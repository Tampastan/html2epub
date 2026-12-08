# -*- coding: utf-8 -*-
"""
epub_core.py —— 多个 HTML「直接拼接」合并为 EPUB 的核心逻辑（不依赖 GUI，可单独调用 / 测试）

主要入口:
    scan_files(files, opts)                                  -> ScanResult
        扫描：书名/作者候选、目录候选（含默认勾选建议）、正文首图、文件编码
    prepare_preview(files, opts, toc, out_dir)               -> PreviewData
        预览：合并后的扁平正文序列（含文件接缝标记），供校对 / 手动修改
    apply_rules(items, rules)                                -> (items, counts)
        全书查找替换规则（普通文字或正则；只改文字不破坏标签，也可作用于 HTML 源码）
    apply_patches(items, patches, rules)                     -> (items, report)
        手动修改：按“原文内容”定位（与位置无关），文件增减、选项微调后仍能套用
    analyze_seams(items)                                     -> [Seam]
        接缝检查：断段、重复段落、续页标题重复、残留提示文字、空文件
    build_epub(files, opts, meta, toc_entries, cover, out, patches)  -> dict(统计信息)
        生成：按用户确认后的目录写出 EPUB3（同时带 EPUB2 的 toc.ncx，兼容老阅读器）
    工作稿：doc_diff / doc_revert / doc_apply_toc / doc_toc_after_edit / scan_doc …
        导入后正文就是一份工作稿，校对、目录、规则、分页都直接改它；生成时 build_epub(..., doc=工作稿) 所见即所得
    open_epub(path, dest)                                    -> EpubInfo
        读取任意 EPUB 的分段与目录，用于程序内预览
    export_json(files, opts, meta, toc, out, patches, rules) -> dict
        导出 JSON（书籍信息 + 按目录分章的 HTML / 纯文本），可再作为源文件导入
    suggest_toc(entries)                                     -> [建议]
        目录智能建议：哪些不像标题（设为正文）、哪些漏选、级别是否统一、章节号是否连续
        （序 / 前言 / 后记 / 编者序 / 译者后记 这类本来就不带序号的标题不会因为「不含数字」被建议剔除）
    strip_source_trailer(root)                               -> 删掉的段落数
        删掉文末 Anna's Archive（读秀）附加的说明和文件统计 JSON
    源文件支持 HTML 和 JSON / JSON Lines（json_to_html 自动识别常见的章节列表 / 分卷结构）。

设计要点:
    * 所有 HTML 按顺序无缝拼接成一条连续正文流（不是“一个文件 = 一章”）；
    * 目录来自正文中的 h1~h6 标题 + 章节正则（如「第X章」）匹配的段落；
    * 为了阅读器性能，内部可按目录位置把正文切成多个 xhtml，但阅读顺序仍是连续的。
"""
from __future__ import annotations

import base64
import copy
from types import SimpleNamespace
import datetime
import difflib
import hashlib
import html as _html
import io
import json
import os
import pathlib
import posixpath
import re
import tempfile
import threading
import urllib.parse
import urllib.request
import zipfile
from collections import Counter, OrderedDict
from dataclasses import dataclass, field, asdict, fields, replace
from xml.etree import ElementTree as ET

from bs4 import BeautifulSoup, Tag, NavigableString, Comment, Doctype, Declaration, ProcessingInstruction

try:
    from bs4.element import CData
except ImportError:  # pragma: no cover
    CData = Comment

try:
    import lxml  # noqa: F401
    PARSER = "lxml"
except ImportError:  # pragma: no cover
    PARSER = "html.parser"

try:  # EPUB 里的 xhtml 用 HTML 解析器读是有意为之（容错更好），不需要 bs4 的提示
    import warnings
    from bs4 import XMLParsedAsHTMLWarning
    warnings.filterwarnings("ignore", category=XMLParsedAsHTMLWarning)
except ImportError:  # pragma: no cover
    pass

# GUI 可注入一个图片转换器： callable(bytes) -> (bytes, 'png'|'jpeg') | None
IMAGE_CONVERTER = None

HTML_EXTS = (".html", ".htm", ".xhtml", ".xht", ".shtml")
JSON_EXTS = (".json", ".jsonl")
EPUB_EXTS = (".epub",)
SOURCE_EXTS = HTML_EXTS + JSON_EXTS + EPUB_EXTS   # 可作为源文件的格式（EPUB：重新导入编辑）
FIXED_SOURCES = ("JSON", "EPUB")                 # 目录来自源文件结构（JSON 字段 / EPUB 自带目录），不靠标签猜
IMAGE_EXTS = (".jpg", ".jpeg", ".png", ".gif", ".webp", ".bmp")

CN_NUM = "0-9０-９零〇一二两兩三四五六七八九十百千万萬壹贰貳叁參肆伍陆陸柒捌玖拾佰仟"
DEFAULT_CHAPTER_RE = (
    rf"^\s*(?:第\s*[{CN_NUM}]+\s*[章节節回卷巻集部篇編幕话話]"
    r"|(?:序章|序言|序幕|楔子|前言|引子|引言|后记|後記|尾声|尾聲|终章|終章|番外|外传|外傳|附录|附錄|完本感言)(?=$|[\s：:·\-—])"
    r"|(?:chapter|prologue|epilogue)\b)"
)
VOLUME_RE = re.compile(rf"^\s*第\s*[{CN_NUM}]+\s*[卷巻部集篇編]")
PAGE_MARK_RE = re.compile(
    r"\s*[\(（\[【]?\s*(?:第\s*\d+\s*[/／]\s*\d+\s*页|\d+\s*[/／]\s*\d+|第\s*\d+\s*页)\s*[\)）\]】]?\s*$"
)
NAV_LINK_RE = re.compile(
    r"^[\s<«←]*(?:上一[页章节篇]|下一[页章节篇]|返回(?:目录|书页|首页|列表|顶部)?|目录|章节目录|章节列表|回目录|"
    r"加入书签|添加书签|书签|投推荐票|推荐本书|回到顶部|首页|上页|下页|前一页|后一页|上一頁|下一頁|"
    r"prev(?:ious)?(?:\s+page)?|next(?:\s+page)?|index|top)[\s>»→]*$",
    re.I,
)
NAV_LEFTOVER_RE = re.compile(r"^[\s|｜/\\\-—–←→<>«»·,，、:：\[\]【】()（）]*$")

HEADINGS = {"h1", "h2", "h3", "h4", "h5", "h6"}
INLINE_TAGS = {
    "a", "abbr", "b", "bdi", "bdo", "big", "cite", "code", "del", "dfn", "em", "font", "i", "img", "ins",
    "kbd", "mark", "q", "rp", "rt", "ruby", "s", "samp", "small", "span", "strike", "strong", "sub", "sup",
    "time", "tt", "u", "var", "wbr", "br", "label",
}
BLOCK_TAGS = {
    "address", "article", "aside", "blockquote", "center", "dd", "details", "div", "dl", "dt", "figcaption",
    "figure", "footer", "h1", "h2", "h3", "h4", "h5", "h6", "header", "hr", "li", "main", "nav", "ol", "p",
    "pre", "section", "table", "tbody", "thead", "tfoot", "tr", "td", "th", "ul", "caption", "summary",
}
BLOCK_LIST = sorted(BLOCK_TAGS)
KNOWN_TAGS = INLINE_TAGS | BLOCK_TAGS | {"img", "hr", "br", "colgroup", "col", "picture", "hgroup"}
WRAPPER_TAGS = {"div", "section", "article", "main", "body", "html", "center", "header", "footer", "aside"}
REGEX_TAGS = {"p", "div", "span", "b", "strong", "center", "td", "font", "li", "dt"} | HEADINGS
NO_BR_SPLIT = {"pre", "table", "tr", "ul", "ol", "dl"} | HEADINGS
REMOVE_TAGS = [
    "script", "noscript", "style", "link", "meta", "iframe", "frame", "frameset", "input", "button", "select",
    "textarea", "object", "embed", "svg", "math", "video", "audio", "canvas", "source", "track", "template",
    "head", "title", "base", "dialog", "map", "area", "param", "applet",
]
UNWRAP_TAGS = {"form", "html", "body", "nobr", "fieldset", "legend", "label", "noindex"}
ALLOWED_ATTRS = {"class", "href", "src", "alt", "title", "lang", "dir", "colspan", "rowspan", "start",
                 "reversed", "datetime", "cite", "scope", "headers", "abbr"}

TAG_OK = re.compile(r"^[a-z][a-z0-9]*$")
ATTR_OK = re.compile(r"^[A-Za-z_][A-Za-z0-9_.\-]*$")
_WS = re.compile(r"\s+")
_BAD_XML = re.compile("[\x00-\x08\x0b\x0c\x0e-\x1f\ufffe\uffff\ud800-\udfff]")

IMAGE_TYPES = {
    "jpeg": ("jpg", "image/jpeg"),
    "png": ("png", "image/png"),
    "gif": ("gif", "image/gif"),
    "svg": ("svg", "image/svg+xml"),
}

_FACTORY = BeautifulSoup("", "html.parser")


# ----------------------------------------------------------------------------- 数据结构
@dataclass
class Options:
    # 读取 / 清理
    encoding: str = "自动"
    content_selector: str = ""
    remove_selectors: str = ""
    remove_text_regex: str = ""
    clean_nav_links: bool = True
    br_to_p: bool = True
    strip_leading_space: bool = True
    join_broken: bool = False
    file_separator: bool = False
    drop_dup_headings: bool = True
    sync_titles: bool = True
    # 目录识别
    heading_levels: list = field(default_factory=lambda: [1])      # 默认只识别 H1；「第X章」等由章节正则识别
    use_regex: bool = True
    chapter_regex: str = DEFAULT_CHAPTER_RE
    keyword_titles: bool = True       # 识别常见章节名：序 / 前言 / 后记 / 番外 / 附录 / プロローグ / Preface …（独立于章节正则）
    regex_max_len: int = 40
    promote_regex: bool = True
    suggest_headings: bool = True     # 识别「疑似标题」（加粗/居中的短行、编号行、未启用级别的 h 标签），默认不勾选、供确认
    heading_include: str = ""         # 自定义：额外识别为标题的正则
    include_level: int = 1            #         以上标题的目录级别
    heading_exclude: str = ""         # 自定义：匹配的文字一律不作为标题
    notes_mode: str = "keep"          # 注释：keep 保留 / markers 删除角标 / all 删除角标和注释内容
    cjk_punct: bool = True            # PDF 识别的 JSON（MinerU）：中文语境里的半角标点改为全角（数字、英文、网址不动）
    front_matter: bool = True         # PDF 识别的 JSON：整理书名页（书名加粗放大、作者在书名下方）、版权页小字、推荐语 / 献词
    keep_fonts: bool = True           # JSON 里带字体信息（字号 / 粗体 / 斜体 / 字体名）时保留；明显大号的短行识别为标题
    chinese_convert: str = "none"     # 繁简转换：none 不转换 / t2s 繁→简 / tw2sp 台湾繁体→大陆简体（含用词）/ hk2s 香港繁体→简 / s2t 简→繁 / s2twp 简→台湾繁体（含用词）
    keep_epub_toc: bool = False       # 导入 EPUB：沿用原书自带的目录（nav / toc.ncx），不另外识别标题，目录不可编辑
    pseudo_heading: str = "auto"      # 被识别成标题、但没进目录的段落：auto 自动 / body 按正文 / heading 保留标题字体 / quote 引文·重点字体
    # 输出
    split_mode: str = "level1"  # level1 / all / file / none
    chapter_new_page: bool = True     # 目录中的每个章节都另起一页（每个目录项单独成一个文件；「不拆分」时用分页样式）
    text_indent: bool = True
    toc_page: bool = True             # 封面之后插入可点击跳转的目录页
    embed_images: bool = True
    download_remote: bool = False
    keep_inline_style: bool = False
    use_source_css: bool = True       # 把源网页 CSS / style 中的粗体、斜体、下划线、居中等转换为正文标记
    body_font: str = ""               # 正文统一字体：见 BODY_FONTS（"" = 不指定，跟随阅读器）
    body_font_headings: bool = False  # 标题也用正文字体
    body_font_front: bool = False     # 书名页 / 版权页 / 献词等也用正文字体
    custom_css: str = ""

    @classmethod
    def from_dict(cls, d):
        o = cls()
        names = {f.name for f in fields(cls)}
        for k, v in (d or {}).items():
            if k in names:
                setattr(o, k, v)
        return o


# 这些选项会影响「目录候选」的识别结果；其余选项只影响输出排版
SCAN_FIELDS = ("encoding", "content_selector", "remove_selectors", "remove_text_regex", "clean_nav_links",
               "br_to_p", "strip_leading_space", "heading_levels", "use_regex", "chapter_regex", "keyword_titles",
               "regex_max_len", "promote_regex", "suggest_headings", "heading_include", "include_level",
               "heading_exclude", "notes_mode", "cjk_punct", "keep_fonts", "front_matter", "chinese_convert",
               "keep_epub_toc")


# ----------------------------------------------------------------------------- JSON 源文件
_J_TITLE = ("title", "chapterTitle", "chapter_title", "chapterName", "chapter_name", "chapter", "name", "heading",
            "subtitle", "sub_title", "subTitle", "episodeTitle", "episode_title", "sectionTitle", "section_title",
            "subject", "volumeName", "volume_name", "volumeTitle", "volume_title", "volume", "标题", "章节", "章节名",
            "章节标题", "卷名", "サブタイトル", "章タイトル", "話タイトル", "タイトル", "見出し")
_J_CONTENT = ("content", "html", "text", "body", "chapterContent", "chapter_content", "chapterText", "chapter_text",
              "chapterBody", "chapter_body", "contentText", "content_text", "txt", "article", "paragraphs", "story",
              "lines", "honbun", "正文", "内容", "本文", "テキスト")
_J_LIST = ("chapters", "chapterList", "chapter_list", "volumes", "volumeList", "volume_list", "list", "items", "data",
           "catalog", "toc", "contents", "sections", "result", "records", "entries", "children", "book", "章节", "目录", "episodes", "エピソード", "話", "章")
_J_BOOK = ("bookName", "book_name", "bookTitle", "book_title", "novelName", "novel_name", "title", "name", "书名", "書名", "作品名", "作品")
_J_AUTHOR = ("author", "authorName", "author_name", "writer", "creator", "作者", "著者", "作者名")
_J_DESC = ("intro", "description", "desc", "summary", "synopsis", "简介", "あらすじ", "紹介")
_J_VOL = ("volumeName", "volume_name", "volumeTitle", "volume_title", "volName", "vol_name", "volume", "vol", "卷名",
          "分卷名", "分卷", "卷", "巻")
_J_IMG_FIELDS = ("images", "imgs", "illustrations", "pictures", "插图", "图片", "挿絵")
_J_COVER = ("cover", "coverUrl", "cover_url", "coverImage", "cover_image", "coverImg", "cover_img", "bookCover",
            "book_cover", "thumbnail", "thumb", "封面", "表紙")


def _j_get(d, keys):
    if not isinstance(d, dict):
        return None
    low = {str(k).lower(): v for k, v in d.items()}
    for k in keys:
        v = low.get(k.lower())
        if v not in (None, "", [], {}):
            return v
    return None


# 数字（汉字 / 日文 / 阿拉伯 / 全角 / 大写 / 圈号 / 罗马数字符号）
NUM_CHARS = "0-9０-９〇零一二三四五六七八九十百千万萬亿億两兩壹贰貳叁參肆伍陆陸柒捌玖拾佰仟壱弐参廿卅卌"
_NUM_SYM = "\u2460-\u2473\u2474-\u2487\u2488-\u249b\u2160-\u217f\u3220-\u3229"
_NN = rf"[{NUM_CHARS}{_NUM_SYM}]"
_ROMAN_WORD = r"(?:chapter|part|vol(?:ume)?\.?|book|episode|act|section)\s+[ivxlcdm]+\b"
_HAS_NUM = re.compile(rf"{_NN}|\b{_ROMAN_WORD}", re.I)
# 「序号位置」上的数字：第N… / 卷N / Chapter N / N、 / (N) / 末尾的 N / （上）（下）
_NUMBERED = re.compile(
    rf"^\s*第\s*{_NN}+"
    rf"|^\s*(?:卷|巻|其之?|其ノ|vol\.?|volume|chapter|ch\.|part|book|episode|ep\.|no\.|act|section|#)\s*{_NN}+"
    rf"|^\s*{_ROMAN_WORD}"
    rf"|^\s*{_NN}+\s*(?:[章节節回话話幕篇集部卷巻册冊折出]|[、.．:：·・\-—_)）\]】〕]|\s|$)"
    rf"|^\s*[（(【\[〔]\s*{_NN}+\s*[)）】\]〕]"
    rf"|^\s*[IVXLC]+\s*[、.．:：]"
    rf"|(?:[\s·・_\-—(（【\[〔]){_NN}+\s*[)）】\]〕]?\s*$"
    rf"|[（(]\s*[上中下终終完]\s*[)）]\s*$", re.I)


# 常见的无序号章节名：序 / 后记 / 番外 / プロローグ / Preface …（目录识别和智能建议共用）
_KW_CJK = ("序章|序言|序幕|序曲|序篇|序文|自序|代序|原序|总序|總序|小序|新版序|再版序|译序|譯序|译者序|譯者序|作者序|序|"
           "楔子|前言|引子|引言|导言|導言|导读|導讀|题记|題記|卷首语|卷首語|写在前面|寫在前面|开篇|開篇|出版说明|出版說明|编者按|編者按|"
           "献词|獻詞|后记|後記|后序|後序|译后记|譯後記|编后记|編後記|跋|尾声|尾聲|终章|終章|最终章|最終章|最终话|最終話|"
           "大结局|大結局|完结篇|完結篇|完結編|结语|結語|尾话|尾話|终曲|終曲|间奏|間奏|"
           "番外篇|番外编|番外編|番外|外传|外傳|外伝|特别篇|特別篇|特別編|间章|間章|幕间|幕間|插曲|闲话|閑話|余话|餘話|余話|断章|斷章|"
           "后日谈|後日談|附录|附錄|致谢|致謝|鸣谢|鳴謝|作者简介|作者簡介|内容简介|內容簡介|完本感言|"
           "[上中下前后後][卷部篇册冊巻]|"
           "プロローグ|エピローグ|あとがき|まえがき|後書き|前書き|はじめに|おわりに|終わりに|特典|書き下ろし|おまけ")
_KW_EN = (r"prologue|epilogue|preface|foreword|afterword|postscript|appendix|interlude|intermission|introduction|"
          r"acknowledg(?:e)?ments?|dedication|author'?s\s+note|side\s*story|extra|bonus(?:\s+chapter)?")
# 整行就是关键词，或「关键词 + 分隔符 + 短副标题」（「序幕拉开了」「Extra money…」这类句子不算）
KEYWORD_TITLE_RE = re.compile(
    rf"^\s*(?:(?:{_KW_CJK})\s*[{NUM_CHARS}A-Za-z]{{0,4}}(?:\s*$|[\s　：:·・\-—–、（(【「『][^。！？!?，,；;]{{0,30}}$)"
    rf"|(?:{_KW_EN})(?:\s+(?:\d+|[ivxlc]+))?\s*(?:$|[:：.\-—–]\s*[^。！？!?]{{0,40}}$))", re.I)


# 带修饰语的序 / 后记：编者序、译者后记、中文版序言、再版后记、代后记、《书名》序、新版序二 …（本来就不带序号）
_PREFACE_MOD = (r"编者|編者|译者|譯者|作者|著者|笔者|筆者|校者|注者|评注者|出版者|出版|主编|主編|丛书|叢書|全书|全書|本书|本書|"
                r"中文版|中译本|中譯本|中文本|简体版|簡體版|简体中文版|簡體中文版|繁体版|繁體版|英文版|日文版|"
                r"新版|再版|修订版|修訂版|增订版|增訂版|初版|首版|原版|原著|典藏版|纪念版|紀念版|珍藏版|精装版|精裝版|"
                rf"第\s*{_NN}+\s*版|{_NN}+版|"
                r"中文|英文|名家|作家|推荐|推薦|特约|特約|总|總|原|自|代|小|新|译|譯|编|編|著")
_PREFACE_RE = re.compile(
    rf"^\s*(?:《[^》]{{1,30}}》\s*(?:{_PREFACE_MOD})?|(?:{_PREFACE_MOD}))\s*的?\s*"
    r"(?:序言|序文|序|前言|引言|导言|導言|导读|導讀|后记|後記|后序|後序|跋语|跋語|跋|附记|附記|结语|結語|题记|題記)"
    rf"\s*{_NN}{{0,2}}\s*(?:$|[\s　：:·・\-—–（(【「『][^。！？!?]{{0,30}}$)")
_PREFACE_EXTRA = re.compile(r"^\s*(?:写在后面|寫在後面|写在最后|寫在最後|写在书后|寫在書後|尾记|尾記|跋记|跋記)"
                            r"\s*(?:$|[\s　：:·・\-—–（(【「『][^。！？!?]{0,30}$)")


_PREFACE_PLAIN = re.compile(
    r"^\s*(?:序言|序文|序|前言|引言|导言|導言|导读|導讀|题记|題記|写在前面|寫在前面|后记|後記|后序|後序|跋|结语|結語|"
    r"preface|foreword|afterword|postscript|introduction|まえがき|あとがき|はじめに|おわりに)"
    rf"\s*{_NN}{{0,2}}\s*(?:$|[\s　：:·・\-—–（(【「『][^。！？!?]{{0,30}}$)", re.I)


def is_preface_title(t):
    """序 / 前言 / 后记类标题（含编者序、译者后记、中文版序言、《书名》序 等）：本来就不带序号"""
    t = norm_ws(t or "")
    return 0 < len(t) <= 40 and bool(_PREFACE_PLAIN.match(t) or _PREFACE_RE.match(t) or _PREFACE_EXTRA.match(t))


def is_keyword_title(t):
    """常见的无序号章节名：序 / 序言 / 编者序 / 后记 / 译者后记 / 番外 / 附录 / プロローグ / Preface …（不含句子）"""
    t = norm_ws(t or "")
    return 0 < len(t) <= 40 and bool(KEYWORD_TITLE_RE.match(t) or _PREFACE_RE.match(t) or _PREFACE_EXTRA.match(t))


# 不是章节序号的数字：版权 / ISBN / 出版信息、页码
_META_NUM_RE = re.compile(
    # 版权 / 书号 / 出版信息
    r"copyright|©|ⓒ|\(c\)\s*\d|all\s+rights\s+reserved|isbn|issn|(?<![a-z])cip(?![a-z])|(?<![a-z])doi(?![a-z])|"
    r"https?://|www\.|版权|版權|著作权|著作權|书号|書號|统一书号|統一書號|定价|定價|版次|印次|印数|印數|开本|開本|"
    r"印张|印張|字数|字數|出版社|出版日期|出版时间|出版時間|出版发行|出版發行|发行|發行|印刷|印装|印裝|经销|經銷|"
    r"责任编辑|責任編輯|责任校对|責任校對|装帧|裝幀|封面设计|封面設計|出品人|策划编辑|策劃編輯|新华书店|新華書店|"
    r"图字|圖字|京权|京權|登记号|登記號|合同登记|合同登記|数据核字|數據核字|核字|"
    r"第\s*[0-9０-９一二三四五六七八九十]+\s*(?:版(?![\u4e00-\u9fff])|次印刷)|printed\s+in|"
    r"first\s+(?:edition|published)|\bedition\b|\d{4}\s*年\s*\d{1,2}\s*月\s*第|"
    # 联系方式：地址 / 邮编 / 电话 / 传真 / 邮箱 / 备案号
    r"地址|地點|地点|社址|住址|通讯处|通訊處|邮编|郵編|邮政编码|郵政編碼|邮箱|郵箱|信箱|电子邮件|電子郵件|"
    r"电话|電話|传真|傳真|手机|手機|热线|熱線|客服|微信|qq\s*[:：群]|"
    r"(?<![a-z])(?:tel|fax|phone|mobile|e-?mail|zip|postcode|post\s*code|address)\s*[:：.]|"
    r"icp\s*[备備证證]|公网安备|公網安備|[\w.+\-]+@[\w\-]+\.[a-z]{2,}|"
    r"p\.?\s*o\.?\s*box|\b(?:no\.?|room|rm\.|suite|unit|floor|bldg\.?|building)\s*\d+[^\n]{0,40}?"
    r"\b(?:street|st\.|road|rd\.|avenue|ave\.|lane|ln\.|boulevard|blvd|drive|dr\.)|"
    r"\d+[a-z]?\s+(?:[a-z][a-z]+\s+){1,3}(?:street|road|avenue|lane|boulevard|drive)\b", re.I)
# 电话号码 / 长数字串：021-12345678、(010)6500 4567、13912345678、+86 21 1234 5678、200040
_PHONE_RE = re.compile(r"(?:\+\d{1,3}[\s\-]?)?\(?0\d{2,3}\)?[\s\-]?\d{3,4}[\s\-]?\d{4}|(?<!\d)1[3-9]\d{9}(?!\d)|"
                       r"\+\d{1,3}(?:[\s\-]?\d{2,4}){2,4}")
_LONG_DIGITS_RE = re.compile(r"[0-9０-９]{5,}")
_DIGIT_GROUPS_RE = re.compile(r"\d+\s*[\-–]\s*\d+\s*[\-–]\s*\d+")          # 01-2021-3456（登记号 / 书号）
# 中文地址：省 / 市 / 区 / 县 / 镇 至少两级 + 「路 / 街 / 弄 + 号」
_ADDR_UNITS_RE = re.compile(r"[省市区區县縣镇鎮]")
_ADDR_ROAD_RE = re.compile(r"(?:路|街|道|弄|巷|胡同|大道|大街|里)\s*[0-9０-９一二三四五六七八九十百]+\s*(?:号|號|弄|栋|棟|楼|樓|室|层|層|座|单元|單元)")
_CHAP_PREFIX = re.compile(rf"^\s*第\s*{_NN}+\s*[章节節回话話幕篇集卷巻部]")
_DASH = r"\-–—―~～·•_"
_PAGE_LINE_RE = re.compile(
    rf"^\s*(?:[{_DASH}]+\s*[0-9０-９]{{1,4}}\s*[{_DASH}]+"
    rf"|(?:p|pp|pg|page|pages|頁|页|ページ)\.?\s*[0-9０-９]{{1,4}}(?:\s*(?:/|／|of)\s*[0-9０-９]{{1,5}})?"
    rf"|第\s*[0-9０-９一二三四五六七八九十百千]{{1,6}}\s*[页頁]"
    rf"|[0-9０-９]{{1,4}}\s*(?:[页頁]|ページ)"
    rf"|[0-9０-９]{{1,4}}\s*(?:/|／|of)\s*[0-9０-９]{{1,5}}"
    rf"|[{_DASH}]\s*[0-9０-９]{{1,4}}|[0-9０-９]{{1,4}}\s*[{_DASH}])\s*$", re.I)
_BARE_NUM_RE = re.compile(r"\s*[0-9０-９]{1,4}\s*")
_TERMINAL = ("。", "！", "？", "!", "?", "…", "”", "」", "』", "）", ")", ".", "；", ";", ":", "：", "—", "～", "~", "’", '"', "》")


def is_page_like(t):
    """明显是页码的写法：- 12 - / 第12页 / Page 12 / 12/300（单独的纯数字要结合上下文判断，不在此列）"""
    return bool(_PAGE_LINE_RE.match(t or ""))


def is_bare_number(t):
    return bool(_BARE_NUM_RE.fullmatch(t or ""))


def is_meta_line(t):
    """版权 / ISBN / 著作权登记号 / 出版信息 / 地址 / 邮编 / 电话之类的行（其中的数字不是章节序号）"""
    t = t or ""
    if len(t) > 160 or _CHAP_PREFIX.match(t):
        return False
    if _META_NUM_RE.search(t) or _DIGIT_GROUPS_RE.search(t):
        return True
    if _PHONE_RE.search(t) and not _NUMBERED_WORD.match(t):
        return True
    if _LONG_DIGITS_RE.search(t) and not _NUMBERED_WORD.match(t):
        return True                                    # 5 位以上的数字串：邮编 / 号码，不是章节序号
    return len(_ADDR_UNITS_RE.findall(t)) >= 2 and bool(_ADDR_ROAD_RE.search(t))


_NUMBERED_WORD = re.compile(rf"^\s*(?:第\s*{_NN}+|(?:chapter|ch\.|part|episode|ep\.|vol\.?|volume)\s*{_NN}+)", re.I)


def _not_seq_number(t):
    return is_page_like(t) or is_meta_line(t)


def has_number(t):
    """标题里是否含有数字（汉字 / 日文 / 阿拉伯 / 全角 / 罗马数字）；版权 / ISBN / 页码里的数字不算"""
    return not _not_seq_number(t) and bool(_HAS_NUM.search(t or ""))


def is_numbered(t):
    """标题是否带序号（数字出现在序号位置，如 第三章 / 1、 / Chapter 2 / （二））；版权 / ISBN / 页码不算"""
    return not _not_seq_number(t) and bool(_NUMBERED.search(t or ""))


_J_CHAPLIKE = re.compile(
    rf"^\s*(?:第\s*{_NN}+\s*[章节節回话話幕篇集部卷巻]|(?:chapter|ch\.|part|vol\.?|volume)\s*(?:\d+|[ivxlc]+\b)|"
    rf"{_NN}{{1,5}}\s*[、.．:：]|[（(]{_NN}{{1,4}}[)）]|序章|序言|楔子|前言|引子|后记|後記|尾声|終章|终章|番外|外传|"
    rf"プロローグ|エピローグ|あとがき|まえがき)", re.I)
_J_SENT_END = ("。", "！", "？", "!", "?", "；", "，", ",", "…", "”", "」", "』")
_J_META_KEYS = {k.lower() for k in _J_BOOK + _J_AUTHOR + _J_DESC} | {
    "id", "url", "link", "cover", "coverurl", "cover_url", "img", "image", "time", "date", "updatetime", "update_time",
    "status", "type", "category", "tags", "tag", "words", "wordcount", "word_count", "source", "lang", "language",
    "isbn", "publisher", "code", "msg", "message", "app", "version"} | {k.lower() for k in _J_VOL + _J_IMG_FIELDS + _J_COVER}
_J_PAGE_KEYS = ("page", "page_no", "pageno", "page_num", "pagenum", "page_number", "pagenumber", "page_index",
                "pageindex", "page_idx", "pageid", "page_id", "pg", "页", "页码", "頁", "ページ")
_J_NOTE_KEYS = ("notes", "note", "footnotes", "footnote", "endnotes", "endnote", "annotations", "annotation", "remarks",
                "注", "注释", "注釋", "注解", "脚注", "腳注", "尾注", "译注", "譯注", "编注", "註", "註釋", "注記", "訳注")
_J_SKIP_KEYS = {k.lower() for k in _J_PAGE_KEYS + _J_NOTE_KEYS} | {
    "bbox", "box", "polygon", "geometry", "boundingbox", "bounding_box", "coordinates", "coords", "points", "position",
    "rect", "font", "fonts", "metadata", "confidence", "score", "relationships", "prov", "provenance"}
_J_META_KEYS |= _J_SKIP_KEYS


class _JBody(str):
    """章节正文（字符串），附带该章的注释列表 notes=[(角标, 注释文字)]"""
    def __new__(cls, s, notes=None):
        o = super().__new__(cls, s or "")
        o.notes = list(notes or [])
        return o


# ---- 注释
_NOTE_LEAD_RE = re.compile(
    r"^\s*(\[\s*(?:注\s*)?\d{1,3}\s*\]|［\s*(?:注\s*)?\d{1,3}\s*］|〔\s*(?:注\s*)?\d{1,3}\s*〕|【\s*注?\s*\d{1,3}\s*】|"
    r"\[\^\d{1,3}\]:?|[\u2460-\u2473\u3251-\u325f\u32b1-\u32bf]|[（(]\s*注?\s*\d{1,3}\s*[)）]|注\s*\d{1,3}\s*[:：.．]?|"
    r"※\s*\d{1,3}|\*\s*\d{1,3}|\d{1,3}\s*[)）]|[*※†‡]+)\s*(.+)$", re.S)
_INLINE_MARK_RE = re.compile(
    r"\[\s*(?:注\s*)?(\d{1,3})\s*\]|［\s*(?:注\s*)?(\d{1,3})\s*］|〔\s*(?:注\s*)?(\d{1,3})\s*〕|【\s*注\s*(\d{1,3})\s*】|"
    r"\[\^(\d{1,3})\]|([\u2460-\u2473\u3251-\u325f\u32b1-\u32bf])|※(\d{1,3})|(?<=[^\s\d*])\*(\d{1,2})(?!\d)")
_SUP_MARK_RE = re.compile(r"<sup\b[^>]*>\s*(\[?\s*(?:注\s*)?(\d{1,3}|[\u2460-\u2473*※†‡])\s*\]?)\s*</sup>", re.I)


def _circled_val(ch):
    o = ord(ch)
    if 0x2460 <= o <= 0x2473:
        return o - 0x2460 + 1
    if 0x3251 <= o <= 0x325F:
        return o - 0x3251 + 21
    if 0x32B1 <= o <= 0x32BF:
        return o - 0x32B1 + 36
    return None


def _mark_key(m):
    """角标 → 比较用的键：[1] / ① / 注1 / *1 → 1；* / ※ → 原样"""
    m = str(m or "").strip()
    if not m:
        return None
    if len(m) == 1 and _circled_val(m):
        return _circled_val(m)
    d = re.search(r"\d+", m.translate(str.maketrans("０１２３４５６７８９", "0123456789")))
    if d:
        return int(d.group(0))
    for ch in m:
        if _circled_val(ch):
            return _circled_val(ch)
    return re.sub(r"[\s\[\]［］〔〕【】()（）:：.．]", "", m) or None


def _split_mark(s):
    """「[1] 注释文字」→ ("[1]", "注释文字")；没有角标时 (None, 原文)"""
    s = (s or "").strip()
    m = _NOTE_LEAD_RE.match(s)
    if m and m.group(2).strip():
        return m.group(1).strip(), m.group(2).strip()
    return None, s


_J_MARK_KEYS = ("mark", "marker", "label", "symbol", "sign", "ref", "anchor", "num", "no", "number", "index", "idx",
                "seq", "id", "key", "sup", "序号", "编号", "番号", "标记")
_J_NOTE_TEXT_KEYS = ("text", "content", "note", "body", "value", "html", "desc", "description", "explain", "comment",
                     "注释", "内容", "注", "説明", "本文")


_MARK_LIKE = re.compile(r"[0-9０-９\u2460-\u2473\u3251-\u325f\u32b1-\u32bf*※†‡]")


def _j_note_item(d):
    low = {str(k).lower(): v for k, v in d.items()}
    mark = None
    for k in _J_MARK_KEYS:
        v = low.get(k.lower())
        if isinstance(v, (str, int)) and not isinstance(v, bool) and 0 < len(str(v).strip()) <= 12 \
                and _MARK_LIKE.search(str(v)):
            mark = str(v).strip()
            break
    text = ""
    for k in _J_NOTE_TEXT_KEYS:
        v = low.get(k.lower())
        if v not in (None, "", [], {}) and not isinstance(v, (int, float)):
            text = _j_text(v)
            break
    if not text:
        strs = [v for k, v in d.items() if isinstance(v, str) and str(v).strip() != (mark or "")]
        text = max(strs, key=len) if strs else ""
    if re.search(r"<[a-zA-Z/][^>]*>", text):
        text = norm_ws(_html.unescape(re.sub(r"<[^>]+>", " ", text)))
    if mark is None or _j_idlike(mark) and not re.fullmatch(r"\d{1,3}", mark):
        m2, t2 = _split_mark(text)
        if m2:
            mark, text = m2, t2
        elif mark is not None and not re.fullmatch(r"\d{1,3}", mark):
            mark = None
    return mark, text.strip()


def _j_note_list(v):
    out = []
    if isinstance(v, str):
        for ln in re.split(r"\r\n|\r|\n", v):
            if ln.strip():
                out.append(_split_mark(ln))
    elif isinstance(v, list):
        for x in v:
            if isinstance(x, str):
                if x.strip():
                    out.append(_split_mark(x))
            elif isinstance(x, dict):
                out.append(_j_note_item(x))
            elif isinstance(x, list) and len(x) >= 2:
                out.append((str(x[0]).strip(), _j_text(x[1]).strip()))
    elif isinstance(v, dict):
        if any(str(k).lower() in _J_NOTE_TEXT_KEYS for k in v):
            out.append(_j_note_item(v))
        else:
            for k, val in v.items():
                t = _j_text(val).strip()
                if t:
                    out.append((str(k).strip(), t))
    return [(m, t) for m, t in out if t]


def _j_notes(d):
    """dict 里注释字段（notes / footnotes / 注释 …）的内容 → [(角标, 文字)]"""
    if not isinstance(d, dict):
        return []
    out = []
    for k, v in d.items():
        if str(k).lower() in {x.lower() for x in _J_NOTE_KEYS} and v not in (None, "", [], {}):
            out.extend(_j_note_list(v))
    return out


# ---- 文字块的类型（PDF / OCR / 版面分析导出的 JSON 常带 type / label / role 字段）
_J_TYPE_KEYS = ("type", "kind", "category", "role", "label", "block_type", "blocktype", "element_type", "elementtype",
                "layout_type", "paragraph_type", "semantic_type", "class")
_KIND_DROP = {"pageheader", "pagefooter", "header", "footer", "pagenumber", "pagenum", "pageno", "artifact", "artefact",
              "discarded", "abandon", "watermark", "runninghead", "runningheader", "runningfooter", "页眉", "页脚", "页码"}
_KIND_HEAD = {"title", "heading", "sectionheader", "sectionheading", "sectiontitle", "chaptertitle", "chapter", "headline",
              "doctitle", "documenttitle", "subtitle", "subheading", "标题", "章节标题", "見出し"}
_KIND_NOTE = {"footnote", "footnotes", "pagefootnote", "endnote", "note", "notes", "annotation", "fn", "脚注", "注释", "注"}
_KIND_FINE = {"word", "words", "char", "character", "token", "glyph", "symbol"}
_KIND_PARA = {"text", "paragraph", "para", "p", "narrativetext", "uncategorizedtext", "listitem", "list", "caption",
              "figurecaption", "tablecaption", "quote", "blockquote", "line", "textline", "body", "bodytext", "plaintext",
              "abstract", "formula", "equation", "code", "address", "textblock", "正文", "段落", "本文"}
_KIND_IMG = {"image", "img", "picture", "figure", "photo", "illustration", "graphic", "chart", "pic", "imageblock",
             "图片", "插图", "图", "図", "画像", "挿絵"}
_KIND_TABLE = {"table", "tablebody", "表格", "表"}
_J_FINE_KEYS = {"lines", "line", "words", "word", "spans", "span", "chars", "characters", "tokens", "glyphs", "runs",
                "segments", "textlines"}
_J_OWN_TEXT_KEYS = ("text", "content", "html", "value", "plain_text", "plaintext", "md", "markdown", "txt", "string",
                    "正文", "内容", "本文", "テキスト")


def _j_type(d):
    low = {str(k).lower(): v for k, v in d.items()}
    for k in _J_TYPE_KEYS:
        v = low.get(k)
        if isinstance(v, str) and 0 < len(v) <= 40:
            return v
    p = low.get("path")
    if isinstance(p, str) and p.startswith("//"):          # Adobe PDF Extract：//Document/H1[2]
        return p.rsplit("/", 1)[-1]
    return None


def _j_kind(t):
    """类型名 → drop 页眉页脚页码 / h 标题 / note 注释 / fine 词字 / p 正文 / None 未知或容器"""
    if not t:
        return None
    t = re.sub(r"\[\d+\]$", "", str(t).strip())
    s = re.sub(r"[^a-z0-9\u3040-\u30ff\u4e00-\u9fff]", "", t.lower())
    if re.fullmatch(r"h[1-6]|heading[1-6]|title[1-6]|header[1-6]", s):
        return "h"
    if s in _KIND_DROP:
        return "drop"
    if s in _KIND_HEAD:
        return "h"
    if s in _KIND_NOTE:
        return "note"
    if s in _KIND_FINE:
        return "fine"
    if s in _KIND_IMG:
        return "img"
    if s in _KIND_TABLE:
        return "table"
    if s in _KIND_PARA:
        return "p"
    return None


def _j_level(d, t):
    m = re.search(r"(?:^|[^a-z])h(?:eading|eader|)?\s*([1-6])\b", str(t or "").lower()) or \
        re.fullmatch(r"(?:title|heading)([1-6])", str(t or "").lower())
    if m:
        return int(m.group(1))
    v = _j_get(d, ("level", "depth", "heading_level", "headinglevel", "lvl", "hlevel", "outline_level", "text_level",
                   "textlevel", "title_level"))
    if isinstance(v, (int, float)) and not isinstance(v, bool) and 0 < v <= 6:
        return int(v)
    if isinstance(v, str) and v.isdigit() and 0 < int(v) <= 6:
        return int(v)
    return None


def _j_own_text(d):
    low = {str(k).lower(): v for k, v in d.items()}
    for k in _J_OWN_TEXT_KEYS:
        v = low.get(k.lower())
        if isinstance(v, str) and v.strip():
            return v
    return None


def _j_page_of(d):
    low = {str(k).lower(): v for k, v in d.items()}
    for k in _J_PAGE_KEYS:
        v = low.get(k.lower())
        if isinstance(v, (int, float)) and not isinstance(v, bool):
            return int(v)
        if isinstance(v, str) and v.strip().isdigit():
            return int(v.strip())
    md = low.get("metadata")
    if isinstance(md, dict):
        return _j_page_of(md)
    pv = low.get("prov") or low.get("provenance")
    if isinstance(pv, list) and pv and isinstance(pv[0], dict):
        return _j_page_of(pv[0])
    return None


def _j_textish(v):
    """v 中是否有带文字的 dict（用来判断要不要往下走）"""
    if isinstance(v, dict):
        return _j_own_text(v) is not None or any(_j_textish(x) for x in v.values() if isinstance(x, (list, dict)))
    if isinstance(v, list):
        return any(isinstance(x, str) and x.strip() for x in v[:50]) or any(_j_textish(x) for x in v[:50] if isinstance(x, (dict, list)))
    return False


# ---- 段落行：普通文字一行一段；RAW 开头 = 原样 HTML 块（图片 / 表格 / 带格式段落）；SUB 开头 = 章内小节标题
RAW = "\x01"
_SUB = "\x01\x02"
_J_IMG_KEYS = ("img_path", "image_path", "imgpath", "imagepath", "img_url", "image_url", "imgurl", "imageurl", "img_src",
               "image_src", "src", "url", "uri", "path", "file", "filename", "file_path", "filepath", "filepaths", "href",
               "image", "img", "picture", "pic", "data")
_IMG_LIKE = re.compile(r"^data:image/|\.(?:jpe?g|png|gif|webp|bmp|svg)(?:[?#].*)?$", re.I)


def _raw(h):
    return RAW + (h or "").replace("\r", "").replace("\n", "&#10;")


_FURN_CLASS = {"header": "x-header", "footer": "x-footer", "pagenum": "x-pagenum"}
_FURN_PREFIX = RAW + '<p class="x-'


def _furn_line(kind, text):
    """识别出来的页眉 / 页脚 / 页码：做成带分类 class 的段落（留在工作稿里方便核对，生成 EPUB、导出时去掉）"""
    return _raw(f'<p class="{_FURN_CLASS.get(kind, "x-header")}">{esc(norm_ws(text))}</p>')


def _is_furn_line(ln):
    return isinstance(ln, str) and ln.startswith(_FURN_PREFIX)


def _sub(text, lv=None, rel="b"):
    return _SUB + f"{lv or ''}|{rel}|{norm_ws(text)}"


def _sub_parts(ln):
    lv, rel, t = ln[2:].split("|", 2)
    return (int(lv) if lv.isdigit() else None), rel, t


def _ln_text(ln):
    """段落行的纯文字（比较、判断用）"""
    if ln.startswith(_SUB):
        return _sub_parts(ln)[2]
    if ln.startswith(RAW):
        return norm_ws(_html.unescape(re.sub(r"<[^>]+>", "", ln[1:].replace("&#10;", " "))))
    return ln


def _j_img_src(v, loose=False, depth=0):
    """取图片地址：本地路径 / 网址 / data URI；loose=True（类型已写明是图片）时不要求扩展名"""
    if isinstance(v, str):
        s = v.strip()
        if not s or "\n" in s[:300]:
            return None
        if _IMG_LIKE.search(s[:400]) or (loose and len(s) <= 2000 and " " not in s[:200]
                                         and (s.startswith(("http://", "https://", "//", "data:")) or "/" in s or "." in s)):
            return s
        return None
    if isinstance(v, list):
        for x in v[:3]:
            r = _j_img_src(x, loose, depth + 1)
            if r:
                return r
        return None
    if not isinstance(v, dict) or depth > 2:
        return None
    low = {str(k).lower(): x for k, x in v.items()}
    for k in _J_IMG_KEYS:
        x = low.get(k)
        if x is not None and not (k == "path" and isinstance(x, str) and x.startswith("//") and not _IMG_LIKE.search(x)):
            r = _j_img_src(x, loose, depth + 1)
            if r:
                return r
    return None


def _j_caption(d, keys=("img_caption", "image_caption", "caption", "captions", "img_footnote", "image_footnote",
                        "说明", "說明", "图注", "キャプション")):
    low = {str(k).lower(): v for k, v in d.items()}
    parts = []
    for k in keys:
        v = low.get(k)
        if isinstance(v, str):
            parts.append(v)
        elif isinstance(v, list):
            parts.extend(x if isinstance(x, str) else str((x or {}).get("text") or "") for x in v
                         if isinstance(x, (str, dict)))
    t = " ".join(p for p in parts if p and p.strip())
    return norm_ws(_html.unescape(re.sub(r"<[^>]+>", " ", t)))[:300]


def _j_img_html(src, cap="", alt=None):
    alt = cap if alt is None else alt
    h = f'<p class="pic"><img src="{esc(src)}" alt="{esc((alt or "")[:100])}"/></p>'
    if cap:
        h += f'<p class="caption">{esc(cap)}</p>'
    return h


def _j_table_html(d):
    low = {str(k).lower(): v for k, v in d.items()}
    cap = _j_caption(d, ("table_caption", "caption", "captions", "title"))
    foot = _j_caption(d, ("table_footnote",))
    h = None
    for k in ("table_body", "html", "table_html", "tablehtml", "content", "text", "body", "value", "markdown", "md"):
        v = low.get(k)
        if isinstance(v, str) and re.search(r"<table\b", v, re.I):
            h = re.sub(r"<(script|style)\b.*?</\1>", "", v, flags=re.S | re.I)
            break
    if h is None:
        data = low.get("data")
        grid = data.get("grid") if isinstance(data, dict) else None
        if isinstance(grid, list) and grid and all(isinstance(r, list) for r in grid):
            rows = []
            for r in grid[:500]:
                rows.append("<tr>" + "".join(f"<td>{esc(norm_ws(str((c or {}).get('text') or '')) if isinstance(c, dict) else str(c))}</td>"
                                             for c in r) + "</tr>")
            h = "<table>" + "".join(rows) + "</table>"
    if h is None:
        return None
    return (f'<p class="caption">{esc(cap)}</p>' if cap else "") + h + \
        (f'<p class="caption">{esc(foot)}</p>' if foot else "")


def _j_docling(obj):
    """Docling 导出（texts / pictures / tables + body 引用顺序）→ 按阅读顺序排列的块列表；图注并入图片"""
    if not (isinstance(obj, dict) and isinstance(obj.get("body"), dict) and isinstance(obj.get("texts"), list)):
        return obj
    idx = {}
    for key in ("texts", "pictures", "tables", "groups", "key_value_items", "form_items"):
        for x in obj.get(key) or []:
            if isinstance(x, dict) and isinstance(x.get("self_ref"), str):
                idx[x["self_ref"]] = x
    used = set()
    for key in ("pictures", "tables"):
        for x in obj.get(key) or []:
            if not isinstance(x, dict):
                continue
            caps = []
            for c in x.get("captions") or []:
                r = c.get("$ref") if isinstance(c, dict) else None
                if r in idx:
                    caps.append(str(idx[r].get("text") or ""))
                    used.add(r)
            if caps:
                x["caption"] = " ".join(caps)
                x.pop("captions", None)
    seq, seen = [], set()

    def walk(node, d=0):
        if d > 30:
            return
        for c in node.get("children") or []:
            r = c.get("$ref") if isinstance(c, dict) else None
            if not r or r in seen or r in used:
                continue
            seen.add(r)
            x = idx.get(r)
            if x is None:
                continue
            if r.startswith("#/groups"):
                walk(x, d + 1)
                continue
            seq.append(x)
            if x.get("children") and not r.startswith(("#/pictures", "#/tables")):
                walk(x, d + 1)          # 图片 / 表格内部识别出的文字不放进正文
    walk(obj["body"])
    return {"blocks": seq} if seq else obj


def _j_needs_rich(v):
    return isinstance(v, list) and any(
        isinstance(x, dict) and (_j_kind(_j_type(x)) in ("h", "img", "table")
                                 or (_j_own_text(x) is None and _j_img_src(x))
                                 or (_J_FONTS_ON[0] and (_j_style(x) is not None or _j_has_spans(x))))
        for x in v[:500])


# ---- 字体信息：字号 / 粗体 / 斜体 / 下划线 / 字体名（PyMuPDF、pdfplumber、Docling、Word 转换等导出的 JSON 常带）
_J_FONTS_ON = [True]                    # json_to_html 按设置临时开关
_J_SIZE_KEYS = ("size", "font_size", "fontsize", "font-size", "textsize", "text_size", "pt", "point_size", "sz")
_J_FONT_KEYS = ("font", "font_name", "fontname", "font_family", "fontfamily", "font-family", "family", "typeface", "face")
_J_STYLE_SUB = ("font", "style", "formatting", "format", "fmt", "attributes", "attrs", "textstyle", "text_style",
                "properties", "props", "run_properties", "rpr")
_FONT_CLASS_RE = (
    ("ff-kai", re.compile(r"kai|楷", re.I)),
    ("ff-fangsong", re.compile(r"fang\s*song|仿宋|\bfs\b", re.I)),
    ("ff-li", re.compile(r"\bli(?:shu)?\b|隶|隸", re.I)),
    ("ff-yuan", re.compile(r"yuan|圆|圓", re.I)),
    ("ff-mono", re.compile(r"mono|courier|consol|menlo|\bcode\b", re.I)),
    ("ff-hei", re.compile(r"hei|黑|雅黑|sans|gothic|arial|helvetica|verdana|tahoma|deng|等线|segoe", re.I)),
    ("ff-song", re.compile(r"song|宋|ming|明|serif|times|mincho|georgia|garamond|roman|cambria", re.I)),
)
_FONT_BOLD_RE = re.compile(r"bold|heavy|black|semibold|demi|粗|[-,]b$|\bw[6-9]\b", re.I)
_FONT_ITALIC_RE = re.compile(r"italic|oblique|斜", re.I)


def _font_class(name):
    n = re.sub(r"^[A-Z]{6}\+", "", str(name or ""))          # 子集字体前缀 ABCDEF+SimSun
    for cls, rx in _FONT_CLASS_RE:
        if rx.search(n):
            return cls
    return None


def _truthy(v):
    if isinstance(v, bool):
        return v
    if isinstance(v, (int, float)):
        return v != 0
    if isinstance(v, str):
        return v.strip().lower() in ("1", "true", "yes", "y", "on", "bold", "italic", "single", "underline")
    return False


def _j_style(d, depth=0):
    """dict 里的字体信息 → dict(sz=字号, fn=字体名, ff=字体类, b=粗体, i=斜体, u=下划线)；没有任何字体信息时返回 None"""
    if not isinstance(d, dict) or depth > 1:
        return None
    low = {str(k).lower(): v for k, v in d.items()}
    st = {}
    for k in _J_SIZE_KEYS:
        v = low.get(k)
        if isinstance(v, str):
            m = re.fullmatch(r"\s*(\d+(?:\.\d+)?)\s*(?:pt|px)?\s*", v)
            v = float(m.group(1)) if m else None
        if isinstance(v, (int, float)) and not isinstance(v, bool) and 3 <= v <= 300:
            st["sz"] = float(v)
            break
    for k in _J_FONT_KEYS:
        v = low.get(k)
        if isinstance(v, str) and v.strip() and len(v) <= 80:
            st["fn"] = v.strip()
            break
    for k in ("bold", "is_bold", "isbold", "strong", "b", "fontbold", "font_bold"):
        if k in low and not isinstance(low[k], (dict, list)):
            st["b"] = _truthy(low[k])
            break
    for k in ("italic", "is_italic", "isitalic", "em", "i", "fontitalic", "font_italic"):
        if k in low and not isinstance(low[k], (dict, list)):
            st["i"] = _truthy(low[k])
            break
    for k in ("underline", "is_underline", "underlined", "u"):
        if k in low and not isinstance(low[k], (dict, list)):
            st["u"] = _truthy(low[k])
            break
    for k in ("font_weight", "fontweight", "weight", "font-weight"):
        v = low.get(k)
        if isinstance(v, (int, float)) and not isinstance(v, bool):
            st["b"] = v >= 600
        elif isinstance(v, str) and v.strip():
            st["b"] = v.strip().lower() in ("bold", "bolder", "heavy", "black", "semibold") or \
                (v.strip().isdigit() and int(v.strip()) >= 600)
    for k in ("font_style", "fontstyle", "font-style"):
        v = low.get(k)
        if isinstance(v, str) and v.strip():
            st["i"] = "italic" in v.lower() or "oblique" in v.lower()
    fl = low.get("flags")
    if isinstance(fl, int) and not isinstance(fl, bool) and ("sz" in st or "fn" in st):     # PyMuPDF：16 粗体 / 2 斜体
        st.setdefault("b", bool(fl & 16))
        st.setdefault("i", bool(fl & 2))
    sv = low.get("style")
    if isinstance(sv, str) and sv.strip() and len(sv) <= 200:
        sl = sv.lower()
        if ":" in sl:                                        # CSS：font-weight: bold; font-size: 14pt
            css = style_flags(sl)
            for f, k in (("bold", "b"), ("italic", "i"), ("underline", "u")):
                if f in css:
                    st[k] = True
            m = re.search(r"font-size\s*:\s*(\d+(?:\.\d+)?)", sl)
            if m and "sz" not in st:
                st["sz"] = float(m.group(1))
            m = re.search(r"font-family\s*:\s*([^;]+)", sl)
            if m and "fn" not in st:
                st["fn"] = m.group(1).strip(" '\"")
        else:                                                # "bold italic"
            for f, k in (("bold", "b"), ("italic", "i"), ("underline", "u")):
                if f in sl:
                    st[k] = True
    for k in _J_STYLE_SUB:
        v = low.get(k)
        if isinstance(v, dict):
            for kk, vv in (_j_style(v, depth + 1) or {}).items():
                st.setdefault(kk, vv)
    if "fn" in st:
        st["ff"] = _font_class(st["fn"])
        if "b" not in st and _FONT_BOLD_RE.search(st["fn"]):
            st["b"] = True
        if "i" not in st and _FONT_ITALIC_RE.search(st["fn"]):
            st["i"] = True
    return st or None


def _span_text(x):
    for k in ("text", "content", "value", "string", "str", "t"):
        v = x.get(k)
        if isinstance(v, str):
            return v
    return None


def _j_spans(obj):
    """dict 的 lines → spans（或直接 spans / runs）→ [[(文字, 样式)]]（每个内层列表是一行）；没有时返回 None"""
    low = {str(k).lower(): v for k, v in obj.items()}
    rows = None
    lines = low.get("lines") or low.get("textlines")
    if isinstance(lines, list) and lines and all(isinstance(x, dict) for x in lines[:20]):
        rows = []
        for ln in lines:
            lw = {str(k).lower(): v for k, v in ln.items()}
            sp = lw.get("spans") or lw.get("runs")
            if isinstance(sp, list) and sp and all(isinstance(x, dict) for x in sp[:20]):
                rows.append([(t, _j_style(x)) for x in sp for t in [_span_text(x)] if t])
            else:
                t = _span_text(ln)
                if t:
                    rows.append([(t, _j_style(ln))])
    else:
        sp = low.get("spans") or low.get("runs")
        if isinstance(sp, list) and sp and all(isinstance(x, dict) for x in sp[:20]):
            rows = [[(t, _j_style(x)) for x in sp for t in [_span_text(x)] if t]]
    if not rows or not any(rows):
        return None
    return [r for r in rows if r]


def _j_has_spans(x):
    return isinstance(x, dict) and _j_own_text(x) is None and _j_spans(x) is not None


def _st_merge(segs):
    """一段文字里各 span 的样式 → 整段的主要样式（按字数加权）"""
    n = sum(len(t) for t, _s in segs if t.strip()) or 1
    out = {}
    szs, ffs = Counter(), Counter()
    for t, s in segs:
        s = s or {}
        if s.get("sz"):
            szs[round(s["sz"] * 2) / 2] += len(t)
        if s.get("ff"):
            ffs[s["ff"]] += len(t)
    if szs:
        out["sz"] = szs.most_common(1)[0][0]
    if ffs:
        f, c = ffs.most_common(1)[0]
        if c >= 0.6 * n:
            out["ff"] = f
    for k in ("b", "i", "u"):
        c = sum(len(t) for t, s in segs if t.strip() and (s or {}).get(k))
        out[k] = c >= 0.9 * n
    return out


def _seg_html(segs, blk):
    """span 列表 → 行内 HTML：和整段样式不同的部分加 <b> / <i> / <u> / 字体类"""
    out = []
    for t, s in segs:
        s = s or {}
        h = esc(t)
        if not t.strip():
            out.append(h)
            continue
        if s.get("ff") and s["ff"] != blk.get("ff") and s["ff"] != blk.get("ff_body"):
            h = f'<span class="{s["ff"]}">{h}</span>'
        if s.get("u") and not blk.get("u"):
            h = f"<u>{h}</u>"
        if s.get("i") and not blk.get("i"):
            h = f"<i>{h}</i>"
        if s.get("b") and not blk.get("b"):
            h = f"<b>{h}</b>"
        out.append(h)
    return re.sub(r"</(b|i|u)><\1>", "", "".join(out))


def _j_apply_styles(blocks):
    """带字体信息的文字块：以全书正文字号（字数最多的字号）和正文字体为准，给每块加字号 / 粗体 / 斜体 / 字体类；
    明显大于正文、又短又不像句子的块当作标题（级别按字号分层）"""
    styled = [b for b in blocks if b.get("segs") is not None and b["k"] in ("p", "h", "fine")]
    if not styled:
        return blocks
    szc, ffc = Counter(), Counter()
    for b in styled:
        for t, s in b["segs"]:
            s = s or {}
            if s.get("sz"):
                szc[round(s["sz"] * 2) / 2] += len(t)
            if s.get("ff"):
                ffc[s["ff"]] += len(t)
    body = szc.most_common(1)[0][0] if szc else None
    body_ff = ffc.most_common(1)[0][0] if ffc else None
    heads = []
    for b in styled:
        st = _st_merge(b["segs"])
        st["ff_body"] = body_ff
        cls = []
        r = (st["sz"] / body) if (body and st.get("sz")) else 1.0
        plain = norm_ws(b["t"])
        if b["k"] == "p" and body and r >= 1.25 and 0 < len(plain) <= 40 and not plain.endswith(_J_SENT_END) \
                and not is_meta_line(plain) and not is_page_like(plain) and not is_bare_number(plain):
            b["k"] = "h"
            b["szr"] = r
            heads.append(b)
            continue
        if b["k"] == "h":
            continue
        if r >= 1.6:
            cls.append("xlarge")
        elif r >= 1.15:
            cls.append("large")
        elif r <= 0.8:
            cls.append("xsmall")
        elif r <= 0.92:
            cls.append("small")
        for k, c in (("b", "bold"), ("i", "italic"), ("u", "underline")):
            if st.get(k):
                cls.append(c)
        if st.get("ff") and st["ff"] != body_ff:
            cls.append(st["ff"])
        h = _seg_html(b["segs"], st)
        if cls or "<" in h:
            b["html"] = h
            b["cls"] = cls
    if heads:                                            # 标题级别：字号相差 15% 以上分一层（最多 3 层）
        vals = sorted({round(b["szr"], 2) for b in heads}, reverse=True)
        tier, cut = {}, 1
        for j, v in enumerate(vals):
            if j and vals[j - 1] / v >= 1.15:
                cut = min(3, cut + 1)
            tier[v] = cut
        if len(set(tier.values())) > 1:
            for b in heads:
                b["lv"] = b.get("lv") or tier[round(b["szr"], 2)]
    return blocks



def _j_rich_text(v, notes):
    """章节正文是「带类型的块」列表（段落 / 小节标题 / 图片 / 表格 / 注释）→ 段落行"""
    blocks = []
    _j_walk(v, blocks)
    _j_apply_styles(blocks)
    lines = []
    for b in blocks:
        k = b["k"]
        if k == "note":
            notes.append((b.get("mark"), b["t"]))
        elif k == "raw":
            lines.append(_raw(b["t"]))
        elif k == "h":
            if norm_ws(b["t"]):
                lines.append(_sub(b["t"], b.get("lv")))
        elif k in ("p", "fine"):
            if b.get("html") is not None:
                lines.append(_raw(_styled_p(b)))
                continue
            lines.extend(x.strip() for x in str(b["t"]).splitlines() if x.strip())
    return "\n".join(lines)


def _styled_p(b):
    cls = " ".join(b.get("cls") or [])
    return f'<p class="{cls}">{b["html"]}</p>' if cls else f"<p>{b['html']}</p>"


def _j_title_clean(t):
    """标题里的 HTML 标签、转义字符（<b>第1章</b>&nbsp;起 → 第1章 起）"""
    t = str(t or "")
    if "<" in t and re.search(r"<[a-zA-Z/][^>]*>", t):
        t = re.sub(r"<br\s*/?>|</?(?:p|div|h[1-6]|li)\b[^>]*>", " ", t, flags=re.I)
        t = re.sub(r"<[^>]+>", "", t)
    if "&" in t:
        t = _html.unescape(t)
    return norm_ws(t.replace("\xa0", " "))


# ---- 正文是 HTML：拆成段落行（简单段落变成文字行，其余块原样保留），与纯文本走同一套清理
_J_PLAIN_BLOCK = {"p", "div"}


def _frag_lines(h):
    out = []
    for seg in re.split(r"<br\s*/?>", h, flags=re.I):
        seg = seg.strip()
        if not seg:
            continue
        if re.search(r"<[a-zA-Z/!][^>]*>", seg):
            if re.sub(r"<[^>]+>", "", seg).strip() or re.search(r"<img\b", seg, re.I):
                out.append(_raw(f"<p>{seg}</p>"))
        else:
            for x in _html.unescape(seg).split("\n"):
                x = x.strip()
                if x:
                    out.append(x)
    return out


def _node_html(k):
    return k.decode(formatter="minimal") if isinstance(k, Tag) else _html.escape(str(k), quote=False)


def _j_html_walk(root, out, depth):
    run = []

    def flush():
        if run:
            out.extend(_frag_lines("".join(run)))
            run.clear()
    for k in list(root.children):
        if isinstance(k, (Comment, Doctype, Declaration, ProcessingInstruction, CData)):
            continue
        if isinstance(k, NavigableString):
            run.append(_node_html(k))
            continue
        name = (k.name or "").lower()
        if name == "br":
            run.append("<br/>")
            continue
        if name in INLINE_TAGS:
            run.append(_node_html(k))
            continue
        flush()
        if name in WRAPPER_TAGS and has_block_desc(k) and depth < 12:
            _j_html_walk(k, out, depth + 1)
            continue
        if name in _J_PLAIN_BLOCK and not has_block_desc(k) and not k.attrs:
            out.extend(_frag_lines(k.decode_contents(formatter="minimal")))
            continue
        out.append(_raw(_node_html(k)))
    flush()


def _j_html_lines(content):
    try:
        soup = BeautifulSoup(content, "html.parser")
    except Exception:
        return None
    out = []
    _j_html_walk(soup, out, 0)
    return out


# ---- Markdown 正文
_MD_HEAD = re.compile(r"^(#{1,6})\s+(.+?)\s*#*\s*$")
_MD_IMG = re.compile(r"^!\[([^\]]*)\]\(\s*<?([^)\s>]+)>?(?:\s+[\"'][^\"']*[\"'])?\s*\)$")
_MD_INLINE = re.compile(r"\*\*[^*\n]+\*\*|__[^_\n]+__|(?<![*A-Za-z0-9])\*[^*\s][^*\n]*\*(?![*A-Za-z0-9])|`[^`\n]+`|"
                        r"!?\[[^\]\n]+\]\([^)\s]+\)|~~[^~\n]+~~")
_MD_LIST = re.compile(r"^[-*+]\s+(\S.*)$")
_MD_QUOTE = re.compile(r"^>\s?(.*)$")
_MD_HR = re.compile(r"^(?:\*\s*){3,}$|^(?:-\s*){3,}$|^(?:_\s*){3,}$")


def _is_markdown(lines):
    heads = sum(1 for x in lines if _MD_HEAD.match(x))
    imgs = sum(1 for x in lines if _MD_IMG.match(x))
    other = sum(1 for x in lines if _MD_INLINE.search(x) or (_MD_LIST.match(x) and not _MD_HR.match(x))
                or (_MD_QUOTE.match(x) and len(x) > 2))
    return heads + imgs >= 1 or other >= 2


def _md_inline(s):
    h = esc(s)
    h = re.sub(r"!\[([^\]]*)\]\(([^)\s]+)\)", lambda m: f'<img src="{m.group(2)}" alt="{m.group(1)}"/>', h)
    h = re.sub(r"\[([^\]^][^\]]*)\]\(([^)\s]+)\)", r'<a href="\2">\1</a>', h)
    h = re.sub(r"\*\*(.+?)\*\*|__(.+?)__", lambda m: f"<b>{m.group(1) or m.group(2)}</b>", h)
    h = re.sub(r"~~(.+?)~~", r"<s>\1</s>", h)
    h = re.sub(r"(?<![*A-Za-z0-9])\*([^*\s][^*]*?)\*(?![*A-Za-z0-9])", r"<i>\1</i>", h)
    h = re.sub(r"`([^`]+)`", r"<code>\1</code>", h)
    return h


def _j_markdown(lines):
    out, ul, qt = [], [], []

    def flush():
        if ul:
            out.append(_raw("<ul>" + "".join(f"<li>{_md_inline(x)}</li>" for x in ul) + "</ul>"))
            ul.clear()
        if qt:
            out.append(_raw("<blockquote>" + "".join(f"<p>{_md_inline(x)}</p>" for x in qt) + "</blockquote>"))
            qt.clear()
    for ln in lines:
        if ln.startswith(RAW):
            flush()
            out.append(ln)
            continue
        m = _MD_LIST.match(ln)
        if m and not _MD_HR.match(ln):
            if qt:
                flush()
            ul.append(m.group(1))
            continue
        m = _MD_QUOTE.match(ln)
        if m and m.group(1).strip():
            if ul:
                flush()
            qt.append(m.group(1).strip())
            continue
        flush()
        if _MD_HR.match(ln):
            out.append(_raw('<hr class="scene"/>'))
            continue
        m = _MD_HEAD.match(ln)
        if m:
            out.append(_sub(m.group(2), len(m.group(1)), "m"))
            continue
        m = _MD_IMG.match(ln)
        if m:
            out.append(_raw(_j_img_html(m.group(2), "", m.group(1))))
            continue
        if _MD_INLINE.search(ln):
            out.append(_raw(f"<p>{_md_inline(ln)}</p>"))
            continue
        out.append(ln)
    flush()
    return out


def _j_unwrap(lines, st):
    """硬换行（每行固定字数换行的 TXT 式正文）：把同一段被折开的行接回去"""
    plain = [x for x in lines if not x.startswith(RAW) and len(x) >= 10]
    if len(plain) < 8:
        return lines
    noend = [x for x in plain if not _ends_sentence(x)]
    if len(noend) < len(plain) * 0.5:
        return lines
    ls = sorted(len(x) for x in noend)
    L = ls[len(ls) // 2]
    if L < 15 or sum(1 for x in noend if abs(len(x) - L) <= max(3, L * 0.15)) < len(noend) * 0.6:
        return lines
    out, last = [], 0
    for x in lines:
        if out and last >= L * 0.8 and not out[-1].startswith(RAW) and not x.startswith(RAW) \
                and not _ends_sentence(out[-1]) and not _is_chap_line(x) and not is_meta_line(x):
            out[-1] = _join_text(out[-1], x)
            st["joined"] = st.get("joined", 0) + 1
        else:
            out.append(x)
        last = len(x)
    return out


def _ln_render(ln, n, mlo):
    if ln.startswith(_SUB):
        lv, rel, t = _sub_parts(ln)
        if rel == "m":
            k = n + (lv or mlo) - mlo + 1
        else:
            k = max(n + 1, lv or 0)
        k = max(1, min(6, k))
        return f"<h{k}>{esc(t)}</h{k}>"
    if ln.startswith(RAW):
        return ln[1:]
    return f"<p>{esc(ln)}</p>"


_J_ALT_PREF = (
    ("para_blocks", {"preproc_blocks", "layout_dets", "images", "tables", "interline_equations", "layout_bboxes",
                     "_layout_tree", "layout_tree"}),          # MinerU middle.json
    ("paragraphs", {"pages", "lines", "words", "styles"}),     # Azure 版面分析：段落 + 逐行文字
)
_J_META_LOW = None


def _j_walk(obj, out, page=None, depth=0):
    """把任意 JSON 拆成按顺序排列的文字块：dict(k=p/h/note/drop/fine, t=文字, page=页, lv=级别, mark=角标)。
    一个对象自己带文字时只取这一份，不再收集它下面「行 / 词」里重复的文字。"""
    global _J_META_LOW
    if _J_META_LOW is None:
        _J_META_LOW = {x.lower() for x in _J_META_KEYS - {"data", "result"}}
    if depth > 16:
        return
    if isinstance(obj, list):
        for x in obj:
            _j_walk(x, out, page, depth + 1)
        return
    if isinstance(obj, str):
        if obj.strip():
            out.append({"k": "p", "t": obj, "page": page})
        return
    if not isinstance(obj, dict):
        return
    pg = _j_page_of(obj)
    page = pg if pg is not None else page
    typ = _j_type(obj)
    kind = _j_kind(typ)
    own = _j_own_text(obj)
    if kind == "drop":
        out.append({"k": "drop", "t": own or "", "page": page})
        return
    if kind == "note":
        m, t = _j_note_item(obj)
        if t:
            out.append({"k": "note", "t": t, "mark": m, "page": page})
        return
    if kind == "img" or (kind is None and own is None and len(obj) <= 8 and _j_img_src(obj)
                         and not any(_j_textish(v) for v in obj.values() if isinstance(v, (list, dict)))):
        s = _j_img_src(obj, loose=kind == "img")
        cap = _j_caption(obj)
        alt = _j_caption(obj, ("alt", "title", "description", "desc")) or cap
        if s:
            out.append({"k": "raw", "t": _j_img_html(s, cap, alt), "page": page})
        elif cap:
            out.append({"k": "p", "t": cap, "page": page})
        return
    if kind == "table":
        th = _j_table_html(obj)
        if th:
            out.append({"k": "raw", "t": th, "page": page})
            return
    kids = [(k, v) for k, v in obj.items() if isinstance(v, (list, dict)) and str(k).lower() not in _J_SKIP_KEYS
            and str(k).lower() not in _J_META_LOW]
    if len(kids) > 1:
        low = {str(k).lower(): v for k, v in kids}
        for pref, alts in _J_ALT_PREF:              # 同一份内容的两种表示（MinerU 预处理块 / 最终段落块等）只取一份
            if pref in low and _j_textish(low[pref]):
                kids = [(k, v) for k, v in kids if str(k).lower() not in alts]
    coarse = [(k, v) for k, v in kids if str(k).lower() not in _J_FINE_KEYS and _j_textish(v)]
    if own is None and not coarse and kind in (None, "p", "h") and _J_FONTS_ON[0]:
        rows = _j_spans(obj)                               # PyMuPDF 等：block → lines → spans（每个 span 带字体）
        if rows and any(s for r in rows for _t, s in r):
            segs, plain = [], ""
            for r in rows:
                line = "".join(t for t, _s in r)
                if not line.strip():
                    continue
                if plain:
                    j = _join_text(plain, line)
                    sep = j[len(plain.rstrip()):len(j) - len(line.lstrip())]
                    plain = j
                    if sep:
                        segs.append((sep, None))
                else:
                    plain = line.strip()
                segs.extend(r)
            if plain.strip():
                out.append({"k": "h" if kind == "h" else "p", "t": plain, "page": page, "lv": _j_level(obj, typ),
                            "segs": segs})
                for m, t in _j_notes(obj):
                    out.append({"k": "note", "t": t, "mark": m, "page": page})
                return
    if own is not None and (kind in ("h", "p", "fine") or not coarse):
        lv = _j_level(obj, typ)
        tl = _j_get(obj, ("text_level", "textlevel", "title_level"))
        if kind in (None, "p") and isinstance(tl, (int, float)) and not isinstance(tl, bool) and 0 < tl <= 6:
            kind = "h"                                     # MinerU：{"type": "text", "text_level": 1} 是标题
        blk = {"k": kind if kind in ("h", "fine") else "p", "t": own, "page": page, "lv": lv}
        if _J_FONTS_ON[0]:
            sty = _j_style(obj)
            if sty:
                blk["segs"] = [(own, sty)]
        out.append(blk)
    else:
        for _k, v in (coarse or [(k, v) for k, v in kids if _j_textish(v)]):
            _j_walk(v, out, page, depth + 1)
    for m, t in _j_notes(obj):
        out.append({"k": "note", "t": t, "mark": m, "page": page})


def _j_is_doc(obj, depth=0):
    """是不是按页 / 按文字块组织的文档（PDF、OCR、版面分析导出），而不是章节列表"""
    if depth > 4:
        return False
    if isinstance(obj, list):
        ds = [x for x in obj[:300] if isinstance(x, dict)]
        if ds and sum(1 for x in ds if isinstance(_j_get(x, _J_TITLE), str) and _j_page_of(x) is None) > len(ds) * 0.3:
            return False                                   # 章节列表
        if len(ds) >= 2 and sum(1 for x in ds if _j_has_spans(x)) >= len(ds) * 0.6:
            return True                                    # PyMuPDF 等：block → lines → spans
        if len(ds) >= 2:
            paged = sum(1 for x in ds if _j_page_of(x) is not None)
            titled = sum(1 for x in ds if isinstance(_j_get(x, _J_TITLE), str))
            if paged >= len(ds) * 0.6 and titled <= len(ds) * 0.3:
                return True
            kinds = [_j_kind(_j_type(x)) for x in ds]
            typed = sum(1 for k in kinds if k)
            if len(ds) >= 3 and typed >= len(ds) * 0.6 and titled <= len(ds) * 0.3 \
                    and (set(kinds) & {"drop", "note", "fine"} or len({k for k in kinds if k}) >= 2):
                return True
        return any(_j_is_doc(x, depth + 1) for x in obj[:20] if isinstance(x, (list, dict)))
    if isinstance(obj, dict):
        if depth > 0 and isinstance(_j_get(obj, _J_TITLE), str) and _j_get(obj, _J_CONTENT) is not None:
            return False                                   # 章节对象
        return any(_j_is_doc(v, depth + 1) for k, v in obj.items()
                   if isinstance(v, (list, dict)) and str(k).lower() not in _J_SKIP_KEYS)
    return False


_CHAP_LINE = re.compile(DEFAULT_CHAPTER_RE, re.I)


def _is_chap_line(t):
    return len(t) <= 40 and not t.endswith(("。", "！", "？", "，", "，")) and \
        bool(_CHAP_LINE.match(t) or VOLUME_RE.match(t) or is_keyword_title(t))


_CHAP_NO_RE = re.compile(rf"^\s*第\s*([{CN_NUM}]+)\s*([章节節回卷巻集部篇編幕话話])")
_CHAP_NO_EN = re.compile(r"^\s*(chapter|part|book)\s+([0-9ivxlc]+|[a-z]+)\b", re.I)
_CHAP_NO_KW = re.compile(r"^\s*(序章|序言|序幕|楔子|前言|引子|引言|后记|後記|尾声|尾聲|终章|終章|完本感言|prologue|epilogue)", re.I)


def _chap_no(t):
    """标题里的章号：「第一章 风起」→ ('一', '章')；没有章号返回 None"""
    m = _CHAP_NO_RE.match(t or "")
    if m:
        n = m.group(1)
        try:
            n = str(cn_to_int(n))
        except Exception:  # noqa
            pass
        return (n, m.group(2))
    m = _CHAP_NO_EN.match(t or "")
    if m:
        return (m.group(1).lower(), m.group(2).lower())
    m = _CHAP_NO_KW.match(t or "")
    return (m.group(1).lower(), "") if m else None


def _chaplike(t):
    return bool(_J_CHAPLIKE.match(t or "")) or is_keyword_title(t)


def _ends_sentence(t):
    if (t or "").startswith("\x01"):
        return True                     # 图片 / 表格 / 小节标题行
    return (t or "").rstrip().endswith(_TERMINAL)


def _join_text(a, b):
    a, b = a.rstrip(), b.lstrip()
    if not a:
        return b
    if re.search(r"[A-Za-z]-$", a) and re.match(r"[a-z]", b):
        return a[:-1] + b
    if re.search(r"[A-Za-z0-9,;]$", a) and re.match(r"[A-Za-z0-9(“\"']", b):
        return a + " " + b
    return a + b


def _norm_edge(t):
    return re.sub(r"[0-9０-９]+", "#", re.sub(r"\s+", "", t))


def _chapter_number_seq(vals):
    """单独数字组成的序列像不像章 / 节序号：从 1（或 0）开始，每次 +1（可以在新的一章里重新从 1 开始）"""
    return bool(vals) and vals[0] <= 1 and all(b == a + 1 or b <= 1 for a, b in zip(vals, vals[1:]))


def _num_val(t):
    return int(t.strip().translate(str.maketrans("０１２３４５６７８９", "0123456789")))


def _j_stream_chapters(blocks, info=None):
    """文字块序列 → 章节：去掉页眉页脚 / 页码，接回跨页断开的段落，提出页底注释，按标题分章"""
    info = {} if info is None else info
    if any(b["k"] in ("p", "h") for b in blocks):
        blocks = [b for b in blocks if b["k"] != "fine"] if any(b["k"] == "p" for b in blocks) else blocks
    lines = []                               # 展开多行文字
    for bi, b in enumerate(blocks):
        if b["k"] not in ("p", "h", "fine"):
            if b["k"] == "note":
                lines.append(dict(b, blk=bi, first=True, last=True))
            elif b["k"] == "raw":
                lines.append({"k": "raw", "t": b["t"], "page": b.get("page"), "blk": bi, "first": True, "last": True})
            elif b["k"] == "drop":
                info["dropped"] = info.get("dropped", 0) + 1
            continue
        t = b["t"]
        if b.get("html") is not None and b["k"] != "h":
            lines.append({"k": "p", "t": norm_ws(t), "page": b.get("page"), "lv": None, "blk": bi, "first": True,
                          "last": True, "multi": False, "html": _styled_p(b)})
            continue
        if re.search(r"<(?:p|br|div|h[1-6])\b", t, re.I):
            t = re.sub(r"<br\s*/?>|</(?:p|div|h[1-6]|li)>", "\n", t, flags=re.I)
            t = _html.unescape(re.sub(r"<[^>]+>", "", t))
        parts = [x.strip() for x in re.split(r"\r\n|\r|\n", t)]
        parts = [x for x in parts if x]
        for j, x in enumerate(parts):
            lines.append({"k": "h" if b["k"] == "h" else "p", "t": x, "page": b.get("page"), "lv": b.get("lv"),
                          "blk": bi, "first": j == 0, "last": j == len(parts) - 1, "multi": len(parts) > 1})
    pages = []
    for ln in lines:
        if not pages or ln["page"] != pages[-1][0]:
            pages.append((ln["page"], []))
        pages[-1][1].append(ln)
    has_pages = any(p is not None for p, _ in pages)
    npg = len(pages)
    # 1) 页眉 / 页脚：在 ≥30% 的页面顶部或底部重复出现的行（数字视为相同）
    if has_pages and npg >= 3:
        cnt, exact = Counter(), Counter()
        for _p, pl in pages:
            body = [x for x in pl if x["k"] != "note"]
            seen = set()
            for x in body[:2] + body[-2:]:
                kk = _norm_edge(x["t"])
                if kk not in seen:
                    seen.add(kk)
                    cnt[kk] += 1
                    exact[x["t"].strip()] += 1
        th = max(3, int(npg * 0.3 + 0.999))
        for _p, pl in pages:
            body = [x for x in pl if x["k"] != "note"]
            top = {id(x) for x in body[:2]}
            for x in body[:2] + body[-2:]:
                kk = _norm_edge(x["t"])
                hit = exact[x["t"].strip()] >= th if (_is_chap_line(x["t"]) or x["k"] == "h") else cnt[kk] >= th
                if hit and len(x["t"]) <= 60 and not x.get("gone") and x["k"] != "raw" \
                        and not x["t"].rstrip().endswith(("。", "！", "？", "!", "?", "…", "”", "」", "；", "，")):
                    x["gone"] = True
                    x["furn"] = "header" if id(x) in top else "footer"     # 留在工作稿里（不输出），方便核对
                    info["headers"] = info.get("headers", 0) + 1
    # 1b) 章名页眉：每章只占几页、达不到上面的比例，但同一个章名在 ≥2 页的最顶 / 最底一字不差地重复。
    #     只有和上一个标题同属一章（中间没有夹别的标题）时才算页眉；不同卷里的同名章不会被误删
    if has_pages and npg >= 3:
        rep, edge_ids = Counter(), set()
        for _p, pl in pages:
            body = [x for x in pl if x["k"] not in ("note", "raw") and not x.get("gone")]
            for x in body[:1] + body[-1:]:
                edge_ids.add(id(x))
            for t in {x["t"].strip() for x in body[:1] + body[-1:]}:
                if len(t) <= 40 and _is_chap_line(t):
                    rep[t] += 1
        rep = {t for t, c in rep.items() if c >= 2}
        if rep:
            last = None
            for x in lines:
                if x.get("gone") or x["k"] in ("note", "raw"):
                    continue
                t = x["t"].strip()
                if not (x["k"] == "h" or _is_chap_line(t)):
                    continue
                if t in rep and id(x) in edge_ids and last is not None and \
                        (last == t or (_chap_no(t) is not None and _chap_no(t) == _chap_no(last))):
                    x["gone"] = True
                    x["furn"] = "header"
                    info["headers"] = info.get("headers", 0) + 1
                    continue
                last = t
    # 2) 页码：每页顶部 / 底部的「12」「- 12 -」「第12页」，以及和页号相同的单独数字
    for p, pl in pages:
        body = [x for x in pl if x["k"] != "note" and not x.get("gone")]
        edge = (body[:2] + body[-2:]) if has_pages else []
        for x in body:
            t = x["t"]
            if is_page_like(t) or (is_bare_number(t) and (x in edge or (p is not None and int(
                    t.strip().translate(str.maketrans("０１２３４５６７８９", "0123456789"))) == p))):
                x["gone"] = True
                x["furn"] = "pagenum"
                info["page_numbers"] = info.get("page_numbers", 0) + 1
    # 3) 页底注释：页面末尾以 [1] / ① / 注1： 开头、且本页正文里有对应角标的行
    for p, pl in pages:
        body = [x for x in pl if not x.get("gone")]
        text_marks = set()
        for x in body:
            if x["k"] == "p":
                for m in _INLINE_MARK_RE.finditer(x["t"]):
                    if m.start() > 0:
                        text_marks.add(_mark_key(next(g for g in m.groups() if g)))
        k = len(body)
        while k > 0 and body[k - 1]["k"] in ("p", "note"):
            x = body[k - 1]
            if x["k"] == "note":
                k -= 1
                continue
            mk, rest = _split_mark(x["t"])
            if mk is None or _mark_key(mk) not in text_marks:
                break
            x.update(k="note", mark=mk, t=rest)
            k -= 1
    # 3b) 被标成「标题」的页码（「13」「- 13 -」「第13页」）去掉；被标成标题的版权 / ISBN / 地址行当正文
    bare_h = [x for x in lines if x["k"] == "h" and not x.get("gone") and is_bare_number(x["t"])]
    keep_bare = _chapter_number_seq([_num_val(x["t"]) for x in bare_h]) and len(bare_h) >= 2
    for x in lines:
        if x["k"] != "h" or x.get("gone"):
            continue
        if is_page_like(x["t"]) or (is_bare_number(x["t"]) and not keep_bare):
            x["gone"] = True
            x["furn"] = "pagenum"
            info["page_numbers"] = info.get("page_numbers", 0) + 1
        elif is_meta_line(x["t"]):
            x["k"] = "p"
    # 4) 分段：硬换行（PDF 每一行一个换行）时把同一段的行接起来；跨页断开的句子接回去
    multi = [x for x in lines if x.get("multi") and x["k"] == "p" and not x.get("gone") and not x["last"] and len(x["t"]) >= 8]
    hard = len(multi) >= 5 and sum(1 for x in multi if not _ends_sentence(x["t"])) >= len(multi) * 0.5
    info["hard_wrap"] = hard
    chapters = []                        # [lv, title, [段落], [注释]]
    cur = [None, "", [], []]
    prev = None                          # 上一个正文行 dict
    scope_no, scope = None, {}           # 当前章号、本章内已出现过的标题（重复的标题不再另起一章）
    furn = []                            # 去掉的页眉 / 页脚 / 页码：标上分类留在工作稿里（不输出），排在下一段正文前面

    def flush_furn():
        if furn:
            cur[2].extend(furn)
            furn.clear()
    for x in lines:
        if x.get("gone"):
            if x.get("furn") and (x.get("t") or "").strip():
                furn.append(_furn_line(x["furn"], x["t"]))
            continue
        t = x["t"]
        if x["k"] == "note":
            cur[3].append((x.get("mark"), t))
            continue
        if x["k"] == "raw":
            flush_furn()
            cur[2].append(_raw(t))
            prev = None
            continue
        if x.get("html") is not None and not _is_chap_line(t):
            flush_furn()
            cur[2].append(_raw(x["html"]))              # 带字体样式的段落
            prev = None
            continue
        if x["k"] == "h" or (_is_chap_line(t) and not is_meta_line(t)):
            nt = norm_ws(t)
            dk, cn = _dedup_key(nt), _chap_no(nt)
            if cn is not None and cn != scope_no:
                scope_no, scope = cn, {}
            dup = dk in scope
            if not dup and cn is not None and cn == scope_no:
                for k0 in scope:                      # 「第一章」与「第一章 风起」：同一章号、一个是另一个的开头
                    if k0.startswith(dk) or dk.startswith(k0) or x.get("rh"):
                        dup = True
                        break
            if dup and dk:
                info["dup_heads"] = info.get("dup_heads", 0) + 1
                if not cur[2] and not cur[3] and cur[1] and dk.startswith(_dedup_key(cur[1])) and len(nt) > len(cur[1]):
                    cur[1] = nt                       # 紧挨着的「第一章」+「第一章 风起」取完整的那个
                scope[dk] = True
                continue
            if dk:
                scope[dk] = True
            if cur[1] or cur[2] or cur[3]:
                chapters.append(cur)
            lv = x.get("lv") if x["k"] == "h" else None
            cur = [lv, nt, [], []]
            prev = None
            continue
        join = False
        if prev is not None and cur[2] and not _ends_sentence(prev["t"]) and not t.startswith(("“", "「", "『", '"', "‘")) \
                and not is_meta_line(t) and not is_meta_line(prev["t"]):
            same_blk = x["blk"] == prev["blk"]
            if same_blk and hard:
                join = True                                   # 同一块内的硬换行
            elif not same_blk and x.get("page") != prev.get("page") and has_pages:
                join = True                                   # 跨页断开
        if join:
            cur[2][-1] = _join_text(cur[2][-1], t)
            info["joined"] = info.get("joined", 0) + 1
        else:
            flush_furn()
            cur[2].append(t)
        prev = x
    if furn:
        if cur[1] or cur[2] or cur[3] or not chapters:
            flush_furn()
        else:
            chapters[-1][2].extend(furn)
    if cur[1] or cur[2] or cur[3]:
        chapters.append(cur)
    # 开头的标题后面只有版权 / ISBN / 出版信息（或什么都没有）：那是书名页，不是章节
    if len(chapters) >= 2 and chapters[0][1] and not chapters[0][3] and not _is_chap_line(chapters[0][1]) \
            and all(is_meta_line(s) or _is_furn_line(s) for s in chapters[0][2]) and len(chapters[0][1]) <= 40:
        info["book_title"] = chapters[0][1]
        chapters[0][1] = ""
        if not [s for s in chapters[0][2] if not _is_furn_line(s)]:
            furn0 = chapters.pop(0)[2]
            chapters[0][2][:0] = furn0
    has_vol = any(VOLUME_RE.match(c[1]) for c in chapters if c[1])
    out = []
    for lv, title, paras, notes in chapters:
        if lv is None and title and has_vol:
            lv = 1 if VOLUME_RE.match(title) else 2
        out.append((lv, title, _JBody("\n".join(paras), notes)))
    return out


def _j_text(v, depth=0, notes=None):
    """取文字。notes：传入列表时，把遇到的注释（注释字段 / type=footnote 的块）收集进去，不混入正文；
    页眉 / 页脚 / 页码类的块直接跳过；同一列表里既有段落又有「词」时只取段落。"""
    if depth > 8 or v is None or isinstance(v, bool):
        return ""
    if isinstance(v, str):
        return v
    if isinstance(v, (int, float)):
        return str(v)
    if isinstance(v, list):
        kinds = [_j_kind(_j_type(x)) for x in v if isinstance(x, dict)]
        skip_fine = "fine" in kinds and any(k in ("p", "h") for k in kinds)
        parts = []
        for x in v:
            if skip_fine and isinstance(x, dict) and _j_kind(_j_type(x)) == "fine":
                continue
            t = _j_text(x, depth + 1, notes)
            if t:
                parts.append(t)
        return "\n".join(parts)
    if isinstance(v, dict):
        kind = _j_kind(_j_type(v))
        if kind == "drop":
            return ""
        if kind == "note":
            if notes is not None:
                m, t = _j_note_item(v)
                if t:
                    notes.append((m, t))
            return ""
        if notes is not None:
            notes.extend(_j_notes(v))
        c = _j_get(v, _J_CONTENT)
        if c is not None:
            return _j_text(c, depth + 1, notes)
        strs = [s for k, s in v.items() if isinstance(s, str) and str(k).lower() not in _J_SKIP_KEYS
                and str(k).lower() not in _J_TYPE_KEYS]      # 段落对象 {"type": "text", "t": "..."}：取最长的文字
        return max(strs, key=len) if strs else ""
    return ""


def _j_idlike(s):
    s = str(s).strip()
    return (not s or bool(re.fullmatch(r"[#_\-]?\d+", s)) or bool(re.fullmatch(r"[0-9a-fA-F\-]{8,}", s))
            or bool(re.fullmatch(r"[A-Za-z_\-]{0,8}\d+", s)) or s.lower().startswith(("http:", "https:", "/")))


def _j_fields(items):
    """在一组 dict 里找出 (正文字段, 标题字段)：优先常见字段名，否则按长度 / 形态推断"""
    ds = [x for x in items if isinstance(x, dict)][:300]
    if not ds:
        return None, None
    n = len(ds)
    st = {}
    for x in ds:
        for k, v in x.items():
            if str(k).lower() in _J_SKIP_KEYS or str(k).lower() in _J_TYPE_KEYS:
                continue
            if isinstance(v, str):
                s = v.strip()
            elif isinstance(v, list) and v and all(isinstance(y, (str, dict)) for y in v) and not _j_is_chapter_list(v):
                s = _j_text(v).strip()
            elif isinstance(v, (int, float)) and not isinstance(v, bool):
                s = str(v)
            else:
                continue
            if not s:
                continue
            e = st.setdefault(k, {"n": 0, "len": 0, "vals": set(), "chap": 0, "word": 0, "idl": 0, "str": 0})
            e["n"] += 1
            e["len"] += len(s)
            e["str"] += isinstance(v, (str, list))
            if len(e["vals"]) < 400:
                e["vals"].add(s[:80])
            e["chap"] += bool(_chaplike(s))
            e["word"] += bool(re.search(r"[A-Za-z\u3040-\u30ff\u3400-\u9fff]", s))
            e["idl"] += _j_idlike(s) or bool(re.fullmatch(r"[\d\-/:. T]+", s))
    if not st:
        return None, None
    low = {str(k).lower(): k for k in st}
    min_n = max(1, int(n * 0.4))

    def avg(k):
        return st[k]["len"] / max(1, st[k]["n"])

    ck = None
    for name in _J_CONTENT:
        k = low.get(name.lower())
        if k is not None and st[k]["n"] >= min_n and st[k]["str"]:
            ck = k
            break
    if ck is None:
        pool = [k for k, e in st.items() if e["n"] >= min_n and e["str"] and e["idl"] < e["n"] * 0.5
                and str(k).lower() not in _J_META_KEYS]
        pool = [k for k in pool if avg(k) >= 20]
        if pool:
            ck = max(pool, key=avg)
    tk = None
    for name in _J_TITLE:
        k = low.get(name.lower())
        if k is not None and k != ck and st[k]["n"] >= min_n and avg(k) <= 120:
            tk = k
            break
    if tk is not None and ck is None:
        # 有标题字段、正文字段名不认识且较短：取其余文字字段中最长的
        pool = [k for k, e in st.items() if k != tk and e["n"] >= min_n and e["str"] and e["idl"] < e["n"] * 0.5
                and str(k).lower() not in _J_META_KEYS and avg(k) > avg(tk)]
        if pool:
            ck = max(pool, key=avg)
    if tk is None:
        best = -1.0
        for k, e in st.items():
            if k == ck or e["n"] < min_n or not e["str"] or not (1 <= avg(k) <= 80) or e["idl"] > e["n"] * 0.5:
                continue
            if str(k).lower() in _J_META_KEYS - {"title", "name"}:
                continue
            distinct = len(e["vals"]) / max(1, min(e["n"], 400))
            if n >= 3 and distinct < 0.6:
                continue
            chap, word = e["chap"] / e["n"], e["word"] / e["n"]
            if word < 0.5 and chap < 0.3:
                continue
            if ck is not None and avg(k) * 2 > avg(ck) and chap < 0.6:
                continue
            score = chap * 3 + word + distinct
            if score > best:
                best, tk = score, k
    return ck, tk


def _j_is_chapter_list(v):
    """dict 列表是不是「章节 / 分卷」列表（而不是一章内的段落对象列表）"""
    ds = [x for x in v if isinstance(x, dict)][:60]
    if not ds:
        return False
    titled = sum(1 for x in ds if isinstance(_j_get(x, _J_TITLE), (str, int)) and len(str(_j_get(x, _J_TITLE))) <= 120)
    if titled >= max(1, len(ds) * 0.5):
        return True
    if any(_j_children(x) is not None for x in ds[:5]):
        return True
    return False


def _j_children(d, skip=None):
    """dict 中存放下级章节列表的字段"""
    if not isinstance(d, dict):
        return None
    for k in _J_LIST:
        v = _j_get(d, (k,))
        if isinstance(v, list) and any(isinstance(x, dict) for x in v):
            return v
    for k, v in d.items():                        # 未知字段名：值是「章节列表」的
        if k == skip or str(k).lower() in {c.lower() for c in _J_CONTENT}:
            continue
        if isinstance(v, list) and len(v) >= 1 and all(isinstance(x, dict) for x in v[:20]) and _j_is_chapter_list(v):
            return v
    return None


def _j_title_from_content(text, loose):
    """没有标题字段时，从正文第一行取标题（「第X章…」之类；loose=True 时短行也算）。页码 / 版权行不算。"""
    s0 = (text or "").lstrip()
    if s0.startswith(_SUB):                       # 正文第一块就是标题块
        first, _sep, rest = s0.partition("\n")
        t = _sub_parts(first)[2].strip()
        if t and len(t) <= 50 and not (is_bare_number(t) or is_page_like(t) or is_meta_line(t)):
            return t, rest
        return "", text
    if s0.startswith(RAW):
        return "", text
    t, rest = _j_title_from_content0(text, loose)
    if t and (is_bare_number(t) or is_page_like(t) or is_meta_line(t)):
        return "", text
    return t, rest


def _j_title_from_content0(text, loose):
    s = (text or "").lstrip()
    if not s:
        return "", text
    if s.startswith("<"):
        m = re.match(r"\s*<(h[1-6]|p|div|strong|b)\b[^>]*>(.*?)</\1>", s, re.S | re.I)
        if m:
            t = norm_ws(_html.unescape(re.sub(r"<[^>]+>", "", m.group(2))))
            if t and len(t) <= 50 and (m.group(1).lower().startswith("h") or _chaplike(t)
                                       or (loose and len(t) <= 30 and not t.endswith(_J_SENT_END))):
                return t, s[m.end():]
        return "", text
    first, _sep, rest = s.partition("\n")
    t = norm_ws(first)
    if t and rest.strip() and len(t) <= 50 and not t.endswith(_J_SENT_END) and \
            (_chaplike(t) or (loose and len(t) <= 30)):
        return t, rest
    return "", text


def _j_score(chs):
    return sum(len(c or "") for _lv, _t, c in chs) + 50 * sum(1 for _lv, t, _c in chs if t)


def _j_parse_list(items, depth, key_titles=None, info=None):
    """dict 列表 → [(级别或 None, 标题, 内容)]"""
    ck, tk = _j_fields(items)
    if ck is None and tk is None:
        # [{"chapter": {...}}, ...]：每项只是一层包装
        inner = []
        for x in items:
            vs = [v for v in x.values() if isinstance(v, dict)] if isinstance(x, dict) else []
            if len(vs) != 1:
                inner = None
                break
            inner.append(vs[0])
        if inner:
            return _j_parse_list(inner, depth + 1, key_titles, info)
    if info is not None and depth <= 3 and (ck or tk) and "content_key" not in info:
        info["content_key"], info["title_key"] = ck, tk
    loose = tk is None
    out = []
    loose_idx = []
    # 分卷字段：每章都带「所属卷名」（volumeName 等），卷名变化时插入 1 级卷标题，章为 2 级
    vk, last_vol = None, None
    ds = [x for x in items if isinstance(x, dict)]
    if ds and tk is not None:
        for name in _J_VOL:
            if name.lower() == str(tk).lower():
                continue
            vals = [_j_get(x, (name,)) for x in ds]
            vals = [norm_ws(v) for v in vals if isinstance(v, str) and v.strip() and not _j_idlike(v)]
            if len(vals) >= max(2, len(ds) * 0.5) and len(set(vals)) < len(vals):
                vk = name
                break
    for idx, x in enumerate(items):
        if isinstance(x, str):
            if x.strip():
                t, body = _j_title_from_content(x, False)
                out.append((None, t, body))
            continue
        if not isinstance(x, dict):
            continue
        title = norm_ws(_j_text(x.get(tk))) if tk is not None else ""
        if not title and key_titles and idx < len(key_titles):
            title = key_titles[idx] or ""
        content = x.get(ck) if ck is not None else None
        if content in ("", [], {}):
            content = None
        kids = _j_children(x, ck)
        lvl = _j_get(x, ("level", "depth"))
        lvl = int(lvl) if isinstance(lvl, (int, float)) or (isinstance(lvl, str) and lvl.isdigit()) else None
        if vk is not None:
            vv = _j_get(x, (vk,))
            vv = _j_title_clean(vv) if isinstance(vv, str) and not _j_idlike(vv) else ""
            if vv and vv != last_vol:
                out.append((1, vv, ""))
                last_vol = vv
            if lvl is None:
                lvl = 2
        if kids is not None and not isinstance(content, str):
            if title:
                out.append((1, title, _JBody("", _j_notes(x))))
            out.extend((2 if lv is None else lv, t, ct) for lv, t, ct in _j_chapters(kids, depth + 1, info))
        elif content is not None and not isinstance(content, dict):
            nts = _j_notes(x)
            body = _j_rich_text(content, nts) if _j_needs_rich(content) else _j_text(content, 0, nts)
            imgs = _j_get(x, _J_IMG_FIELDS)
            for im in (imgs if isinstance(imgs, list) else [imgs] if imgs else []):
                s = _j_img_src(im, loose=True)
                if s:
                    body = (body + "\n" if body else "") + _raw(_j_img_html(s, _j_caption(im) if isinstance(im, dict) else ""))
            orig = body
            if not title:
                title, body = _j_title_from_content(body, loose)
                if title and loose:
                    loose_idx.append((len(out), orig))
            out.append((lvl, title, _JBody(body, nts)))
        elif isinstance(content, dict):
            sub = _j_chapters(content, depth + 1, info)
            if title and sub and not sub[0][1]:
                sub[0] = (lvl, title, sub[0][2])
            elif title:
                out.append((lvl or 1, title, ""))
            out.extend(sub)
        elif title:
            out.append((lvl or 1, title, ""))
    # 从首行猜出的「标题」大半相同 → 那是每页 / 每段重复的页眉或书名，不是章节标题
    if len(loose_idx) >= 3:
        cnt = Counter(out[i][1] for i, _o in loose_idx)
        if cnt.most_common(1)[0][1] >= len(loose_idx) * 0.5:
            for i, orig in loose_idx:
                lv_, _t, b = out[i]
                out[i] = (lv_, "", _JBody(orig, getattr(b, "notes", [])))
    return out


def _j_chapters(obj, depth=0, info=None):
    """→ [(级别或 None, 标题, 内容)]；识别 章节列表 / 分卷 / {编号: 章节} / {标题: 内容} / 标题与正文两个列表 / 纯文本 等结构。
    字段名不是常见名称时，按「短且各不相同的文字 = 标题、最长的文字 = 正文」自动推断。"""
    if depth > 8:
        return []
    if depth == 0 and _mu_is_middle(obj):                # MinerU middle.json：按版面信息专门处理
        r = _mu_chapters(obj, info if info is not None else {})
        if r:
            if info is not None:
                info["structure"] = "mineru"
            return r
    if depth == 0 and _j_is_doc(obj):
        blocks = []
        _j_walk(obj, blocks)
        _j_apply_styles(blocks)
        r = _j_stream_chapters(blocks, info)
        if r:
            if info is not None:
                info["structure"] = "doc"
            return r
    if isinstance(obj, str):
        return [(None, "", obj)] if obj.strip() else []
    if isinstance(obj, list):
        if not obj:
            return []
        if all(isinstance(x, str) for x in obj):
            multi = [x for x in obj if "\n" in x.strip()]
            if len(obj) >= 2 and len(multi) >= len(obj) * 0.6:            # 每个字符串是一章（首行是标题）
                out = []
                for x in obj:
                    t, body = _j_title_from_content(x, True)
                    out.append((None, t, body))
                return out
            return [(None, "", "\n".join(obj))]                           # 段落列表
        if all(isinstance(x, list) for x in obj):                         # [[标题, 内容], ...]
            out = []
            for x in obj:
                if len(x) >= 2 and isinstance(x[0], str) and isinstance(x[1], (str, list)) and len(x[0]) <= 80:
                    out.append((None, norm_ws(x[0]), _j_text(x[1])))
                else:
                    out.extend(_j_chapters(x, depth + 1, info))
            return out
        return _j_parse_list(obj, depth, None, info)
    if not isinstance(obj, dict):
        return []
    cands = []
    kids = _j_children(obj)
    if kids is not None:
        r = _j_chapters(kids, depth + 1, info)
        if r:
            cands.append(r)
    content = _j_get(obj, _J_CONTENT)
    if content is not None and not isinstance(content, dict):
        if isinstance(content, list) and any(isinstance(x, dict) for x in content) and _j_is_chapter_list(content):
            cands.append(_j_chapters(content, depth + 1, info))
        else:
            title = norm_ws(_j_text(_j_get(obj, _J_TITLE) or ""))
            if depth == 0 and not (_chaplike(title) or is_numbered(title)):
                title = ""                 # 顶层的 title 多半是书名；像「第X章」时才当作章节名
            nts = _j_notes(obj)
            body = _j_rich_text(content, nts) if _j_needs_rich(content) else _j_text(content, 0, nts)
            if not title:
                title, body = _j_title_from_content(body, False)
            cands.append([(None, title, _JBody(body, nts))])
    if not cands:
        vals = list(obj.items())
        dict_vals = [(k, v) for k, v in vals if isinstance(v, dict)]
        # {编号或标题: {章节}}
        if len(dict_vals) >= 2 and len(dict_vals) >= len(vals) * 0.6:
            keys = [k for k, _v in dict_vals]
            kt = [("" if _j_idlike(k) else norm_ws(str(k))) for k in keys]
            r = _j_parse_list([v for _k, v in dict_vals], depth + 1, kt, info)
            if r:
                cands.append(r)
        # 标题、正文分在两个等长列表里
        lists = [(k, v) for k, v in vals if isinstance(v, list) and len(v) >= 2 and all(isinstance(x, str) for x in v)]
        for ka, la in lists:
            for kb, lb in lists:
                if ka == kb or len(la) != len(lb):
                    continue
                aa = sum(map(len, la)) / len(la)
                ab = sum(map(len, lb)) / len(lb)
                if aa <= 60 and ab >= max(20, aa * 3):
                    cands.append([(None, norm_ws(t), c) for t, c in zip(la, lb)])
        # 递归各个字段，取正文最多的结构
        for _k, v in vals:
            if isinstance(v, (dict, list)):
                r = _j_chapters(v, depth + 1, info)
                if r:
                    cands.append(r)
        # {标题: 正文}
        strs = [(k, v) for k, v in vals if isinstance(v, str) and str(k).lower() not in _J_META_KEYS]
        if len(strs) >= 2:
            avg_v = sum(len(v) for _k, v in strs) / len(strs)
            chap_keys = sum(1 for k, _v in strs if _chaplike(str(k)) or is_numbered(str(k)))
            if avg_v >= 20 or (chap_keys >= max(2, len(strs) * 0.5) and avg_v > 2):
                cands.append([(None, norm_ws(str(k)), v) for k, v in strs])
    if not cands:
        return []
    return max(cands, key=_j_score)


def _j_load(text):
    """解析 JSON；兼容 JSON Lines、JS 变量 / JSONP 包装（var x = {...};  cb({...})）和尾逗号"""
    text = text.lstrip("\ufeff").strip()
    try:
        return json.loads(text)
    except json.JSONDecodeError:
        pass
    lines = [ln for ln in text.splitlines() if ln.strip()]
    if len(lines) > 1:
        try:
            return [json.loads(ln) for ln in lines]
        except json.JSONDecodeError:
            pass
    m = re.search(r"[\[{]", text)
    if m:
        body = text[m.start():]
        dec = json.JSONDecoder()
        for cand in (body, re.sub(r",\s*([}\]])", r"\1", body)):
            try:
                return dec.raw_decode(cand)[0]
            except json.JSONDecodeError:
                continue
    return json.loads(text)          # 抛出原始错误


def _j_all_text(obj, out, depth=0):
    """兜底：按顺序收集所有较长的文字"""
    if depth > 10:
        return
    if isinstance(obj, str):
        if len(obj.strip()) >= 2 and not _j_idlike(obj):
            out.append(obj)
    elif isinstance(obj, list):
        for x in obj:
            _j_all_text(x, out, depth + 1)
    elif isinstance(obj, dict):
        for k, v in obj.items():
            if str(k).lower() not in _J_META_KEYS:
                _j_all_text(v, out, depth + 1)


def _j_clean_html(content):
    """JSON 字段里的 HTML：整页时只取 body；去掉 script / style；兼容被转义两次的 HTML 和字面的 \\n"""
    if "<" not in content and re.search(r"&lt;(?:p|br|div|h[1-6])\b", content, re.I):
        content = _html.unescape(content)
    if "\n" not in content and "\\n" in content:
        content = content.replace("\\r\\n", "\n").replace("\\n", "\n")
    if re.search(r"<body\b", content, re.I):
        m = re.search(r"<body\b[^>]*>(.*?)(?:</body>|$)", content, re.S | re.I)
        if m:
            content = m.group(1)
    content = re.sub(r"<(script|style|head|noscript)\b.*?</\1>", "", content, flags=re.S | re.I)
    content = re.sub(r"<!DOCTYPE[^>]*>|</?(?:html|body)\b[^>]*>", "", content, flags=re.I)
    return content


def _j_meta(obj):
    out = {}
    cands = []

    def collect(d, depth):
        if not isinstance(d, dict) or depth > 3:
            return
        cands.append(d)
        for k in ("book", "info", "meta", "metadata", "bookInfo", "book_info", "novel", "data", "result"):
            v = _j_get(d, (k,))
            if isinstance(v, dict):
                collect(v, depth + 1)
    collect(obj, 0)
    for d in cands:                        # {"book": "书名", ...}：book / novel 的值本身就是书名
        for k in ("book", "novel", "bookname"):
            v = _j_get(d, (k,))
            if "title" not in out and isinstance(v, str) and v.strip() and len(v.strip()) <= 60:
                out["title"] = v.strip()
    if isinstance(obj, dict) and isinstance(obj.get("texts"), list) and isinstance(obj.get("body"), dict):
        nm = obj.get("name")
        if isinstance(nm, str) and nm.strip() and not _is_generic_title(os.path.splitext(nm.strip())[0]):
            out["title"] = os.path.splitext(nm.strip())[0]
    for d in cands:
        for k in _J_COVER:
            v = _j_get(d, (k,))
            s = _j_img_src(v, loose=True) if v is not None else None
            if s and "cover" not in out:
                out["cover"] = s
    for d in cands:
        if _j_children(d) is None and _j_get(d, _J_CONTENT) is not None and d is obj:
            continue                       # 整个 JSON 只是一章：它的 title 是章节名
        for key, keys in (("title", _J_BOOK), ("author", _J_AUTHOR), ("description", _J_DESC)):
            v = _j_get(d, keys)
            if key not in out and isinstance(v, (str, int, float)) and str(v).strip():
                out[key] = str(v).strip()
    return out


def _bare_val(t):
    return int(t.strip().translate(str.maketrans("０１２３４５６７８９", "0123456789")))


def _j_page_clean(lines, st):
    """去掉正文里的页码行；夹在句子中间的页码去掉后把前后接起来。返回 (行, [(行号, 页码值, 是否夹在句中)])"""
    out, bares, pend = [], [], False
    for i, ln in enumerate(lines):
        nxt = lines[i + 1] if i + 1 < len(lines) else None
        if is_page_like(ln) or (is_bare_number(ln) and out and nxt and not _ends_sentence(out[-1])
                                and not _is_chap_line(nxt)):
            st["page_numbers"] = st.get("page_numbers", 0) + 1
            if is_bare_number(ln):
                bares.append((None, _bare_val(ln), True))
            if out and not _ends_sentence(out[-1]):
                pend = True
            continue
        if is_bare_number(ln):
            bares.append((len(out), _bare_val(ln), False))
            out.append(ln)
            pend = False
            continue
        if pend and out and not ln.startswith(("“", "「", "『", '"', "‘", RAW)) and not out[-1].startswith(RAW) \
                and not _is_chap_line(ln):
            out[-1] = _join_text(out[-1], ln)
            st["joined"] = st.get("joined", 0) + 1
        else:
            out.append(ln)
        pend = False
    return out, bares


def _inline_tokens(h, html_mode):
    """段落（已转义的 HTML）里的注释角标 → [(起, 止, 键, 显示文字)]；段首的不算（那是注释本身或列表编号）"""
    toks = []
    tags = [(m.start(), m.end()) for m in re.finditer(r"<[^>]*>", h)] if html_mode else []
    for m in _SUP_MARK_RE.finditer(h) if html_mode else ():
        toks.append((m.start(), m.end(), _mark_key(m.group(2)), m.group(1).strip()))
    for m in _INLINE_MARK_RE.finditer(h):
        st_, en = m.start(), m.end()
        if any(a <= st_ < b for a, b in tags) or any(a <= st_ < b for a, b, _k, _d in toks):
            continue
        before = h[:st_]
        if (not html_mode and not before.strip()) or (html_mode and re.search(r"(?:^|<(?:p|div|li|h[1-6]|dd|dt)\b[^>]*>)\s*$", before)):
            continue
        g = next(x for x in m.groups() if x)
        toks.append((st_, en, _mark_key(g), re.sub(r"^\[\^(\d+)\]$", r"[\1]", m.group(0))))
    return sorted(toks)


def _note_label(mark, k):
    if not mark:
        return f"[{k}]"
    mark = re.sub(r"^\[\^(\d+)\]:?$", r"\1", mark.strip())
    return f"[{mark}]" if re.fullmatch(r"\d{1,3}", mark) else mark


def _circled(n):
    """数字 → 带圈数字（1–50），超出范围返回 None"""
    if 1 <= n <= 20:
        return chr(0x2460 + n - 1)
    if 21 <= n <= 35:
        return chr(0x3251 + n - 21)
    if 36 <= n <= 50:
        return chr(0x32B1 + n - 36)
    return None


def _relabel(disp, n):
    """把角标 / 注释编号的数字换成 n，保留原来的样式：[1]→[3]、注1→注3、①→③"""
    if disp and re.search(r"[0-9０-９]+", disp):
        return re.sub(r"[0-9０-９]+", str(n), disp, count=1)
    if disp and any(_circled_val(ch) for ch in disp):
        c = _circled(n)
        if c:
            return "".join(c if _circled_val(ch) else ch for ch in disp)
    return f"[{n}]"


def _note_renumber(notes):
    """同一章里重复出现的编号（第二个 [1]、第二个 ①…）按顺序顺延：取本章已用的最大号 + 1。返回 {注释序号: 新编号}"""
    seen, top, ren = set(), 0, {}
    for k, (mark, _text) in enumerate(notes, 1):
        key = _mark_key(mark) if mark else None
        if not isinstance(key, int):
            continue
        if key in seen:
            top += 1
            while top in seen:
                top += 1
            ren[k] = top
            seen.add(top)
        else:
            seen.add(key)
            top = max(top, key)
    return ren


def _j_link_notes(paras, notes, ci, html_mode, st):
    """把注释放到章末，并和正文角标互相链接。paras：已转义的段落 HTML 列表。返回 (段落, 注释 HTML 列表)
    同一章里重复的编号自动顺延（[1][2][1] → [1][2][3]），角标和章末注释一起改。"""
    if not notes:
        return paras, []
    ren = _note_renumber(notes)
    toks = [(pi,) + t for pi, h in enumerate(paras) for t in _inline_tokens(h, html_mode)]
    used, last, link = set(), (-1, -1), {}
    for k, (mark, _text) in enumerate(notes, 1):
        key = _mark_key(mark) if mark else k
        pick = next((ti for ti, t in enumerate(toks) if ti not in used and t[3] == key and (t[0], t[1]) >= last), None)
        if pick is None:
            pick = next((ti for ti, t in enumerate(toks) if ti not in used and t[3] == key), None)
        if pick is not None:
            used.add(pick)
            last = (toks[pick][0], toks[pick][1])
            link[pick] = k
    paras = list(paras)
    by_para = {}
    for ti, k in link.items():
        by_para.setdefault(toks[ti][0], []).append((toks[ti][1], toks[ti][2], k, toks[ti][4]))
    for pi, reps in by_para.items():
        h = paras[pi]
        for a, b, k, disp in sorted(reps, reverse=True):
            nid = f"n{ci}-{k}"
            if k in ren:
                disp = esc(_relabel(_html.unescape(disp), ren[k]))
            h = h[:a] + f'<a class="noteref" href="#fn{nid}" id="nr{nid}"><sup>{disp}</sup></a>' + h[b:]
        paras[pi] = h
    linked = set(link.values())
    outn = ['<hr class="footnote-sep"/>']
    for k, (mark, text) in enumerate(notes, 1):
        lab = _note_label(mark, k)
        lab = esc(_relabel(lab, ren[k]) if k in ren else lab)
        if k in linked:
            nid = f"n{ci}-{k}"
            outn.append(f'<p class="footnote" id="fn{nid}"><a href="#nr{nid}">{lab}</a> {esc(text)}</p>')
        else:
            outn.append(f'<p class="footnote">{lab} {esc(text)}</p>')
    st["notes"] = st.get("notes", 0) + len(notes)
    st["notes_linked"] = st.get("notes_linked", 0) + len(linked)
    if ren:
        st["notes_renumbered"] = st.get("notes_renumbered", 0) + len(ren)
    return paras, outn


_NOTE_STYLE_MARK = re.compile(r"^[\[［〔【※*注\u2460-\u2473\u3251-\u325f\u32b1-\u32bf]")


def _j_inline_notes(lines):
    """正文里以 [1] / ① / 注1： 开头、且前文有对应角标的段落 → 注释（从正文移出）"""
    seen, keep, notes = set(), [], []
    for ln in lines:
        mk, rest = _split_mark(ln)
        if mk and _NOTE_STYLE_MARK.match(mk) and _mark_key(mk) in seen and rest:
            if keep and _NOTE_TITLE_RE.match(keep[-1]) and not notes:
                keep.pop()
            notes.append((mk, rest))
            continue
        for m in _INLINE_MARK_RE.finditer(ln):
            if m.start() > 0:
                seen.add(_mark_key(next(x for x in m.groups() if x)))
        keep.append(ln)
    if notes and keep and _NOTE_TITLE_RE.match(keep[-1]):
        keep.pop()
    return keep, notes


def _j_dedupe(lines, st):
    """去掉重复段落：连续重复、同一章里再次出现的长段落、「整段 + 拆开的各行」两份并存"""
    out, seen = [], set()
    i, n = 0, len(lines)
    while i < n:
        ln = lines[i]
        if ln.startswith(RAW) and "<img" in ln:
            out.append(ln)
            i += 1
            continue
        k = _dedup_key(_ln_text(ln)) if ln.startswith(_SUB) else _dedup_key(ln)
        if len(k) >= 6:
            acc, j = "", i + 1
            while j < n and len(acc) < len(k):
                acc += _dedup_key(lines[j])
                j += 1
            if acc == k and j - i - 1 >= 2:                 # 后面几行拼起来正好是这一段
                out.append(ln)
                seen.add(k)
                st["dups"] = st.get("dups", 0) + (j - i - 1)
                i = j
                continue
            acc, m = "", len(out)
            while m > 0 and len(acc) < len(k):
                acc = _dedup_key(out[m - 1]) + acc
                m -= 1
            if acc == k and len(out) - m >= 2:              # 前面几行拼起来正好是这一段
                st["dups"] = st.get("dups", 0) + (len(out) - m)
                del out[m:]
        if k and out and k == _dedup_key(out[-1]) and len(k) >= 2:
            st["dups"] = st.get("dups", 0) + 1
        elif len(k) >= 25 and k in seen:
            st["dups"] = st.get("dups", 0) + 1
        else:
            out.append(ln)
            seen.add(k)
        i += 1
    return out


# ----------------------------------------------------------------------------- MinerU middle.json（按版面信息专门处理）
# middle.json = {"pdf_info": [{"page_idx", "page_size", "para_blocks", "discarded_blocks", ...}], "_backend", "_version_name"}
# 与通用 JSON 遍历的区别：
#   · 文字在 lines → spans → content 里；块类型 title / text / image / table / interline_equation / list / index …
#   · 页脚注释在 discarded_blocks（type=page_footnote），每页从 ① 重新编号 → 按「物理页」与正文角标精确配对；
#     跨页段落 MinerU 会把下一页开头的行搬到上一页的块里（span.cross_page=true，下一页留一个 lines_deleted 的空块），
#     这些行里的角标对应的是下一页的注释；
#   · 标题按版面大小判断：正文字号的「标题」（歌词、诗行、强调句）还原为正文、列为疑似标题；书名页 / 版权页的标题不进目录；
#   · 没有合并的跨页段落按句末标点 + 首行缩进接回；被误判成页眉的半句话（上一页句子没说完、全书只出现一次）找回来。
_MU_DROP = {"header", "footer", "page_number", "page_header", "page_footer", "aside_text", "page_aside", "abandon",
            "watermark", "discarded", "pagenumber"}
_MU_NOTE = {"page_footnote", "footnote", "page_footnotes", "footnotes"}
_MU_TOC_KEYS = {"目录", "目次", "目錄", "contents", "tableofcontents"}
_MU_S0, _MU_S1 = "\ue005", "\ue006"                       # 行内公式里的角标（^{①}）：确定是上标
_MU_U0, _MU_U1, _MU_D0, _MU_D1 = "\ue001", "\ue002", "\ue003", "\ue004"   # 其他上标 / 下标
_MU_B0, _MU_B1, _MU_I0, _MU_I1 = "\ue007", "\ue008", "\ue009", "\ue00a"   # span 自带的粗体 / 斜体
_MU_CIRC = "\u2460-\u2473\u3251-\u325f\u32b1-\u32bf"
_MU_MARK_RE = re.compile(
    "\ue005([^\ue006]{1,8})\ue006"
    rf"|([{_MU_CIRC}])"
    r"|\[\s*(?:注\s*)?(\d{1,3})\s*\]|［\s*(?:注\s*)?(\d{1,3})\s*］|〔\s*(?:注\s*)?(\d{1,3})\s*〕|【\s*注\s*(\d{1,3})\s*】"
    r"|([⁰¹²³⁴⁵⁶⁷⁸⁹]{1,3})|※\s?(\d{1,3})|(?<=[^\s\d*])\*(\d{1,2})(?!\d)|(?<=[^\s*])([*†‡])(?![\s*]*\*)")
_MU_NOTE_HEAD = re.compile(
    rf"\s*(?:[{_MU_CIRC}]|\[\s*\d{{1,3}}\s*\]|［\s*\d{{1,3}}\s*］|〔\s*\d{{1,3}}\s*〕|【\s*注?\s*\d{{1,3}}\s*】|"
    r"注\s*\d{1,3}\s*[:：.．、]|[*†‡]|[⁰¹²³⁴⁵⁶⁷⁸⁹]{1,3}|\d{1,3}\s*[)）.．、]?(?=\s*\S))")
_MU_SCENE_RE = re.compile(r"^[\s*＊·•※◇◆○●☆★~～]{3,}$")
_MU_OPEN_Q = ("“", "「", "『", '"', "‘", "（", "(", "《", "【")
_MU_CIP_RE = re.compile(r"^\s*([^/／]{1,40}?)\s*[/／]\s*([^/／;；]{1,40}?)\s*(?:原著|编著|主编|著绘|编绘|著|编|撰|绘)\s*(?:[;；,，].*)?[.。]?\s*$")


def _mu_is_middle(obj):
    if not isinstance(obj, dict) or not isinstance(obj.get("pdf_info"), list):
        return False
    pg = [p for p in obj["pdf_info"][:20] if isinstance(p, dict)]
    return bool(pg) and any(isinstance(p.get("para_blocks"), list) or isinstance(p.get("preproc_blocks"), list) for p in pg)


def _mu_units(t):
    """估算文字占几个字宽：汉字 / 全角 1，西文 0.55，空格 0.3"""
    u = 0.0
    for ch in t:
        o = ord(ch)
        if ch.isspace():
            u += 0.3
        elif o >= 0x2E80 or 0xFF01 <= o <= 0xFF60 or 0x2460 <= o <= 0x24FF or ch in "“”‘’—…":
            u += 1.0
        else:
            u += 0.55
    return u


def _mu_eq(latex):
    """行内公式：^{①} / ^{1} / \\textcircled{1} → 确定的角标；x^{2} / x_{1} → 上标 / 下标；其他保留 LaTeX 原文"""
    s = (latex or "").strip().strip("$").strip()
    s2 = re.sub(r"\s+", "", s)
    inner = None
    if s2.startswith(("^", "{}^")):
        m = re.fullmatch(r"(?:\{\})?\^\{?(.+?)\}?", s2)
        inner = m.group(1) if m else None
    elif s2.startswith("\\textcircled"):
        inner = s2
    if inner is not None:
        inner = inner.strip("{}")
        mm = re.fullmatch(r"\\textcircled\{?(\d{1,2})\}?", inner)
        if mm and _circled(int(mm.group(1))):
            inner = _circled(int(mm.group(1)))
        inner = {"\\ast": "*", "\\star": "*", "\\dagger": "†", "\\ddagger": "‡"}.get(inner, inner)
        inner = re.sub(r"^\[(\d{1,3})\]$", r"\1", inner)
        if re.fullmatch(rf"\d{{1,3}}|[*†‡]|[{_MU_CIRC}]", inner):
            return _MU_S0 + inner + _MU_S1
    m = re.fullmatch(r"([A-Za-z0-9]*)(?:\^\{?([A-Za-z0-9+\-]{1,6})\}?|_\{?([A-Za-z0-9+\-]{1,6})\}?)", s2)
    if m:
        return m.group(1) + (_MU_U0 + m.group(2) + _MU_U1 if m.group(2) else _MU_D0 + m.group(3) + _MU_D1)
    return s


class _MuText:
    """一段文字 + 每个位置的物理页（跨页段落里的角标要对应它所在那一页的注释）"""
    __slots__ = ("t", "pm")

    def __init__(self, t="", pg=None):
        self.t, self.pm = "", []
        if t:
            self.add(t, pg)

    def add(self, s, pg):
        if not s:
            return
        if not self.pm or self.pm[-1][1] != pg:
            self.pm.append((len(self.t), pg))
        self.t += s

    def join(self, other, sep=None):
        b = other.t.lstrip()
        lead = len(other.t) - len(b)
        if sep is not None:
            r = self.t + sep + b
        else:
            r = _join_text(self.t, b) if self.t.strip() else b
        off = len(r) - len(b)
        self.pm = [(o, p) for o, p in self.pm if o < off] or self.pm[:1]
        for o, p in other.pm:
            o2 = max(off, o - lead + off)
            if not self.pm or self.pm[-1][1] != p:
                self.pm.append((o2, p))
        self.t = r

    def page_at(self, i):
        pg = self.pm[0][1] if self.pm else None
        for o, p in self.pm:
            if o <= i:
                pg = p
            else:
                break
        return pg

    def strip(self):
        a = len(self.t) - len(self.t.lstrip())
        self.t = self.t.strip()
        self.pm = [(max(0, o - a), p) for o, p in self.pm]
        return self


def _mu_vlines(b, page):
    """块 → 视觉行 [(_MuText, bbox, 是否来自 span 内的换行)]：行内公式转换；跨页搬来的行记作下一页"""
    out = []
    for ln in b.get("lines") or []:
        if not isinstance(ln, dict):
            continue
        cur = _MuText()
        rows = [cur]
        for s in ln.get("spans") or []:
            if not isinstance(s, dict):
                continue
            c = s.get("content")
            if not isinstance(c, str) or not c:
                continue
            ty = str(s.get("type") or "text")
            if ty in ("inline_equation", "interline_equation", "equation"):
                c = _mu_eq(c)
            pg = page + 1 if s.get("cross_page") else page
            if _J_FONTS_ON[0] and ty not in ("inline_equation", "interline_equation", "equation") and len(s) > 3:
                sty = _j_style(s)
                if sty and (sty.get("b") or sty.get("i")):
                    b0 = (_MU_B0 if sty.get("b") else "") + (_MU_I0 if sty.get("i") else "")
                    b1 = (_MU_I1 if sty.get("i") else "") + (_MU_B1 if sty.get("b") else "")
                    c = "\n".join((b0 + x + b1) if x else x for x in c.split("\n"))
            parts = c.split("\n")
            for k, part in enumerate(parts):
                if k:
                    cur = _MuText()
                    rows.append(cur)
                if part:
                    if cur.t and re.search(r"[A-Za-z0-9,.;:!?]$", cur.t) and re.match(r"[A-Za-z0-9(]", part):
                        cur.add(" ", pg)
                    cur.add(part, pg)
        bb = ln.get("bbox") or b.get("bbox")
        for k, r in enumerate(rows):
            if r.t.strip():
                out.append((r.strip(), bb, len(rows) > 1))
    return out


def _mu_bbox(b):
    bb = b.get("bbox") if isinstance(b, dict) else None
    if isinstance(bb, (list, tuple)) and len(bb) >= 4 and all(isinstance(v, (int, float)) for v in bb[:4]):
        return [float(v) for v in bb[:4]]
    return None


def _mu_geom(pages):
    """全书的正文单行高度、字宽（版面信息缺失 / 无效时返回 None）"""
    hs, rows = [], []
    for _pg, blocks, _d in pages:
        for b in blocks:
            if b.get("type") != "text":
                continue
            for ln in b.get("lines") or []:
                bb = _mu_bbox(ln)
                if not bb:
                    continue
                t = "".join(str(s.get("content") or "") for s in ln.get("spans") or [] if isinstance(s, dict))
                h, w = bb[3] - bb[1], bb[2] - bb[0]
                if h > 0 and w > 0 and t.strip():
                    t = t.strip()
                    hs.append(h)
                    cjk = sum(1 for ch in t if "\u4e00" <= ch <= "\u9fff" or "\u3040" <= ch <= "\u30ff")
                    rows.append((h, w, _mu_units(t), cjk >= 0.8 * len(t) and len(t) >= 6))
    if len(hs) < 5:
        return None
    hs.sort()
    base = hs[len(hs) // 10]
    cand = [h for h in hs if h <= base * 1.6]
    hb = cand[len(cand) // 2]
    cws = sorted(w / u for h, w, u, cj in rows if h <= hb * 1.35 and u >= 6 and cj)     # 纯汉字行最准
    if len(cws) < 3:
        cws = sorted(w / u for h, w, u, cj in rows if h <= hb * 1.35 and u >= 4)
    if hb < 4 or len(cws) < 3:
        return None
    cw = cws[len(cws) // 2]
    ws = sorted(w for h, w, u, cj in rows if h <= hb * 1.35)
    colw = ws[int(len(ws) * 0.75)] if ws else cw * 30            # 满行宽度（大部分正文行是满行）
    return {"hb": hb, "cw": cw, "colw": colw} if cw >= 2 else None


def _mu_page_edges(blocks, geom):
    """本页正文的左右边界：满行的多行正文块的左 / 右边 → [(纵坐标, 左, 右)]（扫描件常有倾斜，用时按纵坐标插值）"""
    hb, colw = geom["hb"], geom["colw"]
    pts = []
    for b in blocks:
        if str(b.get("type") or "") != "text":
            continue
        bb = _mu_bbox(b)
        if not bb or bb[3] - bb[1] <= hb * 1.6 or bb[2] - bb[0] < colw * 0.8:
            continue
        if any("\n" in str(sp.get("content") or "") for ln in b.get("lines") or [] if isinstance(ln, dict)
               for sp in ln.get("spans") or [] if isinstance(sp, dict)):
            continue                                           # 诗行块（span 里有换行）不代表页边
        pts.append(((bb[1] + bb[3]) / 2, bb[0], bb[2]))
    pts.sort()
    return pts


def _mu_edge_at(pts, y):
    if not pts:
        return None
    up = [p for p in pts if p[0] <= y]
    dn = [p for p in pts if p[0] > y]
    if up and dn:
        a, c = up[-1], dn[0]
        r = (y - a[0]) / max(1e-6, c[0] - a[0])
        return a[1] + (c[1] - a[1]) * r, a[2] + (c[2] - a[2]) * r
    p = up[-1] if up else dn[0]
    return p[1], p[2]


def _mu_gaps(pts, bb, cw):
    """块离左 / 右页边各几个字宽"""
    e = _mu_edge_at(pts, (bb[1] + bb[3]) / 2) if (pts and bb) else None
    if e is None:
        return None, None
    return (bb[0] - e[0]) / cw, (e[1] - bb[2]) / cw


def _mu_line_align(lg, rg):
    """单行块的排版：right 右对齐（署名、引文出处）/ center 居中 / verse 比段首缩进更深的诗行、歌词 / None 普通段落"""
    if lg is None:
        return None
    if rg is not None and rg <= 1.5 and lg >= 6:
        return "right"
    if rg is not None and lg >= 6 and abs(lg - rg) <= 2.5:
        return "center"
    if 3.8 <= lg <= 12:
        return "verse"
    return None


# ---- 中文标点：PDF / OCR 识别常把中文里的标点识别成半角（「要是伤感,你怎么还会笑呢?」）
_CJK_CH = re.compile("[\u2e80-\u2fff\u3000-\u303f\u3040-\u30ff\u3400-\u4dbf\u4e00-\u9fff\uf900-\ufaff"
                     "\uff01-\uff60\u201c\u201d\u2018\u2019\u2026\u2014]")
_PUNCT_FW = {",": "\uff0c", ";": "\uff1b", ":": "\uff1a", "?": "\uff1f", "!": "\uff01"}
_PUNCT_SKIP = set("\ue001\ue002\ue003\ue004\ue005\ue006\ue007\ue008\ue009\ue00a")
_PUNCT_PROTECT = re.compile(r"(?:https?|ftp)://\S+|www\.\S+|[\w.+\-]+@[\w\-]+\.[\w.]+")
_FW_SP_BEFORE = re.compile("[ \t\u00a0\u3000]+(?=[\uff0c\u3002\uff1b\uff1a\uff1f\uff01\u3001\uff09\u300d\u300f\u201d\u2019])")
_FW_SP_AFTER = re.compile("(?<=[\uff0c\u3002\uff1b\uff1a\uff1f\uff01\u3001\uff08\u300c\u300e\u201c\u2018])[ \t\u00a0\u3000]+")


def _latin_phrase_before(s, i):
    """标点前面（到上一个汉字为止）是不是由两个以上英文单词组成的短语"""
    j = i - 1
    while j >= 0 and not _CJK_CH.match(s[j]):
        j -= 1
    seg = "".join(s[j + 1:i])
    return len(re.findall(r"[A-Za-z][A-Za-z'\-]*", seg)) >= 2


def cjk_punct(t):
    """中文语境里的半角 , ; : ? ! ( ) " 改为全角（逐字替换，长度不变，便于保持角标位置）。
    只看前后最近的非空白字符：有一边是汉字（或中文标点）才改；数字之间（1,000 / 10:30）、纯英文句子、网址、邮箱不动"""
    if not t or not _CJK_CH.search(t) or not re.search(r'[,;:?!()"]', t):
        return t
    prot = set()
    for m in _PUNCT_PROTECT.finditer(t):
        prot.update(range(m.start(), m.end()))
    s = list(t)
    n = len(s)

    def nb(i, step):
        j = i + step
        while 0 <= j < n and (s[j].isspace() or s[j] in _PUNCT_SKIP or _circled_val(s[j])):
            j += step
        return s[j] if 0 <= j < n else ""

    def cj(c):
        return bool(c) and bool(_CJK_CH.match(c))

    stack, pairs = [], []
    for i, c in enumerate(s):
        if i in prot:
            continue
        if c == "(":
            stack.append(i)
        elif c == ")" and stack:
            pairs.append((stack.pop(), i))
    for a, b in pairs:
        if cj(nb(a, -1)) or _CJK_CH.search(t[a + 1:b]):
            s[a], s[b] = "\uff08", "\uff09"
    open_q = False
    for i, c in enumerate(s):
        if c == "\u201c":
            open_q = True
        elif c == "\u201d":
            open_q = False
        if i in prot:
            continue
        if c in _PUNCT_FW:
            a, b = nb(i, -1), nb(i, 1)
            if c in ",;:" and a.isdigit() and (b.isdigit() or not b):
                continue                                       # 1,000 / 10:30
            if (not cj(a) and a.isascii() and a.isalnum() and (i + 1 >= n or s[i + 1].isspace())
                    and _latin_phrase_before(s, i)):
                continue                                       # 「Hello, world? 以及」：英文短语自带、后面空开的标点不动
            if cj(a) or cj(b):
                s[i] = _PUNCT_FW[c]
        elif c == '"':
            a, b = nb(i, -1), nb(i, 1)
            if cj(a) or cj(b):
                s[i] = "\u201d" if open_q else "\u201c"
                open_q = not open_q
    return "".join(s)


def cjk_space(t):
    """全角标点前后多余的空格（OCR 常在半角逗号后面留一个空格）"""
    if not t:
        return t
    return _FW_SP_AFTER.sub("", _FW_SP_BEFORE.sub("", t))


def _mu_block_text(b, page):
    rows = _mu_vlines(b, page)
    if not rows:
        return None
    tx = rows[0][0]
    for r, _bb, _nl in rows[1:]:
        tx.join(r)
    return tx


def _mu_sub_blocks(b, kinds):
    return [x for x in (b.get("blocks") or []) if isinstance(x, dict) and str(x.get("type") or "") in kinds]


def _mu_img_src(b):
    for x in [b] + list(b.get("blocks") or []):
        for ln in (x.get("lines") or []) if isinstance(x, dict) else []:
            for s in ln.get("spans") or []:
                p = s.get("image_path") if isinstance(s, dict) else None
                if isinstance(p, str) and p.strip():
                    p = p.strip()
                    if not re.match(r"^(?:[a-z]+:|/|\.)", p, re.I) and "/" not in p:
                        p = "images/" + p                     # MinerU：图片在 json 旁边的 images 文件夹
                    return p
    return None


def _mu_caption(b, kinds, page):
    parts = []
    for x in _mu_sub_blocks(b, kinds):
        tx = _mu_block_text(x, page)
        if tx and tx.t:
            parts.append(_mu_plain(tx.t))
    return norm_ws(" ".join(parts))


def _mu_plain(t):
    t = t.replace(_MU_S0, "").replace(_MU_S1, "")
    for a in (_MU_U0, _MU_U1, _MU_D0, _MU_D1, _MU_B0, _MU_B1, _MU_I0, _MU_I1):
        t = t.replace(a, "")
    return t


def _mu_esc(t):
    h = esc(t)
    return (h.replace(_MU_S0, "<sup>").replace(_MU_S1, "</sup>").replace(_MU_U0, "<sup>").replace(_MU_U1, "</sup>")
            .replace(_MU_D0, "<sub>").replace(_MU_D1, "</sub>").replace(_MU_B0, "<b>").replace(_MU_B1, "</b>")
            .replace(_MU_I0, "<i>").replace(_MU_I1, "</i>"))


def _mu_mark_key(m):
    g = next((x for x in m.groups() if x), None)
    if g is None:
        return None, ""
    if m.group(1):                                        # 公式里的角标
        g = m.group(1)
    if re.fullmatch(r"[⁰¹²³⁴⁵⁶⁷⁸⁹]+", g):
        return int(g.translate(str.maketrans("⁰¹²³⁴⁵⁶⁷⁸⁹", "0123456789"))), g
    if g in "*†‡":
        return g, g
    return _mark_key(g), g


def _mu_note_key(mark):
    if not mark:
        return None
    m = mark.strip()
    if re.fullmatch(r"[⁰¹²³⁴⁵⁶⁷⁸⁹]+", m):
        return int(m.translate(str.maketrans("⁰¹²³⁴⁵⁶⁷⁸⁹", "0123456789")))
    if m in ("*", "†", "‡") or re.fullmatch(r"[*†‡]+", m):
        return m[0]
    return _mark_key(m)


def _mu_split_note_head(t):
    """「① 注释文字」→ ("①", "注释文字")；没有编号 → (None, 原文)"""
    t = t.strip()
    mk, rest = _split_mark(t)
    if mk is not None and rest:
        return mk, rest
    m = re.match(r"^([⁰¹²³⁴⁵⁶⁷⁸⁹]{1,3})\s*(\S.*)$", t, re.S)
    if m:
        return m.group(1), m.group(2).strip()
    m = re.match(r"^(\d{1,3})\s*[)）.．、]?\s*([^\d\s.．、)）].*)$", t, re.S)
    if m and not re.match(r"^\d{1,3}\s*(?:年|月|日|世纪|岁|%|％)", t):
        return m.group(1), m.group(2).strip()
    return None, t


def _mu_note_pieces(b, page):
    """一个页脚注释块 → [(角标, 文字)]：块里有几条注释（每条以 ①② 或 [1] 开头）就拆成几条；没有编号的是上一条的续文"""
    rows = _mu_vlines(b, page)
    if not rows:
        return []
    out = []
    for r, _bb, _nl in rows:
        t = _mu_plain(r.t).strip()
        if not t:
            continue
        # 一行里还有下一条注释：句末标点后面紧跟着下一个编号
        segs, last = [], 0
        for m in re.finditer(rf"(?<=[。．.!?！？”」』)）\]】;；])\s*(?=[{_MU_CIRC}]|\[\d{{1,3}}\]|〔\d{{1,3}}〕|注\s*\d{{1,3}}\s*[:：])", t):
            segs.append(t[last:m.start()])
            last = m.end()
        segs.append(t[last:])
        for sg in segs:
            sg = sg.strip()
            if not sg:
                continue
            mk, rest = _mu_split_note_head(sg)
            key = _mu_note_key(mk) if mk else None
            prev_key = _mu_note_key(out[-1][0]) if out and out[-1][0] else None
            if mk and (not out or prev_key is None or not isinstance(key, int) or not isinstance(prev_key, int)
                       or key > prev_key or key == 1):
                out.append([mk, rest])
            elif out:
                out[-1][1] = _join_text(out[-1][1], sg)
            else:
                out.append([None, sg])
    return [(m, t) for m, t in out if t]


def _mu_meta(items, pages_text):
    """书名 / 作者：图书在版编目（CIP）数据「书名/作者著;译者译」；作者名在书名页上找更完整的写法"""
    title = author = ""
    for t in pages_text:
        m = _MU_CIP_RE.match(t)
        if m and not is_page_like(t):
            title, author = norm_ws(m.group(1)), norm_ws(m.group(2))
            break
    if author:
        author = re.sub(r"^[\(（\[【〔][^)）\]】〕]{1,4}[\)）\]】〕]\s*", "", author)
        author = re.split(r"[,，、]", author)[0].strip()
        best = author
        for t in pages_text[:80]:
            for tok in re.split(r"[\s　/／;；,，]+", t):
                tok = re.sub(r"^[\(（\[【〔][^)）\]】〕]{1,4}[\)）\]】〕]", "", tok).strip()
                tok = re.sub(r"(?:著|译|編|编|撰)$", "", tok)
                if tok.endswith(author) and len(author) < len(tok) <= 16 and len(tok) > len(best):
                    best = tok
        author = best
    return title, author


# ---- 书前部分（第一个目录标题之前）：书名页 / 版权页 / 推荐语 / 献词
FM_CLASSES = {"book-title", "book-orig", "book-en-author", "book-author", "book-translator", "book-en", "book-note",
              "book-publisher", "copyright", "cr-head", "blurb", "blurb-src", "dedication", "fm-note", "fm-break"}
PSEUDO_CLASSES = {"ph1", "ph2", "ph3", "emph"}
_FM_PUB_RE = re.compile(r"(?:出版社|出版公司|出版集团|出版集團|出版社有限公司|书局|書局|书店|書店|出版|press|"
                        r"publishing(?:\s+house)?|publishers?)\s*$", re.I)
_FM_ROLE_END = re.compile(r"(?:著|编著|編著|主编|主編|编|編|译|譯|编译|編譯|译注|譯注|校注|绘|繪|撰|原著|改编|改編|注)\s*$")
_FM_TRANS_END = re.compile(r"(?:译|譯|编译|編譯|译注|譯注|翻译|翻譯)\s*$")
_FM_NATION = re.compile(r"^\s*[(（\[［【〔][^)）\]］】〕]{1,4}[)）\]］】〕]")
_FM_DEDIC_RE = re.compile(r"^\s*(?:献给|獻給|谨以|謹以|谨将|謹將|谨献|謹獻|谨此|謹此|纪念|紀念|致[^，。]{1,12}$|给[^，。]{1,12}$|"
                          r"to\s|for\s|in\s+memory|dedicated)", re.I)
_FM_SRC_RE = re.compile(r"^\s*(?:——|—|－－|--|──|―)\s*\S")
_FM_CR_HEAD_RE = re.compile(r"^\s*(?:图书在版编目|圖書在版編目|版权所有|版權所有|版权声明|版權聲明)", re.I)


def _fm_key(t):
    return re.sub(r"[\W_]+", "", t or "").lower()


def _fm_uniq(lst):
    """去掉重复的行（同一内容在封面、书名页各出现一次；短的那个被长的包含时只留长的）"""
    out = []
    for t in lst:
        k = _fm_key(t)
        if not k or any(k in _fm_key(r) for r in out):
            continue
        out = [r for r in out if _fm_key(r) not in k]
        out.append(t)
    return out


def _fm_author_parts(t, author):
    """「（英）因德拉·辛哈 路旦俊 辛红娟 译」→ [("author", "（英）因德拉·辛哈 著"), ("trans", "路旦俊 辛红娟 译")]"""
    a = re.sub(r"[\s·・.．]", "", author or "")
    m = None
    if len(a) >= 2:
        m = re.search(r"[\s·・.．]*".join(map(re.escape, a)), t)
    if m is None:
        if _FM_TRANS_END.search(t) and not re.search(r"著|编著|主编", t):
            return [("trans", t)]
        return [("author", t)]
    head, rest = t[:m.end()].strip(), t[m.end():].strip()
    m2 = re.match(r"(?:等)?\s*(著|编著|編著|主编|主編|编|編|撰|绘|繪|原著|著绘)\s*", rest)
    if m2:
        head += " " + m2.group(1)
        rest = rest[m2.end():].strip(" ，,;；/")
    out = []
    if rest:
        if not _FM_ROLE_END.search(head):
            head += " 著"
        out = [("author", head), ("trans", rest)]
    else:
        out = [("author", head)]
    return out


def _mu_front_matter(its, book_t, author, st):
    """书前部分重新组织：书名页（书名加粗放大，原书名、作者、译者依次排在书名下面，出版社在最后；封面和扉页重复的只留一份）
    → 版权页（小字、左对齐、不缩进）→ 推荐语 / 献词等其余各页（原顺序）。每部分另起一页。不像书名页 / 版权页时返回 None"""
    pages = []
    for it in its:
        if not pages or pages[-1][0] != it.get("page"):
            pages.append((it.get("page"), []))
        pages[-1][1].append(it)
    bk = _fm_key(book_t)

    def txt(it):
        return norm_ws(_mu_plain(it["tx"].t)) if it["k"] == "p" else ""
    kinds = []
    for _pg, pis in pages:
        ps = [x for x in pis if x["k"] == "p"]
        ts = [txt(x) for x in ps]
        nmeta = sum(1 for x, t in zip(ps, ts) if x.get("meta") or is_meta_line(t))
        srcs = sum(1 for t in ts if _FM_SRC_RE.match(t) and len(t) <= 40)
        longp = sum(1 for t in ts if len(t) > 60)
        has_title = bool(bk) and any(bk in _fm_key(t) for t in ts)
        if len(ps) >= 3 and nmeta >= max(2, 0.3 * len(ps)):
            kinds.append("copyright")
        elif has_title and not longp and len(ps) <= 12:
            kinds.append("title")
        elif srcs >= 2 or (srcs and longp):
            kinds.append("blurb")
        elif 1 <= len(ps) <= 3 and not nmeta and all(len(t) <= 40 for t in ts) and (
                any(_FM_DEDIC_RE.match(t) for t in ts) or all(x.get("align") in ("right", "center") for x in ps)):
            kinds.append("dedication")
        else:
            kinds.append("other")
    if "title" not in kinds and "copyright" not in kinds:
        return None

    def mk(text, cls, pg):
        return {"k": "p", "tx": _MuText(text, pg), "page": pg, "fmcls": cls, "meta": False}

    sections = []
    if "title" in kinds:
        roles = {r: [] for r in ("title", "orig", "enau", "author", "trans", "en", "note", "pub")}
        pg0 = None
        for (pg, pis), kd in zip(pages, kinds):
            if kd != "title":
                continue
            pg0 = pg if pg0 is None else pg0
            for x in pis:
                t = txt(x)
                if not t:
                    continue
                k = _fm_key(t)
                if bk and bk in k:
                    roles["title"].append(book_t)
                    rest = t.replace(book_t, " ") if book_t in t else ""
                    rest = norm_ws(rest).strip(" ·:：-—|/／")
                    if rest:
                        roles["orig"].append(rest)
                elif _FM_PUB_RE.search(t) and len(t) <= 30 and not _FM_ROLE_END.search(t):
                    roles["pub"].append(t)
                elif (author and _fm_key(author) and _fm_key(author) in k) or _FM_ROLE_END.search(t) or _FM_NATION.match(t):
                    for r, v in _fm_author_parts(t, author):
                        roles[r].append(v)
                elif not _CJK_CH.search(t):
                    w = t.split()
                    roles["enau" if (len(w) <= 4 and t.upper() == t and re.search(r"[A-Z]", t)) else "en"].append(t)
                else:
                    roles["note"].append(t)
        sec = []
        for r, cls in (("title", "book-title"), ("orig", "book-orig"), ("enau", "book-en-author"), ("author", "book-author"),
                       ("trans", "book-translator"), ("en", "book-en"), ("note", "book-note"), ("pub", "book-publisher")):
            for t in (_fm_uniq(roles[r]) if r != "title" else roles[r][:1]):
                sec.append(mk(t, cls, pg0))
        if sec:
            sections.append(sec)
        st["title_page"] = len(sec)
    cr_keys = set()
    for (pg, pis), kd in zip(pages, kinds):
        if kd != "copyright":
            continue
        sec = []
        for x in pis:
            if x["k"] == "p":
                t = txt(x)
                cr_keys.add(_fm_key(t))
                x["fmcls"] = "copyright cr-head" if _FM_CR_HEAD_RE.match(t) else "copyright"
            sec.append(x)
        sections.append(sec)
        st["copyright_lines"] = st.get("copyright_lines", 0) + sum(1 for x in pis if x["k"] == "p")
    for (pg, pis), kd in zip(pages, kinds):
        if kd in ("title", "copyright"):
            continue
        sec = []
        for x in pis:
            t = txt(x)
            if x["k"] == "p" and (x.get("meta") or is_meta_line(t)) and kd != "other":
                if _fm_key(t) in cr_keys:
                    continue                                   # 封底上的定价 / ISBN：版权页里已有
                x["fmcls"] = "copyright"
            elif x["k"] == "p" and kd == "blurb":
                x["fmcls"] = "blurb-src" if (_FM_SRC_RE.match(t) and len(t) <= 40) else ("blurb" if len(t) > 30 else "fm-note")
            elif x["k"] == "p" and kd == "dedication":
                x["fmcls"] = "dedication"
            sec.append(x)
        if sec:
            sections.append(sec)
    st["front_pages"] = dict(Counter(kinds))
    out = []
    for k, sec in enumerate(sections):
        if k:
            first = next((x for x in sec if x["k"] == "p"), None)
            if first is not None:
                first["fmbreak"] = True
            elif sec and sec[0]["k"] == "raw":
                sec[0]["html"] = '<div class="fm-break"></div>' + sec[0]["html"]
        out.extend(sec)
    return out


def _mu_chapters(obj, info):
    """MinerU middle.json → [(级别或 None, 标题, _JBody(已排好的 HTML，含章末注释和双向链接))]"""
    pdf = [p for p in obj.get("pdf_info") or [] if isinstance(p, dict)]
    pages = []
    for k, p in enumerate(pdf):
        pg = p.get("page_idx")
        pg = int(pg) if isinstance(pg, (int, float)) and not isinstance(pg, bool) else k
        blocks = p.get("para_blocks")
        if not isinstance(blocks, list):
            blocks = p.get("preproc_blocks") if isinstance(p.get("preproc_blocks"), list) else []
        blocks = [b for b in blocks if isinstance(b, dict)]
        disc = [b for b in p.get("discarded_blocks") or [] if isinstance(b, dict)]
        pages.append((pg, blocks, disc))
    if not pages:
        return []
    st = {"pages": len(pages), "version": str(obj.get("_version_name") or ""),
          "backend": str(obj.get("_backend") or obj.get("_parse_type") or "")}
    geom = _mu_geom(pages)
    hb = geom["hb"] if geom else None
    cw = geom["cw"] if geom else None
    page_h = {}
    for k, p in enumerate(pdf):
        ps = p.get("page_size")
        if isinstance(ps, (list, tuple)) and len(ps) >= 2 and isinstance(ps[1], (int, float)):
            page_h[pages[k][0]] = float(ps[1])

    # 每页的左右页边；整页没有满行段落（全是短对话 / 诗行）时借用最近的同侧页（奇偶页版心位置不同）
    edges_of = {}
    if geom:
        raw_edges = [(pg, _mu_page_edges(blocks, geom)) for pg, blocks, _d in pages]
        for k, (pg, pts) in enumerate(raw_edges):
            if not pts:
                for dk in (2, -2, 4, -4, 1, -1, 6, -6, 3, -3):
                    if 0 <= k + dk < len(raw_edges) and raw_edges[k + dk][1]:
                        q = raw_edges[k + dk][1]
                        pts = [(0.0, sorted(x[1] for x in q)[len(q) // 2], sorted(x[2] for x in q)[len(q) // 2])]
                        break
            edges_of[pg] = pts
    cjkp = bool(info.get("_cjk_punct", True))

    # ---- 1) 逐页拆成条目：段落 p / 标题 h / 原样 HTML raw / 场景分隔 scene；注释另外收集
    page_items, notes, headers = {}, [], []
    furn_of = {}                          # 页号 → [(分类, 文字, bbox)]：去掉的页眉 / 页脚 / 页码，留在工作稿里（不输出）
    meta_pages = set()
    order = []
    for pg, blocks, disc in pages:
        order.append(pg)
        its = page_items.setdefault(pg, [])
        # 页边距（多行块的左边界；没有多行块时取所有文字块的最左边，至少 3 块）
        edges = edges_of.get(pg)
        nmeta = 0
        for b in blocks:
            ty = str(b.get("type") or "text").lower()
            bb = _mu_bbox(b)
            if ty in ("text", "title", "ref_text", "phonetic", "abstract"):
                rows = _mu_vlines(b, pg)
                if not rows:
                    continue
                if ty == "title":
                    tx = rows[0][0]
                    for r, _x, _n in rows[1:]:
                        tx.join(r)
                    nl = max(1, len(b.get("lines") or []))
                    it = {"k": "h", "tx": tx, "page": pg, "bbox": bb, "lvl": b.get("level"), "szh": None, "szw": None}
                    if geom and bb and nl == 1:
                        it["lg"], it["rg"] = _mu_gaps(edges, bb, cw)
                    if geom and bb:
                        hl = (bb[3] - bb[1]) / nl
                        u = _mu_units(_mu_plain(tx.t))
                        it["szh"] = hl / hb
                        it["szw"] = ((bb[2] - bb[0] - 0.2 * hb) / u / cw) if u >= 1 else None   # 扣掉框的留白
                    its.append(it)
                    continue
                # 正文块：span 内的换行（诗行）保留；块内的折行接起来
                hard = False
                nl_rows = [r for r in rows if r[2]]
                if len(nl_rows) >= 2:
                    cap = (geom["colw"] / cw) if geom else 25          # 和满行比（诗行块自己的宽度就是诗行长度）
                    shorts = [r for r in nl_rows[:-1] if _mu_units(r[0].t) < cap * 0.75]
                    hard = len(shorts) >= max(1, 0.6 * (len(nl_rows) - 1))
                groups = [[rows[0]]]
                for r in rows[1:]:
                    if hard and r[2] and groups[-1][-1][2]:
                        groups.append([r])
                    else:
                        groups[-1].append(r)
                ind = al = None
                if geom and bb:
                    lines_bb = [_mu_bbox(ln) for ln in b.get("lines") or [] if isinstance(ln, dict) and _mu_bbox(ln)]
                    if len(lines_bb) >= 2 and not any(r[2] for r in rows):
                        ind = (lines_bb[0][0] - min(x[0] for x in lines_bb)) / cw
                    elif bb[3] - bb[1] <= hb * 1.35 and edges:
                        lg, rg = _mu_gaps(edges, bb, cw)
                        ind, al = lg, _mu_line_align(lg, rg)
                for gi, g in enumerate(groups):
                    tx = g[0][0]
                    for r, _x, _n in g[1:]:
                        tx.join(r)
                    t0 = tx.t.strip()
                    if not t0:
                        continue
                    if _MU_SCENE_RE.match(t0) and len(t0.replace(" ", "")) <= 12:
                        its.append({"k": "scene", "page": pg})
                        continue
                    meta = is_meta_line(_mu_plain(t0))
                    nmeta += meta
                    its.append({"k": "p", "tx": tx, "page": pg, "bbox": bb, "mp": bool(b.get("merge_prev")) and gi == 0,
                                "ind": ind if gi == 0 else None, "meta": meta,
                                "verse": (hard and len(groups) > 1) or (al == "verse" and not meta),
                                "align": al if al in ("right", "center") else None, "y0": bb[1] if bb else None})
                continue
            if ty == "index":                                     # 书里原有的目录页：EPUB 有自己的目录
                st["toc_dropped"] = st.get("toc_dropped", 0) + 1
                continue
            if ty == "list":
                for x in b.get("blocks") or []:
                    tx = _mu_block_text(x, pg) if isinstance(x, dict) else None
                    if tx and tx.t.strip():
                        its.append({"k": "p", "tx": tx, "page": pg, "bbox": _mu_bbox(x), "mp": False, "ind": None,
                                    "meta": False, "verse": False, "y0": None})
                continue
            if ty == "image":
                src = _mu_img_src(b)
                cap = _mu_caption(b, ("image_caption",), pg)
                foot = _mu_caption(b, ("image_footnote",), pg)
                if src:
                    its.append({"k": "raw", "page": pg, "html": _j_img_html(src, norm_ws(cap + " " + foot), cap)})
                elif cap or foot:
                    its.append({"k": "raw", "page": pg, "html": f'<p class="caption">{esc(norm_ws(cap + " " + foot))}</p>'})
                st["images"] = st.get("images", 0) + bool(src)
                continue
            if ty == "table":
                html = None
                for x in [b] + list(b.get("blocks") or []):
                    for ln in (x.get("lines") or []) if isinstance(x, dict) else []:
                        for s in ln.get("spans") or []:
                            h = s.get("html") if isinstance(s, dict) else None
                            if isinstance(h, str) and "<table" in h.lower():
                                html = re.sub(r"<(script|style)\b.*?</\1>", "", h, flags=re.S | re.I)
                cap = _mu_caption(b, ("table_caption",), pg)
                foot = _mu_caption(b, ("table_footnote",), pg)
                if html is None:
                    src = _mu_img_src(b)
                    html = _j_img_html(src, "", cap) if src else ""
                if html or cap:
                    its.append({"k": "raw", "page": pg, "html": (f'<p class="caption">{esc(cap)}</p>' if cap else "")
                                + html + (f'<p class="caption">{esc(foot)}</p>' if foot else "")})
                continue
            if ty in ("interline_equation", "equation"):
                tx = _mu_block_text(b, pg)
                if tx and tx.t.strip():
                    its.append({"k": "raw", "page": pg, "html": f'<p class="pic">{_mu_esc(tx.t.strip())}</p>'})
                continue
            if ty == "code":
                parts = [(_mu_block_text(x, pg) or _MuText()).t for x in (b.get("blocks") or [b]) if isinstance(x, dict)]
                code = "\n".join(x for x in parts if x)
                if code.strip():
                    its.append({"k": "raw", "page": pg, "html": f"<pre>{esc(code)}</pre>"})
                continue
            tx = _mu_block_text(b, pg)                               # 其他类型：按正文
            if tx and tx.t.strip():
                its.append({"k": "p", "tx": tx, "page": pg, "bbox": bb, "mp": False, "ind": None, "meta": False,
                            "verse": False, "y0": bb[1] if bb else None})
        if nmeta >= 2:
            meta_pages.add(pg)
        for b in disc:
            ty = str(b.get("type") or "").lower()
            if ty in _MU_NOTE:
                for mk, t in _mu_note_pieces(b, pg):
                    notes.append({"page": pg, "mark": mk, "key": _mu_note_key(mk), "text": t, "strong": True})
                continue
            tx = _mu_block_text(b, pg)
            t = _mu_plain(tx.t).strip() if tx else ""
            if ty in ("header", "page_header") and t:
                headers.append({"page": pg, "t": t, "tx": tx, "bbox": _mu_bbox(b)})
                continue
            if t and ty in ("discarded", "footer", "page_footer", "abandon") and _MU_NOTE_HEAD.match(t) \
                    and not is_bare_number(t) and not is_page_like(t):
                mk, rest = _mu_split_note_head(t)
                if mk:                                          # 旧版 MinerU：注释也放在笼统的 discarded 里
                    notes.append({"page": pg, "mark": mk, "key": _mu_note_key(mk), "text": rest, "strong": False})
                    continue
            if t and ty in _MU_DROP and ty not in ("watermark",):
                fk = "pagenum" if (ty in ("page_number", "pagenumber") or is_page_like(t) or is_bare_number(t)) else \
                    ("footer" if ty in ("footer", "page_footer") else "")
                furn_of.setdefault(pg, []).append((fk, t, _mu_bbox(b)))
            st["dropped"] = st.get("dropped", 0) + 1

    # ---- 1b) 同一左边界、连续的单行短句，其中有一行没说完（以逗号结尾 / 没有标点）→ 诗行（如外文诗句 + 译文），
    #          它们的缩进和段首缩进一样深，单看缩进认不出来
    if geom:
        def _short1(it):
            bb = it.get("bbox")
            return (it["k"] == "p" and not it.get("meta") and not it.get("align") and bb is not None
                    and bb[3] - bb[1] <= hb * 1.35 and bb[2] - bb[0] < geom["colw"] * 0.8)
        for pg in order:
            its = page_items.get(pg) or []
            j = 0
            while j < len(its):
                if not _short1(its[j]):
                    j += 1
                    continue
                x0 = its[j]["bbox"][0]
                e = j + 1
                while e < len(its) and _short1(its[e]) and abs(its[e]["bbox"][0] - x0) <= 0.6 * cw:
                    e += 1
                run = its[j:e]
                if len(run) >= 2 and not all(x.get("verse") for x in run) and any(
                        not _ends_sentence(_mu_plain(x["tx"].t).strip()) for x in run[:-1]):
                    for x in run:
                        if not x.get("verse"):
                            x["verse"] = True
                            st["verse_runs"] = st.get("verse_runs", 0) + 1
                j = e

    def last_p(pg_from):
        """pg_from 及之前最近一个有内容的页上的最后一个条目（必须是段落）"""
        k = order.index(pg_from)
        for j in range(k, -1, -1):
            its = page_items.get(order[j]) or []
            if its:
                return its[-1] if its[-1]["k"] == "p" else None
        return None

    # ---- 2) 被误判成页眉的半句话：全书只出现一次、上一页的句子没说完 → 接回上一页末段
    hcount = Counter(_norm_edge(h["t"]) for h in headers)
    for h in headers:
        k = order.index(h["page"])
        if k == 0 or hcount[_norm_edge(h["t"])] > 1 or len(h["t"]) > 60:
            st["dropped"] = st.get("dropped", 0) + 1
            furn_of.setdefault(h["page"], []).append(("header", h["t"], h["bbox"]))
            continue
        its = page_items.get(h["page"]) or []
        first_y = min([x["y0"] for x in its if x.get("y0") is not None] or [1e9])
        prev = last_p(order[k - 1])
        hy = h["bbox"][1] if h["bbox"] else 0
        if prev is not None and not _ends_sentence(_mu_plain(prev["tx"].t)) and not prev["meta"] and hy <= first_y \
                and not prev.get("verse") \
                and not is_page_like(h["t"]) and not is_bare_number(h["t"]):
            prev["tx"].join(h["tx"])
            st["restored"] = st.get("restored", 0) + 1
        else:
            st["dropped"] = st.get("dropped", 0) + 1
            furn_of.setdefault(h["page"], []).append(("header", h["t"], h["bbox"]))

    # ---- 3) 没合并的跨页段落：上一页末段没说完 → 接上（下一页首段明显缩进的除外）；
    #         说完了但下一页首行顶格（全书段首都缩进时）→ 也是同一段
    known = [it["ind"] for its in page_items.values() for it in its if it["k"] == "p" and it.get("ind") is not None]
    uses_indent = len(known) >= 10 and sum(1 for x in known if x >= 1.2) >= 0.5 * len(known)
    for k in range(1, len(order)):
        its = page_items.get(order[k]) or []
        if not its or its[0]["k"] != "p":
            continue
        b = its[0]
        a = last_p(order[k - 1])
        if a is None or a is b:
            continue
        ta, tb = _mu_plain(a["tx"].t), _mu_plain(b["tx"].t)
        join = False
        if b.get("mp"):
            join = True
        elif a["meta"] or b["meta"] or a.get("verse") or b.get("verse") or _MU_SCENE_RE.match(tb):
            join = False
        elif not _ends_sentence(ta):
            join = not (uses_indent and b.get("ind") is not None and b["ind"] >= 1.2)
            if join and not uses_indent and b.get("ind") is None and tb.startswith(_MU_OPEN_Q) and ta.endswith(("。", "！", "？")):
                join = False
        elif uses_indent and b.get("ind") is not None and b["ind"] < 0.5 and not tb.startswith(_MU_OPEN_Q):
            join = True
        if join:
            a["tx"].join(b["tx"])
            a["meta"] = a["meta"] and b["meta"]
            its.pop(0)
            st["joined"] = st.get("joined", 0) + 1
    # 页内的 merge_prev（同一段被分栏 / 插图隔开）
    for pg in order:
        its = page_items.get(pg) or []
        j = 1
        while j < len(its):
            if its[j]["k"] == "p" and its[j].get("mp") and its[j - 1]["k"] == "p":
                its[j - 1]["tx"].join(its[j]["tx"])
                its.pop(j)
                st["joined"] = st.get("joined", 0) + 1
                continue
            j += 1

    # 去掉的页眉 / 页脚 / 页码放回这一页的开头 / 末尾（跨页接段已做完，不会再打断段落）：标上分类，生成 EPUB 时不输出
    for pg, fl in furn_of.items():
        its = page_items.setdefault(pg, [])
        ys = [x["y0"] for x in its if x.get("y0") is not None]
        top_y = min(ys) if ys else None
        head, foot = [], []
        for fk, t, bb in fl:
            if not fk:
                fk = "header" if (bb and top_y is not None and bb[1] <= top_y) else "footer"
            x = {"k": "raw", "page": pg, "furn": fk, "html": _furn_line(fk, t)[len(RAW):].replace("&#10;", " ")}
            (head if fk == "header" or (bb and top_y is not None and bb[1] <= top_y) else foot).append(x)
        its[:0] = head
        its.extend(foot)
    items = [it for pg in order for it in page_items.get(pg) or []]
    if cjkp:                                                     # 中文里的半角标点 → 全角（逐字替换，角标位置不变）
        nfix = 0
        for it in items:
            if it["k"] in ("p", "h") and it.get("tx") is not None:
                t2 = cjk_punct(it["tx"].t)
                nfix += sum(1 for x, y in zip(it["tx"].t, t2) if x != y)
                it["tx"].t = t2
        for n in notes:
            t2 = cjk_punct(n["text"])
            nfix += sum(1 for x, y in zip(n["text"], t2) if x != y)
            n["text"] = t2
        st["punct_fixed"] = nfix

    # ---- 4) 标题：正文字号的「标题」还原为正文（列为疑似标题）；书名页 / 版权页 / 原书目录不进目录
    pages_text = [_mu_plain(it["tx"].t) for it in items if it["k"] in ("p", "h")]
    cip_title, author = _mu_meta(items, pages_text)
    first_chap = next((i for i, it in enumerate(items) if it["k"] == "h" and
                       (_is_chap_line(_mu_plain(it["tx"].t)) or is_numbered(_mu_plain(it["tx"].t)))), len(items))
    big_front = [it for it in items[:first_chap] if it["k"] == "h" and it["page"] <= order[min(len(order) - 1, 5)]
                 and (it["szh"] or 0) >= 1.25 and not is_meta_line(_mu_plain(it["tx"].t))]
    book_t = cip_title or (norm_ws(_mu_plain(max(big_front, key=lambda x: x["szh"] or 0)["tx"].t)) if big_front else "")
    bk = _dedup_key(book_t)
    hints, demoted, toc_mode = [], 0, False
    for i, it in enumerate(items):
        if toc_mode:
            if it["k"] == "p" and re.search(r"(?:[.…·．_\-—\s]{2,}|\s)[0-9０-９ivxlcIVXLC]{1,4}\s*$", _mu_plain(it["tx"].t)):
                it["k"] = "gone"
                st["toc_dropped"] = st.get("toc_dropped", 0) + 1
                continue
            if it["k"] == "h" and re.search(r"[0-9０-９]{1,4}\s*$", _mu_plain(it["tx"].t)):
                it["k"] = "gone"
                st["toc_dropped"] = st.get("toc_dropped", 0) + 1
                continue
            toc_mode = False
        if it["k"] != "h":
            continue
        t = norm_ws(_mu_plain(it["tx"].t))
        if cjkp:
            t = cjk_space(t)
        it["t"] = t
        tk = _dedup_key(t)
        # 主要看行高（最稳定）；字宽只作辅助（短标题的框留白多，单看字宽会偏大）
        big = bool(geom) and ((it["szh"] or 0) >= 1.25 or ((it["szw"] or 0) >= 1.5 and (it["szh"] or 0) >= 1.0))
        chaplike = _is_chap_line(t) or is_numbered(t) or bool(VOLUME_RE.match(t))
        if not t:
            it["k"] = "gone"
        elif tk in _MU_TOC_KEYS:
            it["k"] = "gone"
            toc_mode = True
            st["toc_dropped"] = st.get("toc_dropped", 0) + 1
        elif is_page_like(t) or (is_bare_number(t) and not big):
            it.update(k="raw", furn="pagenum", html=_furn_line("pagenum", t)[len(RAW):].replace("&#10;", " "))
        elif is_meta_line(t) or len(t) > 60 or (it["page"] in meta_pages and not chaplike):
            it.update(k="p", meta=is_meta_line(t), hint=False)
            demoted += 1
        elif i < first_chap and bk and (tk == bk or (len(bk) >= 2 and bk in tk) or (len(tk) >= 4 and tk in bk)):
            it.update(k="p", meta=False, hint=False)            # 封面 / 书名页上的书名
            demoted += 1
        elif geom and not big and not chaplike:
            # 正文字号的「标题」：按版面判断是什么
            al = _mu_line_align(it.get("lg"), it.get("rg"))
            it.update(k="p", meta=False, hint=False, ind=it.get("lg"), pseudo=True)
            if al == "verse":
                it["verse"] = True                              # 比段首缩进更深的短行：诗行、歌词
                st["verse_titles"] = st.get("verse_titles", 0) + 1
            elif al == "right":
                it["align"] = "right"                           # 右对齐：署名、出处
            elif al is None and it.get("lg") is not None and it["lg"] < 3.8 and _ends_sentence(t):
                st["plain_titles"] = st.get("plain_titles", 0) + 1   # 普通段首缩进、句末标点：就是一句正文
            else:
                it["hint"] = True                               # 其余（居中的短行等）：列为疑似标题，供确认
                if al == "center":
                    it["align"] = "center"
                hints.append(t)
        for key in ("mp", "ind", "verse", "y0", "align"):
            it.setdefault(key, None)
        it.setdefault("meta", False)

    # ---- 5) 分章：「第一章」+「风起」两个标题合并；同一章里重复的标题（续页）去掉
    chapters = []
    cur = {"title": "", "items": [], "h": None}
    num_only = re.compile(rf"^\s*(?:第\s*{_NN}+\s*[章节節回话話卷巻集部篇編幕]|(?:chapter|part|book|vol\.?)\s*(?:\d+|[ivxlc]+)|"
                          rf"{_NN}{{1,4}}|[IVXLC]{{1,6}})\s*$", re.I)
    for it in items:
        if it["k"] == "gone":
            continue
        if it["k"] == "h":
            t = it["t"]
            dk = _dedup_key(t)
            if cur["h"] is not None and not cur["items"]:
                ct = cur["title"]
                ck = _dedup_key(ct)
                if num_only.match(ct) and not _is_chap_line(t) and not is_numbered(t) and it["page"] - cur["h"]["page"] <= 1:
                    cur["title"] = f"{ct} {t}"                   # 「第一章」「风起」→「第一章 风起」
                    continue
                if dk == ck or (dk.startswith(ck) and _chap_no(t) == _chap_no(ct) and _chap_no(t) is not None):
                    cur["title"] = t if len(t) > len(ct) else ct
                    st["dup_heads"] = st.get("dup_heads", 0) + 1
                    continue
            if cur["h"] is not None and dk and dk == _dedup_key(cur["title"]):
                st["dup_heads"] = st.get("dup_heads", 0) + 1     # 每页顶上重复的章名：当页眉留着（不输出）
                cur["items"].append({"k": "raw", "page": it.get("page"), "furn": "header",
                                     "html": _furn_line("header", t)[len(RAW):].replace("&#10;", " ")})
                continue
            if cur["title"] or cur["items"]:
                chapters.append(cur)
            cur = {"title": t, "items": [], "h": it}
            continue
        cur["items"].append(it)
    if cur["title"] or cur["items"]:
        chapters.append(cur)

    # ---- 6) 目录级别：分卷 → 卷 1 级、章 2 级；否则按标题字号分层（同一格式的标题同级）；没有版面信息时参考 MinerU 的 level
    heads = [c for c in chapters if c["h"] is not None]
    lv_of = {}
    if any(VOLUME_RE.match(c["title"]) for c in heads) and any(not VOLUME_RE.match(c["title"]) for c in heads):
        for c in heads:
            lv_of[id(c)] = 1 if (VOLUME_RE.match(c["title"]) or is_keyword_title(c["title"])) else 2
    else:
        grp = {}
        for c in heads:
            grp.setdefault(re.sub(rf"{_NN}+", "#", _dedup_key(c["title"])), []).append(c)
        if geom and len(heads) >= 2:
            med = {g: sorted(x["h"]["szh"] or 1 for x in cs)[len(cs) // 2] for g, cs in grp.items()}
            vals = sorted(set(med.values()), reverse=True)
            tiers, cut = {}, 0
            for j, v in enumerate(vals):
                if j and vals[j - 1] / max(v, 0.01) >= 1.2:
                    cut += 1
                tiers[v] = min(3, cut + 1)
            if cut:
                for g, cs in grp.items():
                    for c in cs:
                        lv_of[id(c)] = tiers[med[g]]
        elif not geom:
            lvs = [c["h"].get("lvl") for c in heads]
            if heads and sum(1 for v in lvs if isinstance(v, int) and 1 <= v <= 6) >= 0.8 * len(heads):
                gl = {}
                for g, cs in grp.items():
                    vs = Counter(c["h"]["lvl"] for c in cs if isinstance(c["h"].get("lvl"), int))
                    if vs:
                        gl[g] = vs.most_common(1)[0][0]
                if gl and len(set(gl.values())) > 1:
                    lo = min(gl.values())
                    for g, cs in grp.items():
                        for c in cs:
                            if g in gl:
                                lv_of[id(c)] = gl[g] - lo + 1

    # ---- 7) 注释：每页的注释和这一页上的正文角标按编号配对（跨页搬来的行算下一页）
    ch_of = {}
    for ci, c in enumerate(chapters):
        for it in c["items"]:
            ch_of[id(it)] = ci
    toks = []
    for ci, c in enumerate(chapters):
        for it in c["items"]:
            if it["k"] != "p":
                continue
            t = it["tx"].t
            for m in _MU_MARK_RE.finditer(t):
                if m.start() == 0 and not m.group(1):
                    continue                                   # 段首的 ① 是列表编号 / 注释本身
                key, disp = _mu_mark_key(m)
                if key is None:
                    continue
                toks.append({"it": it, "a": m.start(), "b": m.end(), "key": key, "page": it["tx"].page_at(m.start()),
                             "sure": bool(m.group(1)), "disp": disp, "note": None, "ci": ci})
    by_page = {}
    for tk in toks:
        by_page.setdefault(tk["page"], []).append(tk)
    pos = {pg: k for k, pg in enumerate(order)}
    last_pick = {}
    for n in notes:
        if n["key"] is None:
            continue
        pg = n["page"]
        cands = by_page.get(pg) or []
        lp = last_pick.get(pg, -1)
        pick = next((t for j, t in enumerate(cands) if t["note"] is None and t["key"] == n["key"] and j > lp), None)
        if pick is None:
            pick = next((t for t in cands if t["note"] is None and t["key"] == n["key"]), None)
        if pick is None and n["strong"]:
            k = pos.get(pg)
            for dk in (-1, 1):                                 # 角标被排到了相邻页（版面分析的误差）
                if k is None or not 0 <= k + dk < len(order):
                    continue
                cc = [t for t in by_page.get(order[k + dk]) or [] if t["note"] is None and t["key"] == n["key"]
                      and not any(x["key"] == n["key"] and x["page"] == order[k + dk] for x in notes)]
                if cc:
                    pick = cc[-1] if dk < 0 else cc[0]
                    break
        if pick is not None:
            pick["note"] = n
            n["tok"] = pick
            if pick["page"] == pg:
                last_pick[pg] = cands.index(pick)
    keep_notes = [n for n in notes if n["strong"] or n.get("tok") is not None]
    # 没有配上角标的注释：放到它所在页所属的那一章
    page_ch = {}
    for ci, c in enumerate(chapters):
        for it in c["items"] + ([c["h"]] if c["h"] else []):
            if it.get("page") is not None:
                page_ch[it["page"]] = ci
    def chap_for_page(pg):
        k = pos.get(pg, 0)
        for j in range(k, -1, -1):
            if order[j] in page_ch:
                return page_ch[order[j]]
        return 0 if chapters else None

    # ---- 8) 输出：每章 HTML；注释按正文里出现的顺序重新编号（①②③…，与原书的编号样式一致），放到章末并互相链接
    if not chapters:
        return []
    out = []
    st["notes"] = len(keep_notes)
    st["notes_linked"] = sum(1 for n in keep_notes if n.get("tok") is not None)
    st["unmatched_marks"] = 0
    pseudo = str(info.get("_pseudo") or "auto")
    for ci, c in enumerate(chapters):
        if ci == 0 and c["h"] is None and len(chapters) >= 2 and info.get("_front", True):
            fm = _mu_front_matter(c["items"], book_t, author, st)
            if fm is not None:
                c["items"] = fm
        links = {}                          # id(item) → [(a, b, nid, label)]
        chap_notes = []
        k = 0
        for it in c["items"]:
            if it["k"] != "p":
                continue
            for tk in (t for t in toks if t["it"] is it):
                n = tk["note"]
                if n is None:
                    continue
                k += 1
                base = n["mark"] or tk["disp"]
                lab = _relabel(base, k) if (_mu_note_key(base) is not None and isinstance(_mu_note_key(base), int)) else base
                if re.fullmatch(r"\d{1,3}", lab or ""):
                    lab = f"[{lab}]" if not tk["sure"] else lab
                nid = f"m{ci}-{k}"
                links.setdefault(id(it), []).append((tk["a"], tk["b"], nid, lab))
                chap_notes.append((nid, lab, n["text"]))
        loose = [n for n in keep_notes if n.get("tok") is None and chap_for_page(n["page"]) == ci]
        html = []
        fx = cjk_space if cjkp else (lambda h: h)
        its = c["items"]
        isv = [it["k"] == "p" and bool(it.get("verse")) and not it.get("fmcls") for it in its]
        if c["h"] is None:
            # 第一个标题之前的书名页 / 版权页：封面上分行的外文书名、作者、奖项（「INDRA SINHA」「Shortlisted for …」）
            # 只是排版分行，不是诗；整节都没有中日韩文字的就按普通段落输出（中文题词、诗句仍按诗歌排）
            ix = 0
            while ix < len(its):
                if not isv[ix]:
                    ix += 1
                    continue
                e = ix
                while e < len(its) and isv[e]:
                    e += 1
                if not any(_CJK_CH.search(its[j]["tx"].t) for j in range(ix, e)):
                    for j in range(ix, e):
                        isv[j] = False
                ix = e
        for ix, it in enumerate(its):
            # 连续的诗行 / 歌词：每行一个 <p class="verse">，一节的首行、末行另加 verse-start / verse-end（留出节间距）。
            # 不用 <div> 包起来：输出时容器会被展开成单独的块，类名就丢了
            v = isv[ix]
            if it["k"] == "scene":
                html.append('<hr class="scene"/>')
                continue
            if it["k"] == "raw":
                html.append(it["html"])
                continue
            t = it["tx"].t
            parts, p0 = [], 0
            for a, b, nid, lab in sorted(links.get(id(it), [])):
                parts.append(fx(_mu_esc(t[p0:a])))
                parts.append(f'<a class="noteref" href="#fn{nid}" id="nr{nid}"><sup>{esc(lab)}</sup></a>')
                p0 = b
            parts.append(fx(_mu_esc(t[p0:])))
            if it.get("fmcls"):
                cl = it["fmcls"].split() + (["fm-break"] if it.get("fmbreak") else [])
                html.append(f'<p class="{" ".join(cl)}">{"".join(parts)}</p>')
                continue
            if v:
                cl = ["verse"] + (["verse-start"] if ix == 0 or not isv[ix - 1] else []) \
                    + (["verse-end"] if ix == len(its) - 1 or not isv[ix + 1] else [])
            else:
                cl = [x for x in ("h2e-hint" if it.get("hint") else "", it.get("align") or "") if x]
            if it.get("pseudo") and pseudo in ("heading", "quote"):
                lv0 = it.get("lvl") if isinstance(it.get("lvl"), int) else 2
                cl.append(f"ph{max(1, min(3, lv0))}" if pseudo == "heading" else "emph")
                st["pseudo_styled"] = st.get("pseudo_styled", 0) + 1
            cls = f' class="{" ".join(cl)}"' if cl else ""
            html.append(f"<p{cls}>{''.join(parts)}</p>")
            if v:
                st["verse"] = st.get("verse", 0) + 1
        if chap_notes or loose:
            html.append('<hr class="footnote-sep"/>')
            for nid, lab, text in chap_notes:
                html.append(f'<p class="footnote" id="fn{nid}"><a href="#nr{nid}">{esc(lab)}</a> {fx(_mu_esc(text))}</p>')
            for n in loose:
                lab = n["mark"] or "注"
                html.append(f'<p class="footnote">{esc(lab)} {fx(_mu_esc(n["text"]))}</p>')
        body = _JBody("\n".join(html), [])
        body.ready = True
        out.append((lv_of.get(id(c)), c["title"], body))
    st["headings"] = sum(1 for c in chapters if c["title"])
    st["hints"] = len(hints)
    st["hint_samples"] = hints[:6]
    st["demoted"] = demoted
    info["mineru"] = st
    for key in ("notes", "notes_linked", "joined", "dropped", "dup_heads"):
        if st.get(key):
            info[key] = info.get(key, 0) + st[key]
    if book_t:
        info["book_title"] = book_t
    if author:
        info["book_author"] = author
    return out


_J_HTML_RE = re.compile(r"<(?:p|br|div|span|img|h[1-6]|blockquote|table|ul|ol|em|strong|b|i|body|html)\b", re.I)


_JSON_HTML_CACHE = OrderedDict() if "OrderedDict" in globals() else None
_JSON_HTML_LOCK = threading.Lock()


def json_to_html(raw, forced=None, info=None, cjk_punct=True, pseudo="auto", front=True, fonts=True):
    """带缓存的 JSON → HTML：扫描和生成会各转换一次同一个 JSON（只有图片处理不同），
    第二次直接复用第一次的结果（按文件内容 + 相关设置区分），大文件生成快一倍左右。"""
    global _JSON_HTML_CACHE
    if _JSON_HTML_CACHE is None:
        from collections import OrderedDict as _OD
        _JSON_HTML_CACHE = _OD()
    try:
        key = (hashlib.sha1(raw).hexdigest(), len(raw), forced, bool(cjk_punct), pseudo or "auto",
               bool(front), bool(fonts))
    except Exception:  # noqa
        key = None
    if key is not None:
        with _JSON_HTML_LOCK:
            hit = _JSON_HTML_CACHE.get(key)
            if hit is not None:
                _JSON_HTML_CACHE.move_to_end(key)
        if hit is not None:
            if info is not None:
                info.clear()
                info.update(copy.deepcopy(hit[1]))
            return hit[0]
    inf = {} if info is None else info
    out = _json_to_html_raw(raw, forced, inf, cjk_punct, pseudo, front, fonts)
    if key is not None:
        try:
            snap = copy.deepcopy(inf)
        except Exception:  # noqa
            return out
        with _JSON_HTML_LOCK:
            _JSON_HTML_CACHE[key] = (out, snap)
            while len(_JSON_HTML_CACHE) > 4:
                _JSON_HTML_CACHE.popitem(last=False)
    return out


def _json_to_html_raw(raw, forced=None, info=None, cjk_punct=True, pseudo="auto", front=True, fonts=True):
    """把 JSON / JSON Lines 源文件转换成 HTML（章节标题带 h2e-title 标记，任何「标题标签」设置下都会被识别为目录）。
    · 章节列表 / 分卷 / {标题: 正文} 等结构按字段识别；
    · 按页 / 按文字块组织的文档（PDF、OCR 导出）先拆成文字块，去掉页眉页脚和页码，接回跨页断开的句子；
    · 注释（notes / footnotes 字段、type=footnote 的块、正文里「[1] …」开头的注释段）统一放到所在章节末尾，
      与正文角标互相链接；
    · 去掉重复段落。
    info: 可选 dict，返回识别情况（chapters 章数、title_key / content_key、mode、notes、page_numbers、dups …）"""
    info = {} if info is None else info
    info["_cjk_punct"] = bool(cjk_punct)
    info["_pseudo"], info["_front"] = pseudo or "auto", bool(front)
    _J_FONTS_ON[0] = bool(fonts)
    try:
        return _json_to_html(raw, forced, info)
    finally:
        _J_FONTS_ON[0] = True


def _json_to_html(raw, forced, info):
    text, _enc = decode_bytes(raw, forced)
    data = _j_load(text)
    meta = _j_meta(data)
    data = _j_docling(data)
    chs = [(lv, _j_title_clean(t), c) for lv, t, c in _j_chapters(data, 0, info)]
    chs = [x for x in chs if x[1] or (x[2] or "").strip() or getattr(x[2], "notes", None)]
    info["mode"] = info.get("mode") or "chapters"
    if not meta.get("title") and info.get("book_title"):
        meta["title"] = info["book_title"]
    if not meta.get("author") and info.get("book_author"):
        meta["author"] = info["book_author"]
    if not chs:
        blocks = []
        _j_walk(data, blocks)
        _j_apply_styles(blocks)
        chs = [(lv, _j_title_clean(t), c) for lv, t, c in _j_stream_chapters(blocks, info)]
        info["mode"] = "text"
        if any(t for _lv, t, _c in chs):
            info["mode"] = "chapters"
    # 标题是页码（「13」「- 13 -」「第13页」）→ 不是章节；标题是版权 / ISBN / 地址行 → 放回正文
    bare_t = [_num_val(t) for _lv, t, _c in chs if t and is_bare_number(t)]
    keep_bare = _chapter_number_seq(bare_t) and (len(bare_t) >= 2 or len(chs) == 1)
    fixed = []
    for lv, t, c in chs:
        if t and (is_page_like(t) or (is_bare_number(t) and not keep_bare)):
            info["page_numbers"] = info.get("page_numbers", 0) + 1
            t = ""
        elif t and is_meta_line(t):
            if getattr(c, "ready", False):
                c2 = _JBody(f"<p>{esc(t)}</p>\n" + c, [])
                c2.ready = True
                c = c2
            else:
                c = _JBody(t + "\n" + (c or ""), getattr(c, "notes", []))
            t = ""
        if t or (c or "").strip() or getattr(c, "notes", None):
            fixed.append((lv, t, c))
    chs = fixed
    has_vol = any(lv == 1 for lv, _t, _c in chs) and any(lv and lv > 1 for lv, _t, _c in chs)
    st = info
    book_t = norm_ws(meta.get("title") or "")

    # 第一遍：拆成段落行（HTML 正文的简单段落变成文字行，图片 / 表格 / 带格式的段落原样保留）、去页码
    prep, bares = [], []
    for ci, (lv, title, content) in enumerate(chs):
        if getattr(content, "ready", False):            # 已排好的 HTML（MinerU middle.json：注释已配对、链接）
            prep.append([lv, title, str(content), True, [], None, False])
            continue
        notes = list(getattr(content, "notes", []) or [])
        content = (content or "").strip()
        rich = RAW in content
        is_html = not rich and (bool(_J_HTML_RE.search(content)) or bool(re.search(r"&lt;(?:p|br|div)\b", content)))
        md = False
        if is_html:
            ch = _j_clean_html(content).strip()
            raw_lines = None if 'href="#' in ch else _j_html_lines(ch)
            if raw_lines is None:            # 已带注释链接（如本程序导出的 JSON）：原样使用
                prep.append([lv, title, ch, True, notes, None, False])
                continue
        else:
            if "\n" not in content and "\\n" in content:
                content = content.replace("\\r\\n", "\n").replace("\\n", "\n")
            raw_lines = [ln.strip() for ln in re.split(r"\r\n|\r|\n", content)]
            md = not rich and _is_markdown([x for x in raw_lines if x])
        lines, bb = _j_page_clean([ln for ln in raw_lines if ln], st)
        bares.extend((ci,) + b for b in bb)
        prep.append([lv, title, "", False, notes, lines, md])
    # 单独成段的数字：一章里从 1 开始逐个 +1 的是小节序号（保留），其余都是页码（去掉）
    by_ch = {}
    for b in bares:
        if not b[3]:
            by_ch.setdefault(b[0], []).append(b)
    drop = set()
    for ci, bl in by_ch.items():
        if not _chapter_number_seq([b[2] for b in bl]):
            drop |= {(b[0], b[1]) for b in bl}
    if drop:
        for ci, p in enumerate(prep):
            if p[5] is not None:
                p[5] = [(_furn_line("pagenum", ln) if (ci, li) in drop else ln) for li, ln in enumerate(p[5])]
        st["page_numbers"] = st.get("page_numbers", 0) + len(drop)
    # Markdown → 小节标题 / 粗体斜体 / 图片 / 列表 / 引用；硬换行的正文接回成段
    for p in prep:
        if p[5] is None:
            continue
        if p[6]:
            p[5] = _j_markdown(p[5])
            st["markdown"] = st.get("markdown", 0) + 1
        p[5] = _j_unwrap(p[5], st)
    # 每页重复的书名（页眉）
    if book_t:
        hits = sum(1 for p in prep if p[5] for ln in p[5] if norm_ws(_ln_text(ln)) == book_t)
        if hits >= 2:
            for p in prep:
                if p[5]:
                    p[5] = [(_furn_line("header", book_t) if norm_ws(_ln_text(ln)) == book_t else ln) for ln in p[5]]
            st["headers"] = st.get("headers", 0) + hits

    out = ['<!DOCTYPE html><html><head><meta charset="utf-8"/><meta name="h2e-source" content="json"/>']
    if meta.get("title"):
        out.append(f"<title>{esc(meta['title'])}</title>")
        out.append(f'<meta name="og:novel:book_name" content="{esc(meta["title"])}"/>')
    if meta.get("author"):
        out.append(f'<meta name="og:novel:author" content="{esc(meta["author"])}"/>')
    if meta.get("description"):
        out.append(f'<meta name="description" content="{esc(meta["description"][:500])}"/>')
    if meta.get("cover"):
        info["cover"] = meta["cover"]
    out.append("</head><body>")
    for ci, (lv, title, content, is_html, notes, lines, _md) in enumerate(prep):
        n = max(1, min(6, int(lv))) if lv else (2 if has_vol else 1)
        lvcls = f" h2e-lv{n}" if lv else ""
        if is_html:
            if title:
                # 内容开头已经是这个标题（如本程序导出的 JSON）：直接给它加标记，不再重复生成
                m = re.match(r"\s*<([a-zA-Z][a-zA-Z0-9]*)\b([^>]*)>(.*?)</\1>", content, re.S)
                if m and norm_ws(_html.unescape(re.sub(r"<[^>]+>", "", m.group(3)))) == title:
                    tag, attrs, inner = m.group(1).lower(), m.group(2), m.group(3)
                    if tag not in HEADINGS:
                        tag, inner, attrs = f"h{n}", re.sub(r"<[^>]+>", "", inner), ""
                    cm = re.search(r'class="([^"]*)"', attrs)
                    attrs = (attrs.replace(cm.group(0), f'class="{cm.group(1)} h2e-title"') if cm
                             else attrs + ' class="h2e-title"')
                    if lv:
                        attrs = attrs.replace('h2e-title"', f'h2e-title h2e-lv{n}"')
                    out.append(f"<{tag}{attrs}>{inner}</{tag}>")
                    content = content[m.end():]
                    title = ""
                else:
                    # 正文前部（如整页 HTML 里）有同名标题：去掉，避免重复
                    m2 = re.search(r"<(h[1-6])\b[^>]*>(.*?)</\1>", content[:4000], re.S | re.I)
                    if m2 and norm_ws(_html.unescape(re.sub(r"<[^>]+>", "", m2.group(2)))) == title:
                        content = content[:m2.start()] + content[m2.end():]
            if title:
                out.append(f'<h{n} class="h2e-title{lvcls}">{esc(title)}</h{n}>')
            if notes and 'href="#' not in content:
                paras, nh = _j_link_notes([content], notes, ci, True, st)
                out.append(paras[0])
                out.extend(nh)
            elif content:
                out.append(content)
            continue
        if lines and title:
            first = _ln_text(lines[0])
            if _dedup_key(first) == _dedup_key(title):
                lines = lines[1:]
            elif not lines[0].startswith(RAW) and len(first) <= 40 and norm_ws(first).startswith(title) \
                    and _is_chap_line(first):
                title, lines = norm_ws(first), lines[1:]
        if title:
            lines = [ln for k, ln in enumerate(lines)
                     if not (k > 0 and norm_ws(_ln_text(ln)) == title and len(_ln_text(ln)) <= 40)]
        lines, extra = _j_inline_notes(lines)
        notes = notes + extra
        lines = _j_dedupe(lines, st)
        if title:
            out.append(f'<h{n} class="h2e-title{lvcls}">{esc(title)}</h{n}>')
        mls = [_sub_parts(ln)[0] for ln in lines if ln.startswith(_SUB) and _sub_parts(ln)[1] == "m"]
        mlo = min([x for x in mls if x] or [1])
        paras, nh = _j_link_notes([_ln_render(ln, n, mlo) for ln in lines], notes, ci, True, st)
        out.extend(paras)
        out.extend(nh)
    info["chapters"] = sum(1 for p in prep if p[1])
    out.append("</body></html>")
    return "\n".join(out)


# ----------------------------------------------------------------------------- EPUB 源文件（重新导入编辑）
_XHTML_VOID = {"area", "base", "br", "col", "embed", "hr", "img", "input", "link", "meta", "param", "source", "track",
               "wbr", "image", "use", "path", "rect", "circle", "line", "polygon", "polyline", "ellipse", "stop"}
_SELF_CLOSE_RE = re.compile(r"<([A-Za-z][\w:.\-]*)((?:\s[^<>]*?)?)\s*/>")
_E_LEAF = {"p", "div", "center", "li", "dt", "dd", "blockquote", "figcaption", "td", "th", "caption"} | HEADINGS
PROJECT_ENTRY = "META-INF/html2epub.json"      # 本程序生成的 EPUB 里附带的书籍信息 / 输出设置（重新导入时恢复）
_UUID_RE = re.compile(r"[0-9a-fA-F]{8}-[0-9a-fA-F]{4}-[0-9a-fA-F]{4}-[0-9a-fA-F]{4}-[0-9a-fA-F]{12}")


def _xhtml_fix(text):
    """XHTML 里自闭合的非空标签（<a id="x"/>、<div/>）按 HTML 解析会把后面的内容吞进去：先展开成成对标签"""
    def f(m):
        name = m.group(1)
        if name.lower().split(":")[-1] in _XHTML_VOID:
            return m.group(0)
        return f"<{name}{m.group(2)}></{name}>"
    return _SELF_CLOSE_RE.sub(f, text)


def _zpath(base_dir, href):
    """包内相对链接 → 包内路径（posix，不含 #）；越出包外返回 None"""
    p = urllib.parse.unquote(urllib.parse.urlsplit(href or "").path)
    if not p:
        return None
    p = posixpath.normpath(posixpath.join(base_dir, p)).lstrip("/")
    return None if p == ".." or p.startswith("../") else p


def _epub_package(z):
    """读取 container.xml + OPF：书籍信息、manifest、spine、目录文件、封面图"""
    cont = ET.fromstring(z.read("META-INF/container.xml"))
    rf = cont.find(".//{*}rootfile")
    opf_path = (rf.get("full-path") or "").lstrip("/")
    opf_dir = posixpath.dirname(opf_path)
    opf = ET.fromstring(z.read(opf_path))
    md = opf.find("{*}metadata")
    mdl = list(md.iter()) if md is not None else []

    def dc(tag):
        return [e for e in mdl if e.tag.endswith("}" + tag) or e.tag == tag]

    def txt(e):
        return norm_ws("".join(e.itertext()))

    roles = {}
    for e in mdl:
        if e.tag.endswith("}meta") and e.get("property") == "role" and (e.get("refines") or "").startswith("#"):
            roles[e.get("refines")[1:]] = txt(e)
    authors, others = [], []
    for e in dc("creator"):
        role = roles.get(e.get("id") or "") or next((v for k, v in e.attrib.items() if k.endswith("role")), "")
        (authors if role in ("", "aut") else others).append(txt(e))
    meta = {"title": next((txt(e) for e in dc("title") if txt(e)), ""),
            "author": "、".join(a for a in authors if a) or (others[0] if others else ""),
            "language": next((txt(e) for e in dc("language") if txt(e)), ""),
            "publisher": next((txt(e) for e in dc("publisher") if txt(e)), ""),
            "description": "", "tags": [txt(e) for e in dc("subject") if txt(e)], "uuid": ""}
    desc = next((txt(e) for e in dc("description") if txt(e)), "")
    if desc and "<" in desc:                     # 简介里常带 HTML 标签
        desc = norm_ws(BeautifulSoup(desc, "html.parser").get_text(" "))
    meta["description"] = desc
    uid = opf.get("unique-identifier")
    ids = dc("identifier")
    ide = next((e for e in ids if uid and e.get("id") == uid), None) or (ids[0] if ids else None)
    if ide is not None:
        m = _UUID_RE.search(txt(ide))
        if m:
            meta["uuid"] = m.group(0).lower()
    manifest = {}
    for it in opf.findall(".//{*}manifest/{*}item"):
        manifest[it.get("id")] = (_zpath(opf_dir, it.get("href") or ""), (it.get("media-type") or "").lower(),
                                  (it.get("properties") or "").split())
    cover_id = next((e.get("content") for e in mdl if e.tag.endswith("}meta") and e.get("name") == "cover"), None)
    cover = manifest[cover_id][0] if cover_id in manifest and manifest[cover_id][1].startswith("image/") else None
    if cover is None:
        cover = next((p for p, mt, pr in manifest.values() if "cover-image" in pr), None)
    generator = " ".join(e.get("content") or "" for e in mdl if e.tag.endswith("}meta") and e.get("name") == "generator")
    sp = opf.find("{*}spine")
    spine = []
    if sp is not None:
        for r in sp.findall("{*}itemref"):
            v = manifest.get(r.get("idref"))
            if v and v[0] and v[1] in ("application/xhtml+xml", "text/html", "application/x-dtbook+xml", ""):
                spine.append((v[0], (r.get("linear") or "yes") != "no"))
    guide = {}
    for r in opf.findall(".//{*}guide/{*}reference"):
        p = _zpath(opf_dir, r.get("href") or "")
        if p:
            guide.setdefault((r.get("type") or "").lower(), p)
    nav = next((p for p, mt, pr in manifest.values() if "nav" in pr), None)
    ncx_id = sp.get("toc") if sp is not None else None
    ncx = manifest[ncx_id][0] if ncx_id in manifest else \
        next((p for p, mt, pr in manifest.values() if mt == "application/x-dtbncx+xml"), None)
    names = set(z.namelist())
    own = PROJECT_ENTRY in names or "html2epub" in generator.lower()
    return {"opf": opf_path, "meta": meta, "manifest": manifest, "spine": spine, "guide": guide, "nav": nav,
            "ncx": ncx, "cover": cover if cover in names else None, "own": own}


def _epub_toc(z, pkg):
    """EPUB 自带目录 → [dict(title, path, frag, level, link)]：优先 EPUB3 nav，没有再读 EPUB2 toc.ncx"""
    names = set(z.namelist())
    toc = []
    nav = pkg["nav"]
    if nav and nav in names:
        soup = BeautifulSoup(_xhtml_fix(decode_bytes(z.read(nav))[0]), "html.parser")
        navs = soup.find_all("nav")
        el = next((n for n in navs if "toc" in str(n.get("epub:type") or n.get("role") or "").replace("doc-", "").split()),
                  None) or (navs[0] if navs else None)
        ol = el.find(["ol", "ul"]) if el is not None else None
        base = posixpath.dirname(nav)

        def walk(ol, lv):
            for li in ol.find_all("li", recursive=False):
                a = next((c for c in li.children if isinstance(c, Tag) and c.name == "a"), None)
                if a is None:
                    a = next((c for c in li.children if isinstance(c, Tag) and c.name not in ("ol", "ul")), None)
                    a = a.find("a") if a is not None and a.name != "a" and a.find("a") is not None else a
                sub = li.find(["ol", "ul"], recursive=False)
                if a is not None:
                    href = (a.get("href") or "").strip() if a.name == "a" else ""
                    toc.append({"title": norm_ws(a.get_text(" ")), "path": _zpath(base, href) if href else None,
                                "frag": urllib.parse.unquote(urllib.parse.urlsplit(href).fragment) if href else "",
                                "level": lv, "link": bool(href)})
                if sub is not None:
                    walk(sub, lv + 1)

        if ol is not None:
            walk(ol, 1)
    if not toc and pkg["ncx"] and pkg["ncx"] in names:
        root = ET.fromstring(z.read(pkg["ncx"]))
        base = posixpath.dirname(pkg["ncx"])

        def walk_np(parent, lv):
            for np_ in parent.findall("{*}navPoint"):
                lab = np_.find("{*}navLabel/{*}text")
                c = np_.find("{*}content")
                src = (c.get("src") or "").strip() if c is not None else ""
                toc.append({"title": norm_ws("".join(lab.itertext()) if lab is not None else ""),
                            "path": _zpath(base, src) if src else None,
                            "frag": urllib.parse.unquote(urllib.parse.urlsplit(src).fragment), "level": lv,
                            "link": bool(src)})
                walk_np(np_, lv + 1)

        nm = root.find("{*}navMap")
        if nm is not None:
            walk_np(nm, 1)
    # 没有链接的分组标题（如只写了「第一卷」的 <span>）：指向它下面第一个有链接的条目
    for k, e in enumerate(toc):
        if not e["path"]:
            nxt = next((x for x in toc[k + 1:] if x["path"]), None)
            if nxt is not None:
                e["path"], e["frag"] = nxt["path"], nxt["frag"]
    return [e for e in toc if e["path"] and e["title"]]


def _epub_cache_dir(raw):
    d = os.path.join(tempfile.gettempdir(), "html2epub_epub", hashlib.sha1(raw).hexdigest()[:16])
    os.makedirs(d, exist_ok=True)
    return d


def _epub_extract(z, zp, cache_dir):
    """把包内的一个资源（图片）解到缓存目录，返回 file:// 地址（之后按普通本地图片处理）"""
    dest = os.path.join(cache_dir, *[x for x in zp.split("/") if x not in ("", ".", "..")])
    if not os.path.isfile(dest):
        os.makedirs(os.path.dirname(dest), exist_ok=True)
        tmp = dest + ".part"
        with open(tmp, "wb") as fh:
            fh.write(z.read(zp))
        os.replace(tmp, dest)
    return pathlib.Path(dest).as_uri()


def _e_text(el):
    return norm_ws(el.get_text(" ")) if isinstance(el, Tag) else norm_ws(str(el))


def _e_near(a, b):
    ka, kb = _dedup_key(a), _dedup_key(b)
    return bool(ka and kb and (ka == kb or ka.startswith(kb) or kb.startswith(ka)))


def _e_is_leaf(t):
    return isinstance(t, Tag) and t.name in _E_LEAF and not has_block_desc(t)


def _e_leaves(start, inclusive, limit=6):
    """从 start 开始按正文顺序取前几个有内容的叶子块（文字段落 / 标题 / 图片段落）"""
    out = []
    it = ([start] if inclusive else []) + list(start.find_all_next(True, limit=400) if not inclusive
                                                else start.find_all(True, limit=400))
    for t in it:
        if _e_is_leaf(t) and (_e_text(t) or t.find("img") is not None) \
                and not any(t in o.parents for o in out if isinstance(o, Tag)):
            out.append(t)
            if len(out) >= limit:
                break
    return out


def _epub_target(el, title):
    """目录项指向的元素 → (目标元素, 动作)：mark 直接标记 / convert 改成标题 / before 在其前插入 / start 插到容器开头"""
    h = el if el.name in HEADINGS else el.find_parent(list(HEADINGS))
    if h is not None:
        return h, "mark"
    txt = _e_text(el)
    if _e_is_leaf(el) and txt:
        return (el, "convert") if len(txt) <= 60 or (_e_near(txt, title) and len(txt) <= 100) else (el, "before")
    blk = el if el.name in BLOCK_TAGS else el.find_parent(lambda t: t.name in BLOCK_TAGS)
    container = has_block_desc(el) or el.name == "body"
    if not container and txt and blk is not None and blk.name not in ("body", "html"):
        bt = _e_text(blk)
        if _e_is_leaf(blk) and len(bt) <= 60 and _e_near(bt, title):
            return blk, "convert"
        return blk, "before"
    leaves = _e_leaves(el, inclusive=container)
    for t in leaves:
        tt = _e_text(t)
        if t.name in HEADINGS:
            return t, "mark"
        if not tt:
            continue                                   # 图片段落（章首插图）：看下一段
        if len(tt) <= 60 and _e_near(tt, title):
            return t, "convert"
        break
    if container:
        return el, "start"
    ref = blk if blk is not None and blk.name not in ("body", "html") else el
    return ref, "before"


def _epub_skip_reason(p, soup, k, pkg, spine_set):
    body = soup.body or soup
    cls = body.get("class") or []
    cls = cls if isinstance(cls, list) else str(cls).split()
    if p == pkg["nav"]:
        return "目录页"
    txt = _e_text(body)
    imgs = len(body.find_all("img")) + len(body.find_all("image"))
    if "cover" in cls or body.find(class_="cover-page") is not None or \
            ((k == 0 or pkg["guide"].get("cover") == p) and len(txt) <= 10 and imgs == 1):
        return "封面页"
    if body.find(class_="toc-page") is not None:
        return "目录页"
    links = [a for a in body.find_all("a", href=True)
             if _zpath(posixpath.dirname(p), a["href"]) in spine_set - {p}]
    if len(links) >= 3 and sum(len(_e_text(a)) for a in links) >= 0.6 * max(1, len(txt)):
        return "目录页"
    return None


def epub_to_html(raw, info=None):
    """把 EPUB 转换成一份 HTML（与 json_to_html 相同的约定）：
    · 按阅读顺序拼接各分段的正文；封面页、目录页不导入（封面图作为建议封面）；
    · EPUB 自带目录（nav / toc.ncx）指向的标题加 h2e-title / h2e-lvN 标记 → 目录和级别与原书一致；
      目录指向的位置没有标题元素时，短段落改成标题，否则在该处插入标题；
    · 分段之间、正文与注释之间的链接改成文内锚点；图片解到缓存目录按本地图片处理；
    · 书名 / 作者 / 简介写进 <meta>，原书 CSS 里的粗体、居中等转换为正文标记（本程序生成的 EPUB 除外）。
    info: 可选 dict，返回 toc（目录项数）、chapters（标出的标题数）、inserted、skipped、cover、own、parts"""
    info = {} if info is None else info
    import warnings
    try:
        from bs4 import XMLParsedAsHTMLWarning
        warnings.filterwarnings("ignore", category=XMLParsedAsHTMLWarning)
    except ImportError:
        pass
    z = zipfile.ZipFile(io.BytesIO(raw))
    names = set(z.namelist())
    pkg = _epub_package(z)
    meta, own = pkg["meta"], pkg["own"]
    info["own"] = own
    cache_dir = _epub_cache_dir(raw)
    spine = [p for p, _lin in pkg["spine"] if p in names]
    spine_set = set(spine)
    docs, skipped = [], []
    for k, p in enumerate(spine):
        soup = BeautifulSoup(_xhtml_fix(decode_bytes(z.read(p))[0]), PARSER)
        why = _epub_skip_reason(p, soup, k, pkg, spine_set)
        if why:
            skipped.append((p, why))
            if why == "封面页" and not pkg["cover"]:
                im = (soup.body or soup).find(["img", "image"])
                src = (im.get("src") or im.get("xlink:href") or im.get("href") or "") if im is not None else ""
                cp = _zpath(posixpath.dirname(p), src) if src else None
                if cp in names:
                    pkg["cover"] = cp
            continue
        docs.append([p, soup])
    info["skipped"] = skipped
    info["parts"] = len(docs)
    if pkg["cover"]:
        info["cover"] = _epub_extract(z, pkg["cover"], cache_dir)

    # 原书 CSS（粗体 / 斜体 / 居中等转换为正文标记；本程序生成的 EPUB 已经是标记了，不再读）
    css, seen_css = [], set()
    if not own:
        for p, soup in docs:
            for ln in soup.find_all("link"):
                rel = ln.get("rel") or []
                rel = rel if isinstance(rel, list) else str(rel).split()
                cp = _zpath(posixpath.dirname(p), ln.get("href") or "")
                if "stylesheet" in [x.lower() for x in rel] and cp in names and cp not in seen_css:
                    seen_css.add(cp)
                    css.append(decode_bytes(z.read(cp))[0])
            for st in soup.find_all("style"):
                t = st.get_text()
                if t not in seen_css:
                    seen_css.add(t)
                    css.append(t)

    # 第一遍：各分段的 id 去重（不同分段里同名的 id 加分段前缀）
    seen, idmaps = set(), {}
    for k, (p, soup) in enumerate(docs):
        body = soup.body or soup
        m = {}
        for t in body.find_all(True):
            old = t.get("id") or (t.get("name") if t.name == "a" else None)
            if not old:
                continue
            old = old if isinstance(old, str) else " ".join(old)
            new = old if old not in seen else unique_id(f"s{k}-{old}", seen)
            seen.add(new)
            m.setdefault(old, new)
            t["id"] = new
            if t.name == "a" and t.get("name") is not None:
                del t["name"]
        idmaps[p] = m
    soups = {p: soup for p, soup in docs}

    def top_id(p):
        body = soups[p].body or soups[p]
        first = next((c for c in body.children if isinstance(c, Tag)), None)
        if first is None:
            return None
        if not first.get("id"):
            first["id"] = unique_id(f"s{spine.index(p)}-top", seen)
            idmaps[p][""] = first["id"]
        return first["id"]

    # 第二遍：链接、图片
    for p, soup in docs:
        body = soup.body or soup
        base = posixpath.dirname(p)
        for a in body.find_all("a", href=True):
            href = (a["href"] if isinstance(a["href"], str) else " ".join(a["href"])).strip()
            low = href.lower()
            if re.match(r"^[a-z][a-z0-9+.\-]*:", low):
                continue                                         # 外部链接（http / mailto …）
            frag = urllib.parse.unquote(urllib.parse.urlsplit(href).fragment)
            tp = p if href.startswith("#") else _zpath(base, href)
            if tp in idmaps:
                nid = idmaps[tp].get(frag) if frag else top_id(tp)
                if nid:
                    a["href"] = "#" + nid
                    continue
            del a["href"]                                        # 指向封面 / 目录页 / 包外：去掉链接，保留文字
        for svg in body.find_all("svg"):
            im = svg.find("image")
            src = (im.get("xlink:href") or im.get("href") or "") if im is not None else ""
            if src:
                svg.replace_with(new_tag("img", src=src, alt=""))
        for img in body.find_all("img"):
            src = (img.get("src") or "").strip()
            if not src or re.match(r"^(?:data|https?):", src, re.I):
                continue
            zp = _zpath(base, src)
            if zp in names:
                img["src"] = _epub_extract(z, zp, cache_dir)

    # 目录：找到每个目录项指向的标题
    toc = _epub_toc(z, pkg)
    info["toc"] = len(toc)
    plan, groups, gone = [], {}, 0
    for e in toc:
        if e["path"] not in soups:
            gone += 1
            continue
        soup = soups[e["path"]]
        body = soup.body or soup
        el = None
        if e["frag"]:
            nid = idmaps[e["path"]].get(e["frag"])
            el = body.find(id=nid) if nid else None
        tgt, act = _epub_target(el if el is not None else body, e["title"])
        rec = [e, tgt, act]
        plan.append(rec)
        if act in ("mark", "convert"):
            groups.setdefault(id(tgt), []).append(rec)
    for recs in groups.values():
        if len(recs) < 2:
            continue
        txt = _e_text(recs[0][1])
        win = next((r for r in recs if r[0]["link"] and _dedup_key(r[0]["title"]) == _dedup_key(txt)), None) \
            or next((r for r in recs if r[0]["link"] and _e_near(r[0]["title"], txt)), None) \
            or next((r for r in reversed(recs) if r[0]["link"]), recs[-1])
        wi = recs.index(win)
        for j, r in enumerate(recs):
            if r is win:
                continue
            if _dedup_key(r[0]["title"]) == _dedup_key(win[0]["title"]):
                r[2] = "drop"                                    # 目录里重复的条目
            else:
                r[2] = "before" if j < wi else "after"
    inserted = marked = 0
    after_ref = {}
    for e, tgt, act in plan:
        lv = max(1, min(6, int(e["level"])))
        title = e["title"]
        if act == "drop":
            continue
        if act in ("mark", "convert"):
            if act == "convert":
                tgt.name = f"h{lv}"
            t0 = _e_text(tgt)
            add_class(tgt, "h2e-title")
            add_class(tgt, f"h2e-lv{lv}")
            if _dedup_key(t0) != _dedup_key(title):
                tgt["title"] = title
                add_class(tgt, "h2e-tt")
            marked += 1
            continue
        h = new_tag(f"h{lv}", class_=f"h2e-title h2e-lv{lv}")
        h.string = title
        if act == "before":
            tgt.insert_before(h)
        elif act == "after":
            ref = after_ref.get(id(tgt), tgt)
            ref.insert_after(h)
            after_ref[id(tgt)] = h
        else:                                                    # start：容器开头
            first = next(iter(tgt.contents), None)
            if first is None:
                tgt.append(h)
            else:
                first.insert_before(h)
        inserted += 1
    info["chapters"] = marked + inserted
    info["inserted"] = inserted
    info["toc_gone"] = gone

    out = ['<!DOCTYPE html><html><head><meta charset="utf-8"/><meta name="h2e-source" content="epub"/>']
    if meta.get("title"):
        out.append(f"<title>{esc(meta['title'])}</title>")
        out.append(f'<meta name="og:novel:book_name" content="{esc(meta["title"])}"/>')
    if meta.get("author"):
        out.append(f'<meta name="og:novel:author" content="{esc(meta["author"])}"/>')
    if meta.get("description"):
        out.append(f'<meta name="description" content="{esc(meta["description"][:500])}"/>')
    for c in css:
        out.append("<style>" + c.replace("</", "<\\/") + "</style>")
    out.append("</head><body>")
    referenced = {a["href"][1:] for _p, soup in docs for a in (soup.body or soup).find_all("a", href=True)
                  if str(a["href"]).startswith("#")}
    for p, soup in docs:
        body = soup.body or soup
        if own:   # 本程序上次输出时留下的文件起点标记 / 分隔线：不是正文
            for t in body.find_all(["div", "hr"], class_=["file-start", "file-sep"]):
                if t.get("id") not in referenced and not _e_text(t):
                    t.decompose()
                elif t.get("id") and re.fullmatch(r"f\d+-start", t["id"]):
                    old_id = t["id"]                              # 有链接指向的文件起点：换成稳定的 id
                    t["id"] = unique_id("s-" + old_id.replace("-start", "-top"), seen)
                    for _p2, s2 in docs:
                        for a in (s2.body or s2).find_all("a", href="#" + old_id):
                            a["href"] = "#" + t["id"]
                    t["class"] = [c for c in (t.get("class") or []) if c != "file-start"] or ["h2e-anchor"]
        out.append("".join(str(c) for c in body.contents))
    out.append("</body></html>")
    return "\n".join(out)


def epub_book_info(path):
    """读取 EPUB 的书籍信息，供界面在导入时填好：
    → dict(meta=dict(title, author, language, publisher, description, tags, uuid),
           cover=(bytes, ext, mime) 或 None, project=本程序附带的设置 dict 或 None, own=是否本程序生成, toc=目录项数)"""
    with zipfile.ZipFile(path) as z:
        pkg = _epub_package(z)
        names = set(z.namelist())
        cover = None
        cp = pkg["cover"]
        if not cp:      # 没声明封面图：看第一页是不是只有一张图的封面页
            for k, (p, _lin) in enumerate(pkg["spine"][:2]):
                if p not in names:
                    continue
                soup = BeautifulSoup(_xhtml_fix(decode_bytes(z.read(p))[0]), PARSER)
                if _epub_skip_reason(p, soup, k, pkg, {x for x, _l in pkg["spine"]}) == "封面页":
                    im = (soup.body or soup).find(["img", "image"])
                    src = (im.get("src") or im.get("xlink:href") or im.get("href") or "") if im is not None else ""
                    cp = _zpath(posixpath.dirname(p), src) if src else None
                    break
        if cp and cp in names:
            try:
                cover = normalize_image(z.read(cp))
            except Exception:  # noqa
                cover = None
        project = None
        if PROJECT_ENTRY in names:
            try:
                project = json.loads(z.read(PROJECT_ENTRY).decode("utf-8"))
            except Exception:  # noqa
                project = None
        ntoc = len(_epub_toc(z, pkg))
    return {"meta": pkg["meta"], "cover": cover, "project": project if isinstance(project, dict) else None,
            "own": pkg["own"], "toc": ntoc}



def scan_signature(files, opts):
    d = asdict(opts)
    return json.dumps([list(files), {k: d[k] for k in SCAN_FIELDS}], ensure_ascii=False, sort_keys=True)


@dataclass
class Candidate:
    key: str            # 稳定标识：源文件路径::序号
    anchor: str         # 正文中的 id
    text: str           # 原始标题文字
    title: str          # 建议标题（去掉分页标记等）
    tag: str            # 原标签名
    source: str         # "H2" / "正则"
    file_index: int
    file_name: str
    level: int = 1
    checked: bool = True
    note: str = ""
    snippet: str = ""
    hint: bool = False  # 疑似标题（建议项，默认不勾选）
    fixed_level: int = 0  # JSON 里写明的目录级别（不再按标签推算）
    pageish: bool = False  # 单独的数字夹在句子中间（多半是页码）
    imgtitle: bool = False  # 标题只有图片、没有文字（目录里先用占位名）
    hidden: bool = False    # 网页上隐藏的标题（display:none 等）


@dataclass
class FileMeta:
    title: str = ""
    metas: dict = field(default_factory=dict)
    h1: str = ""
    head_text: str = ""
    lines: list = field(default_factory=list)          # 正文开头的若干行（找书名页、作者行）
    headings: list = field(default_factory=list)       # 正文开头的 h1~h3
    title_hints: list = field(default_factory=list)    # class/id 像“书名”的元素文字
    author_hints: list = field(default_factory=list)   # class/id/itemprop 像“作者”的元素文字


@dataclass
class ProcessResult:
    file_blocks: list = field(default_factory=list)
    candidates: list = field(default_factory=list)
    images: dict = field(default_factory=dict)
    metas: list = field(default_factory=list)
    encodings: list = field(default_factory=list)
    first_image: tuple | None = None
    missing_images: int = 0
    elements: dict = field(default_factory=dict)
    toc_locked: bool = False   # 选了「沿用原书目录」且每个源文件都是带目录的 EPUB：目录照原书，不可编辑


@dataclass
class ScanResult:
    files: list
    candidates: list
    metas: list
    titles: list
    authors: list
    first_image: tuple | None
    encodings: list
    toc_locked: bool = False


# ----------------------------------------------------------------------------- 小工具
def natural_key(s):
    return [int(t) if t.isdigit() else t.lower() for t in re.split(r"(\d+)", s)]


_CN_DIGIT = {"零": 0, "〇": 0, "一": 1, "二": 2, "两": 2, "三": 3, "四": 4, "五": 5, "六": 6, "七": 7, "八": 8, "九": 9}
_CN_UNIT = {"十": 10, "百": 100, "千": 1000}
_SORT_NUM_RE = re.compile(r"(\d+|[零〇一二两三四五六七八九十百千万亿]+)")


_CN_VARIANT = str.maketrans({"壹": "一", "贰": "二", "貳": "二", "弐": "二", "叁": "三", "參": "三", "参": "三",
                             "肆": "四", "伍": "五", "陆": "六", "陸": "六", "柒": "七", "捌": "八", "玖": "九",
                             "拾": "十", "佰": "百", "仟": "千", "萬": "万", "億": "亿", "兩": "两", "壱": "一",
                             "０": "0", "１": "1", "２": "2", "３": "3", "４": "4", "５": "5", "６": "6", "７": "7",
                             "８": "8", "９": "9"})


def cn_to_int(s):
    """中文数字 → 整数：十二 → 12，一百零五 → 105，二〇二三 → 2023（逐位写法）"""
    if not s:
        return 0
    s = str(s).translate(_CN_VARIANT)
    if s.isdigit():
        return int(s)
    s = s.replace("廿", "二十").replace("卅", "三十").replace("卌", "四十")
    if all(ch in _CN_DIGIT for ch in s):
        return int("".join(str(_CN_DIGIT[ch]) for ch in s))
    total, wan, section, num = 0, 0, 0, 0
    for ch in s:
        if ch in _CN_DIGIT:
            num = _CN_DIGIT[ch]
        elif ch in _CN_UNIT:
            section += (num or 1) * _CN_UNIT[ch]
            num = 0
        elif ch == "万":
            wan += (section + num or 1) * 10_000
            section = num = 0
        elif ch == "亿":
            total += (wan + section + num or 1) * 100_000_000
            wan = section = num = 0
    return total + wan + section + num


def _num_tokens(s):
    """拆成 [文字, 数字, 文字, 数字, …, 文字]（偶数位一定是 str、奇数位一定是 int，可安全比较）"""
    parts = _SORT_NUM_RE.split((s or "").casefold())
    out = []
    for k, p in enumerate(parts):
        if k % 2:
            try:
                out.append(int(p))
            except ValueError:
                out.append(cn_to_int(p))
        else:
            out.append(p)
    return out


def file_sort_key(path):
    """源文件「按数字」排序：先按所在文件夹，再按文件名中的数字（2 在 10 之前；支持全角数字和「第十二章」等中文数字）"""
    p = str(path or "")
    d, name = os.path.split(p)
    stem, ext = os.path.splitext(name)
    return _num_tokens(d), _num_tokens(stem), ext.casefold(), p


def align_index(a, b):
    """
    两个序列（如编辑前后的行）的近似对应关系，返回 (a2b, b2a)：a2b[i] = a 第 i 项对应的 b 序号，反之亦然。
    相同的部分一一对应；改动 / 增删的部分就近对应。任一序列为空时对应为 []。
    """
    import difflib
    na, nb = len(a), len(b)
    if not na or not nb:
        return [0] * na if nb else [], [0] * nb if na else []
    if list(a) == list(b):
        return list(range(na)), list(range(nb))
    a2b, b2a = [0] * na, [0] * nb
    sm = difflib.SequenceMatcher(None, list(a), list(b), autojunk=False)
    for tag, i1, i2, j1, j2 in sm.get_opcodes():
        if tag == "equal":
            for t in range(i2 - i1):
                a2b[i1 + t] = j1 + t
                b2a[j1 + t] = i1 + t
            continue
        for i in range(i1, i2):
            a2b[i] = min(j1 + (i - i1), j2 - 1) if j2 > j1 else min(j1, nb - 1)
        for j in range(j1, j2):
            b2a[j] = min(i1 + (j - j1), i2 - 1) if i2 > i1 else max(0, min(i1 - 1, na - 1))
    return a2b, b2a


def norm_ws(s):
    return _WS.sub(" ", s or "").strip()


def esc(s):
    return _html.escape(str(s), quote=True)


def safe_filename(s, maxlen=80):
    s = re.sub(r'[\\/:*?"<>|\r\n\t]+', "_", s or "").strip(" .")
    return s[:maxlen] or "未命名"


def compile_regex(pattern, flags=0):
    try:
        return re.compile(pattern, flags)
    except re.error:
        return None


def new_tag(name, **attrs):
    t = _FACTORY.new_tag(name)
    for k, v in attrs.items():
        t[k.rstrip("_")] = v
    return t


def add_class(t, cls):
    c = t.get("class") or []
    if isinstance(c, str):
        c = c.split()
    if cls not in c:
        c = list(c) + [cls]
    t["class"] = c


def _alive(t):
    # 直接读节点自身的标记：bs4 的 decomposed 属性在节点没有 _decomposed 时会退回成“找名为 _decomposed 的子标签”，很慢
    d = getattr(t, "__dict__", None)
    return not (d and d.get("_decomposed"))


def _norm_path(p):
    return os.path.normcase(os.path.abspath(p))


def el_text(el):
    """取元素文字：<br> 视作空格，内联标签不额外加空格。"""
    kids = el.contents
    if el.name not in ("rt", "rp") and (el.parent is None or el.parent.name not in ("rt", "rp")) \
            and all(type(k) is NavigableString for k in kids):
        return norm_ws("".join(kids))              # 快速通道：只有文字、没有子标签（绝大多数正文段落）
    parts = []
    for d in el.descendants:
        if isinstance(d, NavigableString):
            if isinstance(d, (Comment, Doctype, Declaration, ProcessingInstruction, CData)):
                continue
            if d.parent is not None and (d.parent.name in ("rt", "rp") or
                                         (d.parent.parent is not None and d.parent.parent.name in ("rt", "rp"))):
                continue                                  # ruby 注音（假名 / 拼音）不算标题文字
            parts.append(str(d))
        elif d.name == "br":
            parts.append(" ")
    return norm_ws("".join(parts))


IMG_TITLE = "（图片标题）"


_TITLE_MARK_TXT = re.compile(r"^\s*(?:[\[［〔(（【]?\s*(?:\d{1,3}|[*※†‡]\d{0,2}|注\s*\d{0,3})\s*[\]］〕)）】]?|"
                             r"[\u2460-\u2473\u3251-\u325f\u32b1-\u32bf])\s*$")
_TITLE_SEP_START = tuple("：:·-—–、，,.．)）]】」』 \u3000")


def _is_title_mark(d):
    """标题里的注释角标：<sup>1</sup>、<a class="noteref">[2]</a>、上标里的链接"""
    if d.name not in ("sup", "a", "span"):
        return False
    if not _TITLE_MARK_TXT.match(d.get_text() or ""):
        return False
    if d.name == "sup" or d.find_parent("sup") is not None:
        return True
    keys = _attr_keys(d) + " " + str(d.get("epub:type") or "") + " " + str(d.get("role") or "")
    return bool(_NOTEREF_RE.search(keys)) or (d.name == "a" and str(d.get("href") or "").startswith("#"))


def _title_piece(node, skip):
    if isinstance(node, NavigableString):
        if isinstance(node, (Comment, Doctype, Declaration, ProcessingInstruction, CData)):
            return ""
        return str(node)
    if id(node) in skip or node.name in ("rt", "rp", "script", "style"):
        return ""
    if node.name == "br":
        return " "
    return "".join(_title_piece(k, skip) for k in node.children)


def title_text(el):
    """标题文字（el_text 的标题版）：去掉注释角标；<span>第一章</span><span>风起</span> 这种拼接处补一个空格"""
    if not any(isinstance(k, Tag) for k in el.contents):
        return el_text(el)                         # 快速通道：没有子标签
    marks = [d for d in el.find_all(["sup", "a", "span"]) if _is_title_mark(d)]
    elems = [k for k in el.children if isinstance(k, Tag)]
    if not marks and len(elems) < 1:
        return el_text(el)
    skip = {id(d) for d in marks}
    out = ""
    for k in el.children:
        piece = _title_piece(k, skip)
        if not piece:
            continue
        a, b = out.strip(), piece.lstrip()
        if (a and b and out == out.rstrip() and piece == b and not b.startswith(_TITLE_SEP_START)
                and not b[0].isdigit() and not re.match(r"[章节節回话話卷巻集部篇幕]", b)
                and _CHAP_TOKEN_RE.fullmatch(a)):
            out += " "
        out += piece
    return norm_ws(out)


def heading_text(el):
    """标题文字；标题是图片时用图片的 alt / title。返回 (文字, 是否只有图片没有文字)"""
    t = title_text(el)
    if t:
        return t, False
    for d in ([el] if el.name == "img" else []) + el.find_all("img"):
        a = norm_ws(d.get("alt") or d.get("title") or "")
        if a:
            return a, False
    a = norm_ws(el.get("title") or "")
    if a:
        return a, False
    if has_img(el):
        return IMG_TITLE, True
    return "", False


def _keep_heading_svg(root):
    """标题里的内嵌 SVG 会在清理时整块删掉：先换成其中的文字（或其中引用的图片），免得标题变空、漏识别"""
    for sv in root.find_all("svg"):
        if not _alive(sv) or sv.find_parent(list(HEADINGS)) is None:
            continue
        txt = norm_ws(" ".join(x.get_text(" ") for x in sv.find_all(["text", "title"])) or sv.get("aria-label") or "")
        if txt:
            sv.replace_with(txt)
            continue
        im = sv.find("image")
        href = (im.get("href") or im.get("xlink:href")) if im is not None else None
        if href:
            sv.replace_with(_FACTORY.new_tag("img", src=href))


def has_block_desc(el):
    for d in el.descendants:
        if isinstance(d, Tag) and d.name in BLOCK_TAGS:
            return True
    return False


def has_img(el):
    if el.name == "img":
        return True
    for d in el.descendants:
        if isinstance(d, Tag) and d.name == "img":
            return True
    return False


def sanitize_id(s):
    s = re.sub(r"[^A-Za-z0-9_\-.]", "_", s or "")
    return s or "x"


def unique_id(base, used):
    if base not in used:
        used.add(base)
        return base
    k = 2
    while f"{base}-{k}" in used:
        k += 1
    nid = f"{base}-{k}"
    used.add(nid)
    return nid


# ----------------------------------------------------------------------------- 编码
_META_CHARSET = re.compile(rb"""<meta[^>]+charset\s*=\s*["']?\s*([A-Za-z0-9_\-]+)""", re.I)
_ENC_ALIAS = {"gb2312": "gb18030", "gbk": "gb18030", "x-gbk": "gb18030", "gb_2312-80": "gb18030",
              "big5": "big5hkscs", "utf8": "utf-8", "unicode": "utf-8"}


def decode_bytes(raw, forced=None):
    if forced:
        enc = _ENC_ALIAS.get(forced.lower(), forced)
        try:
            return raw.decode(enc, "replace"), forced
        except LookupError:
            pass
    for bom, enc in ((b"\xef\xbb\xbf", "utf-8-sig"), (b"\xff\xfe", "utf-16"), (b"\xfe\xff", "utf-16")):
        if raw.startswith(bom):
            return raw.decode(enc, "replace"), enc.replace("-sig", "")
    cands = []
    m = _META_CHARSET.search(raw[:4096])
    if m:
        declared = m.group(1).decode("ascii", "ignore").lower()
        cands.append(_ENC_ALIAS.get(declared, declared))
    cands += ["utf-8", "gb18030", "big5hkscs"]
    for enc in cands:
        try:
            return raw.decode(enc), enc
        except (UnicodeDecodeError, LookupError):
            continue
    return raw.decode("utf-8", "replace"), "utf-8(容错)"


# ----------------------------------------------------------------------------- 图片
def sniff_image(data):
    if not data:
        return None
    if data[:3] == b"\xff\xd8\xff":
        return "jpeg"
    if data[:8] == b"\x89PNG\r\n\x1a\n":
        return "png"
    if data[:6] in (b"GIF87a", b"GIF89a"):
        return "gif"
    if data[:4] == b"RIFF" and data[8:12] == b"WEBP":
        return "webp"
    if data[:2] == b"BM":
        return "bmp"
    head = data[:2048].lstrip().lower()
    if head.startswith(b"<svg") or (head.startswith(b"<?xml") and b"<svg" in head):
        return "svg"
    return "unknown"


def convert_image(data):
    """把 webp/bmp 等转换为 png/jpeg，返回 (bytes, kind) 或 None。"""
    if IMAGE_CONVERTER is not None:
        try:
            r = IMAGE_CONVERTER(data)
            if r:
                return r
        except Exception:
            pass
    try:
        from PIL import Image
        im = Image.open(io.BytesIO(data))
        buf = io.BytesIO()
        if im.mode in ("RGBA", "LA", "P"):
            im.convert("RGBA").save(buf, "PNG")
            return buf.getvalue(), "png"
        im.convert("RGB").save(buf, "JPEG", quality=92)
        return buf.getvalue(), "jpeg"
    except Exception:
        return None


def normalize_image(data):
    """返回 (bytes, ext, mime) 或 None"""
    kind = sniff_image(data)
    if kind in IMAGE_TYPES:
        ext, mime = IMAGE_TYPES[kind]
        return data, ext, mime
    conv = convert_image(data)
    if conv:
        b, k = conv
        ext, mime = IMAGE_TYPES[k]
        return b, ext, mime
    return None


def _fetch(url, timeout=15, limit=20 * 1024 * 1024):
    req = urllib.request.Request(url, headers={"User-Agent": "Mozilla/5.0 (html2epub)"})
    with urllib.request.urlopen(req, timeout=timeout) as r:
        return r.read(limit)


def load_image(src, base_dir, allow_remote, ctx):
    key = (base_dir, src)
    cache = ctx["img_cache"]
    if key in cache:
        return cache[key]
    data = None
    try:
        if src.startswith("data:"):
            m = re.match(r"data:([^;,]*)((?:;[^;,]*)*?)(;base64)?,(.*)$", src, re.S)
            if m:
                payload = m.group(4)
                data = base64.b64decode(payload) if m.group(3) else urllib.parse.unquote_to_bytes(payload)
        else:
            if src.startswith("//"):
                src = "https:" + src
            u = urllib.parse.urlsplit(src)
            if u.scheme in ("http", "https"):
                if allow_remote:
                    try:
                        data = _fetch(src)
                    except Exception as e:
                        ctx["log"](f"⚠ 网络图片下载失败：{src[:80]}（{e}）")
                        data = None
                if not data and base_dir:
                    # 网络图片的本地副本（MinerU 在线版：json 里是网址，下载的结果包里 images 文件夹有同名文件）
                    bn = os.path.basename(urllib.parse.unquote(u.path))
                    for p in (os.path.join(base_dir, "images", bn), os.path.join(base_dir, bn)):
                        if bn and os.path.isfile(p):
                            with open(p, "rb") as fh:
                                data = fh.read()
                            break
            else:
                if u.scheme == "file":
                    p = urllib.request.url2pathname(u.path)
                elif len(u.scheme) == 1:  # Windows 盘符 C:\...
                    p = src
                elif u.scheme == "":
                    p = os.path.join(base_dir, urllib.parse.unquote(u.path))
                else:
                    p = None
                if p and os.path.isfile(p):
                    with open(p, "rb") as fh:
                        data = fh.read()
    except Exception as e:
        ctx["log"](f"⚠ 图片读取失败：{src[:80]}（{e}）")
        data = None
    norm = normalize_image(data) if data else None
    cache[key] = norm
    return norm


def store_image(res, norm):
    data, ext, mime = norm
    name = f"img_{hashlib.sha1(data).hexdigest()[:12]}.{ext}"
    res.images[name] = (data, mime)
    return name


# ----------------------------------------------------------------------------- 元数据
_TITLE_SEP = re.compile(r"\s*[-_|｜—–·/:：,，]+\s*|\s{2,}")
_TITLE_JUNK = re.compile(
    r"(?:最新章节(?:列表)?|全文(?:免费)?阅读|免费阅读|在线阅读|无弹窗|txt(?:全集)?下载|全集下载|全本|小说网|首发|正文)$",
    re.I,
)
_SITE_LIKE = re.compile(r"(?:阁|网|小说|书屋|书城|书院|文学|中文|读书|看书|书库|\.com|\.net|\.cn|\.org)$", re.I)
_CHAP_CUT = re.compile(rf"\s*第\s*[{CN_NUM}]+\s*[章节節回卷巻集部篇編话話]")
_STRIP_CH = " -_|｜—–·/:：,，"


def _clean_title(s):
    s = norm_ws(s).strip(_STRIP_CH)
    m = re.fullmatch(r"《(.+?)》.*", s)
    if m:
        s = m.group(1)
    s = _CHAP_CUT.split(s)[0]
    s = re.sub(rf"第\s*[{CN_NUM}]*$", "", s)
    prev = None
    while prev != s:
        prev = s
        s = _TITLE_JUNK.sub("", s).strip(_STRIP_CH)
    return s


def _clean_author(s):
    s = norm_ws(s)
    s = re.sub(r"^(?:作\s*者|by|文)\s*[:：/]?\s*", "", s, flags=re.I)
    s = re.sub(r"\s*(?:著|编著|作品)$", "", s)
    return s.strip(_STRIP_CH)


_GENERIC_TITLE_RE = re.compile(
    r"^(?:full(?:\s*text)?|fulltext|index|default|home(?:page)?|main|untitled(?:\s*document)?|document|page|"
    r"contents?|text|book|chapter|print(?:able)?|reader|read(?:ing)?|view|article|post|blank|new\s*tab|test|"
    r"temp|tmp|x?html?|web\s*page|webpage|downloads?|desktop|documents|files?|output|src|epub|html2epub|"
    r"无标题(?:文档|网页|页)?|未命名|新建(?:文本文档|文档|网页|文件夹)?|新标签页|网页|首页|主页|目录|正文|全文|"
    r"阅读|在线阅读|打印|打印版|桌面|下载|文档|我的文档|小说|电子书)"
    r"(?:[\s_\-]*[（(]?\d*[）)]?)?$", re.I)
_BAD_AUTHOR_RE = re.compile(r"^(?:admin|administrator|unknown|anonymous|none|null|author|user|guest|未知|匿名|"
                            r"作者|佚名作者|网友|本站|编辑|小编|管理员)$", re.I)
_AUTHOR_LINE_RE = re.compile(r"^\s*(?:作\s*者|著\s*者|原\s*著|作\s*家|文\s*[/／]|author|written\s+by|by)\s*[:：/／]?\s*(.+)$",
                             re.I)
_AUTHOR_SUFFIX_RE = re.compile(r"^\s*([^\s:：《》<>]{2,20})\s*[/／]?\s*(?:著|编著|撰|作品)\s*$")
_AUTHOR_CUT_RE = re.compile(r"\s*(?:[|｜,，;；、/／()（）\[\]【】]|\s{2,}|更新|字数|状态|分类|类别|类型|来源|发布|时间|"
                            r"连载|完结|最新|简介|点击|收藏|推荐)")
_BOOKNAME_LINE_RE = re.compile(r"^\s*(?:书\s*名|作品名称|作品名|书籍名称|小说名(?:称)?|title)\s*[:：]\s*《?(.+?)》?\s*$", re.I)
_TITLE_CLASS_RE = re.compile(r"book[-_]?name|book[-_]?title|novel[-_]?(?:name|title)|bookinfo[-_]?title|^bt$", re.I)
_AUTHOR_CLASS_RE = re.compile(r"author|writer|byline|zuozhe", re.I)


def _is_generic_title(v):
    s = (v or "").strip()
    if not s:
        return True
    if len(s) < 2 and not re.search(r"[\u3400-\u9fff]", s):
        return True
    if _GENERIC_TITLE_RE.match(s) or re.fullmatch(r"[\d\W_]+", s):
        return True
    if re.search(r"\.(?:x?html?|shtml|php|aspx?|jsp)$", s, re.I) or re.match(r"(?:https?://|www\.)", s, re.I):
        return True
    return False


def extract_file_meta(soup, want_text):
    fm = FileMeta()
    t = soup.find("title")
    fm.title = norm_ws(t.get_text()) if t else ""
    for m in soup.find_all("meta"):
        k = (m.get("name") or m.get("property") or m.get("itemprop") or "").strip().lower()
        v = (m.get("content") or "").strip()
        if k and v and k not in fm.metas:
            fm.metas[k] = v
    if fm.metas.get("h2e-source") == "json":       # JSON 源文件：书名 / 作者只取 JSON 字段，不拿章节标题猜书名
        return fm
    h = soup.find("h1")
    fm.h1 = el_text(h) if h else ""
    body = soup.body
    if want_text and body is not None:
        fm.head_text = body.get_text(" ", strip=True)[:3000]
        for s in body.get_text("\n").splitlines():
            s = norm_ws(s)
            if s:
                fm.lines.append(s)
                if len(fm.lines) >= 60:
                    break
        fm.headings = [el_text(x) for x in body.find_all(["h1", "h2", "h3"], limit=8) if el_text(x)]
        for el in body.find_all(True, limit=4000):
            cls = el.get("class") or []
            keys = " ".join(cls if isinstance(cls, list) else [str(cls)])
            keys += " " + str(el.get("id") or "") + " " + str(el.get("itemprop") or "")
            keys = keys.strip()
            if not keys:
                continue
            if _AUTHOR_CLASS_RE.search(keys):
                txt = norm_ws(el.get_text(" "))
                if 0 < len(txt) <= 60 and txt not in fm.author_hints:
                    fm.author_hints.append(txt)
            elif any(_TITLE_CLASS_RE.search(k) for k in keys.split()):
                txt = norm_ws(el.get_text(" "))
                if 0 < len(txt) <= 60 and txt not in fm.title_hints:
                    fm.title_hints.append(txt)
    return fm


class _Ranked:
    """候选值打分：同一值取最高分，多处出现略加分；同分按首次出现顺序"""

    def __init__(self):
        self.score, self.order = {}, []

    def add(self, v, s):
        if v not in self.score:
            self.score[v] = s
            self.order.append(v)
        else:
            self.score[v] = max(self.score[v], s) + 3

    def ranked(self):
        return sorted(self.order, key=lambda v: (-self.score[v], self.order.index(v)))


def _author_from_text(s):
    """从一行文字中取作者名：「作者：张三 | 字数…」→ 张三；「张三 著」→ 张三"""
    s = norm_ws(s)
    m = _AUTHOR_LINE_RE.match(s)
    if m:
        return _AUTHOR_CUT_RE.split(m.group(1).strip(_STRIP_CH))[0]
    m = _AUTHOR_SUFFIX_RE.match(s)
    if m:
        return m.group(1)
    return ""


def guess_metadata(metas, files):
    """
    返回 (书名候选列表, 作者候选列表)，按可信度排序。
    依据（由强到弱）：meta 书名/作者 → 正文「书名：」「作者：」行与书名页 → 带书名/作者 class 的元素 →
    标题中的《》→ 各页 <title> 的公共部分 → 正文开头的标题 → 文件夹名 → 文件名。
    「full」「index」「无标题」之类通用网页名不会作为书名。
    """
    T, A = _Ranked(), _Ranked()
    chap = re.compile(DEFAULT_CHAPTER_RE, re.I)

    def add_t(v, score):
        raw = norm_ws(v or "").strip(_STRIP_CH)
        m = _BOOKNAME_LINE_RE.match(raw)                 # 「书名：《xx》」→ xx
        if m:
            raw = m.group(1)
        v = _clean_title(raw)
        if not v or len(v) > 60 or chap.search(v) or _is_generic_title(v):
            return
        if _SITE_LIKE.search(v) or (v != raw and _SITE_LIKE.search(raw) and not raw.startswith("《")):
            score = min(score, 12)                       # 站名（含去掉「小说网」后缀之后剩下的部分）
        if _AUTHOR_LINE_RE.match(v) or re.search(r"作\s*者\s*[:：]", v):
            return
        # 对话、句子不像书名：以引号开头，或以句末标点结尾
        if v[0] in "“「『\"‘'" or (len(v) > 4 and v[-1] in "。！!，,；;…”」』"):
            score = min(score, 10)
        T.add(v, score)

    def add_a(v, score):
        v = _clean_author(v or "")
        v = re.sub(r"^[《【\[(（]+|[》】\])）]+$", "", v).strip(_STRIP_CH)
        if (not v or len(v) > 24 or _BAD_AUTHOR_RE.match(v) or chap.search(v) or re.search(r"https?://|www\.", v, re.I)
                or sum(ch.isdigit() for ch in v) > len(v) / 2):
            return
        A.add(v, score)

    for fm in metas[:3]:
        for k in ("og:novel:book_name", "og:book:title", "book_name", "bookname", "dc.title", "dcterms.title"):
            add_t(fm.metas.get(k), 100)
        for k in ("og:novel:author", "og:book:author", "author", "dc.creator", "dcterms.creator",
                  "book:author", "article:author", "byl"):
            add_a(fm.metas.get(k), 100)
        for k in ("description", "og:description", "keywords"):
            v = fm.metas.get(k) or ""
            m = re.search(r"作\s*者\s*[:：]\s*([^\s,，。|/／<>\[\]【】()（）]{1,20})", v)
            if m:
                add_a(m.group(1), 70)
        # 正文开头：「书名：」「作者：」行；作者行上方的那一行通常就是书名
        lines = fm.lines[:60]
        for j, line in enumerate(lines):
            if len(line) > 80:
                continue
            m = _BOOKNAME_LINE_RE.match(line)
            if m:
                add_t(m.group(1), 95)
            au = _author_from_text(line) if len(line) <= 60 else ""
            if au:
                add_a(au, 90)
                for back in range(j - 1, max(-1, j - 4), -1):
                    prev = re.split(r"\s*[>»›]\s*", lines[back])[-1]          # 面包屑「首页 > 分类 > 书名」取最后一段
                    if 0 < len(prev) <= 40 and not _AUTHOR_LINE_RE.match(prev):
                        add_t(prev, 85)
                        break
            m = re.fullmatch(r"《([^》]{1,40})》", line)
            if m:
                add_t(m.group(1), 88)
            # 同一行「书名 作者：某某」「《书名》 作者：某某」「书名 / 某某 著」
            m = re.match(r"^\s*《?([^《》:：|｜]{1,40}?)》?\s*[|｜/／\-—_·]*\s*(?:作\s*者|著\s*者)\s*[:：]\s*(.+)$", line)
            if m and len(line) <= 80:
                add_t(re.split(r"\s*[>»›]\s*", m.group(1))[-1], 86)
                add_a(_AUTHOR_CUT_RE.split(m.group(2).strip(_STRIP_CH))[0], 90)
            m = re.match(r"^\s*《([^》]{1,40})》\s*[|｜/／\-—_·]*\s*([^\s:：《》]{2,20})\s*(?:著|编著)\s*$", line)
            if m:
                add_t(m.group(1), 86)
                add_a(m.group(2), 88)
            # 面包屑导航「首页 > 分类 > 书名」：最后一段常是书名（若最后一段是章节名则取前一段）
            if re.match(r"^\s*(?:首页|主页|网站首页|home|当前位置|您的位置|位置)", line, re.I) and re.search(r"[>»›]", line):
                segs = [x.strip() for x in re.split(r"\s*[>»›]\s*", line) if x.strip()]
                segs = [x for x in segs[1:] if not chap.search(x)]
                if segs and 0 < len(segs[-1]) <= 40:
                    add_t(segs[-1], 62)
        m = re.search(r"书\s*名\s*[:：]\s*《?([^\s》,，|]{1,40})", fm.head_text)
        if m:
            add_t(m.group(1), 95)
        m = re.search(r"作\s*者\s*[:：]\s*([^\s,，|/／<>\[\]【】()（）]{1,20})", fm.head_text)
        if m:
            add_a(m.group(1), 85)
        for v in fm.title_hints:
            add_t(v, 80)
        for v in fm.author_hints:
            add_a(_author_from_text(v) or v, 80)

    pts = [fm.title for fm in metas if fm.title]
    for p in pts[:3]:
        for m in re.finditer(r"《([^》]{1,40})》", p):
            add_t(m.group(1), 75)
        m = re.search(r"作\s*者\s*[:：]?\s*([^\s_\-|｜,，—–·/:：()（）]{2,20})", p)
        if m:
            add_a(m.group(1), 70)
    if len(pts) >= 2:
        pre = os.path.commonprefix(pts)
        suf = os.path.commonprefix([p[::-1] for p in pts])[::-1]
        pre = _CHAP_CUT.split(pre)[0]
        pre = re.sub(rf"第\s*[{CN_NUM}]*$", "", pre)
        segs = _TITLE_SEP.split(pre)
        if len(segs) > 1 and segs[-1] and len(set(pts)) > 1:
            segs = segs[:-1]  # 最后一段可能被截断
        for s in segs:
            add_t(s, 55)
        segs = _TITLE_SEP.split(suf)
        if len(segs) > 1 and segs[0] and len(set(pts)) > 1:
            segs = segs[1:]
        for s in segs:
            add_t(s, 50)
        # 常见网页标题「章节名_书名_作者_站名」：书名后面紧跟的短名字很可能是作者（低可信度，仅作候选）
        segs = [x for x in segs if x.strip()]
        for a, b in zip(segs, segs[1:]):
            if (_clean_title(a) in T.score and re.fullmatch(r"[\u3400-\u9fff·•]{2,8}", b.strip())
                    and not _SITE_LIKE.search(b) and not _is_generic_title(b)):
                add_a(b, 30)
                break
    elif pts:
        for s in _TITLE_SEP.split(pts[0]):
            add_t(s, 45)

    if metas:
        heads = [h for h in metas[0].headings if not chap.search(h)
                 and not h.strip().startswith(("“", "「", "『", '"', "‘"))
                 and not h.strip().endswith(("。", "！", "？", "!", "?", "…", "，", "”", "」"))]
        if heads:
            add_t(heads[0], 48)
        if metas[0].h1:
            add_t(metas[0].h1, 40)
    for fm in metas[:3]:
        for k in ("og:title", "title", "twitter:title"):
            add_t(fm.metas.get(k), 35)
    if files:
        folder = os.path.basename(os.path.dirname(os.path.abspath(files[0])))
        stem = os.path.splitext(os.path.basename(files[0]))[0]
        for name, score in ((folder, 30), (stem, 15)):
            m = re.match(r"^\s*《?([^《》]+?)》?\s*[_\-—\s]*(?:作者|著者)\s*[:：_\-]?\s*(.+?)\s*$", name)
            if m:                                   # 「书名 作者：某某」「《书名》作者_某某」
                add_t(m.group(1), score + 20)
                add_a(m.group(2), 60)
            else:
                add_t(name, score)

    authors = A.ranked()
    titles = [v for v in T.ranked() if v not in authors]
    return titles[:15], authors[:10]


# ----------------------------------------------------------------------------- 清理
def _warn_once(ctx, key, msg):
    if key not in ctx["warned"]:
        ctx["warned"].add(key)
        ctx["log"](msg)


def br_to_paragraphs(root):
    targets = []
    for el in [root] + root.find_all(True):
        if el.name in INLINE_TAGS or el.name in NO_BR_SPLIT:
            continue
        if sum(1 for c in el.children if isinstance(c, Tag) and c.name == "br") >= 2:
            targets.append(el)
    for el in targets:
        if el.name == "p":
            el.name = "div"
        kids = list(el.contents)
        for k in kids:
            k.extract()
        line = []

        def flush():
            if line:
                if any(isinstance(n, Tag) or n.strip() for n in line):
                    p = new_tag("p")
                    for n in line:
                        p.append(n)
                    el.append(p)
                line.clear()

        for k in kids:
            if isinstance(k, Tag) and k.name == "br":
                flush()
            elif isinstance(k, Tag) and k.name not in INLINE_TAGS:
                flush()
                el.append(k)
            else:
                line.append(k)
        flush()


# ----------------------------------------------------------------------------- 注释（脚注 / 尾注）
_NOTE_MARK = (r"(?:\[\s*(?:注\s*)?\d{1,3}\s*\]|［\s*(?:注\s*)?\d{1,3}\s*］|〔\s*(?:注\s*)?\d{1,3}\s*〕|"
              r"【\s*注\s*\d{0,3}\s*】|[\u2460-\u2473\u3251-\u325f\u32b1-\u32bf])")
NOTE_MARK_RE = re.compile(_NOTE_MARK)
_NOTE_BODY_RE = re.compile(r"^\s*(?:" + _NOTE_MARK + r"|注\s*\d{0,3}\s*[:：]|注释\s*\d{0,3}\s*[:：])\s*\S")
_NOTE_TITLE_RE = re.compile(r"^\s*[【\[]?(?:注|注释|注解|脚注|尾注|译注|编注|notes?|footnotes?|endnotes?)[】\]]?\s*[:：]?\s*$", re.I)
_NOTE_ATTR_RE = re.compile(r"(?:^|[\s_-])(?:foot|end|rear)?notes?(?:$|[\s_-])|footnote|endnote|^fn\d*$|^note\d+$|zhushi|"
                           r"duokan-footnote", re.I)
_NOTE_EPUB_RE = re.compile(r"(?:foot|end|rear)note|doc-(?:foot|end)note", re.I)
_NOTEREF_RE = re.compile(r"noteref|doc-noteref|footnote-?ref|fnref|duokan-footnote", re.I)
_BLOCK_NAMES = BLOCK_TAGS | {"body"}


def _attr_keys(t):
    cls = t.get("class") or []
    cls = cls if isinstance(cls, list) else str(cls).split()
    return " ".join(cls) + " " + str(t.get("id") or "")


def strip_notes(root, mode):
    """
    删除注释。mode = markers：只删正文中的注释角标（[1]、①、上标数字、noteref 链接）；
                  all：再删除注释内容（epub:type=footnote 等容器、「[1] …」「注：…」开头的注释段、「注释」小标题）。
    返回删除的数量。
    """
    if mode not in ("markers", "all"):
        return 0
    n = 0
    if mode == "all":
        for t in root.find_all(True):
            if not _alive(t):
                continue
            et = f"{t.get('epub:type') or ''} {t.get('role') or ''}"
            if _NOTE_EPUB_RE.search(et) or (t.name in ("aside", "div", "section", "ol", "ul", "li", "p", "dl", "table", "footer")
                                            and _NOTE_ATTR_RE.search(_attr_keys(t))):
                t.decompose()
                n += 1
    # 角标元素
    for t in root.find_all(["sup", "a", "span", "small", "sub"]):
        if not _alive(t):
            continue
        txt = t.get_text().strip()
        et = f"{t.get('epub:type') or ''} {t.get('role') or ''} {_attr_keys(t)}"
        href = str(t.get("href") or "")
        if not txt and not t.find("img"):
            continue
        if (NOTE_MARK_RE.fullmatch(txt) or _NOTEREF_RE.search(et)
                or (t.name == "sup" and re.fullmatch(r"\d{1,3}|[*＊†‡]+|注\d{0,3}", txt))
                or (t.name == "a" and href.startswith("#") and re.fullmatch(r"\d{1,3}|[*＊]", txt))):
            t.decompose()
            n += 1
    # 文字中的角标（段首的不删：那是注释内容本身或列表编号）
    for blk in root.find_all(list(_BLOCK_NAMES)):
        if not _alive(blk) or has_block_desc(blk):
            continue
        first = True
        for s in list(blk.find_all(string=True)):
            if type(s) is not NavigableString:
                continue
            txt = str(s)
            if first and not txt.strip():
                continue
            if NOTE_MARK_RE.search(txt):
                lead = len(txt) - len(txt.lstrip()) if first else -1
                new = NOTE_MARK_RE.sub(lambda m: m.group(0) if m.start() == lead else "", txt)
                if new != txt:
                    n += 1
                    s.replace_with(new)
            first = False
    if mode == "all":
        blocks = [b for b in root.find_all(["p", "div", "li", "dd", "dt"] + sorted(HEADINGS))
                  if _alive(b) and not has_block_desc(b)]
        for b in blocks:
            if not _alive(b):
                continue
            t = norm_ws(b.get_text())
            if _NOTE_BODY_RE.match(t) or (len(t) <= 12 and _NOTE_TITLE_RE.match(t)):
                b.decompose()
                n += 1
    return n


# ----------------------------------------------------------------------------- 文末附加说明（不是正文）
# Anna's Archive（读秀 DuXiu）把 PDG 转成 PDF 时在最后一页附加的说明 + 文件统计 JSON：
#   Document generated by Anna's Archive around 2023-2024 as part of the DuXiu collection (https://annas-blog.org/…).
#   Images have been losslessly embedded. Information about the original file can be found in PDF attachments. …
#   { "filename": "…", "md5": "…", "pdg_main_pages_found": 344, … }
_AA_START = re.compile(r"Document\s+generated\s+by\s+Anna\W{0,2}s\s+Archive", re.I)
_AA_LINE = re.compile(r"annas-(?:blog|archive)\.|Anna\W{0,2}s\s+Archive|DuXiu\s+collection|losslessly\s+embedded|"
                      r"Information\s+about\s+the\s+original\s+file|PDF\s+attachments|^\s*Some\s+stats\b", re.I)
_AA_JSON_KEY = re.compile(r'"[A-Za-z0-9_]{1,40}"\s*[:：]')
_AA_PUNCT = re.compile(r"[\s{}\[\],，]*")


def _aa_follow(t):
    """紧跟在说明后面的行是不是说明的一部分（说明文字 / 统计 JSON 的行 / 单独的括号）"""
    t = (t or "").strip()
    if not t or _AA_PUNCT.fullmatch(t) or _AA_LINE.search(t):
        return True
    if _CJK_CH.search(t):
        return False
    return bool(_AA_JSON_KEY.search(t)) and bool(re.match(r'^\s*[{\["]', t))


def _truncate_from(el, rx):
    """去掉元素里从 rx 匹配处开始的文字及其后的全部内容；找不到（匹配跨了多个文字节点）时返回 False"""
    for s in el.find_all(string=True):
        if isinstance(s, (Comment, Doctype, Declaration, ProcessingInstruction, CData)):
            continue
        m = rx.search(str(s))
        if m is None:
            continue
        later = [x for x in s.next_elements if any(p is el for p in getattr(x, "parents", ()))]
        keep = str(s)[:m.start()].rstrip()
        if keep:
            s.replace_with(keep)
        else:
            s.extract()
        for x in later:
            if x.parent is not None and any(p is el for p in x.parents):
                x.extract()
        return True
    return False


def strip_source_trailer(root):
    """删掉正文末尾「Document generated by Anna's Archive … DuXiu collection」的说明和后面的文件统计 JSON。
    说明后面一出现正常的正文（不像说明的行）就停下，不会误删正文。返回删掉的段落数"""
    tail = root.get_text(" ")[-20000:]
    if not _AA_START.search(tail):
        return 0
    leaves = [t for t in root.find_all(True) if t.name in BLOCK_TAGS and not has_block_desc(t)]
    start = None
    for j in range(len(leaves) - 1, -1, -1):           # 从后往前找：说明在文末
        if _AA_START.search(leaves[j].get_text(" ")):
            start = j
            break
    if start is None:
        return 0
    el = leaves[start]
    txt = el.get_text(" ")
    m = _AA_START.search(txt)
    if not (norm_ws(txt[:m.start()]) and _truncate_from(el, _AA_START)):
        el.decompose()                                 # 说明自成一段：整段删掉；被接在上一段正文后面：只去掉说明部分
    n = 1
    for t in leaves[start + 1:]:
        if not _alive(t):
            continue
        if not _aa_follow(t.get_text(" ")):
            break
        t.decompose()
        n += 1
    return n


def clean_tree(root, opts, remove_re, ctx):
    for s in root.find_all(string=lambda t: isinstance(t, (Comment, Doctype, Declaration,
                                                           ProcessingInstruction, CData))):
        s.extract()
    _keep_heading_svg(root)
    for t in root.find_all(REMOVE_TAGS):
        if _alive(t):
            t.decompose()

    sel = (opts.remove_selectors or "").strip().strip(",")
    if sel:
        try:
            for t in root.select(sel):
                if _alive(t):
                    t.decompose()
        except Exception as e:
            _warn_once(ctx, "rsel", f"⚠ 「移除元素」选择器无效，已忽略：{e}")

    if opts.clean_nav_links:
        for a in root.find_all("a"):
            if not _alive(a) or a.find("img") is not None:
                continue
            if NAV_LINK_RE.match(a.get_text()):
                parent = a.parent
                a.decompose()
                for _ in range(3):
                    if parent is None or parent is root or isinstance(parent, BeautifulSoup):
                        break
                    if (parent.name in ("p", "div", "span", "center", "td", "li", "font", "b", "strong", "ul",
                                        "tr", "table", "nav", "small")
                            and parent.find("img") is None and NAV_LEFTOVER_RE.match(parent.get_text())):
                        gp = parent.parent
                        parent.decompose()
                        parent = gp
                    else:
                        break

    for t in root.find_all(True):
        n = t.name
        if n in UNWRAP_TAGS or not TAG_OK.match(n or "") or n not in KNOWN_TAGS:
            t.unwrap()
        elif n in ("font", "big"):
            t.name = "span"
        elif n == "center":
            t.name = "div"
            t["align"] = "center"
        elif n == "strike":
            t.name = "s"
        elif n == "tt":
            t.name = "code"

    if opts.br_to_p:
        br_to_paragraphs(root)

    if getattr(opts, "notes_mode", "keep") in ("markers", "all"):
        k = strip_notes(root, opts.notes_mode)
        if k:
            ctx.setdefault("notes", 0)
            ctx["notes"] += k

    if remove_re is not None:
        for t in root.find_all(["p", "div", "span", "li", "td", "font", "b", "strong", "a", "dd", "dt"]
                               + sorted(HEADINGS)):
            if not _alive(t) or has_block_desc(t):
                continue
            txt = t.get_text()
            if len(txt) <= 300 and remove_re.search(txt):
                t.decompose()

    if opts.strip_leading_space:
        for p in root.find_all("p"):
            for s in [d for d in p.descendants if type(d) is NavigableString]:
                new = s.lstrip(" \t\r\n\u3000\xa0")
                if new != s:
                    s.replace_with(new)
                if new:
                    break


def process_images(root, base_dir, opts, want, res, ctx):
    for img in root.find_all("img"):
        src = ""
        for k in ("data-original", "data-src", "data-lazy-src", "data-echo", "data-url", "src"):
            v = img.get(k)
            if isinstance(v, list):
                v = " ".join(v)
            v = (v or "").strip()
            if v:
                src = v
                break
        if not src:
            img.decompose()
            continue
        if want:
            norm = load_image(src, base_dir, opts.download_remote, ctx)
            if norm:
                img["src"] = "../images/" + store_image(res, norm)
            else:
                res.missing_images += 1
                alt = (img.get("alt") or "").strip()
                if alt:
                    img.replace_with(f"[{alt}]")
                else:
                    img.decompose()
                continue
        else:
            img["src"] = src
            try:
                res.img_refs = getattr(res, "img_refs", 0) + 1     # 扫描时记下有没有图片：没有图片时生成可直接复用扫描结果
            except Exception:  # noqa
                pass
            if res.first_image is None and not src.lower().startswith(("http://", "https://", "//")):
                norm = load_image(src, base_dir, False, ctx)
                if norm:
                    res.first_image = norm
        if not img.get("alt"):
            img["alt"] = ""


# ----------------------------------------------------------------------------- 源网页样式 → 正文标记
def style_flags(decls):
    """从 CSS 声明中提取：粗体 / 斜体 / 下划线 / 删除线 / 居中 / 右对齐"""
    flags = set()
    d = {}
    for part in (decls or "").split(";"):
        k, _, v = part.partition(":")
        if k.strip():
            d[k.strip().lower()] = v.strip().lower().replace("!important", "").strip()
    fw = d.get("font-weight", "")
    if fw in ("bold", "bolder") or (fw.isdigit() and int(fw) >= 600):
        flags.add("bold")
    if "italic" in d.get("font-style", "") or "oblique" in d.get("font-style", ""):
        flags.add("italic")
    td = d.get("text-decoration", "") + " " + d.get("text-decoration-line", "")
    if "underline" in td:
        flags.add("underline")
    if "line-through" in td:
        flags.add("strike")
    if d.get("text-align") in ("center", "right"):
        flags.add(d["text-align"])
    return flags


def apply_flags(el, flags):
    for f in flags:
        if f in ("center", "right"):
            if el.name not in INLINE_TAGS and not has_block_desc(el):
                add_class(el, f)
        else:
            add_class(el, f)


def css_rules(css_text):
    """解析样式表，只保留带 class / id 的选择器及其粗体等标记（忽略 @media、伪类）"""
    css = re.sub(r"/\*.*?\*/", "", css_text or "", flags=re.S)
    prev = None
    while prev != css:
        prev = css
        css = re.sub(r"@[^{};]+\{(?:[^{}]*\{[^{}]*\})*[^{}]*\}", "", css)
    css = re.sub(r"@[^{};]+;", "", css)
    rules = []
    for m in re.finditer(r"([^{}]+)\{([^{}]*)\}", css):
        flags = style_flags(m.group(2))
        if not flags:
            continue
        for sel in m.group(1).split(","):
            sel = sel.strip()
            if not sel or ":" in sel or ("." not in sel and "#" not in sel):
                continue
            rules.append((sel, frozenset(flags)))
    return rules[:500]


def collect_source_css(soup, base_dir, ctx):
    rules = []
    cache = ctx.setdefault("css_cache", {})
    for st in soup.find_all("style"):
        txt = st.get_text()
        key = hashlib.sha1(txt.encode("utf-8", "ignore")).hexdigest()
        if key not in cache:
            cache[key] = css_rules(txt)
        rules.extend(cache[key])
    for ln in soup.find_all("link"):
        rel = ln.get("rel") or []
        rel = rel if isinstance(rel, list) else str(rel).split()
        href = (ln.get("href") or "").strip()
        if "stylesheet" not in [r.lower() for r in rel] or not href or re.match(r"^[a-z]+://", href, re.I):
            continue
        p = os.path.normpath(os.path.join(base_dir, urllib.parse.unquote(urllib.parse.urlsplit(href).path)))
        if p not in cache:
            try:
                with open(p, "rb") as fh:
                    cache[p] = css_rules(decode_bytes(fh.read())[0])
            except OSError:
                cache[p] = []
        rules.extend(cache[p])
    return rules


def apply_css_rules(root, rules):
    for sel, flags in rules:
        try:
            els = root.select(sel)
        except Exception:
            continue
        for el in els:
            apply_flags(el, flags)


def clean_attrs(root, opts, i, idmap, used_ids, keep_ids=False):
    """keep_ids：本程序生成的 EPUB 重新导入时为 True —— id 原样保留（只去重），
    否则每导入保存一次 id 就多一层 f{i}- 前缀。"""
    prefix = f"f{i}-"
    for t in root.find_all(True):
        old_id = t.get("id") or (t.get("name") if t.name == "a" else None)
        align = t.get("align")
        align = (align if isinstance(align, str) else "").strip().lower()
        st = t.get("style")
        sflags = style_flags(st if isinstance(st, str) else " ".join(st or [])) if st else set()
        new = {}
        for k, v in t.attrs.items():
            kl = k.lower()
            if not ATTR_OK.match(k) or kl == "id":
                continue
            ok = (kl in ALLOWED_ATTRS
                  or (kl in ("width", "height") and t.name == "img")
                  or (kl == "type" and t.name == "ol")
                  or (kl == "value" and t.name == "li")
                  or (kl == "style" and opts.keep_inline_style))
            if not ok:
                continue
            if kl in ("width", "height", "colspan", "rowspan", "start", "value"):
                if not re.fullmatch(r"\d{1,5}", str(v).strip()):
                    continue
                v = str(v).strip()
            new[kl] = v
        t.attrs = new
        if sflags:
            apply_flags(t, sflags)
        # 仅对“叶子”块应用居中/右对齐，避免整个正文容器被居中
        if align in ("center", "right") and not has_block_desc(t):
            add_class(t, align)
        if old_id:
            old_id = old_id if isinstance(old_id, str) else " ".join(old_id)
            sid = sanitize_id(old_id)
            if keep_ids and not re.fullmatch(r"f\d+-start", sid):
                base = sid
            elif sid.startswith(prefix) and not sid.endswith("-start"):
                base = sid
            else:
                base = prefix + sid
            nid = unique_id(base, used_ids)
            idmap.setdefault(old_id, nid)
            t["id"] = nid
    # 只有图片的段落：取消缩进、居中
    for p in root.find_all("p"):
        if has_img(p) and not p.get_text().strip():
            add_class(p, "pic")


def follow_text(el, limit=160):
    last = el
    while isinstance(last, Tag) and last.contents:
        last = last.contents[-1]
    out, total, steps = [], 0, 0
    for node in last.next_elements:
        steps += 1
        if steps > 600:
            break
        if isinstance(node, NavigableString):
            if isinstance(node, (Comment, Doctype, Declaration, ProcessingInstruction, CData)):
                continue
            s = norm_ws(str(node))
            if s:
                out.append(s)
                total += len(s)
                if total >= limit:
                    break
        elif isinstance(node, Tag) and (node.name in BLOCK_TAGS or node.name == "br"):
            out.append("\n")
    txt = re.sub(r"\n\s*", "\n", "".join(out)).strip()
    return txt[:limit + 40]


_SENT_END = tuple("。！？!?…；;，,、”’」』）)")
_NUMBERED_RE = re.compile(rf"^\s*(?:[0-9０-９]{{1,4}}\s*[、.．:：]|[一二三四五六七八九十百千零〇两]{{1,6}}\s*[、.．:：]|"
                          r"[（(][0-9一二三四五六七八九十]{1,4}[)）]|(?:chapter|part|section|ch\.)\s*[0-9ivxlc]+\b|"
                          rf"卷\s*[{CN_NUM}]+|[0-9０-９]{{1,4}}\s*$)", re.I)


def _looks_bold_line(el):
    """整行加粗 / 居中（或由源网页样式转换来的 bold / center 标记）"""
    cls = el.get("class") or []
    cls = cls if isinstance(cls, list) else str(cls).split()
    if el.name in ("b", "strong") or {"bold", "center"} & set(cls) or str(el.get("align") or "").lower() == "center":
        return True
    kids = [k for k in el.children if not (isinstance(k, NavigableString) and not k.strip())]
    return len(kids) == 1 and isinstance(kids[0], Tag) and kids[0].name in ("b", "strong")


def _in_note(el):
    """元素（或其上两层）是注释 / 注释角标"""
    for t in [el] + list(el.parents)[:2]:
        if isinstance(t, Tag) and t.name not in ("body", "html", "[document]"):
            cls = t.get("class") or []
            cls = " ".join(cls) if isinstance(cls, list) else str(cls)
            if cls and (_NOTE_ATTR_RE.search(cls) or _NOTEREF_RE.search(cls)):
                return True
    return False


def _sib_text(el, forward):
    sib = el
    for _ in range(4):
        sib = sib.find_next_sibling(True) if forward else sib.find_previous_sibling(True)
        if sib is None:
            return None
        t = norm_ws(sib.get_text())
        if t:
            return t
    return None


def _mid_sentence(el):
    """单独一行的数字：前一段没说完（没有句末标点）、后面还有正文 → 多半是插进句子里的页码"""
    prev, nxt = _sib_text(el, False), _sib_text(el, True)
    return bool(prev and nxt and not _ends_sentence(prev) and not _is_chap_line(nxt))


def mark_page_numbers(cands):
    """疑似页码：单独的数字（不是 JSON / 自定义规则给出的标题）
    · 夹在句子中间的；
    · 或全书一直递增、不随章节重新从 1 开始，且有一部分夹在句中 / 跨过了其他标题。"""
    nums = [c for c in cands if is_bare_number(c.text) and c.source not in FIXED_SOURCES + ("自定义",)]
    if not nums:
        return 0
    vals = [_bare_val(c.text) for c in nums]
    pos = {id(c): k for k, c in enumerate(cands)}
    others = [pos[id(c)] for c in cands if c.checked and not is_bare_number(c.text)]
    crossings = resets = 0
    for a, b, va, vb in zip(nums, nums[1:], vals, vals[1:]):
        if any(pos[id(a)] < o < pos[id(b)] for o in others):
            crossings += 1
            resets += vb <= 2 or vb < va
    mono = all(y >= x for x, y in zip(vals, vals[1:]))
    mid = sum(1 for c in nums if c.pageish)
    seq = len(nums) >= 3 and mono and (mid >= len(nums) * 0.25 or (crossings >= 1 and resets == 0))
    n = 0
    for c in nums:
        if c.pageish or seq:
            c.checked, c.hint, c.note = False, True, "疑似页码（不是标题）"
            n += 1
    return n


_TRAIL_MARKS_RE = re.compile(r"(?:\s*(?:\[\s*\d{1,3}\s*\]|［\s*\d{1,3}\s*］|〔\s*\d{1,3}\s*〕|[\u2460-\u2473\u3251-\u325f\u32b1-\u32bf]|"
                             r"[*※†‡]\d{0,2}))+\s*$")


def _is_sentence_text(t):
    """以句号 / 逗号 / 分号结尾的句子（末尾的注释角标不算）"""
    s = _TRAIL_MARKS_RE.sub("", t or "").rstrip()
    return s.endswith(("。", "，", ",", "；", ";", "、")) or (s != (t or "").rstrip() and s.endswith(_SENT_END))


_HIDDEN_STYLE_RE = re.compile(r"display\s*:\s*none|visibility\s*:\s*hidden", re.I)
_HIDDEN_CLS_RE = re.compile(r"(?:^|\s)(?:hidden|hide|d-none|sr-only|visually-hidden|screen-reader-text|invisible)(?:$|\s)", re.I)


def _is_hidden_el(t):
    for x in [t] + list(t.parents)[:3]:
        if not isinstance(x, Tag) or x.name in ("body", "html", "[document]"):
            break
        st = x.get("style")
        st = st if isinstance(st, str) else " ".join(st or [])
        cls = x.get("class") or []
        cls = " ".join(cls) if isinstance(cls, list) else str(cls)
        if (x.has_attr("hidden") or str(x.get("aria-hidden") or "").lower() == "true"
                or (st and _HIDDEN_STYLE_RE.search(st)) or (cls and _HIDDEN_CLS_RE.search(cls))):
            return True
    return False


def _pre_mark(root, res):
    """在清理属性之前记下：网页上隐藏的标题；被注释角标链接指向的段落（章末注释正文，不是标题）"""
    hid = getattr(res, "_hidden", None)
    if hid is None:
        hid = res._hidden = set()
        res._note_targets = set()
    nts = res._note_targets
    for t in root.find_all(list(HEADINGS)):
        if _is_hidden_el(t):
            hid.add(id(t))
    targets = set()
    for a in root.find_all("a", href=True):
        h = a.get("href")
        h = h if isinstance(h, str) else " ".join(h)
        if h.startswith("#") and len(h) > 1 and (_is_title_mark(a) or a.find_parent("sup") is not None):
            targets.add(urllib.parse.unquote(h[1:]))
    if targets:
        for t in root.find_all(id=True):
            if t.get("id") in targets:
                nts.add(id(t))
                if t.name in ("a", "span", "sup", "b", "strong") and t.parent is not None:
                    nts.add(id(t.parent))


_INLINE_RX = ("b", "strong", "span", "font")


def _mid_line(el):
    """行内元素与同一行（不隔 <br> / 块元素）的其他文字相连：是句子里的词语，不是独立的标题行。"""
    for sibs in (el.previous_siblings, el.next_siblings):
        for s in sibs:
            if isinstance(s, NavigableString):
                if str(s).strip():
                    return True
                continue
            if s.name == "br" or s.name in BLOCK_TAGS:
                break
            if s.get_text().strip():
                return True
    return False


def detect_candidates(root, path, i, opts, levels, chapter_re, used_ids, res):
    matched = set()
    n = 0
    fname = os.path.basename(path)
    inc_re = compile_regex(opts.heading_include, re.I) if (getattr(opts, "heading_include", "") or "").strip() else None
    exc_re = compile_regex(opts.heading_exclude, re.I) if (getattr(opts, "heading_exclude", "") or "").strip() else None
    inc_level = max(1, min(6, int(getattr(opts, "include_level", 1) or 1)))
    start = len(res.candidates)
    json_lv = {}
    # JSON 源文件已标明章节：正文里正则匹配到的「第X章…」只作为疑似标题（默认不勾选、不改正文标签）
    json_src = root.find(class_="h2e-title") is not None
    epub_src = json_src and bool(getattr(res, "_epub_file", False))   # 来自 EPUB 自带目录
    # 沿用原书目录：只用 EPUB 自带目录指向的标题，不再按标签 / 正则 / 疑似标题另外识别，也不改动正文标签
    lock = epub_src and bool(getattr(opts, "keep_epub_toc", False))
    kw_on = bool(getattr(opts, "keyword_titles", True))
    hidden = getattr(res, "_hidden", set())
    note_tg = getattr(res, "_note_targets", set())

    def add(el, src, txt, hint=False, imgt=False):
        nonlocal n
        anchor = el.get("id") or unique_id(f"t{i}-{n}", used_ids)
        el["id"] = anchor
        res.elements[anchor] = el
        cd = Candidate(key=f"{path}::{n}", anchor=anchor, text=txt, title=txt, tag=el.name, source=src,
                       file_index=i, file_name=fname, snippet=follow_text(el), hint=hint, imgtitle=imgt,
                       hidden=id(el) in hidden)
        if src == "自定义":
            cd.level = inc_level
        elif src in FIXED_SOURCES:
            fl = json_lv.get(id(el), 0)
            if 1 <= fl <= 6:
                cd.level = cd.fixed_level = fl
        res.candidates.append(cd)
        n += 1

    for el in root.find_all(True):
        name = el.name
        cls = el.get("class") or []
        if _HIDDEN_CLASSES & set(cls if isinstance(cls, list) else str(cls).split()):
            continue                                   # 页眉 / 页脚 / 页码（不输出）不当标题
        is_json = name in HEADINGS and "h2e-title" in (cls if isinstance(cls, list) else str(cls).split())
        src = None
        t = None
        if is_json:
            keep = []
            for k in cls:                       # 内部标记用完即删，不带进成书
                if k.startswith("h2e-lv") and k[6:].isdigit():
                    json_lv[id(el)] = int(k[6:])
                elif k != "h2e-title":
                    keep.append(k)
            toc_t = None
            if "h2e-tt" in keep:                # EPUB 目录里的标题文字与正文标题不同：目录用目录里的写法
                keep.remove("h2e-tt")
                toc_t = norm_ws(el.get("title") or "")
                if el.get("title") is not None:
                    del el["title"]
            if keep:
                el["class"] = keep
            else:
                del el["class"]
            t = toc_t or el_text(el)
            if lock:
                src = "EPUB"
            else:
                src = "自定义" if (inc_re is not None and t and inc_re.search(t)) else ("EPUB" if epub_src else "JSON")
        elif lock:
            continue
        elif name in REGEX_TAGS and (inc_re is not None or chapter_re is not None or kw_on) and not has_block_desc(el) \
                and not _in_note(el) and not (FM_CLASSES & set(cls if isinstance(cls, list) else str(cls).split())):
            if name not in HEADINGS and id(el) in note_tg:
                continue                               # 章末注释正文（被角标链接指向）
            if name in _INLINE_RX and _mid_line(el):
                continue                               # 句子中间的加粗 / 字体词语（「他说<b>第二章</b>的…」）不是标题
            t = heading_text(el)[0] if name in HEADINGS else title_text(el)
            if t == IMG_TITLE:
                t = ""
            if t and len(t) <= opts.regex_max_len:
                if inc_re is not None and inc_re.search(t):
                    src = "自定义"
                elif _is_sentence_text(t) or is_meta_line(t):
                    pass                               # 「第一节课结束了。」这种句子、版权 / 地址行不是标题
                elif not (name in HEADINGS and int(name[1]) in levels) and (
                        (chapter_re is not None and chapter_re.search(t)) or (kw_on and is_keyword_title(t))):
                    src = "正则"
        if src is None:
            if name in HEADINGS and int(name[1]) in levels:
                src = name.upper()
            else:
                continue
        if any(id(p) in matched for p in el.parents):
            continue
        txt = t if t is not None else (title_text(el) if name in HEADINGS else el_text(el))
        imgt = False
        if not txt and name in HEADINGS:              # 图片标题：用 alt / title；都没有就先用占位名
            txt, imgt = heading_text(el)
        if not txt:
            continue
        if exc_re is not None and not lock and exc_re.search(txt):
            if name in HEADINGS:                       # 自定义「不作为标题」：h 标签也还原成普通正文段落
                el.name = "p"
            continue
        matched.add(id(el))
        if json_src and src == "正则":
            add(el, "建议", txt, hint=True)
            continue
        if epub_src and src.startswith("H") and src[1:].isdigit():   # EPUB 目录里没有的标题：只列出来供确认
            add(el, "建议", txt, hint=True)
            continue
        if src.startswith("H") and _in_note(el):      # 注释区里的小标题（如「注释」）：不默认进目录
            add(el, src, txt, hint=True)
            continue
        if src in ("正则", "自定义") and opts.promote_regex and name in ("p", "div"):
            el.name = f"h{inc_level}" if src == "自定义" else ("h1" if VOLUME_RE.match(txt) else "h2")
            add_class(el, "chapter")
        add(el, src, txt, imgt=imgt)

    # MinerU 标成标题、但按版面看是正文字号的短行（json_to_html 标了 h2e-hint）：内部标记用完即删
    mu_hint = set()
    for el in root.find_all(class_="h2e-hint"):
        mu_hint.add(id(el))
        cl = [k for k in (el.get("class") or []) if k != "h2e-hint"]
        if cl:
            el["class"] = cl
        else:
            del el["class"]
    # 疑似标题：没有被识别、但很像标题的短行（默认不勾选，在目录里供确认）；沿用原书目录时不列
    if getattr(opts, "suggest_headings", True) and not lock:
        found = []
        for el in root.find_all(["p", "div", "b", "strong", "h1", "h2", "h3", "h4", "h5", "h6"]):
            if id(el) in matched or el.get("id") in res.elements or has_block_desc(el):
                continue
            if any(id(p) in matched for p in el.parents):
                continue
            if el.name in ("b", "strong") and el.parent is not None and el.parent.name not in ("div", "body", "td"):
                continue                               # 段落中的加粗词语
            ec0 = el.get("class") or []
            if FM_CLASSES & set(ec0 if isinstance(ec0, list) else str(ec0).split()):
                continue                               # 书名页 / 版权页 / 推荐语 / 献词
            is_h = el.name in HEADINGS
            imgt = False
            if is_h:
                # 作者明确标成 h1~h6 的：只要有文字就列出来（一个字的「序」、纯数字「1」、句号结尾、引号开头都算）
                txt, imgt = heading_text(el)
                if not txt or len(txt) > 100:
                    continue
            elif id(el) in mu_hint:
                txt = title_text(el)
                if not txt or len(txt) > 60:
                    continue
            else:
                if id(el) in note_tg:
                    continue                           # 章末注释正文
                txt = title_text(el)
                if not txt or len(txt) < 2 or len(txt) > min(30, opts.regex_max_len) or txt.endswith(_SENT_END) \
                        or _is_sentence_text(txt):
                    continue
                if txt.startswith(("“", "「", "『", '"', "‘")):
                    continue
            if exc_re is not None and exc_re.search(txt):
                continue
            if is_page_like(txt) or is_meta_line(txt) or _in_note(el):
                continue                               # 页码 / 版权 / ISBN 行、注释段落
            ecls = el.get("class") or []
            if "caption" in (ecls if isinstance(ecls, list) else str(ecls).split()) or el.name == "figcaption":
                continue                               # 图注 / 表注
            why = None
            if is_h or id(el) in mu_hint:
                why = "tag"
            elif _NUMBERED_RE.match(txt) or is_numbered(txt):
                why = "num"
            elif _looks_bold_line(el) and len(txt) <= 20:
                why = "bold"
            if why:
                found.append((el, txt, why, imgt))
        if len(found) > 80:                              # 太多时只保留标签 / 编号类，避免把强调句都列进来
            found = [f for f in found if f[2] != "bold"]
        rest = 0
        for el, txt, why, imgt in found:
            if why != "tag":                             # h 标签全部列出；编号 / 加粗行最多 300 条
                rest += 1
                if rest > 300:
                    continue
            matched.add(id(el))
            add(el, "建议", txt, hint=True, imgt=imgt)
            if is_bare_number(txt) and _mid_sentence(el):
                res.candidates[-1].pageish = True
        if found:   # 按正文顺序排列（疑似标题是第二遍找到的）
            order = {id(x): k for k, x in enumerate(root.find_all(True))}
            new = res.candidates[start:]
            new.sort(key=lambda cd: order.get(id(res.elements.get(cd.anchor)), 10 ** 9))
            res.candidates[start:] = new
    return n


def collect_links(root, i, base_dir, path_index, links):
    for a in root.find_all("a"):
        href = a.get("href")
        if href is None:
            continue
        href = (href if isinstance(href, str) else " ".join(href)).strip()
        low = href.lower()
        if not href or low.startswith(("javascript:", "data:", "vbscript:")):
            del a["href"]
            continue
        if low.startswith(("http://", "https://", "mailto:", "ftp://")):
            a["href"] = href
            continue
        if href.startswith("#"):
            links.append((a, i, urllib.parse.unquote(href[1:])))
            continue
        u = urllib.parse.urlsplit(href)
        if u.scheme and len(u.scheme) > 1:
            del a["href"]
            continue
        target = _norm_path(os.path.join(base_dir, urllib.parse.unquote(u.path)))
        j = path_index.get(target)
        if j is None:
            del a["href"]
        else:
            links.append((a, j, urllib.parse.unquote(u.fragment)))


def group_inline(nodes):
    """把顶层连续的文字 / 内联元素包成 <p>，丢弃纯空白。"""
    out, run = [], []

    def flush():
        if run:
            if any(isinstance(n, Tag) or n.strip() for n in run):
                p = new_tag("p")
                for n in run:
                    p.append(n)
                out.append(p)
            run.clear()

    for n in nodes:
        if isinstance(n, NavigableString) or (isinstance(n, Tag) and n.name in INLINE_TAGS):
            run.append(n)
        else:
            flush()
            out.append(n)
    flush()
    return out


_END_PUNCT = tuple("。！？!?…」』”\"’）)】》.~～—:：;；")


def _edge_paragraph(blocks, last):
    seq = reversed(blocks) if last else blocks
    for b in seq:
        if isinstance(b, NavigableString):
            if b.strip():
                return None
            continue
        txt = b.get_text().strip()
        if not txt:
            if b.name == "img" or b.find("img") is not None:
                return None
            continue
        if b.name == "p":
            return b
        ps = b.find_all("p")
        if not ps:
            return None
        p = ps[-1] if last else ps[0]
        pt = p.get_text().strip()
        if pt and (txt.endswith(pt) if last else txt.startswith(pt)):
            return p
        return None
    return None


def join_broken_paragraph(prev, cur):
    a = _edge_paragraph(prev, True)
    b = _edge_paragraph(cur, False)
    if a is None or b is None or b.get("id") or b.find(id=True) is not None:
        return False
    at = a.get_text().rstrip()
    if not at or at.endswith(_END_PUNCT):
        return False
    for c in list(b.contents):
        a.append(c.extract())
    if any(x is b for x in cur):
        cur[:] = [x for x in cur if x is not b]
    else:
        b.decompose()
    return True


# ----------------------------------------------------------------------------- 目录默认值
_NON_WORD = re.compile(r"[\s\W_]+")
_HAS_DIGIT = re.compile(r"\d")


def _dedup_key(t):
    t = t or ""
    if _HAS_DIGIT.search(t):          # 分页标记一定含数字；不含数字时跳过这个较慢的正则
        t = PAGE_MARK_RE.sub("", t)
    return _NON_WORD.sub("", t).lower()


def assign_levels(cands):
    """按标题标签的相对层级给出默认目录级别；忽略“多页重复”的站名类标题。"""
    valid = [c for c in cands if not c.note.startswith(("多页重复", "疑似书名"))]
    hs = sorted({int(c.tag[1]) for c in valid if c.source not in ("正则", "自定义", "建议") and c.tag in HEADINGS})
    rank = {h: k + 1 for k, h in enumerate(hs)}
    has_vol = any(VOLUME_RE.match(c.text) for c in valid)
    chap_re = re.compile(DEFAULT_CHAPTER_RE, re.I)

    def head_level(c):
        lvl = rank.get(int(c.tag[1]), 1) if c.tag in HEADINGS else 1
        return 2 if (has_vol and lvl == 1) else lvl

    chap_levels = Counter(head_level(c) for c in valid
                          if c.source not in ("正则", "建议", "自定义") and c.tag in HEADINGS
                          and not VOLUME_RE.match(c.text) and chap_re.search(c.text))
    regex_level = chap_levels.most_common(1)[0][0] if chap_levels else (2 if has_vol else 1)
    # 没勾选的 h2 / h3 等（疑似标题）：按标签相对章节标签的深度给级别，勾上后自然成为下一级
    all_tags = sorted({int(c.tag[1]) for c in valid if c.tag in HEADINGS})
    chap_tags = Counter(int(c.tag[1]) for c in valid if c.tag in HEADINGS and c.source != "自定义"
                        and not VOLUME_RE.match(c.text) and (chap_re.search(c.text) or c.source.startswith("H")))
    base_tag = chap_tags.most_common(1)[0][0] if chap_tags else None
    if base_tag is not None and chap_tags:
        base_tag = min(t for t, k in chap_tags.items() if k >= max(1, chap_tags[base_tag] // 3))
    seen_base = set()                      # 已出现过章节标签的文件
    for c in cands:
        if c.tag in HEADINGS and base_tag is not None and int(c.tag[1]) == base_tag:
            seen_base.add(c.file_index)
        if c.source == "自定义" or c.fixed_level:
            continue                       # 自定义规则 / JSON 指定的级别
        if VOLUME_RE.match(c.text):
            c.level = 1
        elif (c.source == "正则" and c.tag in HEADINGS and base_tag is not None and int(c.tag[1]) > base_tag
              and c.file_index in seen_base):
            # 带编号的小节（<h2>第1章</h2> 下的 <h3>第1节</h3>）：比章节再低一级，而不是与章同级
            c.level = min(6, regex_level + len([h for h in all_tags if base_tag < h <= int(c.tag[1])]))
        elif c.source == "建议" and c.tag in HEADINGS and base_tag is not None and int(c.tag[1]) > base_tag:
            c.level = min(6, regex_level + len([h for h in all_tags if base_tag < h <= int(c.tag[1])]))
        elif c.source in ("正则", "建议"):
            c.level = regex_level
        else:
            c.level = head_level(c)


def apply_defaults(cands, n_files):
    keys = [_dedup_key(c.text) for c in cands]
    runs, prev = Counter(), None
    for k in keys:
        if k != prev:
            runs[k] += 1
        prev = k
    repeated = {k for k, r in runs.items()
                if n_files >= 3 and r >= 3 and r >= 0.5 * n_files}
    last_key = None
    for c, k in zip(cands, keys):
        c.checked, c.note = True, ""
        clean = PAGE_MARK_RE.sub("", c.text).strip()
        if c.source not in FIXED_SOURCES:
            clean = _TRAIL_MARKS_RE.sub("", clean).strip() or clean   # 标题末尾的文字角标 [2]、①、※
        c.title = clean or c.text
        if k in repeated:
            c.checked, c.note = False, "多页重复（疑似站名/书名）"
            continue
        if c.imgtitle:
            c.checked, c.note = False, "图片标题（没有文字，改名后勾选）"
            continue
        if c.source in ("H1", "H2", "H3", "H4", "H5", "H6") and is_meta_line(c.text):
            c.checked, c.note = False, "版权 / 出版信息（不是标题）"
            continue
        if c.hidden:
            c.checked, c.note = False, "网页上隐藏的标题（请确认）"
            continue
        if c.hint:
            c.checked, c.note = False, "疑似标题（请确认）"
            continue
        if k and k == last_key:
            c.checked, c.note = False, "与上一条重复（分页续篇）"
        elif len(c.text) > 60:
            c.checked, c.note = False, "标题过长"
        last_key = k


# ----------------------------------------------------------------------------- 目录智能建议
_KEYWORD_HEAD = re.compile(r"^\s*(?:序章|序言|序幕|序|自序|代序|楔子|前言|引子|引言|题记|卷首语|后记|後記|跋|尾声|尾聲|終章|终章|"
                           r"最终章|最終章|最终话|最終話|大结局|完结篇|完結編|番外|外传|外傳|特别篇|特別編|间章|間章|幕间|幕間|插曲|附录|附錄|閑話|闲话|"
                           r"[上中下前后後][卷部篇册冊巻]|"
                           r"プロローグ|エピローグ|あとがき|まえがき|後書き|前書き|はじめに|おわりに|終わりに|序文|余話|断章|外伝|番外編|特別篇|特典|書き下ろし|おまけ|"
                           r"结语|結語|尾话|尾話|终曲|終曲|序曲|间奏|間奏|"
                           r"prologue|epilogue|preface|foreword|afterword|postscript|appendix|interlude|intermission|introduction|side\s*story|extra\b|bonus\b)", re.I)
# 作者感言 / 求票 / 请假 / 更新公告等——不是正文章节
_NOTE_HEAD = re.compile(
    r"(?:上架感言|完本感言|完结感言|完結感言|感言|作者的话|作者的話|作者有话说|作者有話說|作者留言|作者公告|作家的话|"
    r"求(?:月票|推荐票?|推薦票?|收藏|订阅|訂閱|打赏|打賞|票|保底)|月票|推荐票|请假|請假|假条|假條|"
    r"更新(?:说明|說明|通知|公告|时间|時間)|(?:今[天日]|明[天日]|本周|今晚).{0,6}[更章]|[一二两兩三四五六七八九十0-9]+更|加更|爆更|断更|斷更|"
    r"作品相关|作品相關|公告|通知|声明|聲明|新书|新書|开新书|发新书|单章|單章|小剧场|抽奖|抽獎|活动|活動|致读者|致讀者|读者群|讀者群|"
    r"^\s*(?:ps|p\.s\.)\b)", re.I)
_CHAP_TOKEN_RE = re.compile(rf"第\s*{_NN}+\s*[章节節回话話卷巻集部篇幕]|(?:chapter|ch\.|part|vol\.?|volume)\s*(?:\d+|[ivxlc]+)|"
                            rf"[0-9０-９]{{1,4}}|{_NN}{{1,4}}", re.I)
_CHAP_NUM = re.compile(rf"^\s*第\s*({_NN}+)\s*([章节節回话話幕篇集部卷巻])")
_CHAP_NORM = {"節": "节", "話": "话", "巻": "卷"}
_SEQ_PATTERNS = ("第N章", "第N节", "第N回", "第N话", "第N幕", "第N集", "chapterN")


def heading_pattern(t):
    """标题的格式类别：第N章 / 第N卷 / N、 / 一、 / Chapter N / (N) / 纯数字 / 关键词 kw / 感言公告 note / other"""
    t = t or ""
    m = _CHAP_NUM.match(t)
    if m:
        return "第N" + _CHAP_NORM.get(m.group(2), m.group(2))
    if (_KEYWORD_HEAD.match(t) or is_keyword_title(t)) and not re.match(r"^\s*(?:完本|完结|完結|上架)?感言", t) \
            and not (is_keyword_title(t) and re.match(r"^\s*(?:完本感言|作者简介|作者簡介|内容简介|內容簡介)", t)):
        return "kw"
    if _NOTE_HEAD.search(t) and len(t) <= 30:
        return "note"
    if re.match(r"^\s*(?:chapter|ch\.)\s*(?:[0-9]+|[ivxlc]+\b)", t, re.I):
        return "chapterN"
    if re.match(r"^\s*[0-9０-９]{1,4}\s*[、.．:：]", t):
        return "N、"
    if re.match(rf"^\s*[{NUM_CHARS}]{{1,6}}\s*[、.．:：]", t) and not re.match(r"^\s*[0-9０-９]", t):
        return "汉N、"
    if re.match(rf"^\s*[（(]{_NN}{{1,4}}[)）]", t):
        return "(N)"
    if re.fullmatch(r"\s*[0-9０-９]{1,4}\s*", t):
        return "N"
    return "other"


_ROMAN_VAL = {"i": 1, "v": 5, "x": 10, "l": 50, "c": 100}


def _roman(s):
    s = s.lower()
    tot = 0
    for k, ch in enumerate(s):
        v = _ROMAN_VAL.get(ch, 0)
        tot += -v if k + 1 < len(s) and _ROMAN_VAL.get(s[k + 1], 0) > v else v
    return tot or None


def _num_of(t):
    """章节序号（第N章 / 第N話 / Chapter N）；取不到返回 None"""
    t = t or ""
    m = _CHAP_NUM.match(t)
    if m:
        s = m.group(1).translate(str.maketrans("０１２３４５６７８９", "0123456789"))
        try:
            return int(s)
        except ValueError:
            return cn_to_int(s) or None
    m = re.match(r"^\s*(?:chapter|ch\.)\s*([0-9]+|[ivxlc]+\b)", t, re.I)
    if m:
        return int(m.group(1)) if m.group(1).isdigit() else _roman(m.group(1))
    return None


def _lead_num(t):
    """「4、」「四、」「（4）」「004」这类前置序号的数值；取不到返回 None"""
    m = re.match(rf"^\s*[（(]?\s*({_NN}{{1,6}})\s*(?:[)）]|[、.．:：\s]|$)", t or "")
    if not m:
        return None
    s = m.group(1).translate(str.maketrans("０１２３４５６７８９", "0123456789"))
    if s.isdigit():
        return int(s)
    try:
        return cn_to_int(s) or None
    except Exception:
        return None


def _sentence_like(t):
    return (t.startswith(("“", "「", "『", '"', "‘")) or (t.endswith(("。", "！", "？", "!", "?", "…", "；", "，", "”", "」"))
                                                       and len(t) > 6) or (len(t) > 30 and ("，" in t or "," in t)))


def suggest_toc(entries, num_rule=True, stats=None):
    """
    分析目录，给出优化建议。entries: [dict(key, title, orig, level, checked, source, tag, note)]（按正文顺序）。
    num_rule: 数字规则——书中带序号的标题足够多（≥3 个且占 20% 以上）时：
        · 已勾选、不含任何数字（汉字 / 大写 / 日文 / 阿拉伯 / 全角 / 罗马数字）的标题 → 建议剔除
        · 已勾选、含数字但不在序号位置（如「三年后」）→ 可选：建议剔除（默认不勾）
        · 未勾选、带序号的标题 → 建议加入；只是含数字的短标题 → 可选：建议加入
        序章 / 楔子 / 番外 / 后记 等常见章节名、自定义规则识别的条目不会被剔除。
    感言 / 求票 / 请假 / 更新公告类标题无论是否开启数字规则都会建议剔除。
    stats: 可选 dict，返回 numbered（带序号标题数）、considered、num_rule_on（数字规则是否生效）。
    返回 [dict(key, action, value, reason, weak)]，weak=True 表示把握不大，界面中默认不勾选。action：
        body 设为正文（不是标题）/ check 建议加入 / uncheck 建议剔除 / level 调整级别（value=级别）/ info 仅提示
    """
    stats = {} if stats is None else stats
    out = []
    checked = [e for e in entries if e.get("checked")]

    def text(e):
        return (e.get("orig") or e.get("title") or "").strip()

    pat = {e["key"]: heading_pattern(text(e)) for e in entries}
    main = Counter(pat[e["key"]] for e in checked if pat[e["key"]] not in ("other", "kw", "note"))
    dom, dom_n = (main.most_common(1)[0] if main else (None, 0))
    dom_ok = dom is not None and dom_n >= 3 and dom_n >= 0.5 * max(1, len(checked))
    dom_levels = Counter(e.get("level") for e in checked if pat[e["key"]] == dom)
    dom_level = dom_levels.most_common(1)[0][0] if dom_levels else 1
    has_vol = any(pat[e["key"]] in ("第N卷", "第N部") for e in entries
                  if e.get("checked") or is_numbered(text(e)))
    done = {}

    def sug(e, action, value, reason, weak=False):
        item = {"key": e["key"], "action": action, "value": value, "reason": reason, "weak": bool(weak)}
        if action != "info":
            prev = done.get(e["key"])
            if prev is not None:
                # 「调整级别」可被把握较大的「剔除 / 改回正文」覆盖（如分卷书中的分页续篇）
                if prev["action"] == "level" and action in ("uncheck", "body") and not weak:
                    prev.clear()
                    prev.update(item)
                return
            done[e["key"]] = item
        out.append(item)

    skip_notes = ("多页重复", "与上一条重复", "疑似书名")

    # 数字规则是否生效：带序号的标题（不含句子样的）≥ 3 个，且占候选的 20% 以上
    considered = [e for e in entries if not _sentence_like(text(e)) and len(text(e)) <= 60
                  and pat[e["key"]] != "note" and (e.get("checked") or is_numbered(text(e)))]
    numbered = [e for e in considered if is_numbered(text(e))]
    num_on = bool(num_rule) and len(numbered) >= 3 and len(numbered) >= 0.2 * max(1, len(considered))
    stats.update(numbered=len(numbered), considered=len(considered), num_rule_on=num_on, num_rule=bool(num_rule))
    if num_on:
        npat = Counter(pat[e["key"]] for e in numbered if pat[e["key"]] not in ("other", "kw", "note"))
        if npat and not dom_ok:
            dom, dom_n = npat.most_common(1)[0]
            dom_ok = dom_n >= 3
            lv = Counter(e.get("level") for e in numbered if pat[e["key"]] == dom and e.get("checked"))
            dom_level = lv.most_common(1)[0][0] if lv else (2 if has_vol and dom != "第N卷" else 1)

    # 补缺：「4、丁」这类标题的序号正好落在前后两章的章号空缺里（如 第3章 … 4、丁 … 第6章），
    # 视为与前后章节同级的正文章节，并在章节号连续性检查中计入
    fill = {}
    if dom_ok and dom in _SEQ_PATTERNS:
        anchors = []                                  # (位置, 章号)，None 表示分卷断点
        for i, e in enumerate(entries):
            p = pat[e["key"]]
            if e.get("checked") and p in ("第N卷", "第N部"):
                anchors.append((i, None))
            elif e.get("checked") and p in _SEQ_PATTERNS:
                n = _num_of(text(e))
                if n is not None:
                    anchors.append((i, n))
        for i, e in enumerate(entries):
            if pat[e["key"]] not in ("N、", "汉N、", "(N)", "N"):
                continue
            v = _lead_num(text(e))
            if v is None:
                continue
            before = [n for j, n in anchors if j < i]
            after = [n for j, n in anchors if j > i]
            prev_n = before[-1] if before else None
            next_n = after[0] if after else None
            if prev_n is not None and next_n is not None and prev_n < v < next_n:
                fill[e["key"]] = v
    fill_unit = ("章" if dom == "chapterN" else dom[-1]) if dom_ok and dom else "章"

    def level_for(e):
        p = pat[e["key"]]
        if e["key"] in fill:
            return dom_level
        if p in ("第N卷", "第N部"):
            return 1
        if dom_ok and p == dom:
            return dom_level
        if p in _SEQ_PATTERNS and dom_ok and dom in _SEQ_PATTERNS:
            return dom_level                                   # 第6話 与 第N章 同级
        if has_vol and p in _SEQ_PATTERNS:
            return 2
        if dom_ok and (dom.startswith("第N") or dom == "chapterN") and p in ("N、", "汉N、", "(N)", "N"):
            return min(6, dom_level + 1)
        return dom_level if dom_ok else (2 if has_vol else 1)

    # 1) 不像标题的条目 → 正文
    for e in checked:
        t = text(e)
        p = pat[e["key"]]
        if p in _SEQ_PATTERNS + ("第N卷", "kw") and len(t) <= 40 and not t.endswith(("。", "！", "？")):
            continue
        if t.startswith(("“", "「", "『", '"', "‘")):
            sug(e, "body", None, "以引号开头，像对话")
        elif t.endswith(("。", "！", "？", "!", "?", "…", "；", "，", "”", "」")) and len(t) > 6:
            sug(e, "body", None, "以句末标点结尾，像正文句子")
        elif len(t) > 30 and ("，" in t or "," in t):
            sug(e, "body", None, "较长且含逗号，像正文段落")
        elif len(t) <= 1 and not has_number(t):
            sug(e, "body", None, "只有一个字符")
        elif p == "N" and dom != "N" and dom_ok and not num_on:
            sug(e, "body", None, "只有数字（可能是页码）")
    # 2) 感言 / 求票 / 请假 / 公告 → 剔除（不受数字规则开关影响）
    for e in checked:
        if pat[e["key"]] == "note" and e.get("source") != "自定义":
            sug(e, "uncheck", None, "作者感言 / 求票 / 请假 / 公告类，不是正文章节")
    # 3) 数字规则
    if num_on:
        for e in checked:
            t = text(e)
            if pat[e["key"]] in ("kw", "note") or e.get("source") == "自定义" or is_preface_title(t):
                continue                     # 序 / 后记 / 编者序 / 译者后记 等本来就不带序号，不建议剔除
            if not has_number(t):
                sug(e, "uncheck", None, f"不含数字（书中 {len(numbered)} 个标题带序号）")
            elif not is_numbered(t) and dom_ok:
                sug(e, "uncheck", None, "含数字但不在序号位置，可能不是章节（可选）", weak=True)
        for e in entries:
            if e.get("checked"):
                continue
            t = text(e)
            p = pat[e["key"]]
            if (e.get("note") or "").startswith(skip_notes) or _sentence_like(t) or len(t) > 40 or p == "note":
                continue
            if e["key"] in fill:
                sug(e, "check", level_for(e), f"带序号，正好补上第 {fill[e['key']]} {fill_unit}的空缺（与前后章节同级）")
            elif is_numbered(t):
                sug(e, "check", level_for(e), "带序号" + (f"（{p}）" if p != "other" else ""))
            elif p == "kw":
                sug(e, "check", level_for(e) if dom_ok else 1, "常见的章节名称（序章 / 番外 / 后记 等）")
            elif has_number(t) and len(t) <= 20:
                sug(e, "check", level_for(e), "标题含数字（可选）", weak=True)
    # 4) 与主流格式一致却没勾选的 → 勾选；疑似标题成批出现 → 勾选
    hint_groups = Counter(pat[e["key"]] for e in entries if not e.get("checked") and "疑似标题" in (e.get("note") or "")
                          and pat[e["key"]] not in ("other", "note"))
    for e in entries:
        if e.get("checked"):
            continue
        note = e.get("note") or ""
        if note.startswith(skip_notes):
            continue
        p = pat[e["key"]]
        t = text(e)
        if t.endswith(("。", "！", "？", "，")) or len(t) > 40 or p == "note":
            continue
        if dom_ok and p == dom:
            sug(e, "check", dom_level, f"与其他 {dom_n} 个标题格式一致（{dom}）")
        elif "疑似标题" in note and p != "other" and hint_groups[p] >= 3:
            lv = min(6, dom_level + 1) if dom_ok else (2 if has_vol else 1)
            sug(e, "check", lv, f"同类编号格式的疑似标题共 {hint_groups[p]} 个" + ("（作为小节）" if dom_ok else ""))
        elif "疑似标题" in note and p == "kw":
            sug(e, "check", 1, "常见的章节名称（序章 / 番外 / 后记 等）")
    # 5) 级别
    for e in checked:
        if e["key"] in done:
            continue
        p = pat[e["key"]]
        if has_vol and p in ("第N卷", "第N部") and e.get("level") != 1:
            sug(e, "level", 1, "卷应为 1 级")
        elif has_vol and p in _SEQ_PATTERNS and e.get("level") == 1:
            sug(e, "level", 2, "有分卷时，章应为卷下的 2 级")
        elif e["key"] in fill and e.get("level") != dom_level:
            sug(e, "level", dom_level, f"序号补上第 {fill[e['key']]} {fill_unit}的空缺，应与前后章节同级")
        elif not has_vol and dom_ok and p == dom and e.get("level") != dom_level:
            sug(e, "level", dom_level, f"同类标题大多是 {dom_level} 级")
    # 6) 章节号连续性（按应用建议后的目录计算；第N章 / 第N話 / Chapter N 合并计算）
    if dom_ok and dom in _SEQ_PATTERNS:
        unit = "章" if dom == "chapterN" else dom[-1]
        act = {}
        for o in out:
            if o["action"] != "info" and not o["weak"]:
                act[o["key"]] = o["action"]
        final = [e for e in entries
                 if (e.get("checked") and act.get(e["key"]) not in ("uncheck", "body")) or act.get(e["key"]) == "check"]
        prev, prev_t = None, ""
        for e in final:
            p = pat[e["key"]]
            if p in ("第N卷", "第N部"):
                prev = None          # 分卷后章节号可能重新开始
                continue
            if p not in _SEQ_PATTERNS and e["key"] not in fill:
                continue
            t = text(e)
            n = fill[e["key"]] if e["key"] in fill else _num_of(t)
            if n is None:
                continue
            if prev is not None:
                if n == prev:
                    if e["key"] not in done or done[e["key"]]["action"] == "level":
                        same = _dedup_key(re.sub(r"[（(][上中下终終完续續\d一二三四五]+[)）]\s*$", "", t)) == \
                            _dedup_key(re.sub(r"[（(][上中下终終完续續\d一二三四五]+[)）]\s*$", "", prev_t))
                        sug(e, "uncheck", None, f"章节号与上一条相同（第 {n} {unit}），可能是分页续篇" + ("" if same else "（可选）"),
                            weak=not same)
                elif n > prev + 1:
                    miss = f"{prev + 1}" if n == prev + 2 else f"{prev + 1}～{n - 1}"
                    sug(e, "info", None, f"前面缺少第 {miss} {unit}（源文件可能缺页）")
                elif n < prev and n != 1:
                    sug(e, "info", None, f"章节号倒退（上一条是第 {prev} {unit}），顺序可能有误")
            prev, prev_t = n, t
    order = {e["key"]: i for i, e in enumerate(entries)}
    out.sort(key=lambda o: order.get(o["key"], 0))
    return out


# ----------------------------------------------------------------------------- 预览双击 → 编辑区定位
_LOC_TAG = re.compile(r"<[^>]*>?")
_LOC_ENT = re.compile(r"&(?:#\d{1,7}|#[xX][0-9a-fA-F]{1,6}|[A-Za-z][A-Za-z0-9]{1,31});")


def _plain_with_map(src, is_html):
    """编辑区文本 → (显示出来的文字, 每个字对应的原文位置)。HTML 模式去掉标签、还原 &amp; 之类的实体"""
    if not is_html:
        return src, None
    out, mp = [], []
    i, n = 0, len(src)
    while i < n:
        ch = src[i]
        if ch == "<":
            m = _LOC_TAG.match(src, i)
            i = m.end()
            continue
        if ch == "&":
            m = _LOC_ENT.match(src, i)
            if m:
                for d in _html.unescape(m.group(0)):
                    out.append(d)
                    mp.append(i)
                i = m.end()
                continue
        out.append(ch)
        mp.append(i)
        i += 1
    return "".join(out), mp


def locate_click(src, off=-1, after="", before="", is_html=False):
    """预览里双击的位置 → 编辑区这一段文字里的光标位置（相对 src 开头的字符数）。
    src：这一段在编辑区里的文字（多行用 \n 连接）；off：双击处在预览这一段里的第几个字（-1 = 不知道）；
    after / before：预览里双击处后面 / 前面的几个字。先找后面的字，再找前面的字，越找越短；
    有多处相同时取离 off 最近的一处。都找不到时返回 None（光标放在段首）"""
    plain, mp = _plain_with_map(src or "", is_html)

    def raw(i):
        if mp is None:
            return max(0, min(i, len(src)))
        return mp[i] if i < len(mp) else len(src)

    def norm_snip(s):
        return (s or "").replace("\u2029", "\n").replace("\xa0", " ")

    after = norm_snip(after).split("\n")[0]
    before = norm_snip(before).split("\n")[-1]
    text = plain.replace("\xa0", " ")
    for L in (8, 6, 4, 3, 2, 1):
        for snip, tail in ((after[:L], False), (before[-L:] if before else "", True)):
            if not snip.strip():
                continue
            hits = [m.start() + (len(snip) if tail else 0) for m in re.finditer(re.escape(snip), text)]
            if hits:
                best = min(hits, key=lambda h: abs(h - off)) if off is not None and off >= 0 else hits[0]
                return raw(best)
    if not after.strip() and before.strip():
        return len(src)                    # 双击在段尾空白处：光标放到段尾
    return None


# ----------------------------------------------------------------------------- 主处理流程

# ----------------------------------------------------------------------------- 繁简转换（OpenCC）
# 需要 opencc-python-reimplemented（纯 Python，Windows 上不用编译）；也兼容官方的 opencc 包。没装时不转换、只提示。
CHINESE_MODES = (
    ("none", "不转换"),
    ("t2s", "繁体 → 简体"),
    ("tw2sp", "台湾繁体 → 大陆简体（含常用词，如 滑鼠→鼠标）"),
    ("hk2s", "香港繁体 → 简体"),
    ("s2t", "简体 → 繁体"),
    ("s2twp", "简体 → 台湾繁体（含常用词）"),
)
CHINESE_LANG = {"t2s": "zh-CN", "tw2sp": "zh-CN", "hk2s": "zh-CN", "s2t": "zh-TW", "s2twp": "zh-TW"}
_CC_CACHE = {}
_CC_ERRORS = {}
_CC_LOCK = threading.Lock()
_CJK_RE = re.compile("[\u3400-\u9fff\uf900-\ufaff\U00020000-\U0002fa1f]")
_CC_SEP = "\ue000"            # 批量转换时的分隔符（私用区字符，OpenCC 原样保留）
_CC_META = {"author", "description", "keywords", "title", "subject", "og:title", "og:description",
            "dc.title", "dc.creator", "dc.description", "book_name", "book_author", "og:novel:book_name",
            "og:novel:author"}


def chinese_converter(mode):
    """返回 convert(str) -> str；mode 为 none / 无效、或没有安装 OpenCC 时返回 None（原因见 chinese_error）"""
    mode = (mode or "none").strip()
    if mode == "none" or mode not in dict(CHINESE_MODES):
        return None
    with _CC_LOCK:
        if mode in _CC_CACHE:
            return _CC_CACHE[mode]
        fn, err = None, ""
        try:
            from opencc import OpenCC
        except Exception as e:  # noqa
            err = f"没有安装繁简转换组件 opencc-python-reimplemented（{type(e).__name__}）"
        else:
            for cfg in (mode, mode + ".json"):        # opencc-python-reimplemented 用 't2s'；官方旧版用 't2s.json'
                try:
                    cc = OpenCC(cfg)
                    cc.convert("測試")
                    fn = cc.convert
                    break
                except Exception as e:  # noqa
                    err = f"繁简转换组件无法加载「{mode}」（{type(e).__name__}: {e}）"
        _CC_CACHE[mode] = fn
        _CC_ERRORS[mode] = "" if fn else err
        return fn


def chinese_error(mode):
    """chinese_converter(mode) 失败的原因（成功或不需要转换时为空）"""
    chinese_converter(mode)
    return _CC_ERRORS.get((mode or "none").strip(), "")


def chinese_available():
    return chinese_converter("t2s") is not None


def convert_chinese_text(text, mode):
    """转换一段纯文字（书名、作者等）；不需要 / 无法转换时原样返回"""
    fn = chinese_converter(mode)
    if not fn or not text or not _CJK_RE.search(text):
        return text
    try:
        return fn(text)
    except Exception:  # noqa
        return text


def _cc_batch(fn, texts, limit=200000):
    """批量转换：拼成大段一起转（快很多），分隔符对不上时逐条转"""
    out, i, n = [], 0, len(texts)
    while i < n:
        j, size = i, 0
        while j < n and (j == i or size + len(texts[j]) < limit):
            size += len(texts[j]) + 1
            j += 1
        chunk = texts[i:j]
        parts = None
        if not any(_CC_SEP in t for t in chunk):
            try:
                parts = fn(_CC_SEP.join(chunk)).split(_CC_SEP)
            except Exception:  # noqa
                parts = None
        if parts is None or len(parts) != len(chunk):
            parts = []
            for t in chunk:
                try:
                    parts.append(fn(t))
                except Exception:  # noqa
                    parts.append(t)
        out.extend(parts)
        i = j
    return out


def convert_chinese_tree(soup, mode):
    """把解析树里的文字（正文、<title>、图片 alt / title、书名作者等 <meta>）做繁简转换。
    标签、属性名、链接地址、图片路径、CSS、脚本都不动。返回改动的文字片段数；没装 OpenCC 返回 -1"""
    fn = chinese_converter(mode)
    if fn is None:
        return 0 if (mode or "none") == "none" else -1
    nodes = []
    for st in soup.find_all(string=True):
        if isinstance(st, (Comment, Doctype, Declaration, ProcessingInstruction)):
            continue
        par = st.parent
        if par is not None and par.name in ("script", "style"):
            continue
        if _CJK_RE.search(st):
            nodes.append(st)
    attrs = []
    for t in soup.find_all(True):
        if t.name == "meta":
            key = str(t.get("name") or t.get("property") or "").strip().lower()
            if key in _CC_META and isinstance(t.get("content"), str):
                attrs.append((t, "content"))
            continue
        for a in ("alt", "title"):
            v = t.attrs.get(a)
            if isinstance(v, str) and _CJK_RE.search(v):
                attrs.append((t, a))
    texts = [str(x) for x in nodes] + [t[a] for t, a in attrs]
    if not texts:
        return 0
    conv = _cc_batch(fn, texts)
    changed = 0
    for st, old, new in zip(nodes, texts, conv):
        if new != old:
            st.replace_with(type(st)(new))
            changed += 1
    for (t, a), old, new in zip(attrs, texts[len(nodes):], conv[len(nodes):]):
        if new != old:
            t[a] = new
            changed += 1
    return changed


def process_files(files, opts, want_images=True, progress=None, log=None):
    log = log or (lambda m: None)
    res = ProcessResult()
    if not want_images:
        try:
            res.img_refs = 0
        except Exception:  # noqa
            pass
    chapter_re = None
    if opts.use_regex and (opts.chapter_regex or "").strip():
        chapter_re = compile_regex(opts.chapter_regex, re.I)
        if chapter_re is None:
            log("⚠ 章节正则无效，已忽略")
    remove_re = None
    if (opts.remove_text_regex or "").strip():
        remove_re = compile_regex(opts.remove_text_regex)
        if remove_re is None:
            log("⚠ 「删除段落」正则无效，已忽略")
    levels = {int(x) for x in (opts.heading_levels or [])}
    path_index = {_norm_path(p): i for i, p in enumerate(files)}
    idmaps = [dict() for _ in files]
    used_ids, links = set(), []
    ctx = {"img_cache": {}, "warned": set(), "log": log}
    n_files = len(files)
    forced = None if (opts.encoding or "自动") in ("", "自动", "auto") else opts.encoding
    cc_mode = (getattr(opts, "chinese_convert", "none") or "none").strip()
    keep_toc = bool(getattr(opts, "keep_epub_toc", False))
    res.toc_locked = keep_toc and n_files > 0

    for i, path in enumerate(files):
        if progress:
            progress(i, n_files, os.path.basename(path))
        base_dir = os.path.dirname(os.path.abspath(path))
        marker_id = f"f{i}-start"
        used_ids.add(marker_id)
        try:
            with open(path, "rb") as fh:
                raw = fh.read()
        except OSError as e:
            log(f"✖ 无法读取：{path}（{e}）")
            res.toc_locked = False
            res.metas.append(FileMeta())
            res.encodings.append("读取失败")
            res.file_blocks.append([new_tag("div", id=marker_id, class_="file-start")])
            continue
        if path.lower().endswith(JSON_EXTS):
            jinfo = {}
            try:
                text, enc = json_to_html(raw, forced, jinfo, cjk_punct=getattr(opts, "cjk_punct", True),
                                             pseudo=getattr(opts, "pseudo_heading", "auto"),
                                             front=getattr(opts, "front_matter", True),
                                             fonts=getattr(opts, "keep_fonts", True)), "JSON"
                if jinfo.get("cover") and not want_images and res.first_image is None:
                    res.first_image = load_image(jinfo["cover"], base_dir, False, ctx)   # JSON 的封面字段 → 建议封面
                jn = os.path.basename(path)
                if jinfo.get("mode") == "text":
                    log(f"⚠ {jn}：没有识别到章节结构，已把其中的文字按正文导入（可用章节正则 / 额外识别规则补充目录）")
                else:
                    keys = "，".join(f"{a}字段「{b}」" for a, b in (("标题", jinfo.get("title_key")),
                                                                   ("正文", jinfo.get("content_key"))) if b)
                    log(f"ℹ {jn}：JSON 识别到 {jinfo.get('chapters', 0)} 个章节标题" + (f"（{keys}）" if keys else "")
                        + ("，按页 / 文字块结构处理" if jinfo.get("structure") == "doc" else "")
                        + ("，按 MinerU 版面信息处理" if jinfo.get("structure") == "mineru" else ""))
                mu = jinfo.get("mineru") or {}
                if mu:
                    extra = [f"{lab} {mu[k]} {unit}" for k, lab, unit in (
                        ("pages", "共", "页"), ("verse", "诗行 / 歌词", "行（按诗歌排版）"),
                        ("punct_fixed", "中文里的半角标点改为全角", "处"), ("images", "插图", "张"),
                        ("toc_dropped", "跳过原书目录", "行")) if mu.get(k)]
                    if extra:
                        log(f"ℹ {jn}：MinerU " + "，".join(extra))
                done = [f"{lab} {jinfo[k]} 处" for k, lab in (
                    ("page_numbers", "去掉页码"), ("headers", "去掉页眉页脚"), ("dropped", "跳过页眉页脚块"),
                    ("joined", "接回跨页断句"), ("dups", "去掉重复段落")) if jinfo.get(k)]
                if jinfo.get("notes"):
                    done.append(f"注释 {jinfo['notes']} 条（其中 {jinfo.get('notes_linked', 0)} 条已和正文角标链接），已放到各章末尾")
                if done:
                    log(f"ℹ {jn}：" + "；".join(done))
            except Exception as e:  # noqa
                log(f"⚠ {os.path.basename(path)}：JSON 无法解析（{e}），已按空文件处理")
                text, enc = "<html><body></body></html>", "JSON 解析失败"
        elif path.lower().endswith(EPUB_EXTS):
            einfo = {}
            en = os.path.basename(path)
            try:
                text, enc = epub_to_html(raw, einfo), "EPUB"
                if einfo.get("cover") and not want_images and res.first_image is None:
                    res.first_image = load_image(einfo["cover"], base_dir, False, ctx)   # EPUB 原封面 → 建议封面
                if einfo.get("chapters"):
                    msg = f"ℹ {en}：按 EPUB 自带目录识别到 {einfo['chapters']} 个标题（{einfo.get('parts', 0)} 个分段）"
                    if einfo.get("inserted"):
                        msg += f"，其中 {einfo['inserted']} 个目录项在正文里没有标题文字，已在相应位置补上标题"
                    log(msg)
                else:
                    log(f"⚠ {en}：EPUB 没有可用的目录，已按正文里的标题识别（可用章节正则 / 额外识别规则补充）")
                if einfo.get("skipped"):
                    kinds = Counter(w for _p, w in einfo["skipped"])
                    log(f"ℹ {en}：没有导入 " + "、".join(f"{w} {n} 页" for w, n in kinds.items())
                        + "（生成时会按当前设置重新生成）")
                if einfo.get("toc_gone"):
                    log(f"ℹ {en}：有 {einfo['toc_gone']} 个目录项指向封面 / 目录页或不存在的文件，已忽略")
            except Exception as e:  # noqa
                log(f"⚠ {en}：EPUB 无法读取（{e}），已按空文件处理")
                text, enc, einfo = "<html><body></body></html>", "EPUB 读取失败", {}
            res._epub_file = bool(einfo.get("chapters"))
            res._epub_own = bool(einfo.get("own"))
        else:
            text, enc = decode_bytes(raw, forced)
        if not path.lower().endswith(EPUB_EXTS):
            res._epub_file = False
            res._epub_own = False
        if keep_toc and not res._epub_file:
            if res.toc_locked:
                log(f"⚠ {os.path.basename(path)}：不是带目录的 EPUB，「沿用原书目录」对这次的文件不起作用，"
                    "目录仍按标题识别，可以编辑")
            res.toc_locked = False
        res.encodings.append(enc)
        soup = BeautifulSoup(text, PARSER)
        if cc_mode != "none":
            n_cc = convert_chinese_tree(soup, cc_mode)
            if n_cc < 0:
                _warn_once(ctx, "chinese", f"⚠ {chinese_error(cc_mode)}，这次没有做繁简转换。"
                                           "请运行 setup_env.bat（或 start.bat 里的「准备环境」）补装，"
                                           "或执行 pip install opencc-python-reimplemented")
            else:
                ctx["cc"] = ctx.get("cc", 0) + n_cc
        res.metas.append(extract_file_meta(soup, want_text=i < 3))

        root = None
        sel = (opts.content_selector or "").strip()
        if sel:
            try:
                root = soup.select_one(sel)
            except Exception as e:
                _warn_once(ctx, "csel", f"⚠ 「正文选择器」无效，已忽略：{e}")
            if root is None:
                log(f"⚠ {os.path.basename(path)}：未匹配到正文选择器「{sel}」，已使用整个页面")
        if root is None:
            root = soup.body or soup

        src_css = collect_source_css(soup, base_dir, ctx) if opts.use_source_css else []
        clean_tree(root, opts, remove_re, ctx)
        n_tr = strip_source_trailer(root)
        if n_tr:
            log(f"ℹ {os.path.basename(path)}：已删掉文末 Anna's Archive（读秀）附加的说明和文件信息（{n_tr} 段），不放进正文")
        if src_css:
            apply_css_rules(root, src_css)
        process_images(root, base_dir, opts, want_images, res, ctx)
        _pre_mark(root, res)
        clean_attrs(root, opts, i, idmaps[i], used_ids, keep_ids=bool(getattr(res, "_epub_own", False)))
        detect_candidates(root, path, i, opts, levels, chapter_re, used_ids, res)
        collect_links(root, i, base_dir, path_index, links)

        kids = list(root.contents)
        for k in kids:
            k.extract()
        blocks = group_inline(kids)
        fb = []
        if opts.file_separator and i > 0:
            fb.append(new_tag("hr", class_="file-sep"))
        fb.append(new_tag("div", id=marker_id, class_="file-start"))
        fb.extend(blocks)
        res.file_blocks.append(fb)

    referenced = set()
    for a, j, frag in links:
        if not _alive(a):
            continue
        nid = idmaps[j].get(frag) if frag else f"f{j}-start"
        if nid is None and frag:
            nid = f"f{j}-start"
        a["href"] = "#" + nid
        referenced.add(nid)

    # 展开外层容器（如 <div id="content">），让正文成为段落级的扁平序列，便于拆分、接缝检查与手动校对
    keep = referenced | set(res.elements)
    for k, fb in enumerate(res.file_blocks):
        res.file_blocks[k] = flatten_blocks(fb, keep)

    if ctx.get("notes"):
        log(f"ℹ 已删除 {ctx['notes']} 处注释 / 注释角标")
    if ctx.get("cc"):
        log(f"ℹ 繁简转换（{dict(CHINESE_MODES).get(cc_mode, cc_mode)}）：改动了 {ctx['cc']} 处文字")
    apply_defaults(res.candidates, n_files)
    k = mark_page_numbers(res.candidates)
    if k:
        log(f"ℹ 有 {k} 处单独的数字疑似页码，已在目录中标出、不勾选")
    assign_levels(res.candidates)
    if want_images and res.missing_images:
        log(f"⚠ 有 {res.missing_images} 张图片无法获取（文件不存在或为网络图片），已用替代文字/移除")
    if progress:
        progress(n_files, n_files, "处理完成")
    return res


def _fallback_heading_level(cands, opts, log=None):
    """设置里选的标题级别（默认 H1）在书里没有（或只用于书名）时，改用书中最上层的标题标签作为章节：
    例如整本书用 <h2> 写章节名，「风起」「云涌」这类没有编号的章节名也能直接进目录。"""
    sel = sorted({int(x) for x in (opts.heading_levels or []) if 1 <= int(x) <= 6})
    if not sel:
        return 0
    hc = [c for c in cands if c.tag in HEADINGS and c.source not in FIXED_SOURCES + ("自定义",)]
    hch = [c for c in hc if c.checked and c.source.startswith("H")]
    lone = None
    if hch:
        # 全书只有开头这一个所选级别的标题（如 <h1>书名</h1>，章节都用 <h3>）：它是书名，不是章节
        c0 = hch[0]
        if (len(hch) == 1 and cands[0] is c0 and c0.file_index == 0 and not is_numbered(c0.text)
                and not is_keyword_title(c0.text) and not is_meta_line(c0.text)):
            lone = c0
        else:
            return 0
    if any(c.source in FIXED_SOURCES for c in cands):
        return 0
    if lone is not None:
        # 低一级的章节标题已经靠「第N章」等编号勾上了：开头这个孤零零的标题就是书名
        lt = int(lone.tag[1])
        rx = [c for c in hc if c.source == "正则" and c.checked and int(c.tag[1]) > lt]
        if len(rx) >= 2:
            lone.checked, lone.note = False, "疑似书名（全书只有这一个，章节用的是更低级的标题）"
            if log:
                log(f"ℹ 开头的「{lone.text[:20]}」是全书唯一的 H{lt}，章节用的是更低级的标题，已当作书名、不放进目录")
            return 0
    sug = [c for c in hc if c.source == "建议" and c.note == "疑似标题（请确认）"]
    cnt = Counter(int(c.tag[1]) for c in sug)
    none_checked = not any(c.checked for c in cands)
    tops = sorted(t for t, k in cnt.items() if (k >= 2 or none_checked) and t > sel[0])
    if not tops:
        return 0
    t0 = tops[0]
    want = {t0 + (lv - sel[0]) for lv in sel}
    n = 0
    for c in sug:
        if int(c.tag[1]) in want and not is_meta_line(c.text):
            c.source, c.hint, c.checked, c.note = c.tag.upper(), False, True, ""
            n += 1
    if n and lone is not None:
        lone.checked, lone.note = False, "疑似书名（全书只有这一个，章节用的是更低级的标题）"
    if n and log:
        names = "、".join(f"H{x}" for x in sel)
        head = f"书中的 {names} 只有开头的书名「{lone.text[:20]}」" if lone is not None else f"书中没有 {names} 章节标题"
        log(f"ℹ {head}，已改用 " + "、".join(f"H{x}" for x in sorted(want) if x <= 6)
            + f" 作为章节标题（{n} 个）；如不需要，可在「标题标签」里调整")
    return n


def scan_files(files, opts, progress=None, log=None):
    e = _process_cached(files, opts, want_images=False, progress=progress, log=log)
    res = replace(e.res, candidates=[replace(c) for c in e.res.candidates])   # 缓存只读：候选条目用副本
    titles, authors = guess_metadata(res.metas, files)
    cc_mode = getattr(opts, "chinese_convert", "none") or "none"
    if cc_mode != "none":   # 从文件名 / 文件夹名猜出的书名、作者也转换（正文里的在读取时已经转过）
        titles = list(dict.fromkeys(convert_chinese_text(t, cc_mode) for t in titles))
        authors = list(dict.fromkeys(convert_chinese_text(a, cc_mode) for a in authors))
    if titles:   # 正文开头的书名标题（书名页）默认不放进目录
        tk = _dedup_key(titles[0])

        def _evidence(fm):
            vals = [fm.title] + [str(v) for v in fm.metas.values()] + list(fm.title_hints)
            if any(tk and tk in _dedup_key(v) for v in vals if v):
                return True
            ls = fm.lines[:20]
            for j, line in enumerate(ls):         # 书名页：标题下方几行内有「作者：」
                if _dedup_key(line) == tk and any(_author_from_text(x) for x in ls[j + 1:j + 4] if len(x) <= 60):
                    return True
            return False
        if not any(_evidence(fm) for fm in res.metas[:3]):
            tk = ""                                 # 书名只是从这个标题本身猜出来的：它就是章节，不是书名页
            if len(titles) > 1 and any(_dedup_key(cd.text) == _dedup_key(titles[0]) for cd in res.candidates):
                titles = titles[1:] + titles[:1]   # 章节名不宜当书名：优先用文件夹名 / 文件名
        # 只看第一个文件开头的前 2 个目录项；带章节编号的标题（第1話、Chapter 2…）永远不是书名页
        head = [cd for cd in res.candidates if cd.file_index == 0][:2]
        for cd in head:
            if (tk and cd.checked and cd.source not in FIXED_SOURCES and _dedup_key(cd.text) == tk
                    and not is_numbered(cd.text)):
                cd.checked, cd.note = False, "疑似书名"
    _fallback_heading_level(res.candidates, opts, log)
    assign_levels(res.candidates)          # 书名 / 改用的标题级别确定后重新计算目录级别
    if res.toc_locked:     # 沿用原书目录：全部照原书勾选，级别用原书目录的层级
        for cd in res.candidates:
            cd.checked, cd.hint = True, False
            if cd.note == "疑似书名":
                cd.note = ""
    return ScanResult(files=list(files), candidates=res.candidates, metas=res.metas, titles=titles,
                      authors=authors, first_image=res.first_image, encodings=res.encodings,
                      toc_locked=bool(res.toc_locked))


# ----------------------------------------------------------------------------- 拆分与输出
def block_ids(b):
    if not isinstance(b, Tag):
        return []
    ids = [b["id"]] if b.get("id") else []
    for t in b.descendants:
        if isinstance(t, Tag):
            v = t.attrs.get("id")
            if v is not None:
                ids.append(v)
    return ids


def _has_content(b):
    if isinstance(b, NavigableString):
        return bool(b.strip())
    if b.name == "hr":
        return False
    return bool(b.get_text().strip()) or b.name == "img" or b.find("img") is not None


def _has_block_child(b):
    return any(isinstance(c, Tag) and c.name in BLOCK_TAGS for c in b.children)


def flatten_blocks(blocks, keep_ids):
    """递归展开含有块级子元素的容器；丢弃空块。容器 id 若被引用则保留为空锚点。"""
    out = []
    for b in blocks:
        if isinstance(b, NavigableString):
            if b.strip():
                out.extend(group_inline([b]))
            continue
        if b.name in WRAPPER_TAGS and _has_block_child(b):
            wid = b.get("id")
            kids = list(b.contents)
            for k in kids:
                k.extract()
            if wid and wid in keep_ids:
                out.append(new_tag("div", id=wid, class_="anchor"))
            out.extend(flatten_blocks(group_inline(kids), keep_ids))
        elif b.name not in ("hr", "img", "table") and not b.get_text().strip() and not has_img(b) \
                and not block_ids(b):
            continue
        else:
            out.append(b)
    return out


def xhtml_doc(title, body, lang, css_href="../styles/book.css", body_class=""):
    cls = f' class="{esc(body_class)}"' if body_class else ""
    return (
        '<?xml version="1.0" encoding="utf-8"?>\n<!DOCTYPE html>\n'
        f'<html xmlns="http://www.w3.org/1999/xhtml" xmlns:epub="http://www.idpf.org/2007/ops" '
        f'xml:lang="{esc(lang)}" lang="{esc(lang)}">\n<head>\n<meta charset="utf-8"/>\n'
        f'<title>{esc(title)}</title>\n<link rel="stylesheet" type="text/css" href="{css_href}"/>\n</head>\n'
        f'<body{cls}>\n{body}\n</body>\n</html>\n'
    )


def _xml_error(doc):
    try:
        ET.fromstring(doc.encode("utf-8"))
        return None
    except ET.ParseError as e:
        return str(e)


def _repair_body(body):
    try:
        from lxml import etree, html as lhtml
        frag = lhtml.fragment_fromstring(body or "<p></p>", create_parent="div")
        s = etree.tostring(frag, method="xml", encoding="unicode").strip()
        s = re.sub(r"^<div>", "", s)
        s = re.sub(r"</div>$", "", s)
        return s
    except Exception:
        return None


def _text_only_body(body):
    text = BeautifulSoup(body, "html.parser").get_text("\n")
    return "\n".join(f"<p>{esc(l.strip())}</p>" for l in text.splitlines() if l.strip())


BASE_CSS = """@charset "utf-8";
body { margin: 0 2%; padding: 0; line-height: 1.75; text-align: justify; font-family: serif; widows: 2; orphans: 2; }
p { margin: 0.4em 0; }
h1, h2, h3, h4, h5, h6 { text-align: center; text-indent: 0; line-height: 1.4; margin: 1.4em 0 1em; font-weight: bold; page-break-after: avoid; break-after: avoid; }
h1 { font-size: 1.6em; } h2 { font-size: 1.4em; } h3 { font-size: 1.2em; } h4, h5, h6 { font-size: 1.05em; }
img { max-width: 100%; height: auto; }
p.pic { text-indent: 0; text-align: center; }
.bold { font-weight: bold; }
.italic { font-style: italic; }
.underline { text-decoration: underline; }
.strike { text-decoration: line-through; }
.center { text-align: center; text-indent: 0; }
.left { text-align: left; }
.right { text-align: right; }
.large { font-size: 1.2em; }
.small { font-size: 0.85em; }
div.file-start, div.anchor { margin: 0; padding: 0; }
hr.file-sep { border: 0; border-top: 1px dashed #999; margin: 1.5em 25%; }
blockquote { margin: 0.8em 1.5em; }
table { border-collapse: collapse; margin: 0.5em auto; }
td, th { border: 1px solid #aaa; padding: 0.2em 0.4em; }
pre { white-space: pre-wrap; font-family: monospace; font-size: 0.9em; }
nav#toc ol { list-style-type: none; padding-left: 1.2em; }
nav#toc > ol { padding-left: 0; }
nav#toc li { margin: 0.3em 0; }
nav#toc a { text-decoration: none; }
div.toc-page ol { list-style-type: none; padding-left: 1.2em; margin: 0; }
div.toc-page > ol { padding-left: 0; }
div.toc-page li { margin: 0.45em 0; text-indent: 0; }
div.toc-page a { text-decoration: none; }
h1.toc-title { margin-top: 0.5em; }
body.cover { margin: 0; padding: 0; text-align: center; }
div.cover-page { margin: 0; padding: 0; height: 100%; text-align: center; }
p.caption { text-indent: 0; text-align: center; font-size: 0.85em; margin: 0.2em 0 0.8em; }
hr.footnote-sep { border: 0; border-top: 1px solid #999; width: 30%; margin: 1.5em 0 0.5em 0; }
p.footnote { text-indent: 0; font-size: 0.85em; margin: 0.25em 0; }
a.noteref { text-decoration: none; }
a.noteref sup, sup { font-size: 0.75em; line-height: 0; }
hr.scene { border: 0; text-align: center; margin: 1em 0; }
hr.scene:after { content: "* * *"; }
p.verse { text-indent: 0; margin: 0.1em 0 0.1em 2em; }
p.verse-start { margin-top: 0.8em; }
p.verse-end { margin-bottom: 0.8em; }
div.verse { margin: 0.8em 0 0.8em 2em; }
div.verse p { text-indent: 0; margin: 0.1em 0; }
.xlarge { font-size: 1.45em; }
.xsmall { font-size: 0.75em; }
.ff-kai, p.emph, p.blurb, p.book-author, p.book-translator, p.dedication { font-family: "楷体", "KaiTi", "STKaiti", "Kaiti SC", "AR PL UKai CN", "BiauKai", serif; }
.ff-fangsong { font-family: "仿宋", "FangSong", "STFangsong", "FangSong_GB2312", serif; }
.ff-hei, p.book-publisher { font-family: "黑体", "SimHei", "Heiti SC", "Microsoft YaHei", "PingFang SC", "Noto Sans CJK SC", sans-serif; }
.ff-song { font-family: "宋体", "SimSun", "Songti SC", "Noto Serif CJK SC", serif; }
.ff-li { font-family: "隶书", "LiSu", "STLiti", serif; }
.ff-yuan { font-family: "幼圆", "YouYuan", "Yuanti SC", sans-serif; }
.ff-mono { font-family: monospace; }
p.book-title { text-align: center; text-indent: 0; font-size: 2em; font-weight: bold; line-height: 1.35; letter-spacing: 0.08em; margin: 3em 0 0.5em; }
p.book-orig { text-align: center; text-indent: 0; font-size: 1.1em; font-style: italic; margin: 0 0 0.3em; }
p.book-en-author { text-align: center; text-indent: 0; font-size: 0.9em; letter-spacing: 0.15em; margin: 0 0 0.3em; }
p.book-author { text-align: center; text-indent: 0; font-size: 1.15em; margin: 1.8em 0 0.2em; }
p.book-translator { text-align: center; text-indent: 0; margin: 0.2em 0; }
p.book-en, p.book-note { text-align: center; text-indent: 0; font-size: 0.85em; margin: 0.8em 0 0.2em; }
p.book-publisher { text-align: center; text-indent: 0; letter-spacing: 0.1em; margin: 4em 0 0; }
p.copyright { text-align: left; text-indent: 0; font-size: 0.75em; line-height: 1.5; margin: 0.1em 0; }
p.cr-head { font-weight: bold; margin-top: 0.9em; }
p.blurb { margin: 0.9em 0 0.1em; }
p.blurb-src { text-align: right; text-indent: 0; font-size: 0.9em; margin: 0 0 0.6em; }
p.fm-note { text-align: center; text-indent: 0; font-size: 0.9em; }
p.dedication { text-align: center; text-indent: 0; font-style: italic; margin: 30% 0 0; }
.fm-break { page-break-before: always; break-before: page; }
.chapter-start { page-break-before: always; break-before: page; }
hr.page-break { border: 0; margin: 0; height: 0; page-break-after: always; break-after: page; }
h1.chapter-top, h2.chapter-top, h3.chapter-top, h4.chapter-top, h5.chapter-top, h6.chapter-top, p.chapter-top { margin-top: 0; padding-top: 3em; }
p.ph1, p.ph2, p.ph3 { text-align: center; text-indent: 0; font-weight: bold; line-height: 1.4; margin: 1em 0 0.6em; }
p.ph1 { font-size: 1.3em; } p.ph2 { font-size: 1.15em; } p.ph3 { font-size: 1.05em; }
p.emph { text-indent: 0; margin: 0.5em 2em; }
p.verse.emph, p.verse.ph1, p.verse.ph2, p.verse.ph3 { text-align: left; margin: 0.1em 0 0.1em 2em; }
p.verse-start.emph, p.verse-start.ph1, p.verse-start.ph2, p.verse-start.ph3 { margin-top: 0.8em; }
p.verse-end.emph, p.verse-end.ph1, p.verse-end.ph2, p.verse-end.ph3 { margin-bottom: 0.8em; }
"""
INDENT_CSS = "p { text-indent: 2em; }\n"


def _toc_tree(items):
    root = []
    stack = [(0, root)]
    for it in items:
        lvl = it["level"]
        while len(stack) > 1 and stack[-1][0] >= lvl:
            stack.pop()
        node = dict(it, children=[])
        stack[-1][1].append(node)
        stack.append((lvl, node["children"]))
    return root


def _nav_ol(nodes, strip=""):
    s = ["<ol>"]
    for n in nodes:
        href = n["href"][len(strip):] if strip and n["href"].startswith(strip) else n["href"]
        s.append(f'<li><a href="{esc(href)}">{esc(n["title"])}</a>')
        if n["children"]:
            s.append(_nav_ol(n["children"], strip))
        s.append("</li>")
    s.append("</ol>")
    return "".join(s)


def _ncx_points(nodes, counter, depth=1):
    out, maxd = [], depth if nodes else 0
    for n in nodes:
        counter[0] += 1
        po = counter[0]
        out.append(f'<navPoint id="np{po}" playOrder="{po}"><navLabel><text>{esc(n["title"])}</text></navLabel>'
                   f'<content src="{esc(n["href"])}"/>')
        if n["children"]:
            s, d = _ncx_points(n["children"], counter, depth + 1)
            out.append(s)
            maxd = max(maxd, d)
        out.append("</navPoint>")
    return "".join(out), maxd



def book_css(opts):
    return BASE_CSS + (INDENT_CSS if opts.text_indent else "") + body_font_css(opts) + \
        ("\n" + opts.custom_css if opts.custom_css else "")


# ----------------------------------------------------------------------------- 正文统一字体
# (代号, 名称, CSS font-family)
BODY_FONTS = [
    ("", "不指定（跟随阅读器）", ""),
    ("song", "宋体", '"宋体", "SimSun", "Songti SC", "STSong", "Noto Serif CJK SC", "Source Han Serif SC", serif'),
    ("kai", "楷体", '"楷体", "KaiTi", "STKaiti", "Kaiti SC", "AR PL UKai CN", "BiauKai", serif'),
    ("hei", "黑体", '"黑体", "SimHei", "Heiti SC", "STHeiti", "Noto Sans CJK SC", "Source Han Sans SC", sans-serif'),
    ("fangsong", "仿宋", '"仿宋", "FangSong", "STFangsong", "FangSong_GB2312", serif'),
    ("yahei", "微软雅黑", '"Microsoft YaHei", "微软雅黑", "PingFang SC", "Noto Sans CJK SC", sans-serif'),
    ("serif", "衬线体（serif）", "serif"),
    ("sans", "无衬线体（sans-serif）", "sans-serif"),
]
BODY_FONT_NAMES = {k: n for k, n, _f in BODY_FONTS}
FRONT_CLASSES = {"book-title", "book-orig", "book-en-author", "book-author", "book-translator", "book-en", "book-note",
                 "book-publisher", "copyright", "cr-head", "blurb", "blurb-src", "fm-note", "dedication"}
_KEEP_SIZE_CLASSES = {"footnote", "caption", "copyright", "fm-note", "blurb-src", "book-en", "book-note"}
_SIZE_CLASSES = {"xlarge", "large", "small", "xsmall"}
_PSEUDO_HEAD = {"ph1", "ph2", "ph3"}


def body_font_css(opts):
    """正文统一字体的样式：正文（含「引文 / 重点」段落）用选定的字体；标题、书名页按选项决定是否跟着变"""
    fam = next((f for k, _n, f in BODY_FONTS if k == (getattr(opts, "body_font", "") or "")), "")
    if not fam:
        return ""
    out = [f"\nbody, p.emph {{ font-family: {fam}; }}"]       # 正文里的字体类已由 unify_fonts 清掉；留下的属于没选中的标题 / 书名页
    if getattr(opts, "body_font_headings", False):
        out.append(f"h1, h2, h3, h4, h5, h6, p.ph1, p.ph2, p.ph3 {{ font-family: {fam}; }}")
    else:
        out.append("h1, h2, h3, h4, h5, h6, p.ph1, p.ph2, p.ph3 { font-family: serif; }")
    if getattr(opts, "body_font_front", False):
        out.append(f"p.blurb, p.book-author, p.book-translator, p.dedication, p.book-publisher, p.book-title, "
                   f"p.copyright {{ font-family: {fam}; }}")
    return "\n".join(out) + "\n"


def _classes(t):
    c = t.get("class") or []
    return c.split() if isinstance(c, str) else list(c)


def _unify_el(root, sizes, headings):
    """去掉元素里的字体标记（字体类、style 里的 font-family / font、<font>），sizes=True 时连字号一起去掉。返回是否改动"""
    changed = False

    def in_heading(t):
        if headings:
            return False
        return any(getattr(x, "name", None) in HEADINGS or _PSEUDO_HEAD & set(_classes(x) if isinstance(x, Tag) else [])
                   for x in [t] + list(t.parents)[:6] if isinstance(x, Tag))

    keep_size = bool(_KEEP_SIZE_CLASSES & set(_classes(root)))
    for t in [root] + root.find_all(True):
        if in_heading(t):
            continue
        cls = _classes(t)
        new = [c for c in cls if not c.startswith("ff-") and not (sizes and not keep_size and c in _SIZE_CLASSES)]
        if new != cls:
            changed = True
            if new:
                t["class"] = new
            else:
                del t["class"]
        st = t.get("style")
        if st:
            decls = [d for d in str(st).split(";") if d.strip()]
            kd = [d for d in decls if not re.match(r"\s*(?:font-family|font)\s*:", d, re.I)
                  and not (sizes and not keep_size and re.match(r"\s*font-size\s*:", d, re.I))]
            if kd != decls:
                changed = True
                if kd:
                    t["style"] = ";".join(kd)
                else:
                    del t["style"]
        for a in (("face",) + (("size",) if sizes and not keep_size else ())):
            if t.name == "font" and t.get(a) is not None:
                del t[a]
                changed = True
    for t in root.find_all("font"):
        if not in_heading(t):
            t.unwrap()
            changed = True
    if sizes and not keep_size:
        for t in root.find_all(["big", "small"]):
            if not in_heading(t):
                t.unwrap()
                changed = True
    for t in root.find_all("span"):
        if not t.attrs and not in_heading(t):
            t.unwrap()
            changed = True
    return changed


def unify_fonts(items, sizes=True, headings=False, front=False):
    """一键统一正文字体：去掉正文段落里五花八门的字体标记，让全书正文用同一种字体（字体本身由 body_font 样式决定）。
    sizes：同时统一字号（注释、图注、版权页的小字保留）；headings：标题也处理；front：书名页 / 版权页也处理。
    返回 (新序列, 改了几段)。没改的块保持原对象（撤销记录只记改了的）"""
    out, n = list(items), 0
    for k, it in enumerate(out):
        if it.kind != "block" or is_page_break(it):
            continue
        h = it.html
        if not ("ff-" in h or "style=" in h or "<font" in h or "<span" in h
                or (sizes and ("large" in h or "small" in h or "<big" in h))):
            continue
        _soup, root = _root_el(h)
        if root is None:
            continue
        rc = set(_classes(root))
        if not headings and (root.name in HEADINGS or rc & _PSEUDO_HEAD):
            continue
        if not front and rc & FRONT_CLASSES:
            continue
        if _unify_el(root, sizes, headings):
            nh = _BAD_XML.sub("", root.decode(formatter="minimal"))
            if nh != h:
                out[k] = make_item(root, it.file, it.patch)
                n += 1
    return out, n


# ----------------------------------------------------------------------------- 段落分类（预览校对：按分类筛选 / 改分类）
# (键, 名称, 能否手动改成这一类)。页眉 / 页脚 / 页码这三类留在工作稿里方便核对，但生成 EPUB、导出时不输出
PARA_CATS = [
    ("body", "正文", True),
    ("h1", "标题 H1", True), ("h2", "标题 H2", True), ("h3", "标题 H3", True), ("h4", "标题 H4~H6", False),
    ("subhead", "小标题（不进目录）", True),
    ("note", "注释", True),
    ("caption", "图注", True),
    ("quote", "引文 / 重点", True),
    ("verse", "诗歌", True),
    ("front", "书名页", False),
    ("dedication", "献词", True),
    ("copyright", "版权页", True),
    ("header", "页眉（不输出）", True),
    ("footer", "页脚（不输出）", True),
    ("pagenum", "页码（不输出）", True),
    ("image", "图片", False),
    ("table", "表格", False),
    ("list", "列表", False),
    ("pagebreak", "分页", False),
    ("other", "其他", False),
]
PARA_CAT_NAMES = {k: n for k, n, _s in PARA_CATS}
HIDDEN_CATS = {"header": "x-header", "footer": "x-footer", "pagenum": "x-pagenum"}
_HIDDEN_CLASSES = set(HIDDEN_CATS.values())
_CAT_SET_CLASS = {"note": "footnote", "caption": "caption", "quote": "emph", "verse": "verse", "dedication": "dedication",
                  "copyright": "copyright", "subhead": "ph2", **HIDDEN_CATS}
# 决定分类的 class（改分类时先全部去掉，再加上新分类的）
CAT_CLASSES = (_HIDDEN_CLASSES | _PSEUDO_HEAD | FRONT_CLASSES
               | {"footnote", "note", "caption", "emph", "verse", "verse-start", "verse-end", "dedication"})
_NOTE_CLASSES = {"footnote", "note", "footnotes", "endnote", "endnotes", "annotation", "fn"}
_START_TAG = re.compile(r"\s*<([a-zA-Z][a-zA-Z0-9]*)\b([^>]*)>")
_CLASS_ATTR = re.compile(r'\bclass\s*=\s*"([^"]*)"|\bclass\s*=\s*\'([^\']*)\'')
_CAT_TEXT_TAGS = {"p", "div", "blockquote", "aside", "figcaption", "h1", "h2", "h3", "h4", "h5", "h6"}


def block_category(it):
    """工作稿里一项的分类键（见 PARA_CATS）；不是正文块（接缝 / 分隔线 / 空锚点）返回 None。
    只看块的第一个标签和它的 class，不解析整段 HTML（几万段也很快）"""
    if getattr(it, "kind", "block") != "block":
        return None
    h = it.html if hasattr(it, "html") else str(it or "")
    if is_page_break(h):
        return "pagebreak"
    m = _START_TAG.match(h)
    if not m:
        return "body" if (getattr(it, "text", "") or "").strip() else "other"
    tag = m.group(1).lower()
    cm = _CLASS_ATTR.search(m.group(2))
    cls = set((cm.group(1) or cm.group(2) or "").split()) if cm else set()
    if cls & _HIDDEN_CLASSES:
        return next(k for k, c in HIDDEN_CATS.items() if c in cls)
    if tag in ("h1", "h2", "h3"):
        return tag
    if tag in HEADINGS:
        return "h4"
    if cls & _PSEUDO_HEAD:
        return "subhead"
    if cls & _NOTE_CLASSES or tag == "aside" or (tag == "hr" and "footnote-sep" in cls):
        return "note"
    if "caption" in cls or tag == "figcaption":
        return "caption"
    if cls & {"copyright", "cr-head"}:
        return "copyright"
    if "dedication" in cls:
        return "dedication"
    if cls & FRONT_CLASSES:
        return "front"
    if cls & {"verse", "verse-start", "verse-end"}:
        return "verse"
    if "emph" in cls or tag == "blockquote":
        return "quote"
    text = (getattr(it, "text", None) if hasattr(it, "text") else None)
    if text is None:
        text = re.sub(r"<[^>]+>", "", h)
    if "<img" in h and not text.strip():
        return "image"
    if tag == "table":
        return "table"
    if tag in ("ul", "ol", "dl", "li"):
        return "list"
    if tag in ("p", "div") and text.strip():
        return "body"
    return "other"


def is_hidden_item(it):
    """标成页眉 / 页脚 / 页码的段落：留在工作稿里，生成 EPUB、导出时去掉"""
    return getattr(it, "kind", "") == "block" and block_category(it) in HIDDEN_CATS


def doc_categories(items):
    """[分类键或 None]，与 items 一一对应"""
    return [block_category(it) for it in items]


def suspect_furniture(items, cats=None):
    """还在正文里的疑似页眉页脚 / 页码：{"repeat": {位置: 说明}, "pagenum": {位置}}"""
    cats = cats if cats is not None else doc_categories(items)
    rep = {}
    for g in find_repeats(items):
        if g["kind"] == "重复" and not g["noise"]:
            continue
        for k in g["items"]:
            if cats[k] == "body":
                rep[k] = f"{g['kind']}：在 {g['files']} 个文件里出现 {g['count']} 次"
    pn = set()
    for k, it in enumerate(items):
        if cats[k] != "body":
            continue
        t = (it.text or "").strip()
        if t and len(t) <= 16 and (is_page_like(t) or is_bare_number(t)):
            pn.add(k)
    return {"repeat": rep, "pagenum": pn}


def doc_set_category(items, ks, cat):
    """把 ks 这些位置的段落改成分类 cat（PARA_CATS 里可手动设置的）。标题类只改标签（目录由界面同步）。
    返回 (新序列, 改了几段, 跳过几段)。图片、表格、列表、分页这些块不改"""
    if cat not in PARA_CAT_NAMES or not dict((k, s) for k, _n, s in PARA_CATS)[cat]:
        raise ValueError(f"不能手动设成这一类：{cat}")
    out, n, skipped = list(items), 0, 0
    for k in sorted(set(ks)):
        if not (0 <= k < len(out)) or out[k].kind != "block" or is_page_break(out[k]):
            skipped += 1
            continue
        it = out[k]
        _soup, root = _root_el(it.html)
        if root is None or root.name not in _CAT_TEXT_TAGS or block_category(it) in ("image", "table", "list"):
            skipped += 1
            continue
        has_blocks = any(isinstance(c, Tag) and c.name in BLOCK_TAGS for c in root.children)
        cls = [c for c in _classes(root) if c not in CAT_CLASSES]
        if cat in ("h1", "h2", "h3"):
            if not has_blocks:
                _set_tag(root, cat)
        else:
            if (root.name in HEADINGS or (root.name in ("aside", "figcaption", "blockquote") and cat != "quote")) \
                    and not has_blocks:
                _set_tag(root, "p")
            add = _CAT_SET_CLASS.get(cat)
            if add and add not in cls:
                cls.append(add)
        if cls:
            root["class"] = cls
        elif root.get("class") is not None:
            del root["class"]
        nh = _BAD_XML.sub("", root.decode(formatter="minimal"))
        if nh != it.html:
            out[k] = make_item(root, it.file, it.patch)
            n += 1
    return out, n, skipped


# ----------------------------------------------------------------------------- 合并序列（Item）
_ID_ATTR = re.compile(r'\sid="[^"]*"')
_HREF_HASH = re.compile(r'href="#([^"]*)"')
_IMG_NAME = re.compile(r'\.\./images/(img_[0-9a-f]{12}\.[a-z]+)')


def block_hash(html_text):
    """内容指纹：忽略 id 与空白差异。手动修改靠它定位，与位置/文件序号无关。"""
    s = _ID_ATTR.sub("", html_text or "")
    s = _WS.sub(" ", s).strip()
    return hashlib.sha1(s.encode("utf-8")).hexdigest()[:16]


@dataclass
class Item:
    kind: str       # block 正文块 / marker 文件起点（接缝）/ sep 分隔线 / anchor 空锚点
    html: str
    file: int       # 来源文件序号
    ids: list
    text: str
    hash: str
    patch: str = ""  # 由哪个手动修改生成


def make_item(b, file, patch=""):
    if isinstance(b, NavigableString):
        p = new_tag("p")
        p.append(str(b))
        b = p
    html_text = _BAD_XML.sub("", b.decode(formatter="minimal"))
    cls = b.get("class") or []
    if isinstance(cls, str):
        cls = cls.split()
    if b.name == "div" and "file-start" in cls:
        kind = "marker"
    elif b.name == "hr" and "file-sep" in cls:
        kind = "sep"
    elif b.name == "div" and "anchor" in cls and not b.get_text().strip():
        kind = "anchor"
    else:
        kind = "block"
    return Item(kind, html_text, file, block_ids(b), el_text(b), block_hash(html_text), patch)


def sanitize_fragment(html_text):
    """把用户手写/编辑的 HTML 片段清理成合法的块列表（Tag）"""
    soup = BeautifulSoup(html_text or "", "html.parser")
    for s in soup.find_all(string=lambda t: isinstance(t, (Comment, Doctype, Declaration,
                                                           ProcessingInstruction, CData))):
        s.extract()
    for t in soup.find_all(REMOVE_TAGS):
        if _alive(t):
            t.decompose()
    for t in soup.find_all(True):
        n = t.name
        if n in UNWRAP_TAGS or not TAG_OK.match(n or "") or n not in KNOWN_TAGS:
            t.unwrap()
            continue
        attrs = {}
        for k, v in t.attrs.items():
            kl = k.lower()
            if ATTR_OK.match(k) and not kl.startswith("on") and kl != "xmlns":
                attrs[kl] = v
        if attrs.get("id"):
            v = attrs["id"]
            attrs["id"] = sanitize_id(v if isinstance(v, str) else " ".join(v))
        t.attrs = attrs
    kids = list(soup.contents)
    for k in kids:
        k.extract()
    out = []
    for b in group_inline(kids):
        if isinstance(b, Tag) and (b.get_text().strip() or has_img(b) or block_ids(b) or b.name in ("hr", "table")):
            out.append(b)
    return out


def normalize_blocks(html_text):
    return [_BAD_XML.sub("", b.decode(formatter="minimal")) for b in sanitize_fragment(html_text)]


def fragment_items(html_text, file, patch=""):
    return [make_item(b, file, patch) for b in sanitize_fragment(html_text)]


def _locate(hashes, target, hint):
    k = len(target)
    best, bestd = -1, None
    if not k:
        return -1
    first = target[0]
    for s in range(0, len(hashes) - k + 1):
        if hashes[s] == first and hashes[s:s + k] == target:
            d = abs(s - hint) if isinstance(hint, int) else s
            if best < 0 or d < bestd:
                best, bestd = s, d
    return best


def _set_item_anchor(block, pos, anchor_id):
    it = block[pos]
    if it.kind == "block" and not it.ids:
        soup = BeautifulSoup(it.html, "html.parser")
        el = next((c for c in soup.contents if isinstance(c, Tag)), None)
        if el is not None:
            el["id"] = anchor_id
            block[pos] = make_item(el, it.file, it.patch)
            return
    block.insert(pos, make_item(new_tag("div", id=anchor_id, class_="anchor"), it.file, it.patch))


def _span_map(removed, block):
    """修改前后的正文块按文字对齐：removed[i] → block 中对应的位置（找不到对应、即被删掉的为负数：-(插入位置)-1）。
    文字没变的一一对应；改了字的按顺序对应（标题对标题、其余按相对位置）——这样改了标题文字后，目录锚点仍落在这个标题上"""
    bpos = [k for k, ni in enumerate(block) if ni.kind == "block"]
    rk = [_dedup_key(it.text) or it.hash for it in removed]
    nk = [_dedup_key(block[k].text) or block[k].hash for k in bpos]
    is_h = lambda h: bool(re.match(r"<h[1-6]\b", h or ""))
    out = {}
    sm = difflib.SequenceMatcher(None, rk, nk, autojunk=False)
    for op, i1, i2, j1, j2 in sm.get_opcodes():
        if op == "equal":
            for d in range(i2 - i1):
                out[i1 + d] = bpos[j1 + d]
        elif op == "replace":
            rh = [i for i in range(i1, i2) if is_h(removed[i].html)]
            nh = [j for j in range(j1, j2) if is_h(block[bpos[j]].html)]
            used = set()
            for i, j in zip(rh, nh):          # 标题对标题（按顺序）
                out[i] = bpos[j]
                used.add(j)
            rest = [j for j in range(j1, j2) if j not in used]
            for i in range(i1, i2):
                if i in out:
                    continue
                if rest:
                    rel = (i - i1) / max(1, i2 - i1)
                    out[i] = bpos[rest[min(len(rest) - 1, int(rel * len(rest)))]]
                else:
                    out[i] = -(bpos[j1] if j1 < len(bpos) else len(block)) - 1
        elif op == "delete":
            for i in range(i1, i2):
                out[i] = -(bpos[j1] if j1 < len(bpos) else len(block)) - 1
    return out


def _replace_span(items, a, b, newl, pid):
    """把 items[a..b] 中的正文块替换为 newl（html 列表），原有 id 迁移到新内容上，非正文项（接缝标记等）保留"""
    span = items[a:b + 1]
    removed = [it for it in span if it.kind == "block"]
    others = [it for it in span if it.kind != "block"]
    file_no = removed[0].file
    block = fragment_items("\n".join(newl), file_no, pid)
    new_ids = {x for it in block for x in it.ids}
    smap = None
    moves = []                    # [(目标, id)]：目标 = 块在 block 中的对象（插入锚点会改变下标，所以记对象）
    for ri, it in enumerate(removed):
        for x in it.ids:
            if x in new_ids:
                continue
            if smap is None:
                smap = _span_map(removed, block)
            pos = smap.get(ri)
            key = _dedup_key(it.text)
            if pos is None and key:
                pos = next((k for k, ni in enumerate(block) if ni.kind == "block" and _dedup_key(ni.text) == key), None)
                if pos is None:
                    pos = next((k for k, ni in enumerate(block)
                                if ni.kind == "block" and re.match(r"<h[1-6]\b", ni.html)
                                and (key in _dedup_key(ni.text) or _dedup_key(ni.text) in key)), None)
            if pos is None:
                pos = -1                      # 兜底：放在开头
            moves.append((pos, x))
            new_ids.add(x)
    # 记下目标对象（插入锚点会改变下标）：落在已有块上的 id 设到块上；被删掉内容的 id 变成独立锚点，放在原来的位置
    targets = [block[p] if p >= 0 else (block[-p - 1] if -p - 1 < len(block) else None) for p, _x in moves]
    for (p, x), tgt in zip(moves, targets):
        if p < 0:
            continue
        k = next((k for k, ni in enumerate(block) if ni is tgt), None)
        if k is None:
            continue
        before = block[k]
        _set_item_anchor(block, k, x)
        if block[k] is not before and block[k].kind == "block":      # 块本身换成了带 id 的新对象
            targets = [block[k] if t is before else t for t in targets]
    for (p, x), tgt in zip(moves, targets):
        if p >= 0:
            continue
        k = next((k for k, ni in enumerate(block) if ni is tgt), len(block)) if tgt is not None else len(block)
        block.insert(k, make_item(new_tag("div", id=x, class_="anchor"), file_no, pid))
    items[a:b + 1] = block + others


def _apply_batch(items, p, pending):
    """批量修改（一次删除 / 修复多处）：只建一次索引，所有位置定位后从后往前替换。返回 (成功数, 总数)"""
    pid = str(p.get("id") or "")
    content = [k for k, it in enumerate(items) if it.kind == "block"]
    hashes = [items[k].hash for k in content]
    where = {}
    for ci, h in enumerate(hashes):
        where.setdefault(h, []).append(ci)
    used, plan, total = set(), [], 0
    for op in p.get("ops") or []:
        orig = list(op.get("orig") or [])
        newl = list(op.get("new") or [])
        if pending:
            orig = rules_transform_htmls(orig, pending)
            newl = rules_transform_htmls(newl, pending)
        target = [block_hash(h) for h in orig]
        if not target:
            continue
        total += 1
        hint = op.get("hint") if isinstance(op.get("hint"), int) else 0
        best = None
        for s in where.get(target[0], []):
            if hashes[s:s + len(target)] != target or any(x in used for x in range(s, s + len(target))):
                continue
            if best is None or abs(s - hint) < abs(best - hint):
                best = s
        if best is None:
            continue
        used.update(range(best, best + len(target)))
        plan.append((best, len(target), newl))
    for s, n, newl in sorted(plan, key=lambda x: -x[0]):
        _replace_span(items, content[s], content[s + n - 1], newl, pid)
    return len(plan), total


def apply_patches(items, patches, rules=None):
    """
    依次套用手动修改。patch = dict(id, orig=[原块html], new=[新块html], hint=原位置序号, rules=[创建时已生效的规则id])
    或批量修改 dict(id, ops=[dict(orig, new, hint), …], rules)。
    若之后新增了替换规则，会先对 orig/new 补套这些规则再定位，保证修改依然能匹配。
    返回 (新序列, {patch_id: "ok"|"partial"|"missing"|"invalid"})。不修改传入的列表。
    被修改区域中原有的 id（目录锚点、链接目标）会自动迁移到新内容上。
    """
    items = list(items)
    report = {}
    active_rules = [r for r in (rules or []) if r.get("enabled", True)]
    for p in patches or []:
        pid = str(p.get("id") or "")
        pending = []
        if p.get("rules") is not None:
            done = set(p.get("rules") or [])
            pending = [r for r in active_rules if r.get("id") not in done]
        if p.get("ops") is not None:
            ok, total = _apply_batch(items, p, pending)
            report[pid] = "invalid" if not total else ("ok" if ok == total else ("partial" if ok else "missing"))
            continue
        orig = list(p.get("orig") or [])
        newl = list(p.get("new") or [])
        if pending:
            orig = rules_transform_htmls(orig, pending)
            newl = rules_transform_htmls(newl, pending)
        target = [block_hash(h) for h in orig]
        if not target:
            report[pid] = "invalid"
            continue
        content = [k for k, it in enumerate(items) if it.kind == "block"]
        s = _locate([items[k].hash for k in content], target, p.get("hint"))
        if s < 0:
            report[pid] = "missing"
            continue
        _replace_span(items, content[s], content[s + len(target) - 1], newl, pid)
        report[pid] = "ok"
    return items, report


# ----------------------------------------------------------------------------- 目录 ⇄ 校对修改（以校对编辑后的正文为准）
PATCH_KEY = "patch::"          # 校对时新加的标题在目录中的 key 前缀（patch::<锚点 id>）
TOC_BODY_FIELDS = ("title", "level", "checked", "htag", "fmt")


def toc_for_body(toc_entries):
    """生成正文（套用手动修改之前）时用的目录状态。
    标题所在段落已被手动修改接管的目录项带有 body：当时生成正文所用的状态。之后目录里再改名 / 改标签，
    不能再去改修改前的原文（否则手动修改就对不上原文、套用失败），而是改到修改后的正文上（见 apply_toc_sync）。
    校对时新加的标题（patch:: 开头）在原文里不存在，这里跳过。"""
    out = []
    for e in toc_entries or []:
        if str(e.get("key") or "").startswith(PATCH_KEY):
            continue
        b = e.get("body")
        if isinstance(b, dict):
            e = dict(e)
            e.update({k: b[k] for k in TOC_BODY_FIELDS if k in b})
        out.append(e)
    return out


def toc_tree_vals(e):
    """目录项中会影响正文的几个字段（用来判断目录里是否又改过）"""
    return {"title": str(e.get("title") or "").strip(), "level": max(1, min(6, int(e.get("level") or 1))),
            "checked": bool(e.get("checked")), "htag": str(e.get("htag") or ""),
            "fmt": [f for f in (e.get("fmt") or []) if f in FMT_ALL]}


def entry_anchor(e, cmap):
    """目录项在正文中的锚点 id：识别出的候选用其锚点；校对时新加的标题用自带的 anchor"""
    c = cmap.get(e.get("key"))
    if c is not None:
        return c.anchor
    a = e.get("anchor")
    if a and str(e.get("key") or "").startswith(PATCH_KEY):
        return str(a)
    return None


def _root_el(html_text):
    soup = BeautifulSoup(html_text or "", "html.parser")
    return soup, next((c for c in soup.contents if isinstance(c, Tag)), None)


def anchor_state(items, index, anchor):
    """锚点在正文中的情况：dict(tag=h1..h6 / p（已是正文段落）/ ""（标题已删掉）, title, patch, k)；找不到锚点返回 None"""
    k = index.get(anchor) if anchor else None
    if k is None or k >= len(items):
        return None
    it = items[k]
    st = {"tag": "", "title": "", "patch": it.patch, "k": k}
    if it.kind != "block":
        return st
    _soup, root = _root_el(it.html)
    if root is None:
        return st
    st["tag"] = root.name if root.name in HEADINGS else "p"
    st["title"] = heading_text(root)[0] if root.name in HEADINGS else norm_ws(el_text(root))[:80]
    return st


def toc_body_edit(html_text, entry, sync_tree, sync_titles=True):
    """把目录里（在校对修改之后）又做的改动套到修改后的标题段落上。
    entry：目录项当前状态；sync_tree：上次同步时的目录状态。返回新的 html；没有需要改的返回 None"""
    if not isinstance(sync_tree, dict):
        return None
    tv, pv = toc_tree_vals(entry), toc_tree_vals(sync_tree)
    if tv == pv:
        return None
    _soup, root = _root_el(html_text)
    if root is None:
        return None
    changed = False
    if tv["htag"] != pv["htag"]:
        tg = tv["htag"].lower()
        if tg == "p" and root.name in HEADINGS:
            root.name = "p"
            cls = [x for x in (root.get("class") or []) if x != "chapter"]
            if cls:
                root["class"] = cls
            elif root.get("class") is not None:
                del root["class"]
            changed = True
        elif tg in HEADINGS and root.name != tg:
            root.name = tg
            changed = True
        elif not tg and root.name not in HEADINGS and tv["checked"]:      # 改回正文的标题又勾选上：恢复为标题
            ot = str(entry.get("otag") or "").lower()
            root.name = ot if ot in HEADINGS else f"h{tv['level']}"
            _strip_pseudo(root)
            changed = True
    if sync_titles and tv["checked"] and tv["title"] and tv["title"] != pv["title"] and root.name in HEADINGS \
            and heading_text(root)[0] != tv["title"]:
        root.clear()
        root.append(tv["title"])
        changed = True
    if tv["fmt"] != pv["fmt"]:
        gone = [f for f in pv["fmt"] if f not in tv["fmt"] and f != "plain"]
        if gone:
            cls = [x for x in (root.get("class") or []) if x not in gone]
            if cls:
                root["class"] = cls
            elif root.get("class") is not None:
                del root["class"]
        add = [f for f in tv["fmt"] if f not in pv["fmt"]]
        if add:
            apply_format(root, add)
        changed = changed or bool(gone or add)
    if not changed:
        return None
    return _BAD_XML.sub("", root.decode(formatter="minimal"))


def apply_toc_sync(items, toc_entries, cmap, opts):
    """生成时的兜底：目录项在校对修改之后又在目录里改过（界面还没来得及把它记成一处手动修改）时，直接改到正文上"""
    todo = [e for e in toc_entries or [] if isinstance(e.get("sync"), dict)
            and toc_tree_vals(e) != toc_tree_vals(e["sync"].get("tree") or {})]
    if not todo:
        return items, 0
    index = {}
    for k, it in enumerate(items):
        for x in it.ids:
            index.setdefault(x, k)
    items, n = list(items), 0
    for e in todo:
        k = index.get(entry_anchor(e, cmap))
        if k is None or items[k].kind != "block":
            continue
        h = toc_body_edit(items[k].html, e, e["sync"].get("tree"), getattr(opts, "sync_titles", True))
        if h is None:
            continue
        _soup, root = _root_el(h)
        if root is not None:
            it = items[k]
            items[k] = make_item(root, it.file, it.patch)
            n += 1
    return items, n


def patch_new_blocks(p, rules=None):
    """一处手动修改套用时实际写入的新块（补套了之后新增的替换规则）。批量修改返回 []"""
    if p.get("ops") is not None:
        return []
    newl = list(p.get("new") or [])
    if p.get("rules") is not None:
        done = set(p.get("rules") or [])
        pending = [r for r in (rules or []) if r.get("enabled", True) and r.get("id") not in done]
        if pending:
            newl = rules_transform_htmls(newl, pending)
    return newl


def patch_created_headings(p, rules=None):
    """这处修改「新加」的标题：{块指纹: 在 new 中的序号}。原来就是标题、只改了字 / 级别的不算；
    原来是正文段落、改成标题的，或新插入的标题行算新加。"""
    newl = patch_new_blocks(p, rules)
    if not newl:
        return {}
    orig = list(p.get("orig") or [])
    is_h = lambda h: bool(re.match(r"\s*<h[1-6]\b", h or ""))
    key = lambda h: _dedup_key(plain_of(h)) or block_hash(h)
    ok_, nk = [key(h) for h in orig], [key(h) for h in newl]
    out = {}
    sm = difflib.SequenceMatcher(None, ok_, nk, autojunk=False)
    for op, i1, i2, j1, j2 in sm.get_opcodes():
        if op == "equal":
            for d in range(i2 - i1):
                if is_h(newl[j1 + d]) and not is_h(orig[i1 + d]):
                    out[block_hash(newl[j1 + d])] = j1 + d
            continue
        oh = sum(1 for i in range(i1, i2) if is_h(orig[i]))
        for j in range(j1, j2):
            if is_h(newl[j]):
                if oh > 0:
                    oh -= 1                    # 对应原来的一个标题（改了字）
                else:
                    out[block_hash(newl[j])] = j
    return out


def _body_view(st):
    """正文中标题的样子：dict(tag=h1..h6 / p / ""（已删掉）, title)"""
    if st is None:
        return None
    tag = st.get("tag") or ""
    return {"tag": tag, "title": (st.get("title") or "") if tag in HEADINGS else ""}


def _patch_block_index(items, k):
    """items[k] 在它所属手动修改的正文块中的序号（-1 = 不是正文块 / 不属于手动修改）"""
    it = items[k]
    if not it.patch or it.kind != "block":
        return -1
    j = -1
    for kk, x in enumerate(items):
        if x.patch == it.patch and x.kind == "block":
            j += 1
            if kk == k:
                return j
    return -1


def _hnum(tag):
    return int(tag[1]) if tag in HEADINGS else 0


def reconcile_toc(base_items, toc_entries, patches, rules, key_anchor, opts=None, gen=None, locked=False):
    """预览校对页套用 / 撤销手动修改后，让「目录」与修改后的正文一致——以校对编辑后的正文为准。

    base_items：套用手动修改之前的序列（已套用替换规则）；toc_entries：目录当前状态（界面的 toc_states）；
    patches：手动修改列表（新加的标题没有 id 时会写入 id，所以可能被修改）；key_anchor：目录 key → 正文锚点；
    gen：生成这份预览时各目录项的状态 {key: toc_tree_vals}（接管时记作 body）。

    做的事：
      1. 标题所在段落被手动修改接管：记下 body（生成正文所用的状态），之后目录里再改名 / 改级别不再去动原文；
      2. 校对时改了标题文字 / 标签 / 改回正文 / 删掉了标题 → 同步到目录（改名、调级别、取消勾选）；
      3. 校对时新加的标题 → 目录里新增一项（key = patch::<锚点>），插在正文顺序对应的位置；
      4. 接管之后又在目录里改的名字 / 标签 / 格式 → 直接写进对应的手动修改（这样再次编辑该段时内容一致）；
      5. 手动修改被撤销 → 目录恢复为接管前的状态（之后在目录里改过的保留），新加的标题项移除。
    locked=True（沿用原书目录、目录不可编辑）：只做第 1 步的接管记录（让校对改过的正文以校对为准），
    不改目录项的名字 / 级别 / 勾选，也不新增目录项。
    返回 dict(items=最终序列, report, entries=新的目录状态列表, patches_changed, stats)。不修改传入的 toc_entries。
    """
    sync_titles = getattr(opts, "sync_titles", True) if opts is not None else True
    gen = gen or {}
    entries = [dict(e) for e in toc_entries or []]
    for e in entries:
        if isinstance(e.get("sync"), dict):
            e["sync"] = {"tree": dict(e["sync"].get("tree") or {}), "seen": dict(e["sync"].get("seen") or {})}
        if isinstance(e.get("body"), dict):
            e["body"] = dict(e["body"])
    pmap = {str(p.get("id")): p for p in patches or []}
    stats = {"renamed": 0, "relevel": 0, "demoted": 0, "deleted": 0, "added": 0, "removed": 0,
             "restored": 0, "baked": 0}
    patches_changed = False

    def anchor_of(e):
        k = str(e.get("key") or "")
        if k.startswith(PATCH_KEY):
            return str(e.get("anchor") or k[len(PATCH_KEY):])
        return key_anchor.get(k)

    def index_of(items):
        idx = {}
        for k, it in enumerate(items):
            for x in it.ids:
                idx.setdefault(x, k)
        return idx

    items, report = apply_patches(base_items, patches, rules)
    index = index_of(items)

    # ---- 4. 接管之后又在目录里改的 → 写进手动修改
    baked = []
    for e in entries:
        sy = e.get("sync")
        if not isinstance(sy, dict):
            continue
        tv = toc_tree_vals(e)
        if tv == toc_tree_vals(sy["tree"] or e):
            continue
        k = index.get(anchor_of(e))
        if k is None or items[k].kind != "block" or not items[k].patch:
            continue
        p = pmap.get(items[k].patch)
        if p is None or p.get("ops") is not None:
            continue
        j = _patch_block_index(items, k)
        newl = list(p.get("new") or [])
        nblk = sum(1 for x in items if x.patch == items[k].patch and x.kind == "block")
        if j < 0 or nblk != len(newl):
            continue                                   # 对不上：交给 apply_toc_sync 兜底
        h = toc_body_edit(newl[j], e, sy["tree"], sync_titles)
        if h is not None and h != newl[j]:
            newl[j] = h
            p["new"] = newl
            patches_changed = True
            stats["baked"] += 1
        sy["tree"] = tv
        baked.append(e)
    if patches_changed:
        items, report = apply_patches(base_items, patches, rules)
        index = index_of(items)
    for e in baked:
        st = anchor_state(items, index, anchor_of(e))
        if st is not None:
            e["sync"]["seen"] = _body_view(st)

    base_index = index_of(base_items)

    # ---- 1 / 2 / 5. 已有的目录项
    drop = set()
    for i, e in enumerate(entries):
        key = str(e.get("key") or "")
        anchor = anchor_of(e)
        k0 = index.get(anchor) if anchor else None
        if k0 is not None and not items[k0].patch and not key.startswith(PATCH_KEY) \
                and not isinstance(e.get("body"), dict) and not isinstance(e.get("sync"), dict):
            continue                                   # 没被手动修改动过的目录项：不用看
        st = anchor_state(items, index, anchor)
        if key.startswith(PATCH_KEY):
            if st is None or st["tag"] not in HEADINGS:
                drop.add(i)                            # 新加的标题已不在正文中（修改被撤销 / 又删掉了）
                stats["removed"] += 1
                continue
        elif st is None:
            continue
        if not st["patch"] and not key.startswith(PATCH_KEY):
            if isinstance(e.get("body"), dict):        # 修改被撤销：恢复接管前的状态（之后在目录里改过的保留）
                b, sy = e["body"], (e.get("sync") or {}).get("tree") or {}
                cur = toc_tree_vals(e)
                for f in TOC_BODY_FIELDS:
                    if f in b and cur.get(f) == sy.get(f, cur.get(f)):
                        e[f] = b[f]
                e.pop("body", None)
                e.pop("sync", None)
                if "note0" in e:                       # 「校对时已删除」的备注换回原来的
                    e["note"] = e.pop("note0")
                e["edited"] = True
                stats["restored"] += 1
            elif isinstance(e.get("sync"), dict):
                e.pop("sync", None)
            continue
        if not isinstance(e.get("sync"), dict):        # 刚被手动修改接管
            if not key.startswith(PATCH_KEY):
                e["body"] = dict(gen.get(key) or toc_tree_vals(e))
            pre = anchor_state(base_items, base_index, anchor)
            e["sync"] = {"tree": toc_tree_vals(e), "seen": _body_view(pre) or _body_view(st)}
        sy = e["sync"]
        seen, now = sy.get("seen") or {}, _body_view(st)
        if now == seen:
            continue
        if locked:                                     # 目录照原书：正文改了也不动目录
            sy["seen"] = now
            continue
        changed = set()
        otag = str(e.get("otag") or "").lower()
        if now["tag"] != seen.get("tag"):
            nt, ot = now["tag"], seen.get("tag") or ""
            if nt in HEADINGS:
                lv = int(e.get("level") or 1)
                base_n = _hnum(ot) or _hnum(otag) or _hnum(nt)
                nlv = max(1, min(6, lv + _hnum(nt) - base_n))
                if nlv != lv:
                    e["level"] = nlv
                    changed.add("level")
                    stats["relevel"] += 1
                htag = "" if nt == otag else nt
                if str(e.get("htag") or "") != htag:
                    e["htag"] = htag
                    changed.add("htag")
                if not e.get("checked") and ot not in HEADINGS:      # 正文段落改成了标题 / 删掉的标题又加回来 → 进目录
                    e["checked"] = True
                    changed.add("checked")
                if "note0" in e:
                    e["note"] = e.pop("note0")
            elif nt == "p":
                if e.get("checked") or e.get("htag") != "p":
                    stats["demoted"] += 1
                e["checked"] = False
                e["htag"] = "p"
                changed.update(("checked", "htag"))
            else:                                      # 标题被删掉
                if e.get("checked"):
                    stats["deleted"] += 1
                e["checked"] = False
                changed.add("checked")
                if "note0" not in e:
                    e["note0"] = str(e.get("note") or "")
                e["note"] = "校对时已删除"
        if now["tag"] in HEADINGS and now["title"] and now["title"] != (seen.get("title") or "") \
                and now["title"] != str(e.get("title") or "").strip():
            e["title"] = now["title"]
            changed.add("title")
            stats["renamed"] += 1
        tvals = toc_tree_vals(e)
        for f in changed:
            sy["tree"][f] = tvals[f]
        for f in TOC_BODY_FIELDS:                      # 接管时 tree 里没有的字段补齐
            sy["tree"].setdefault(f, tvals[f])
        sy["seen"] = now
        if changed:
            e["edited"] = True
    entries = [e for i, e in enumerate(entries) if i not in drop]

    # ---- 3. 校对时新加的标题
    known = {a for a in key_anchor.values() if a} | {anchor_of(e) for e in entries}
    new_found = []           # (k, pid, j, hash)
    for p in patches or []:
        pid = str(p.get("id") or "")
        if report.get(pid) != "ok" or p.get("ops") is not None:
            continue
        created = patch_created_headings(p, rules)
        if not created:
            continue
        blocks = [k for k, it in enumerate(items) if it.patch == pid and it.kind == "block"]
        same_len = len(blocks) == len(patch_new_blocks(p, rules))
        used = set()
        for h, j in sorted(created.items(), key=lambda x: x[1]):
            if same_len:                               # 块数一致：按位置对应（迁移来的 id 会改变指纹）
                k = blocks[j] if j < len(blocks) and blocks[j] not in used else None
            else:
                k = next((k for k in blocks if items[k].hash == h and k not in used), None)
            if k is None:
                continue
            used.add(k)
            if known & set(items[k].ids):
                continue                               # 这个标题对应已有的目录项（正文段落改成了标题）
            new_found.append((k, p, j))
    if locked:
        new_found = []                                 # 目录照原书：校对时新加的标题不进目录
    stamped = False
    for k, p, j in new_found:
        if not items[k].ids:
            newl = list(p.get("new") or [])
            if 0 <= j < len(newl) and len(newl) == sum(1 for x in items if x.patch == items[k].patch
                                                         and x.kind == "block"):
                newl[j] = set_block_id(newl[j], sanitize_id(f"pt{p.get('id')}-{j}"))
                p["new"] = newl
                stamped = True
    if stamped:
        patches_changed = True
        items, report = apply_patches(base_items, patches, rules)
        index = index_of(items)
        known = {a for a in key_anchor.values() if a} | {anchor_of(e) for e in entries}
        found2 = []
        for _k, p, j in new_found:
            pid = str(p.get("id") or "")
            want = sanitize_id(f"pt{pid}-{j}")
            k = index.get(want)
            if k is None:                               # 有迁移来的 id（没写入）：按指纹再找一次
                h = block_hash((patch_new_blocks(p, rules) or [""] * (j + 1))[j]) if j < len(p.get("new") or []) else ""
                k = next((kk for kk, it in enumerate(items) if it.patch == pid and it.kind == "block"
                          and it.hash == h and it.ids and not (known & set(it.ids))), None)
            if k is not None:
                found2.append((k, p, j))
        new_found = found2

    pos = {}
    for i, e in enumerate(entries):
        k = index.get(anchor_of(e))
        if k is not None:
            pos[i] = k
    adds = []
    for k, p, _j in new_found:
        it = items[k]
        if not it.ids or (known & set(it.ids)):
            continue
        st = anchor_state(items, index, it.ids[0])
        if st is None or st["tag"] not in HEADINGS:
            continue
        # 级别：参照前面最近的一个标题目录项（标签差几级，目录就差几级）
        prev = max((i for i, kk in pos.items() if kk < k), key=lambda i: pos[i], default=None)
        lv = _hnum(st["tag"])
        if prev is not None:
            ps = anchor_state(items, index, anchor_of(entries[prev]))
            if ps is not None and ps["tag"] in HEADINGS:
                lv = int(entries[prev].get("level") or 1) + _hnum(st["tag"]) - _hnum(ps["tag"])
        lv = max(1, min(6, lv))
        ne = {"key": PATCH_KEY + it.ids[0], "anchor": it.ids[0], "orig": st["title"], "title": st["title"],
              "level": lv, "checked": True, "edited": True, "htag": "", "fmt": [], "otag": st["tag"],
              "pid": str(p.get("id") or ""), "file": it.file, "note": "校对时新加"}
        ne["sync"] = {"tree": toc_tree_vals(ne), "seen": _body_view(st)}
        adds.append((k, ne))
        known.add(it.ids[0])
        stats["added"] += 1
    for k, ne in sorted(adds, key=lambda x: x[0]):
        after = [i for i, e in enumerate(entries) if index.get(anchor_of(e)) is not None
                 and index[anchor_of(e)] < k]
        at = (max(after, key=lambda i: index[anchor_of(entries[i])]) + 1) if after else \
            next((i for i, e in enumerate(entries) if index.get(anchor_of(e)) is not None), len(entries))
        entries.insert(at, ne)

    entries = _order_patch_entries(entries, index, anchor_of)
    cmap = {kk: SimpleNamespace(anchor=a) for kk, a in key_anchor.items()}
    items, _n = apply_toc_sync(items, entries, cmap, opts)
    return {"items": items, "report": report, "entries": entries, "patches_changed": patches_changed,
            "stats": stats}


def _order_patch_entries(entries, index, anchor_of):
    """校对时新加的目录项按它在正文中的位置排好（插在正文里前面最近的那个目录项后面）；其余目录项顺序不动"""
    fixed = [e for e in entries if not str(e.get("key") or "").startswith(PATCH_KEY)]
    extra = [e for e in entries if str(e.get("key") or "").startswith(PATCH_KEY)]
    if not extra:
        return entries
    out = list(fixed)
    for ne in sorted(extra, key=lambda e: index.get(anchor_of(e), 1 << 30)):
        k = index.get(anchor_of(ne))
        if k is None:
            out.append(ne)
            continue
        best, at = -1, 0
        for i, e in enumerate(out):
            kk = index.get(anchor_of(e))
            if kk is not None and kk < k and kk >= best:
                best, at = kk, i + 1
        if best < 0:          # 正文里它前面没有目录项：放在第一个能定位的目录项前面
            at = next((i for i, e in enumerate(out) if index.get(anchor_of(e)) is not None), len(out))
        out.insert(at, ne)
    return out


def set_block_id(html_text, anchor_id):
    """给块的根元素加上 id（已有 id 时不变）"""
    _soup, root = _root_el(html_text)
    if root is None or root.get("id"):
        return html_text
    root["id"] = anchor_id
    return _BAD_XML.sub("", root.decode(formatter="minimal"))


# ----------------------------------------------------------------------------- 工作稿：导入后在软件里直接改的正文
# 导入（扫描 + 生成预览）之后，正文就是一份「工作稿」（Item 序列），校对编辑、目录编辑、替换规则、体检、分页
# 都直接改这份工作稿，生成 / 导出也直接用它——不再按原文定位、不再重读原文件，所以不会有「修改套用不上」。
# 只有点「按原文件重置」才重新读原文件。每次改动记下前后不同的 Item 对象（doc_diff），撤销时按对象换回（doc_revert）。

def doc_index(items):
    idx = {}
    for k, it in enumerate(items):
        for x in it.ids:
            idx.setdefault(x, k)
    return idx


def doc_diff(old, new):
    """两份序列的差别（没改的 Item 是同一个对象）。返回 [(前一个对象或 None, 旧对象列表, 新对象列表)]"""
    a = [id(x) for x in old]
    b = [id(x) for x in new]
    n, m = len(a), len(b)
    p = 0
    while p < n and p < m and a[p] == b[p]:
        p += 1
    s = 0
    while s < n - p and s < m - p and a[n - 1 - s] == b[m - 1 - s]:
        s += 1
    if p + s >= n and p + s >= m:
        return []
    segs = []
    sm = difflib.SequenceMatcher(None, a[p:n - s], b[p:m - s], autojunk=False)
    for op, i1, i2, j1, j2 in sm.get_opcodes():
        if op == "equal":
            continue
        prev = new[p + j1 - 1] if p + j1 > 0 else None
        segs.append((prev, list(old[p + i1:p + i2]), list(new[p + j1:p + j2])))
    return segs


def doc_revert(items, segs, partial=True):
    """撤销 doc_diff 记下的改动：新对象还原样连续地在当前序列里 → 换回旧对象。
    之后又被改过的段落换不回来：partial=False 时只要有一段换不回就整个不撤销。返回 (新序列, 成功段数, 总段数)"""
    pos = {id(x): k for k, x in enumerate(items)}
    plan, bad = [], 0
    for prev, old_seg, new_seg in segs:
        if new_seg:
            ks = [pos.get(id(x)) for x in new_seg]
            if any(k is None for k in ks) or ks != list(range(ks[0], ks[0] + len(ks))):
                bad += 1
                continue
            plan.append((ks[0], len(ks), list(old_seg)))
        else:
            if prev is None:
                at = 0
            else:
                k = pos.get(id(prev))
                if k is None:
                    bad += 1
                    continue
                at = k + 1
            plan.append((at, 0, list(old_seg)))
    if bad and not partial:
        return list(items), 0, len(segs)
    out = list(items)
    for st, n_, old_seg in sorted(plan, key=lambda x: (-x[0], 0 if x[1] else 1)):
        out[st:st + n_] = old_seg
    return out, len(plan), len(segs)


def doc_reuse(old_span, items, lo, hi):
    """替换后的 items[lo:hi] 中与原来一模一样的块换回原来的对象（撤销记录只记真正改了的段落）"""
    pool = {}
    for it in old_span:
        pool.setdefault((it.kind, it.html), []).append(it)
    out = list(items)
    for k in range(lo, min(hi, len(out))):
        c = pool.get((out[k].kind, out[k].html))
        if c:
            out[k] = c.pop(0)
    return out


def doc_locate(items, orig, hint=None):
    """按内容在工作稿里找到一段（编辑区载入后工作稿又被别处改过时的兜底）。返回 (首块位置, 末块位置) 或 None"""
    content = [k for k, it in enumerate(items) if it.kind == "block"]
    target = [block_hash(h) for h in orig or []]
    s = _locate([items[k].hash for k in content], target, hint)
    if s < 0:
        return None
    return content[s], content[s + len(target) - 1]


def _block_el(html_text, anchor=None):
    """(soup, 块根元素, 锚点所在元素)。锚点是块里面某个元素的 id 时返回那个元素"""
    soup, root = _root_el(html_text)
    if root is None:
        return soup, None, None
    if not anchor or root.get("id") == anchor:
        return soup, root, root
    el = root.find(id=anchor)
    return soup, root, el


def el_view(items, index, anchor):
    """目录项在工作稿正文里的样子：None = 锚点已不在；dict(tag, title)：tag 为 h1..h6 / p（普通段落）/ ""（只剩空锚点）"""
    k = index.get(anchor) if anchor else None
    if k is None or k >= len(items):
        return None
    it = items[k]
    if it.kind != "block":
        return {"tag": "", "title": ""}
    _s, _root, el = _block_el(it.html, anchor)
    if el is None:
        return {"tag": "", "title": ""}
    if el.name in HEADINGS:
        return {"tag": el.name, "title": heading_text(el)[0]}
    return {"tag": "p", "title": norm_ws(el_text(el))[:80]}


def _set_tag(el, name):
    if el.name == name:
        return False
    el.name = name
    if name == "p":
        cls = [x for x in (el.get("class") or []) if x != "chapter"]
        if cls:
            el["class"] = cls
        elif el.get("class") is not None:
            del el["class"]
    else:
        _strip_pseudo(el)
    return True


def doc_entry_edit(html_text, anchor, entry, prev, opts=None):
    """目录里的一次改动（entry：现在的目录项；prev：上次套用到正文时的 toc_tree_vals）→ 改到工作稿的这一块上。
    改名、H1~H6、改回正文、恢复原标签、格式都直接写进正文。返回新的块 html；不用改返回 None"""
    tv = toc_tree_vals(entry)
    pv = dict(prev or tv)
    if tv == pv:
        return None
    _soup, root, el = _block_el(html_text, anchor)
    if el is None:
        return None
    sync_titles = getattr(opts, "sync_titles", True) if opts is not None else True
    promote = getattr(opts, "promote_regex", True) if opts is not None else True
    pmode = (getattr(opts, "pseudo_heading", "auto") if opts is not None else "auto") or "auto"
    otag = str(entry.get("otag") or "").lower()
    changed = False
    tg = tv["htag"].lower()
    if tv["htag"] != pv.get("htag") or tv["checked"] != pv.get("checked"):
        if tg == "p":
            changed |= _set_tag(el, "p")
        elif tg in HEADINGS:
            if tv["checked"] or el.name in HEADINGS:
                changed |= _set_tag(el, tg)
        elif tv["checked"]:
            want = None
            if otag in HEADINGS:
                want = otag                                       # 恢复原来的标题标签（含「疑似标题」样式改回）
            elif el.name not in HEADINGS and promote and str(entry.get("src") or "") == "建议":
                want = f"h{tv['level']}"                          # 勾选「疑似标题」：正文中也转为标题
            elif pv.get("htag") and otag and el.name != otag:
                want = otag
            if want:
                changed |= _set_tag(el, want)
                if want in HEADINGS and str(entry.get("src") or "") == "建议":
                    add_class(el, "chapter")
        elif pv.get("htag") and otag and el.name != otag:          # 「恢复原标签」：没勾选也恢复
            changed |= _set_tag(el, otag)
        if not tv["checked"] and pv.get("checked") and not tg and el.name in HEADINGS and pmode != "auto":
            changed |= _apply_pseudo(el, SimpleNamespace(note=str(entry.get("note") or "")), pmode)
    title = tv["title"]
    if sync_titles and tv["checked"] and title and (title != pv.get("title") or not pv.get("checked")):
        cur = heading_text(el)[0] if el.name in HEADINGS else norm_ws(el_text(el))
        if cur != title and (el.name in HEADINGS or title != pv.get("title")):
            el.clear()
            el.append(title)
            changed = True
    if tv["fmt"] != pv.get("fmt", []):
        gone = [f for f in (pv.get("fmt") or []) if f not in tv["fmt"] and f != "plain"]
        if gone:
            cls = [x for x in (el.get("class") or []) if x not in gone]
            if cls:
                el["class"] = cls
            elif el.get("class") is not None:
                del el["class"]
        add = [f for f in tv["fmt"] if f not in (pv.get("fmt") or [])]
        if add:
            apply_format(el, add)
        changed = changed or bool(gone or add)
    if not changed:
        return None
    return _BAD_XML.sub("", root.decode(formatter="minimal"))


def doc_apply_toc(items, changes, opts=None):
    """目录 → 工作稿。changes：[(目录项, 上次套用的 toc_tree_vals, 锚点)]。返回 (新序列, 改了几块)"""
    index = doc_index(items)
    out, n = list(items), 0
    for e, prev, anchor in changes:
        k = index.get(anchor) if anchor else None
        if k is None or out[k].kind != "block":
            continue
        h = doc_entry_edit(out[k].html, anchor, e, prev, opts)
        if h is None or h == out[k].html:
            continue
        _soup, root = _root_el(h)
        if root is None:
            continue
        out[k] = make_item(root, out[k].file, out[k].patch)
        n += 1
    return out, n


def doc_toc_after_edit(entries, before, after, anchor_of, locked=False):
    """工作稿 → 目录：正文改动前后标题的样子（before / after：{锚点: el_view}）有变化的目录项跟着改。
    标题改了字 → 目录改名；改了标签 → 调级别；普通段落改成标题 → 勾选。
    这一段被删掉了 / 标题改成了普通段落 / 锚点落到了文字不相干的另一段上 → 从目录里移除（不再留在候选里）。
    返回 (新的目录状态列表, 统计, 改了的 key 集合（含移除的）, {移除的 key: 原因 deleted / demoted / replaced})"""
    stats = Counter()
    touched = set()
    removed = {}
    out = []
    for e in entries:
        e = dict(e)
        out.append(e)
        a = anchor_of(e)
        if locked or not a or a not in before:
            continue
        b, nv = before[a], after.get(a)
        if b is None or nv == b:
            continue
        otag = str(e.get("otag") or "").lower()
        why = None
        if nv is None or nv["tag"] == "":
            why = "deleted"                                   # 这一段被删掉了（只剩空锚点 / 锚点也没了）
        elif nv["tag"] not in HEADINGS and b["tag"] in HEADINGS:
            why = "demoted"                                   # 标题改成了普通段落
        elif nv["tag"] not in HEADINGS and b["tag"] not in HEADINGS and nv["title"] != b["title"] \
                and not (_title_similar(nv["title"], b["title"]) or _title_similar(nv["title"], e.get("title"))):
            why = "replaced"                                  # 锚点落到了别的段落上 / 整段重写了
        if why:
            out.pop()
            removed[e["key"]] = why
            touched.add(e["key"])
            stats["deleted" if why != "demoted" else "demoted"] += 1
            continue
        nt, ot = nv["tag"], b["tag"]
        if nt != ot:
            if nt in HEADINGS:
                lv = int(e.get("level") or 1)
                if ot in HEADINGS:
                    nlv = max(1, min(6, lv + _hnum(nt) - _hnum(ot)))
                    if nlv != lv:
                        e["level"] = nlv
                        stats["relevel"] += 1
                e["htag"] = "" if nt == otag else nt
                if not e.get("checked") and ot not in HEADINGS:
                    e["checked"] = True
                    stats["checked"] += 1
                if "note0" in e:
                    e["note"] = e.pop("note0")
            elif nt == "p" and ot in HEADINGS:
                if e.get("checked"):
                    stats["demoted"] += 1
                e["checked"] = False
                e["htag"] = "p"
            e["edited"] = True
            touched.add(e["key"])
        if nv["title"] and nv["title"] != b["title"] and nv["title"] != str(e.get("title") or "").strip() \
                and (nt in HEADINGS or e.get("checked") or _title_similar(nv["title"], b["title"])):
            e["title"] = nv["title"]
            e["edited"] = True
            stats["renamed"] += 1
            touched.add(e["key"])
    return out, dict(stats), touched, removed


def _title_similar(a, b, ratio=0.4):
    """两段标题文字还算不算同一个（改了几个字仍算；锚点迁到了别的段落上、或整段重写了就不算）"""
    x, y = _dedup_key(str(a or "")), _dedup_key(str(b or ""))
    if not x or not y:
        return False
    if x == y:
        return True
    return difflib.SequenceMatcher(None, x, y, autojunk=False).ratio() >= ratio


def _entry_view(items, index, anchor, title=""):
    """目录项在工作稿里的样子（同 el_view）。锚点是一个空锚点时，看紧跟着的那一段是不是这个标题
    （原文里 <div id> 包着标题的情况），是就按那一段算；不是就当这一段已被删掉（tag = ""）"""
    v = el_view(items, index, anchor)
    if v is None or v["tag"] != "":
        return v
    k = index.get(anchor)
    for j in range(k + 1, min(len(items), k + 4)):
        it = items[j]
        if it.kind == "anchor":
            continue
        if it.kind != "block":
            break
        _s, root = _root_el(it.html)
        if root is None:
            break
        t = heading_text(root)[0] if root.name in HEADINGS else norm_ws(el_text(root))[:80]
        if title and _title_similar(t, title):
            return {"tag": root.name if root.name in HEADINGS else "p", "title": t}
        break
    return v


def prune_doc_entries(items, entries, anchor_of, index=None):
    """清理目录里已经不在工作稿里的条目（「刷新」「重新扫描」时用）：
    · 锚点找不到、或只剩一个空锚点（那段被删掉时留下的）
    · 旧版留下的「校对时已删除」项（没勾选、正文里已不是标题）
    · 没勾选、锚点落到了文字不相干的另一段上（删掉标题时锚点迁到了相邻段落）
    后两种只看在软件里改过的段落（原文里的段落不动，避免繁简转换等让文字对不上时误删）。
    返回 (保留的目录项, [(移除的目录项, 原因)])"""
    index = doc_index(items) if index is None else index
    kept, gone = [], []
    for e in entries:
        a = anchor_of(e)
        k = index.get(a) if a else None
        if k is None or k >= len(items):
            gone.append((e, "deleted"))
            continue
        edited = bool(items[k].patch)
        names = [str(e.get("orig") or ""), str(e.get("title") or "")]
        v = _entry_view(items, index, a, names[0] or names[1])
        if v is None or (v["tag"] == "" and edited):
            gone.append((e, "deleted"))
            continue
        if not e.get("checked") and v["tag"] not in HEADINGS:
            if str(e.get("note") or "") == "校对时已删除":
                gone.append((e, "deleted"))
                continue
            has_img = "<img" in (items[k].html or "")
            if edited and v["title"] and not has_img and not any(_title_similar(v["title"], n) for n in names if n):
                gone.append((e, "replaced"))
                continue
        kept.append(e)
    return kept, gone


def _unique_anchor(base, used):
    return unique_id(sanitize_id(base), used)


def doc_new_headings(items, lo, hi, orig, new, known, pid):
    """校对编辑在 items[lo:hi] 里「新加」的标题（原来是正文段落改成标题、或新插入的标题行）。
    没有 id 的补上 id。返回 (新序列, [(位置, 锚点, 标签, 标题)])"""
    created = patch_created_headings({"orig": list(orig or []), "new": list(new or [])})
    if not created:
        return items, []
    out = list(items)
    blocks = [k for k in range(lo, min(hi, len(out))) if out[k].kind == "block"]
    same = len(blocks) == len(new or [])
    used = set(doc_index(out))
    found, taken = [], set()
    for h, j in sorted(created.items(), key=lambda x: x[1]):
        if same:
            k = blocks[j] if j < len(blocks) else None
        else:
            k = next((k for k in blocks if k not in taken and _ROOT_HEAD.match(out[k].html)
                      and block_hash(out[k].html) == h), None)
        if k is None or k in taken:
            continue
        taken.add(k)
        it = out[k]
        m = _ROOT_HEAD.match(it.html)
        if not m:
            continue
        if known & set(it.ids):
            continue
        _soup, root = _root_el(it.html)
        if root is None:
            continue
        if not root.get("id"):
            root["id"] = _unique_anchor(f"pt{pid}-{j}", used)
            it = out[k] = make_item(root, it.file, it.patch)
        found.append((k, root["id"], m.group(1).lower(), heading_text(root)[0]))
    return out, found


def doc_set_block(items, k, tag=None, anchor_hint="h"):
    """把第 k 块改成 tag（h1..h6 / p；None = 不改标签），保证块根元素带 id。返回 (新序列, 锚点, 原标签, 标题)；改不了返回 None"""
    if not (0 <= k < len(items)) or items[k].kind != "block":
        return None
    it = items[k]
    _soup, root = _root_el(it.html)
    if root is None or is_page_break(it):
        return None
    otag = root.name
    if tag and root.name != tag:
        _set_tag(root, tag)
    if not root.get("id"):
        root["id"] = _unique_anchor(f"{anchor_hint}{k}", set(doc_index(items)))
    out = list(items)
    h = _BAD_XML.sub("", root.decode(formatter="minimal"))
    if h != it.html:
        out[k] = make_item(root, it.file, it.patch)
    title = heading_text(root)[0] if root.name in HEADINGS else norm_ws(el_text(root))[:80]
    return out, root["id"], otag, title


def doc_entry_level(items, index, entries, anchor_of, k, tag):
    """新加标题的目录级别：参照正文里它前面最近的一个目录项（标签差几级，目录就差几级）"""
    best, bk = None, -1
    for e in entries:
        kk = index.get(anchor_of(e) or "")
        if kk is not None and kk < k and kk > bk:
            best, bk = e, kk
    lv = _hnum(tag) or 1
    if best is not None:
        st = el_view(items, index, anchor_of(best))
        if st is not None and st["tag"] in HEADINGS and _hnum(tag):
            lv = int(best.get("level") or 1) + _hnum(tag) - _hnum(st["tag"])
    return max(1, min(6, lv))


def new_doc_entry(anchor, tag, title, level, file_no=0, note="校对时新加", src="校对新加", checked=True):
    e = {"key": PATCH_KEY + anchor, "anchor": anchor, "orig": title, "title": title, "level": int(level),
         "checked": bool(checked), "edited": True, "htag": "", "fmt": [], "otag": tag, "file": file_no,
         "note": note, "src": src}
    return e


def order_doc_entries(entries, items, anchor_of):
    """校对 / 重新扫描新加的目录项按正文顺序插好位置（其余目录项顺序不动）"""
    return _order_patch_entries(entries, doc_index(items), anchor_of)


def scan_doc(items, entries, anchor_of, opts, skip_anchors=None):
    """「重新扫描」：按工作稿（软件里改过的正文）重新整理目录，不读原文件。
    · 已有的目录项：保留你的勾选 / 改名 / 级别；锚点已不在正文里的（那段已被删掉）移除
    · 正文里新出现、目录里还没有的标题（h1~h6）→ 新增：属于「识别的标题级别」的默认勾选，其余不勾选
    · 符合章节正则、还没进目录的短段落（如「第十章 xxx」）→ 新增并勾选
    · skip_anchors：在目录里手动删掉的条目的锚点，不再识别回来
    返回 (新序列, 新目录状态列表, 统计)；统计里 gone = 被移除的目录项列表"""
    index = doc_index(items)
    kept, gone = prune_doc_entries(items, entries, anchor_of, index)
    removed = len(gone)
    known = {anchor_of(e) for e in kept} | set(skip_anchors or ())
    levels = {f"h{int(n)}" for n in (getattr(opts, "heading_levels", None) or [1])}
    chap_re = compile_regex(opts.chapter_regex, re.I) if getattr(opts, "use_regex", True) and opts.chapter_regex else None
    maxlen = int(getattr(opts, "regex_max_len", 40) or 40)
    exc_re = compile_regex(opts.heading_exclude) if getattr(opts, "heading_exclude", "") else None
    used = set(index)
    out, added = list(items), []
    for k, it in enumerate(out):
        if it.kind != "block" or (known & set(it.ids)) or is_page_break(it) or is_hidden_item(it):
            continue
        m = _ROOT_HEAD.match(it.html)
        if m:
            tag, src = m.group(1).lower(), "标题"
            checked = tag in levels or bool(chap_re is not None and 0 < len(it.text) <= maxlen
                                            and chap_re.search(it.text) and not _is_sentence_text(it.text))
        elif chap_re is not None and it.html.startswith("<p") and 0 < len(it.text) <= maxlen \
                and chap_re.search(it.text) and not _is_sentence_text(it.text) and not _sentence_like(it.text) \
                and not re.search(r"[。！？；!?]", it.text) and not (exc_re is not None and exc_re.search(it.text)):
            tag, checked, src = "p", True, "正则"
        else:
            continue
        _soup, root = _root_el(it.html)
        if root is None:
            continue
        if not root.get("id"):
            root["id"] = _unique_anchor(f"rs{k}", used)
            out[k] = make_item(root, it.file, it.patch)
        a = root["id"]
        title = heading_text(root)[0] if tag in HEADINGS else norm_ws(el_text(root))[:80]
        if not title:
            continue
        lv = _hnum(tag) if tag in HEADINGS else (1 if VOLUME_RE.match(title) else 2 if any(
            (str(x.get("otag") or "") == "p" or _hnum(str(x.get("otag") or "")) == 1) and VOLUME_RE.match(
                str(x.get("title") or "")) for x in kept) else 1)
        added.append(new_doc_entry(a, tag, title, lv, it.file, note="重新扫描时识别", src=src, checked=checked))
        known.add(a)
    allx = kept + added
    out_entries = order_doc_entries(allx, out, anchor_of) if added else allx
    return out, out_entries, {"removed": removed, "added": len(added), "gone": [e for e, _w in gone],
                              "added_checked": sum(1 for e in added if e["checked"])}


def doc_to_json(items):
    """工作稿 → 可写进工程文件的列表"""
    return [[it.kind, it.html, it.file, list(it.ids), it.text, it.patch] for it in items]


def doc_from_json(rows):
    out = []
    for r in rows or []:
        try:
            kind, h, f, ids, text, patch = (list(r) + [None] * 6)[:6]
            out.append(Item(str(kind or "block"), str(h or ""), int(f or 0), list(ids or []), str(text or ""),
                            block_hash(h or ""), str(patch or "")))
        except Exception:  # noqa  坏行跳过
            continue
    return out


# ----------------------------------------------------------------------------- 全书查找替换规则
_TAG_SPLIT = re.compile(r"(<[^>]+>)")


def compile_rule(r):
    pat = (r or {}).get("find") or ""
    if not pat:
        return None
    try:
        return re.compile(pat if r.get("regex") else re.escape(pat), 0 if r.get("case") else re.I)
    except re.error:
        return None


def _min_escape(s):
    return s.replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;")


def sub_html(html_text, rx, repl, regex=False, scope="text"):
    """在一个块的 HTML 中替换。scope=text：只改文字、保留标签；scope=html：直接改 HTML 源码。返回 (新html, 次数)"""
    fn = (lambda m: m.expand(repl)) if regex else (lambda m: repl)
    if scope == "html":
        return rx.subn(fn, html_text)
    parts = _TAG_SPLIT.split(html_text)
    total = 0
    for k in range(0, len(parts), 2):
        if not parts[k]:
            continue
        seg = _html.unescape(parts[k])
        new, n = rx.subn(fn, seg)
        if n:
            parts[k] = _min_escape(new)
            total += n
    return "".join(parts), total


def plain_of(html_text):
    return _html.unescape(_TAG_SPLIT.sub("", html_text or ""))


def _active_rules(rules):
    out = []
    for r in rules or []:
        if not r.get("enabled", True):
            continue
        kind = r.get("kind") or "replace"
        if kind == "drop":
            out.append((r, "drop", (set(r.get("keys") or []), set(r.get("dkeys") or []))))
        elif kind == "fix":
            out.append((r, "fix", tuple(r.get("codes") or FIX_CODES)))
        else:
            rx = compile_rule(r)
            if rx is not None:
                out.append((r, "replace", rx))
    return out


def text_key(text):
    """段落文字的比对键（去标点空白、分页标记，转小写）；dkey 再把数字统一为 #（页码类内容）"""
    k = _dedup_key(norm_ws(text))
    return k, re.sub(r"\d+", "#", k)


def apply_rules(items, rules):
    """
    依次对正文块套用启用的规则。返回 (新序列, {rule_id: 受影响段数})。
    规则种类：replace 查找替换（默认）/ drop 按文字删除整段（重复的页眉页脚等）/ fix 自动修复乱码、不可见字符等。
    替换后变空或被删除的段落会被移除（保留其锚点）。
    """
    active = _active_rules(rules)
    if not active:
        return list(items), {}
    out, counts = [], Counter()
    ids = all_ids(items) if any(kind == "fix" and "note" in arg for _r, kind, arg in active) else None
    for it in items:
        if it.kind != "block":
            out.append(it)
            continue
        h, changed, structural, dropped = it.html, False, False, False
        for r, kind, arg in active:
            if kind == "drop":
                txt = it.text if (h is it.html and it.text) else norm_ws(plain_of(h))
                if len(txt) > 200:            # 页眉页脚都是短段落
                    continue
                k, dk = text_key(txt)
                if k and (k in arg[0] or dk in arg[1]):
                    dropped = True
                    counts[r.get("id")] += 1
                    break
                continue
            if kind == "fix":
                if h is it.html and it.text and not _maybe_bad(it.text) and "&" not in h \
                        and not ("note" in arg and NOTE_MARK_RE.search(it.text)):
                    continue
                nh, n = fix_html(h, arg, ids)
                if n and nh != h:
                    h, changed = nh, True
                    counts[r.get("id")] += 1
                continue
            scope = r.get("scope") or "text"
            if scope == "text" and not arg.search(plain_of(h)):
                continue
            try:
                nh, n = sub_html(h, arg, r.get("repl") or "", bool(r.get("regex")), scope)
            except (re.error, IndexError):
                continue
            if n and nh != h:
                h, changed = nh, True
                structural = structural or scope == "html"
                counts[r.get("id")] += 1
        if dropped:
            for x in it.ids:
                out.append(make_item(new_tag("div", id=x, class_="anchor"), it.file, it.patch))
            continue
        if not changed:
            out.append(it)
            continue
        if not structural:
            # 只改了文字：标签结构不变，无需重新解析
            txt = norm_ws(plain_of(h))
            if txt or "<img" in h:
                out.append(Item("block", h, it.file, list(it.ids), txt, block_hash(h), it.patch))
            else:
                for x in it.ids:
                    out.append(make_item(new_tag("div", id=x, class_="anchor"), it.file, it.patch))
            continue
        new_items = fragment_items(h, it.file, it.patch)
        have = {x for ni in new_items for x in ni.ids}
        for x in it.ids:
            if x not in have:
                new_items.insert(0, make_item(new_tag("div", id=x, class_="anchor"), it.file, it.patch))
        out.extend(new_items)
    return out, dict(counts)


def rules_transform_htmls(htmls, rules):
    if not rules:
        return list(htmls)
    pseudo = [Item("block", h, 0, [], "", "") for h in htmls]
    items, _ = apply_rules(pseudo, rules)
    return [it.html for it in items if it.kind == "block"]


def _dedupe_ids(items):
    seen = set()
    for k, it in enumerate(items):
        dup = [x for x in it.ids if x in seen]
        if dup:
            h = it.html
            for x in dup:
                h = h.replace(f' id="{x}"', "", 1)
            items[k] = Item(it.kind, h, it.file, [x for x in it.ids if x not in dup], it.text, it.hash, it.patch)
        seen.update(it.ids)


# ----------------------------------------------------------------------------- 体检：乱码 / 错误字符 / 重复页眉页脚
# (代码, 说明, 能否自动修复)
ISSUE_TYPES = [
    ("replacement", "无法还原的乱码（� / 锟斤拷 / 烫烫烫）", False),
    ("gbk", "疑似编码错乱的中文（如 鍙戦€佺殑）", True),
    ("latin", "UTF-8 被误读的乱码（如 Ã©、â€œ）", True),
    ("qmark", "编码丢失变成的问号（???）", False),
    ("box", "方块 / 缺字符号（□□）", False),
    ("pua", "私用区字符（多为网站反爬字体，无法显示）", False),
    ("control", "控制字符", True),
    ("invisible", "不可见字符（零宽空格、软连字符等）", True),
    ("entity", "残留的 HTML 转义（&nbsp; &#12345; 等）", True),
    ("code", "残留代码 / 标签（function、<div>、CSS 等）", False),
    ("error", "错误页 / 占位文字（404、加载中、undefined 等）", False),
    ("url", "残留网址", True),
    ("ad", "推广语（请记住本站、求月票等）", False),
    ("note", "未设置跳转的注释角标（[1]、①、〔注2〕等；已链接到注释的不算）", True),
]
ISSUE_LABEL = {k: v for k, v, _f in ISSUE_TYPES}
ISSUE_ORDER = {k: i for i, (k, _v, _f) in enumerate(ISSUE_TYPES)}
FIX_CODES = ("entity", "latin", "gbk", "invisible", "control", "url", "note")

_RX_REPL = re.compile(r"\ufffd+|(?:锟斤拷)+|(?:烫烫)+烫?|(?:屯屯)+屯?")
_RX_QMARK = re.compile(r"(?<=[\u4e00-\u9fff，。])\?{2,}|\?{3,}(?=[\u4e00-\u9fff])|\?{4,}")
_RX_BOX = re.compile(r"[□■▯▢◻◼]{2,}|[□▯]")
_RX_PUA = re.compile(r"[\ue000-\uf8ff]+")
_RX_CONTROL = re.compile(r"[\x00-\x08\x0b\x0c\x0e-\x1f\x7f-\x9f]+")
_RX_INVIS = re.compile(r"[\u200b-\u200f\u202a-\u202e\u2060-\u2064\ufeff\u00ad]+")
_RX_ENTITY = re.compile(r"&(?:[a-zA-Z]{2,8}|#\d{2,7}|#[xX][0-9a-fA-F]{2,6});")
_RX_CODE = re.compile(r"\bfunction\s*\(|\bvar\s+[A-Za-z_$][\w$]*\s*=|\bdocument\.(?:write|getElementById|cookie|createElement)|"
                      r"\bwindow\.\w+|\$\(\s*['\"]|\binnerHTML\b|</?(?:p|div|br|span|script|style|a|font|img)\b[^>]*>|"
                      r"\{\s*[\w-]+\s*:\s*[^;{}]{1,40};[^{}]*\}|@media\b|!important")
_RX_ERROR_A = re.compile(r"\b(?:undefined|NaN)\b|\[object \w+\]|\b40[34] (?:Not Found|Forbidden)\b|"
                         r"\b50[0-4] (?:Internal Server Error|Bad Gateway|Service (?:Temporarily )?Unavailable|Gateway Time-?out)\b|"
                         r"Just a moment\.\.\.|Checking your browser|Access denied|Page not found", re.I)
_RX_ERROR_C = re.compile(r"页面不存在|访问出错|请求失败|内容加载失败|章节内容缺失|正在加载中?|加载中[.。…]*$|请稍后再试|"
                         r"(?:请)?刷新(?:页面)?重试|本章(?:内容)?(?:正在)?(?:手打|更新)中")
_RX_URL = re.compile(r"(?:https?://|www\.)[A-Za-z0-9./?=&%#_~:+\-]+|"
                     r"\b[A-Za-z0-9][A-Za-z0-9\-]{1,30}\.(?:com|net|org|cn|cc|la|info|me|tw|co|io|xyz|top|vip)\b(?:/[\w./?=&%#\-]*)?",
                     re.I)
_RX_AD = re.compile(r"请记住本(?:站|书)|本书首发|最新章节|手机(?:阅读|用户|版)|加入书签|求(?:月票|推荐票|收藏|订阅)|"
                    r"笔趣阁|顶点小说|起点中文|免费阅读|无弹窗|全文阅读|本章未完|未完待续|点击下一页|章节报错|"
                    r"一秒记住|看最新章节|天才一秒")
_RX_LATIN_RUN = re.compile("[\u0080-\u00ff\u0152\u0153\u0160\u0161\u0178\u017d\u017e\u0192\u02c6\u02dc\u2013\u2014"
                           "\u2018-\u201e\u2020-\u2022\u2026\u2030\u2039\u203a\u20ac\u2122]{2,}")
_RX_WIDE_RUN = re.compile(r"[^\x00-\x7f\s，。！？、；：“”‘’（）《》【】…—·]{3,}")
_RX_HAS_ASCII = re.compile(r"[A-Za-z0-9&<>{}$?@]")
_RX_ASCII_HINT = re.compile(r"[&<>{}$?]|function|var\s|document|window|innerHTML|undefined|NaN|object|"
                            r"40[34]|50[0-4]|moment|browser|denied|not found|http|www|\.(?:com|net|org|cn|cc|la|info|me|tw|co|io|xyz|top|vip)\b|@media|important",
                            re.I)
_RX_SPECIAL = re.compile("[\ufffd\ue000-\uf8ff\x00-\x08\x0b\x0c\x0e-\x1f\x7f-\x9f\u200b-\u200f\u202a-\u202e"
                         "\u2060-\u2064\ufeff\u00ad□■▯▢◻◼\u00c2-\u00f4锟烫屯]")
_DETECT = [("replacement", _RX_REPL), ("qmark", _RX_QMARK), ("box", _RX_BOX), ("pua", _RX_PUA),
           ("control", _RX_CONTROL), ("invisible", _RX_INVIS), ("entity", _RX_ENTITY), ("code", _RX_CODE),
           ("error", _RX_ERROR_A), ("error", _RX_ERROR_C), ("url", _RX_URL), ("ad", _RX_AD)]
_ASCII_CODES = {"code", "url", "entity"}


def _non_gb2312(s):
    """不在 GB2312（常用汉字）里的字符数（C 层编码计数，速度快）"""
    if s.isascii():
        return 0
    return s.encode("gb2312", errors="replace").count(b"?") - s.count("?")


def _in_gb2312(ch):
    try:
        ch.encode("gb2312")
        return True
    except UnicodeEncodeError:
        return False


def _cp1252_bytes(s):
    """按 Windows-1252 还原字节（1252 未定义的 0x81/0x8D/0x8F/0x90/0x9D 按 Latin-1 处理）"""
    out = bytearray()
    for ch in s:
        try:
            out += ch.encode("cp1252")
        except UnicodeEncodeError:
            if ord(ch) < 256:
                out.append(ord(ch))
            else:
                return None
    return bytes(out)


def _fix_latin_run(run):
    b = _cp1252_bytes(run)
    if b is None:
        return None
    try:
        fixed = b.decode("utf-8")
    except UnicodeDecodeError:
        return None
    return fixed if fixed != run and len(fixed) < len(run) else None


def _gbk_bytes(p):
    """乱码文字 → 原始字节。Windows 的 GBK（cp936）把单字节 0x80 显示为 €，Python 的 gb18030 不会这样编码，需单独处理"""
    return b"\x80".join(x.encode("gb18030") for x in p.split("\u20ac"))


def _fix_gbk_run(run):
    """
    UTF-8 文字被按 GBK 解读后的乱码 → 还原。原文在解读时已丢失字节的位置（显示为 �）无法还原，保留为 �，
    其余部分尽量还原（例：鏂囦欢鍙戦�佹垚鍔 → 文件发�成功）。还原结果不像正常中文时返回 None。
    """
    pieces = run.split("\ufffd")
    out, good, total = [], 0, 0
    for i, p in enumerate(pieces):
        if p:
            try:
                dec = _gbk_bytes(p).decode("utf-8", errors="replace")
            except UnicodeEncodeError:
                return None
            total += len(dec)
            good += len(dec) - dec.count("\ufffd")
            out.append(dec)
        if i < len(pieces) - 1:
            out.append("\ufffd")
    fixed = re.sub("\ufffd+", "\ufffd", "".join(out))
    core_txt = fixed.replace("\ufffd", "")
    if fixed == run or not total or good < 0.5 * total or len(re.findall(r"[\u4e00-\u9fff]", core_txt)) < 2:
        return None
    if _non_gb2312(core_txt) > max(1, len(core_txt) // 10) or _RX_ODD_SCRIPT.search(core_txt):
        return None
    return fixed


_RX_ODD_SCRIPT = re.compile(r"[^\x00-\x7f\u3000-\u303f\u3400-\u9fff\uff00-\uffef“”‘’—…·\ufffd]")


def _gbk_runs(s):
    """疑似「UTF-8 被当成 GBK」的片段：生僻字比例高；返回 [(start, end, 还原结果或 None)]"""
    out = []
    if _non_gb2312(s) < 2:
        return out
    for m in _RX_WIDE_RUN.finditer(s):
        run = m.group(0)
        bad = _non_gb2312(run.replace("\ufffd", ""))
        if bad < 2 or bad < 0.4 * len(run) or len(re.findall(r"[\u3400-\u9fff]", run)) < 2:
            continue
        fixed, off = None, 0
        for off in range(0, max(1, min(6, len(run) - 2))):     # 乱码前面可能夹着几个正常字
            fixed = _fix_gbk_run(run[off:])
            if fixed is not None and (not fixed.startswith("\ufffd") or run[off] == "\ufffd"):
                break
            fixed = None
        if fixed is None:
            off = 0
            if bad < 0.6 * len(run) or len(run) < 6:      # 无法还原的，只在很像乱码时才提示
                continue
        out.append((m.start() + off, m.end(), fixed))
    return out


def _latin_runs(s):
    out = []
    for m in _RX_LATIN_RUN.finditer(s):
        run = m.group(0)
        if not re.search("[\u00c2-\u00f4]", run):
            continue
        fixed = _fix_latin_run(run)
        if fixed is not None:
            out.append((m.start(), m.end(), fixed))
    return out


def fix_text(s, codes=FIX_CODES, keep_lead=True):
    """按 codes 自动修复一段纯文字，返回 (新文字, 改动处数)。顺序：转义 → 乱码还原 → 去不可见 / 控制字符 → 网址
    keep_lead：段首的注释编号保留（那是注释正文本身或列表编号）；这段文字不在段首时传 False"""
    n = 0
    codes = set(codes)
    if not _maybe_bad(s) and not ("note" in codes and NOTE_MARK_RE.search(s)):
        return s, 0
    if "entity" in codes:
        for _ in range(3):
            if not _RX_ENTITY.search(s):
                break
            t = _html.unescape(s)
            if t == s:
                break
            s, n = t, n + 1
    for code, finder in (("latin", _latin_runs), ("gbk", _gbk_runs)):
        if code in codes:
            runs = [r for r in finder(s) if r[2] is not None]
            for a, b, fixed in reversed(runs):
                s = s[:a] + fixed + s[b:]
                n += 1
    for code, rx in (("invisible", _RX_INVIS), ("control", _RX_CONTROL)):
        if code in codes:
            s, k = rx.subn("", s)
            n += k
    if "note" in codes:
        lead = len(s) - len(s.lstrip()) if keep_lead else -1
        s2 = NOTE_MARK_RE.sub(lambda m: m.group(0) if m.start() == lead else "", s)
        if s2 != s:
            s, n = s2, n + 1
    if "url" in codes:
        s2, k = _RX_URL.subn("", s)
        if k:
            s = re.sub(r"[ \t]{2,}", " ", s2)
            s = re.sub(r"[（(\[【]\s*[)）\]】]", "", s)
            n += k
    return s, n


def fix_html(h, codes=FIX_CODES, ids=None):
    """在块 HTML 的文字部分自动修复（不动标签），返回 (新html, 改动处数)。
    删除注释角标（note）时：已设置为可跳转的注释角标（链接到注释的 <a href="#…">）不删；
    段首的注释编号不删；删完留下的空 <sup></sup> 一并去掉。ids：全书现有的 id（判断链接能否跳转），None 表示不检查目标"""
    parts = _TAG_SPLIT.split(h)
    codes = tuple(codes)
    has_note = "note" in codes
    no_note = tuple(c for c in codes if c != "note")
    total = 0
    linked = _linked_note_ranges(parts, ids) if has_note else set()
    first = True
    for k in range(0, len(parts), 2):
        if not parts[k]:
            continue
        seg = _html.unescape(parts[k])
        if k in linked:
            cs, keep = no_note, True
        else:
            cs, keep = codes, first
        if seg.strip():
            first = False
        if not cs:
            continue
        new, n = fix_text(seg, cs, keep_lead=keep)
        if n:
            parts[k] = _min_escape(new)
            total += n
    out = "".join(parts)
    if total and has_note:
        for _ in range(3):
            out2 = _EMPTY_MARK_TAG.sub("", out)
            if out2 == out:
                break
            out = out2
    return out, total


_EMPTY_MARK_TAG = re.compile(r"<(sup|sub|small|span)\b(?![^>]*\bid=)[^>]*>\s*</\1>")
_A_OPEN = re.compile(r"<a\b([^>]*)>", re.I)
_A_CLOSE = re.compile(r"</a\s*>", re.I)
_HREF_ATTR = re.compile(r"""\bhref\s*=\s*(?:"([^"]*)"|'([^']*)')""", re.I)
_CLASS_ATTR = re.compile(r"""\bclass\s*=\s*(?:"([^"]*)"|'([^']*)')""", re.I)
_LINK_MARK_TXT = re.compile(r"[^\u3400-\u9fffA-Za-z]{1,4}")          # 链接文字是短符号：*、†、※、私用区图标等


def _is_note_link(attrs, txt, ids):
    """<a> 是不是可以跳转的注释角标（或注释里跳回正文的编号）"""
    m = _HREF_ATTR.search(attrs or "")
    href = _html.unescape((m.group(1) if m.group(1) is not None else m.group(2)) if m else "").strip()
    if not href.startswith("#") or len(href) < 2:
        return False
    if ids is not None and urllib.parse.unquote(href[1:]) not in ids and href[1:] not in ids:
        return False                                      # 目标已经不在了：点了不会跳，不算
    mc = _CLASS_ATTR.search(attrs or "")
    cls = (mc.group(1) or mc.group(2) or "") if mc else ""
    t = txt.strip()
    if not t:
        return False
    return bool(_NOTEREF_RE.search(cls) or NOTE_MARK_RE.fullmatch(t) or _TITLE_MARK_TXT.match(t)
                or _LINK_MARK_TXT.fullmatch(t))


def _linked_note_ranges(parts, ids=None):
    """_TAG_SPLIT 切开的块 HTML → 位于「可跳转的注释角标」链接里的文字片段下标集合"""
    out, stack = set(), []
    for k, p in enumerate(parts):
        if k % 2:
            if _A_CLOSE.match(p):
                if stack:
                    attrs, segs = stack.pop()
                    txt = "".join(_html.unescape(parts[j]) for j in segs)
                    if _is_note_link(attrs, txt, ids):
                        out.update(segs)
                        if stack:                         # 嵌套的链接（不规范，但也可能出现）：外层也包含这些文字
                            stack[-1][1].extend(segs)
                    elif stack:
                        stack[-1][1].extend(segs)
                continue
            m = _A_OPEN.match(p)
            if m and not p.endswith("/>"):
                stack.append((m.group(1), []))
        elif p and stack:
            stack[-1][1].append(k)
    return out


def linked_note_spans(html_text, ids=None):
    """块 HTML 里已设置为可跳转的注释角标 → 在 plain_of(html_text) 文字中的位置 [(起, 止)]"""
    if "<a" not in html_text and "<A" not in html_text:
        return []
    parts = _TAG_SPLIT.split(html_text)
    linked = _linked_note_ranges(parts, ids)
    if not linked:
        return []
    spans, pos = [], 0
    for k in range(0, len(parts), 2):
        n = len(_html.unescape(parts[k])) if parts[k] else 0
        if k in linked and n:
            if spans and spans[-1][1] == pos:
                spans[-1] = (spans[-1][0], pos + n)
            else:
                spans.append((pos, pos + n))
        pos += n
    return spans


def all_ids(items):
    """全书现有的 id（判断注释链接能否跳转）"""
    out = set()
    for it in items:
        out.update(it.ids or ())
    return out


def _mask_spans(t, spans):
    """把已链接的注释角标换成同样长度的全角空格：位置不变，又不会被当成乱码 / 角标"""
    for a, b in spans or ():
        t = t[:a] + "\u3000" * (b - a) + t[b:]
    return t


def _maybe_bad(t):
    """快速预筛：绝大多数正常段落在这里就被排除"""
    return bool(_RX_SPECIAL.search(t) or (_RX_HAS_ASCII.search(t) and _RX_ASCII_HINT.search(t))
                or _RX_AD.search(t) or _RX_ERROR_C.search(t) or _non_gb2312(t) >= 2)


def text_issues(t, skip=None):
    """一段文字中的问题：[(code, start, end, 能否修复)]，按出现位置排序。
    skip：不检查的位置 [(起, 止)]，即已设置为可跳转的注释角标（linked_note_spans）"""
    found = []
    lead = len(t) - len(t.lstrip())
    if skip:
        t = _mask_spans(t, skip)
    if not _maybe_bad(t):
        m = next((x for x in NOTE_MARK_RE.finditer(t) if x.start() != lead), None) if NOTE_MARK_RE.search(t) else None
        return [("note", m.start(), m.end(), True)] if m else found
    has_ascii = bool(_RX_HAS_ASCII.search(t))
    seen = set()
    for code, rx in _DETECT:
        if code in seen or (not has_ascii and (code in _ASCII_CODES or rx is _RX_ERROR_A or code == "qmark")):
            continue
        m = rx.search(t)
        if m:
            seen.add(code)
            found.append((code, m.start(), m.end(), code in FIX_CODES))
    m = next((x for x in NOTE_MARK_RE.finditer(t) if x.start() != lead), None) if NOTE_MARK_RE.search(t) else None
    if m:
        found.append(("note", m.start(), m.end(), True))
    for a, b, fixed in _gbk_runs(t)[:1]:
        found.append(("gbk", a, b, fixed is not None))
    for a, b, _fx in _latin_runs(t)[:1]:
        found.append(("latin", a, b, True))
    return sorted(found, key=lambda x: (x[1], ISSUE_ORDER[x[0]]))


def html_issues(html_text, ids=None):
    """块 HTML 的问题（同 text_issues，位置按 plain_of 的文字算）；已设置为可跳转的注释角标不算问题"""
    return text_issues(plain_of(html_text), linked_note_spans(html_text, ids))


_LINE_TOKEN = re.compile(r"&(?:[a-zA-Z]{2,8}|#\d{1,7}|#[xX][0-9a-fA-F]{1,6});|.", re.S)


def line_issue_span(line, ids=None):
    """编辑区的一行（block_to_line 的格式）里第一个问题的位置 (起, 止)；没有问题返回 None。
    含行内标签的行：按文字检查（标签不算残留代码），已设置为可跳转的注释角标不算"""
    if "<" not in line:
        found = text_issues(line)
        return (found[0][1], found[0][2]) if found else None
    parts = _TAG_SPLIT.split(line)
    pmap, off = [], 0                                       # 文字第 i 个字 → 行内的 (起, 止)
    for k, p in enumerate(parts):
        if k % 2 == 0 and p:
            for m in _LINE_TOKEN.finditer(p):
                for _ch in _html.unescape(m.group(0)):
                    pmap.append((off + m.start(), off + m.end()))
        off += len(p)
    found = html_issues(line, ids)
    if not found or not pmap:
        return None
    _c, a, b, _f = found[0]
    a, b = min(a, len(pmap) - 1), min(max(b, a + 1), len(pmap))
    return pmap[a][0], pmap[b - 1][1]


def scan_issues(items, ignored=None, limit=5000):
    """
    逐段检查乱码 / 错误字符串。返回 [dict(k, codes, snippet, fix)]：
      k 序列位置；codes 问题代码（按严重程度）；snippet 带【】标记的片段；
      fix 自动修复后的 html（"" 表示修复后整段为空、应删除；None 表示无法自动修复）。
    ignored：已忽略的段落指纹（Item.hash）集合。
    """
    ignored = ignored or set()
    out = []
    ids = all_ids(items)
    for k, it in enumerate(items):
        if it.kind != "block" or it.hash in ignored or is_hidden_item(it):
            continue
        t = plain_of(it.html)
        if not t.strip():
            continue
        found = text_issues(t, linked_note_spans(it.html, ids))      # 已链接到注释的角标不算问题
        if not found:
            continue
        codes = sorted({f[0] for f in found}, key=lambda c: ISSUE_ORDER[c])
        _c, a, b, _fx = found[0]
        s, e = max(0, a - 18), min(len(t), b + 18)
        bad = t[a:b]
        shown = "".join(f"\\u{ord(ch):04x}" if (ch in "\ufeff\u00ad" or 0x200b <= ord(ch) <= 0x206f or ord(ch) < 32
                                                  or 0x7f <= ord(ch) <= 0x9f) else ch for ch in bad)
        snippet = (("…" if s else "") + t[s:a] + "【" + shown[:40] + "】" + t[b:e] + ("…" if e < len(t) else "")).replace("\n", " ")
        fixable = [c for c in codes if c in FIX_CODES]
        fix = None
        if fixable:
            nh, n = fix_html(it.html, fixable, ids)
            if n and nh != it.html:
                fix = nh if (norm_ws(plain_of(nh)) or "<img" in nh) else ""
        out.append({"k": k, "codes": codes, "snippet": snippet, "fix": fix})
        if len(out) >= limit:
            break
    return out


def find_repeats(items, protect_ids=None, ignored=None, max_len=120):
    """
    找出反复出现的短段落（疑似页眉、页脚、站名、水印、页码）。
    返回 [dict(gkey, keys, use_dkey, sample, count, files, edge, kind, items, checked, noise)]，按可信度排序。
      edge：出现在文件开头 / 结尾 3 段内的比例；checked：建议默认勾选删除。
    """
    protect_ids = protect_ids or set()
    ignored = ignored or set()
    chap = re.compile(DEFAULT_CHAPTER_RE, re.I)
    per_file = {}
    for k, it in enumerate(items):
        if it.kind != "block" or "<img" in it.html or is_hidden_item(it):
            continue
        t = it.text or norm_ws(plain_of(it.html))
        if not t or len(t) > max_len or (it.ids and set(it.ids) & protect_ids):
            continue
        per_file.setdefault(it.file, []).append((k, t))
    nf = max(1, len({it.file for it in items if it.kind == "marker"}) or len(per_file))
    groups = {}
    for f, lst in per_file.items():
        n = len(lst)
        for pos, (k, t) in enumerate(lst):
            key, dkey = text_key(t)
            if (len(key) < 2 and "#" not in dkey) or dkey in ignored:      # 单个数字（页码）也要统计
                continue
            g = groups.setdefault(dkey, {"gkey": dkey, "keys": Counter(), "texts": Counter(), "items": [],
                                         "files": set(), "head": 0, "tail": 0})
            g["keys"][key] += 1
            g["texts"][t] += 1
            g["items"].append(k)
            g["files"].add(f)
            if pos < 3:
                g["head"] += 1
            elif pos >= n - 3:
                g["tail"] += 1
    out = []
    need_files = max(3, -(-nf * 25 // 100)) if nf >= 4 else max(2, nf)
    for g in groups.values():
        cnt = len(g["items"])
        if cnt < 2:
            continue
        sample = g["texts"].most_common(1)[0][0]
        if chap.search(sample) and len(g["keys"]) > 1:
            continue                     # 「第1章」「第2章」……只是数字不同的章节标题
        nfiles = len(g["files"])
        edge = (g["head"] + g["tail"]) / cnt
        noise = bool(SEAM_NOISE_RE.search(sample) or _RX_AD.search(sample) or _RX_URL.search(sample)
                     or re.fullmatch(r"[\W_]*(?:第\s*)?\d+\s*(?:[/／]\s*\d+)?\s*页?[\W_]*", sample))
        wide = nfiles >= need_files
        if not (wide or (noise and cnt >= 3) or (cnt >= 5 and edge >= 0.8)):
            continue
        if not (edge >= 0.4 or noise or (nfiles >= max(3, nf // 2) and len(g["gkey"]) >= 4)):
            continue
        kind = "页眉" if g["head"] >= max(g["tail"], 1) * 2 and edge >= 0.6 else (
            "页脚" if g["tail"] >= max(g["head"], 1) * 2 and edge >= 0.6 else ("页眉/页脚" if edge >= 0.6 else "重复"))
        checked = (wide and edge >= 0.6) or (noise and (edge >= 0.4 or wide))
        out.append({"gkey": g["gkey"], "keys": sorted(g["keys"]), "use_dkey": len(g["keys"]) > 1,
                    "sample": sample, "count": cnt, "files": nfiles, "edge": round(edge, 2), "kind": kind,
                    "items": g["items"], "checked": bool(checked), "noise": noise})
    out.sort(key=lambda g: (not g["checked"], -g["files"], -g["count"]))
    return out[:300]


# ----------------------------------------------------------------------------- 接缝检查
SEAM_NOISE_RE = re.compile(r"本章未完|未完待续|下一页|下一章|继续阅读|点击|手机(?:版|阅读|用户)|最新章节|请记住|网址|"
                           r"www\.|\.com|加入书签|推荐票|月票|广告|上一页|返回目录", re.I)


@dataclass
class Seam:
    index: int      # 序列中 marker 的位置
    file: int       # 接缝后的文件序号
    flags: list     # [(code, 说明)]


def analyze_seams(items):
    markers = [k for k, it in enumerate(items) if it.kind == "marker"]
    seams = []
    for mi, m in enumerate(markers):
        if mi == 0:
            continue
        prev_m = markers[mi - 1]
        next_m = markers[mi + 1] if mi + 1 < len(markers) else len(items)
        prevs = [items[k] for k in range(prev_m + 1, m) if items[k].kind == "block"]
        nexts = [items[k] for k in range(m + 1, next_m) if items[k].kind == "block"]
        flags = []
        if not prevs:
            flags.append(("empty_prev", "前一文件无正文"))
        if not nexts:
            flags.append(("empty", "后一文件无正文"))
        if prevs and nexts:
            a, b = prevs[-1], nexts[0]
            at = a.text.strip()
            if a.html.startswith("<p") and b.html.startswith("<p") and at and not at.endswith(_END_PUNCT):
                flags.append(("broken", "前页末段未结束，可能断段"))
            pa = {_dedup_key(x.text) for x in prevs[-3:] if len(_dedup_key(x.text)) >= 4}
            if any(_dedup_key(x.text) in pa for x in nexts[:3]):
                flags.append(("dup", "接缝两侧有重复段落"))
            if re.match(r"<h[1-6]\b", b.html):
                ph = next((x for x in reversed(prevs) if re.match(r"<h[1-6]\b", x.html)), None)
                if ph is not None and _dedup_key(b.text) and _dedup_key(ph.text) == _dedup_key(b.text):
                    flags.append(("dup_head", "续页标题重复"))
        if any(len(x.text) <= 40 and SEAM_NOISE_RE.search(x.text) for x in prevs[-3:] + nexts[:3]):
            flags.append(("noise", "疑似残留提示文字"))
        seams.append(Seam(m, items[m].file, flags))
    return seams


# ----------------------------------------------------------------------------- 校对编辑：文本模式 ⇄ HTML
SEAM_LINE_PREFIX = "⟦"


PAGE_BREAK_LINE = "【分页】"                    # 文本模式里的分页行（单独一行）
PAGE_BREAK_HTML = '<hr class="page-break"/>'    # 工作稿里的分页标记；生成 EPUB 时从这里另起一页


def is_page_break(it):
    """序列中的这一项是不是手动插入的分页"""
    h = it.html if hasattr(it, "html") else str(it or "")
    return h.startswith("<hr") and "page-break" in h[:80]


def _escape_line(t):
    if t == PAGE_BREAK_LINE:
        return "\\" + t
    return "\\" + t if t.startswith(("#", "<", "![", SEAM_LINE_PREFIX, "\\")) else t


_INLINE_OK = {"b", "strong", "i", "em", "u", "s", "del", "ins", "sup", "sub", "span", "a", "br", "small", "mark",
              "ruby", "rt", "rp", "code", "q", "cite", "abbr"}
_INLINE_TAG_RE = re.compile(r"</?(?:%s)\b[^>]*>" % "|".join(sorted(_INLINE_OK)), re.I)


_LINE_BREAKS = re.compile(r"[\r\n\x0b\x0c\x1c-\x1e\x85\u2028\u2029]+")


def block_to_line(html_text):
    """一个块 → 恰好一行文字（不含任何换行符，保证编辑区的行与块一一对应）"""
    return _LINE_BREAKS.sub(" ", _block_to_line(html_text))


def _block_to_line(html_text):
    """一个块 → 一行文字。纯文字段落/标题转为简洁写法；只含粗体/斜体等行内格式的段落写成“文字+行内标签”；其它块保留为一行 HTML。"""
    soup = BeautifulSoup(html_text, "html.parser")
    el = next((c for c in soup.contents if isinstance(c, Tag)), None)
    if el is None:
        return _escape_line(norm_ws(soup.get_text()))
    attrs = {k: v for k, v in el.attrs.items() if k != "id"}
    cls = attrs.get("class") or []
    if isinstance(cls, str):
        cls = cls.split()
    if el.name == "hr" and "page-break" in cls:
        return PAGE_BREAK_LINE
    simple = all(isinstance(d, NavigableString) for d in el.descendants)
    if simple and set(attrs) <= {"class"} and not [c for c in cls if c != "chapter"]:
        txt = norm_ws(el.get_text())
        if el.name == "p" and txt:
            return _escape_line(txt)
        if el.name in HEADINGS and txt:
            return "#" * int(el.name[1]) + " " + txt
    if el.name == "p" and "pic" in cls:
        imgs = el.find_all("img")
        if len(imgs) == 1 and not el.get_text().strip():
            return f"![{imgs[0].get('alt', '')}]({imgs[0].get('src', '')})"
    if el.name == "p" and not attrs and el.get_text().strip() and \
            all(isinstance(d, NavigableString) or d.name in _INLINE_OK for d in el.descendants):
        inner = re.sub(r"\s*\n\s*", " ", el.decode_contents(formatter="minimal").strip())
        if not inner.startswith(("#", "![", SEAM_LINE_PREFIX, "\\")) and _INLINE_TAG_RE.search(inner):
            return inner
    return re.sub(r"\s*\n\s*", " ", html_text.strip())


def blocks_to_text(entries):
    """entries: [('block', html) | ('seam', 说明)] → (文本, 行→原html 映射)。未改动的行生成时原样还原。"""
    lines, lmap = [], {}
    for kind, val in entries:
        if kind == "seam":
            lines.append(f"{SEAM_LINE_PREFIX}{val}⟧")
            continue
        line = block_to_line(val)
        lines.append(line)
        lmap.setdefault(line, []).append(val)
    return "\n".join(lines), lmap


def text_to_blocks(text, line_map=None):
    """
    文本模式 → 块 html 列表。每个非空行一个段落：
        # 标题 / ## 标题 …    → h1 / h2 …
        ![说明](图片地址)     → 图片
        以 < 开头            → 原样 HTML（如 <p class="center">…</p>）
        文字中含 <b>/<i> 等  → 保留行内格式
        以 \\ 开头            → 普通文字（转义）
        ⟦…⟧                 → 接缝标记（忽略）
        【分页】              → 分页（生成 EPUB 时从这里另起一页）
    """
    pool = {k: list(v) for k, v in (line_map or {}).items()}
    out = []
    for raw in (text or "").splitlines():
        line = raw.strip()
        if not line or line.startswith(SEAM_LINE_PREFIX):
            continue
        if pool.get(line):
            out.append(pool[line].pop(0))
            continue
        if line == PAGE_BREAK_LINE:
            out.append(PAGE_BREAK_HTML)
            continue
        if line.startswith("\\"):
            frag = f"<p>{esc(line[1:])}</p>"
        else:
            m = re.match(r"^(#{1,6})\s+(.+)$", line)
            mi = re.match(r"^!\[(.*?)\]\((\S+?)\)$", line)
            if m:
                n = len(m.group(1))
                frag = f"<h{n}>{esc(m.group(2).strip())}</h{n}>"
            elif mi:
                frag = f'<p class="pic"><img alt="{esc(mi.group(1))}" src="{esc(mi.group(2))}"/></p>'
            elif line.startswith("<"):
                frag = line
            elif _INLINE_TAG_RE.search(line):
                frag = f"<p>{line}</p>"       # 文字中带 <b> 等行内标签
            else:
                frag = f"<p>{esc(line)}</p>"
        out.extend(normalize_blocks(frag))
    return out


def html_to_blocks(text):
    return normalize_blocks(text)


# ----------------------------------------------------------------------------- 准备合并序列
FMT_CLASSES = ("bold", "italic", "underline", "center", "left", "large", "small")
FMT_ALL = ("plain",) + FMT_CLASSES          # plain：先清除原有格式（粗体 / 斜体 / 对齐 / 字号 / 内联样式）
_FMT_STRIP_CLASSES = {"bold", "italic", "underline", "strike", "center", "left", "right", "large", "small", "chapter"}


def apply_format(el, fmt):
    """给块元素设置格式。fmt：FMT_ALL 中的若干项；含 plain 时先去掉原有的格式标记和 b/strong/i/em/u 等行内格式"""
    fmt = [f for f in (fmt or []) if f in FMT_ALL]
    if not fmt:
        return
    if "plain" in fmt:
        cls = [x for x in (el.get("class") or []) if x not in _FMT_STRIP_CLASSES]
        if cls:
            el["class"] = cls
        elif el.get("class") is not None:
            del el["class"]
        for a in ("style", "align"):
            if el.get(a) is not None:
                del el[a]
        for t in el.find_all(["b", "strong", "i", "em", "u", "big", "small", "font", "center"]):
            t.unwrap()
        for t in el.find_all(True):
            tc = [x for x in (t.get("class") or []) if x not in _FMT_STRIP_CLASSES]
            if tc:
                t["class"] = tc
            elif t.get("class") is not None:
                del t["class"]
    if "left" in fmt or "center" in fmt:          # 对齐方式互斥
        cls = [x for x in (el.get("class") or []) if x not in ("left", "center", "right")]
        if cls:
            el["class"] = cls
        elif el.get("class") is not None:
            del el["class"]
    if "large" in fmt and "small" in fmt:
        fmt = [f for f in fmt if f != "small"]
    for f in fmt:
        if f != "plain":
            add_class(el, f)


def title_rule_pattern(title):
    """
    由一个示例标题生成「同类标题」的正则（用于「排除此类」「识别同类」）：
    数字 → 任意数字，「第X章」中的中文数字 → 任意中文数字，其余文字原样；前后锚定。
    例：「第十二章 风起」→ ^第[零〇一二…]+章 风起$ 太具体，所以只保留编号前缀 + 任意后缀：^第[…]+章
    """
    t = norm_ws(title or "")
    if not t:
        return ""
    m = _CHAP_NUM.match(t)
    if m:
        return rf"^\s*第\s*[{CN_NUM}0-9０-９]+\s*{m.group(2)}"
    m = re.match(r"^\s*(chapter|ch\.|part|section)\s*[0-9ivxlc]+\b", t, re.I)
    if m:
        return rf"^\s*{re.escape(m.group(1))}\s*[0-9ivxlc]+\b"
    m = re.match(r"^\s*[0-9０-９]{1,4}\s*([、.．:：])", t)
    if m:
        return rf"^\s*[0-9０-９]{{1,4}}\s*{re.escape(m.group(1))}"
    m = re.match(r"^\s*[一二三四五六七八九十百千零〇两]{1,6}\s*([、.．:：])", t)
    if m:
        return rf"^\s*[一二三四五六七八九十百千零〇两]{{1,6}}\s*{re.escape(m.group(1))}"
    m = re.match(r"^\s*[（(][0-9一二三四五六七八九十]{1,4}[)）]", t)
    if m:
        return r"^\s*[（(][0-9一二三四五六七八九十]{1,4}[)）]"
    if re.fullmatch(r"[0-9０-９]{1,4}", t):
        return r"^\s*[0-9０-９]{1,4}\s*$"
    # 其它：把数字段泛化，其余原样（整句匹配）
    parts = re.split(r"([0-9０-９]+)", t)
    body = "".join(r"[0-9０-９]+" if k % 2 else re.escape(p) for k, p in enumerate(parts))
    return "^" + body + "$"


def _pseudo_targets(cands, toc_entries):
    """没进目录的标题（目录里没勾选、也没指定标签）：[(候选, 处理方式)]。处理方式：title 书名 / 其余按选项"""
    ent = {x.get("key"): x for x in toc_entries or []}
    out = []
    for c in cands:
        x = ent.get(c.key)
        if x is not None and (x.get("checked") or x.get("htag")):
            continue
        if c.note.startswith(("多页重复", "与上一条重复")):
            continue
        out.append(c)
    return out


def _apply_pseudo(el, c, mode):
    """没进目录的 h 标签：书名 → 书名样式；其余按选项：body 正文 / heading 标题字体 / quote 引文字体（auto 不改）"""
    if el is None or el.name not in HEADINGS:
        return False
    if c.note.startswith("疑似书名"):
        lv = "book-title"
    elif mode == "body":
        lv = None
    elif mode == "heading":
        lv = f"ph{max(1, min(3, int(el.name[1])))}"
    elif mode == "quote":
        lv = "emph"
    else:
        return False
    el.name = "p"
    cls = [k for k in (el.get("class") or []) if k not in ("chapter",) and k not in PSEUDO_CLASSES]
    if lv:
        cls.append(lv)
    if cls:
        el["class"] = cls
    elif el.get("class") is not None:
        del el["class"]
    return True


def _strip_pseudo(el):
    cls = [k for k in (el.get("class") or []) if k not in PSEUDO_CLASSES and k != "h2e-hint"]
    if cls:
        el["class"] = cls
    elif el.get("class") is not None:
        del el["class"]


def _prepare_items_slow(files, opts, toc_entries, want_images=True, progress=None, log=None):
    """参考实现：每次重新处理全部文件，直接在解析树上修改（跨文件接回断句时使用；回归测试用它核对快速实现）"""
    log = log or (lambda m: None)
    toc_entries = toc_for_body(toc_entries)
    res = process_files(files, opts, want_images=want_images, progress=progress, log=log)
    cmap = {c.key: c for c in res.candidates}

    # 正文中删除未勾选的重复标题（分页续篇标题、每页都有的站名）——让拼接后的正文真正连续
    if opts.drop_dup_headings:
        checked_keys = {e.get("key") for e in (toc_entries or []) if e.get("checked") or e.get("htag") == "p"}
        removed = 0
        for c in res.candidates:
            if c.key in checked_keys or not c.note.startswith(("多页重复", "与上一条重复")):
                continue
            el = res.elements.get(c.anchor)
            if el is not None and _alive(el):
                nb = el.find_next_sibling(True) or el.find_previous_sibling(True)
                if nb is not None:
                    if nb.get("id"):
                        c.anchor = nb["id"]
                    else:
                        nb["id"] = c.anchor
                el.decompose()
                removed += 1
        if removed:
            for fb in res.file_blocks:
                fb[:] = [b for b in fb if not (isinstance(b, Tag) and not _alive(b))]
            log(f"ℹ 已从正文删除 {removed} 个重复标题")
    # 目录中改过的标题同步到正文
    if opts.sync_titles:
        for e in toc_entries or []:
            c = cmap.get(e.get("key"))
            t = (e.get("title") or "").strip()
            if c is None or not e.get("checked") or not t or t == c.text:
                continue
            el = res.elements.get(c.anchor)
            if el is not None and _alive(el):
                el.clear()
                el.append(t)
    # 目录中指定的标题标签（H1~H6 / 改回正文 p）和格式（粗体、斜体、下划线、居中、左对齐）同步到正文
    for e in toc_entries or []:
        tg = str(e.get("htag") or "").lower()
        fmt = [f for f in (e.get("fmt") or []) if f in FMT_ALL]
        c = cmap.get(e.get("key"))
        if c is None or (not tg and not fmt):
            continue
        el = res.elements.get(c.anchor)
        if el is None or not _alive(el):
            continue
        if tg == "p":
            el.name = "p"
            cls = [x for x in (el.get("class") or []) if x != "chapter"]
            if cls:
                el["class"] = cls
            elif el.get("class") is not None:
                del el["class"]
        elif tg in HEADINGS and e.get("checked") and el.name != tg:
            el.name = tg
        apply_format(el, fmt)
    # 勾选了「疑似标题」（原本是普通段落 / 加粗行）：正文中也转为标题，与目录级别一致
    if getattr(opts, "promote_regex", True):
        for e in toc_entries or []:
            c = cmap.get(e.get("key"))
            if c is None or not e.get("checked") or e.get("htag") or c.source != "建议":
                continue
            el = res.elements.get(c.anchor)
            if el is not None and _alive(el) and el.name not in HEADINGS:
                el.name = f"h{max(1, min(6, int(e.get('level') or 1)))}"
                _strip_pseudo(el)
                add_class(el, "chapter")
    pmode = getattr(opts, "pseudo_heading", "auto") or "auto"
    for c in _pseudo_targets(res.candidates, toc_entries):
        el = res.elements.get(c.anchor)
        if el is not None and _alive(el):
            _apply_pseudo(el, c, pmode)
    if opts.join_broken:
        joined = sum(1 for k in range(1, len(res.file_blocks))
                     if join_broken_paragraph(res.file_blocks[k - 1], res.file_blocks[k]))
        if joined:
            log(f"ℹ 已合并 {joined} 处跨文件断开的段落")

    items = []
    for i, fb in enumerate(res.file_blocks):
        for b in fb:
            if isinstance(b, Tag) and not _alive(b):
                continue
            it = make_item(b, i)
            if it.kind == "block" and not it.text.strip() and "<img" not in it.html and not it.ids \
                    and not it.html.startswith(("<hr", "<table")):
                continue
            items.append(it)
    return link_html_notes(items, toc_entries, res, opts, log), res


# ----------------------------------------------------------------------------- 处理结果缓存（目录勾选 / 改级别时不再重读整本书）
_PROC_CACHE = OrderedDict()
_PROC_LOCK = threading.RLock()
_PROC_MAX = 3


class _ProcEntry:
    __slots__ = ("res", "logs", "id_block", "base_items", "lock")

    def __init__(self, res, logs):
        self.res = res
        self.logs = logs
        self.base_items = {}
        self.lock = threading.Lock()
        self.id_block = {}
        for i, fb in enumerate(res.file_blocks):
            for j, b in enumerate(fb):
                for x in block_ids(b):
                    self.id_block.setdefault(x, (i, j))

    def item(self, i, j):
        it = self.base_items.get((i, j))
        if it is None:
            it = make_item(self.res.file_blocks[i][j], i)
            self.base_items[(i, j)] = it
        return it


def _file_stamp(p):
    try:
        st = os.stat(p)
        return [p, st.st_mtime_ns, st.st_size]
    except OSError:
        return [p, 0, -1]


def _proc_key(files, opts, want_images):
    return json.dumps([[_file_stamp(p) for p in files], asdict(opts), bool(want_images)],
                      ensure_ascii=False, sort_keys=True, default=str)


def clear_cache():
    """清空处理缓存（源文件被外部程序改写、或想强制重读时调用）"""
    with _PROC_LOCK:
        _PROC_CACHE.clear()


def _process_cached(files, opts, want_images=True, progress=None, log=None):
    """process_files 的缓存版：文件（路径 + 修改时间 + 大小）和设置都没变时直接复用上次的结果。
    缓存里的解析树只读，不能修改；需要修改的段落请先复制（见 prepare_items）。"""
    log = log or (lambda m: None)
    key = _proc_key(files, opts, want_images)
    with _PROC_LOCK:
        e = _PROC_CACHE.get(key)
        if e is not None:
            _PROC_CACHE.move_to_end(key)
    if e is None and want_images:                         # 扫描结果里没有任何图片 / 封面：和带图片处理的结果相同，直接复用
        with _PROC_LOCK:
            e0 = _PROC_CACHE.get(_proc_key(files, opts, False))
        r0 = getattr(e0, "res", None)
        if r0 is not None and getattr(r0, "img_refs", 1) == 0 and getattr(r0, "first_image", 1) is None \
                and not getattr(r0, "missing_images", 0):
            e = e0
    if e is not None:
        for m in e.logs:
            log(m)
        if progress:
            progress(len(files), len(files), "处理完成（使用缓存）")
        return e
    logs = []

    def _log(m):
        logs.append(m)
        log(m)
    res = process_files(files, opts, want_images=want_images, progress=progress, log=_log)
    e = _ProcEntry(res, logs)
    with _PROC_LOCK:
        _PROC_CACHE[key] = e
        while len(_PROC_CACHE) > _PROC_MAX:
            _PROC_CACHE.popitem(last=False)
    return e


def prepare_items(files, opts, toc_entries, want_images=True, progress=None, log=None):
    """按用户确认的目录生成合并序列。
    重活（读取、JSON 转换、解析、清理、识别标题）走缓存；这里只复制并修改受目录影响的段落，
    其余段落直接复用缓存好的预览块——勾选 / 改级别后刷新预览只需零点几秒。"""
    log = log or (lambda m: None)
    toc_entries = toc_for_body(toc_entries)
    if opts.join_broken:          # 跨文件接回断句会改动相邻文件的段落：走参考实现
        return _prepare_items_slow(files, opts, toc_entries, want_images, progress, log)
    e = _process_cached(files, opts, want_images, progress, log)
    src_res = e.res
    cands = [replace(c) for c in src_res.candidates]
    cmap = {c.key: c for c in cands}
    clones = {}                   # (i, j) -> [复制的段落, {id: 元素}]
    removed = set()

    def locate(anchor):
        """anchor 所在段落的副本里对应的元素（第一次用到时复制该段落）"""
        loc = e.id_block.get(anchor)
        if loc is None:
            return None, None
        ent = clones.get(loc)
        if ent is None:
            cl = copy.copy(src_res.file_blocks[loc[0]][loc[1]])
            idm = {}
            if isinstance(cl, Tag):
                if cl.get("id") is not None:
                    idm[cl["id"]] = cl
                for t in cl.descendants:
                    if isinstance(t, Tag) and t.attrs.get("id") is not None:
                        idm.setdefault(t["id"], t)
            ent = clones[loc] = [cl, idm]
        el = ent[1].get(anchor)
        if el is None or not _alive(el) or loc in removed:
            return None, loc
        return el, loc

    if opts.drop_dup_headings:
        checked_keys = {x.get("key") for x in (toc_entries or []) if x.get("checked") or x.get("htag") == "p"}
        n_rm = 0
        for c in cands:
            if c.key in checked_keys or not c.note.startswith(("多页重复", "与上一条重复")):
                continue
            el, loc = locate(c.anchor)
            if el is None:
                continue
            ent = clones[loc]
            if el is ent[0]:              # 整个段落就是这个标题：整段去掉
                removed.add(loc)
            else:
                nb = el.find_next_sibling(True) or el.find_previous_sibling(True)
                if nb is not None:
                    if nb.get("id"):
                        c.anchor = nb["id"]
                    else:
                        nb["id"] = c.anchor
                        ent[1][c.anchor] = nb
                el.decompose()
            n_rm += 1
        if n_rm:
            log(f"ℹ 已从正文删除 {n_rm} 个重复标题")
    if opts.sync_titles:
        for x in toc_entries or []:
            c = cmap.get(x.get("key"))
            t = (x.get("title") or "").strip()
            if c is None or not x.get("checked") or not t or t == c.text:
                continue
            el, _loc = locate(c.anchor)
            if el is not None:
                el.clear()
                el.append(t)
    for x in toc_entries or []:
        tg = str(x.get("htag") or "").lower()
        fmt = [f for f in (x.get("fmt") or []) if f in FMT_ALL]
        c = cmap.get(x.get("key"))
        if c is None or (not tg and not fmt):
            continue
        el, _loc = locate(c.anchor)
        if el is None:
            continue
        if tg == "p":
            el.name = "p"
            cls = [k for k in (el.get("class") or []) if k != "chapter"]
            if cls:
                el["class"] = cls
            elif el.get("class") is not None:
                del el["class"]
        elif tg in HEADINGS and x.get("checked") and el.name != tg:
            el.name = tg
        apply_format(el, fmt)
    if getattr(opts, "promote_regex", True):
        for x in toc_entries or []:
            c = cmap.get(x.get("key"))
            if c is None or not x.get("checked") or x.get("htag") or c.source != "建议":
                continue
            el, _loc = locate(c.anchor)
            if el is not None and el.name not in HEADINGS:
                el.name = f"h{max(1, min(6, int(x.get('level') or 1)))}"
                _strip_pseudo(el)
                add_class(el, "chapter")
    pmode = getattr(opts, "pseudo_heading", "auto") or "auto"
    for c in _pseudo_targets(cands, toc_entries):
        if pmode == "auto" and not c.note.startswith("疑似书名"):
            continue                                  # 不改的就不复制
        src_el = src_res.elements.get(c.anchor)
        if src_el is None or src_el.name not in HEADINGS:
            continue
        el, _loc = locate(c.anchor)
        _apply_pseudo(el, c, pmode)

    items = []
    for i, fb in enumerate(src_res.file_blocks):
        for j, b in enumerate(fb):
            loc = (i, j)
            if loc in removed:
                continue
            ent = clones.get(loc)
            if ent is not None:
                it = make_item(ent[0], i)
            else:
                with e.lock:
                    it = e.item(i, j)
                it = replace(it, ids=list(it.ids))
            if it.kind == "block" and not it.text.strip() and "<img" not in it.html and not it.ids \
                    and not it.html.startswith(("<hr", "<table")):
                continue
            items.append(it)
    res2 = replace(src_res, candidates=cands)
    return link_html_notes(items, toc_entries, res2, opts, log), res2


# ----------------------------------------------------------------------------- HTML 正文里的注释：移到章末、双向链接、同章重复编号顺延
_HN_VOL_RE = re.compile(r"^\s*(?:第\s*[0-9０-９零〇一二三四五六七八九十百千两]+\s*[卷部集篇册]|卷\s*[0-9０-９零〇一二三四五六七八九十百千]+|[上中下]\s*[卷部篇])")
_HN_BLOCK_RE = re.compile(r"^<(p|div)\b", re.I)
_HN_A_RE = re.compile(r"<a\b[^>]*>.*?</a>", re.I | re.S)


def _hn_body(it):
    """正文块是不是「[1] 注释文字」形式的注释正文 → (角标, 注释 HTML)；不是返回 None"""
    if it.kind != "block" or not _HN_BLOCK_RE.match(it.html) or 'class="footnote' in it.html or "<img" in it.html:
        return None
    t = (it.text or "").strip()
    if not t or len(t) > 1500:
        return None
    inner = re.sub(r"^<(p|div)\b[^>]*>|</(p|div)>\s*$", "", it.html.strip(), flags=re.I)
    weak = False
    mk, rest = _split_mark(t)
    if not mk or not rest or not _NOTE_STYLE_MARK.match(mk) or not isinstance(_mark_key(mk), int):
        ms = re.match(r"^\s*<sup\b[^>]*>\s*(\d{1,3})\s*</sup>", inner, re.I)   # <sup>1</sup> 注释文字（弱）
        mw = None if ms else re.match(r"^(\d{1,3})\s*[.．、]\s*(\S.*)$", t, re.S)   # 1. 注释文字（弱：只认章末连续的）
        if ms:
            mk = ms.group(1)
            rest = t[t.find(mk) + len(mk):].strip(" .．、:：")
            weak = True
            if not rest:
                return None
        elif mw:
            mk, rest, weak = mw.group(1), mw.group(2), True
        else:
            return None
    m = re.match(r"^((?:\s|<sup\b[^>]*>|<span\b[^>]*>)*)" + re.escape(mk) + r"((?:\s|</sup>|</span>|[:：.．、])*)", inner, re.I)
    if m and not re.search(r"<span", m.group(1), re.I):
        body = inner[m.end():].strip()
    else:
        body = esc(rest)
    return mk, body or esc(rest), weak


def _hn_boundaries(items, toc_entries, res):
    """章节起点（items 下标）：勾选的 1 级目录项；1 级是「卷」时 2 级的章也算"""
    ck = [e for e in (toc_entries or []) if e.get("checked")]
    cmap = {c.key: c for c in res.candidates}
    vol = any(int(e.get("level") or 1) == 1 and _HN_VOL_RE.match(str(e.get("title") or "")) for e in ck)
    anchors = set()
    for e in ck:
        lv = int(e.get("level") or 1)
        c = cmap.get(e.get("key"))
        if c is not None and (lv == 1 or (vol and lv == 2)):
            anchors.add(c.anchor)
    return sorted({k for k, it in enumerate(items) if anchors and anchors.intersection(it.ids)} | {0})


def link_html_notes(items, toc_entries, res, opts, log=None):
    """HTML 正文里的「[1] …」「① …」「注1：…」注释段：
    · 与本章前文的角标（<sup>1</sup>、[1]、① …）配对，移到本章末尾，角标和注释双向跳转；
    · 同一章里重复的编号自动顺延（[1][2][1] → [1][2][3]），角标和注释一起改；
    · 找不到对应角标的段落不动（多半是编号列表）。已经链接好的注释（JSON 转换、源网页自带链接）不重复处理。
    · 「1. 文字」这种普通编号段只在章末连续出现、且正文里有对应的上标 <sup>1</sup> 时才当注释。"""
    if getattr(opts, "notes_mode", "keep") != "keep" or not items:
        return items
    cmap = {c.key: c.anchor for c in res.candidates}
    toc_anchors = {cmap.get(e.get("key")) for e in (toc_entries or []) if e.get("checked")} - {None}
    bodies = {}
    for k, it in enumerate(items):          # 先用便宜的检查挑出可能是注释正文的段落；没有就直接返回
        if toc_anchors and toc_anchors.intersection(it.ids):
            continue                        # 用户勾进目录的段落不动，免得目录链接失效
        b = _hn_body(it)
        if b:
            bodies[k] = b
    if not bodies:
        return items
    bounds = _hn_boundaries(items, toc_entries, res) + [len(items)]
    items = list(items)
    out, total, total_ren, seg_no = [], 0, 0, 0
    for s, e in zip(bounds, bounds[1:]):
        seg = items[s:e]
        segb = [k - s for k in range(s, e) if k in bodies]
        if not segb or any('class="noteref"' in it.html or 'class="footnote' in it.html for it in seg):
            out.extend(seg)
            continue
        # 本章正文里的角标
        toks = []
        bset = set(segb)
        for pi, it in enumerate(seg):
            if pi in bset or it.kind != "block" or it.html.startswith(("<h", "<H")):
                continue
            if not (_SUP_MARK_RE.search(it.html) or _INLINE_MARK_RE.search(it.html)):
                continue
            links = [(m.start(), m.end()) for m in _HN_A_RE.finditer(it.html)]
            for a, b, key, disp in _inline_tokens(it.html, True):
                if not any(x <= a < y for x, y in links):
                    toks.append((pi, a, b, key, disp))
        if not toks:
            out.extend(seg)
            continue
        # 弱注释（「1. 文字」）只认章末那一串：它后面直到本章结束都只能是注释段或空白
        tail_ok, ok = set(), True
        for pi in range(len(seg) - 1, -1, -1):
            if pi in bset:
                if ok:
                    tail_ok.add(pi)
            elif seg[pi].kind == "block" and (seg[pi].text.strip() or "<img" in seg[pi].html) \
                    and not seg[pi].html.startswith("<hr"):
                ok = False
        used, link, notes, last = set(), {}, [], (-1, -1)
        for pi in segb:
            mk, body, weak = bodies[s + pi]
            if weak and pi not in tail_ok:
                continue
            key = _mark_key(mk)
            cand = [ti for ti, t in enumerate(toks) if ti not in used and t[3] == key and t[0] < pi
                    and (not weak or seg[t[0]].html[t[1]:t[1] + 4].lower() == "<sup")]
            pick = next((ti for ti in cand if (toks[ti][0], toks[ti][1]) >= last), cand[0] if cand else None)
            if pick is None:
                continue
            used.add(pick)
            last = (toks[pick][0], toks[pick][1])
            notes.append((pi, mk, body))
            link[pick] = len(notes)
        if not notes:
            out.extend(seg)
            continue
        seg_no += 1
        ren = _note_renumber([(mk, "") for _pi, mk, _b in notes])
        by_para = {}
        for ti, n in link.items():
            pi, a, b, _key, disp = toks[ti]
            by_para.setdefault(pi, []).append((a, b, n, disp))
        moved = {pi for pi, _mk, _b in notes}
        for pi, reps in by_para.items():
            h = seg[pi].html
            for a, b, n, disp in sorted(reps, reverse=True):
                nid = f"h{seg_no}-{n}"
                d = _html.unescape(re.sub(r"<[^>]+>", "", disp)).strip()
                if n in ren:
                    d = _relabel(d, ren[n])
                h = h[:a] + f'<a class="noteref" href="#fn{nid}" id="nr{nid}"><sup>{esc(d)}</sup></a>' + h[b:]
            seg[pi] = make_item(BeautifulSoup(h, "html.parser").find(True), seg[pi].file, seg[pi].patch)
        keep = [it for pi, it in enumerate(seg) if pi not in moved]
        f = seg[notes[0][0]].file
        tail = [make_item(new_tag("hr", class_="footnote-sep"), f)]
        for n, (pi, mk, body) in enumerate(notes, 1):
            nid = f"h{seg_no}-{n}"
            lab = _note_label(mk, n)
            lab = re.sub(r"[:：.．、]\s*$", "", lab)
            if n in ren:
                lab = _relabel(lab, ren[n])
            h = f'<p class="footnote" id="fn{nid}"><a href="#nr{nid}">{esc(lab)}</a> {body}</p>'
            tail.append(make_item(BeautifulSoup(h, "html.parser").find(True), seg[pi].file))
        out.extend(keep + tail)
        total += len(notes)
        total_ren += len(ren)
    if total and log:
        log(f"ℹ 已把 {total} 条注释移到章末并链接" + (f"，其中 {total_ren} 个同章重复编号已顺延" if total_ren else ""))
    return out


@dataclass
class PreviewData:
    files: list
    items: list
    css: str
    key_anchor: dict
    out_dir: str
    missing_images: int = 0
    images: dict = field(default_factory=dict)     # 图片 {文件名: (数据, mime)}：工作稿生成 EPUB 时直接用，不再读原文件


def prepare_preview(files, opts, toc_entries, out_dir, progress=None, log=None):
    """生成预览所需的合并序列，并把图片写到 out_dir/images 供预览引用（../images/xxx）"""
    items, res = prepare_items(files, opts, toc_entries, want_images=opts.embed_images, progress=progress, log=log)
    img_dir = os.path.join(out_dir, "images")
    os.makedirs(img_dir, exist_ok=True)
    for name, (data, _mime) in res.images.items():
        p = os.path.join(img_dir, name)
        if not os.path.exists(p):
            with open(p, "wb") as fh:
                fh.write(data)
    return PreviewData(files=list(files), items=items, css=book_css(opts),
                       key_anchor={c.key: c.anchor for c in res.candidates}, out_dir=out_dir,
                       missing_images=res.missing_images, images=dict(res.images))


def load_images(files, opts, out_dir, progress=None, log=None):
    """只取原文件里的图片（重新打开保存了工作稿的工程时用：正文来自工作稿，图片数据仍从原文件读取）。
    返回 (图片 dict, 缺失数)；同时写到 out_dir/images 供预览引用"""
    e = _process_cached(files, opts, want_images=opts.embed_images, progress=progress, log=log)
    img_dir = os.path.join(out_dir, "images")
    os.makedirs(img_dir, exist_ok=True)
    for name, (data, _mime) in e.res.images.items():
        p = os.path.join(img_dir, name)
        if not os.path.exists(p):
            with open(p, "wb") as fh:
                fh.write(data)
    return dict(e.res.images), e.res.missing_images


_ROOT_TAG = re.compile(r'^(\s*<[A-Za-z][\w:-]*)([^>]*?)(/?>)')
_CLASS_ATTR = re.compile(r'\sclass="([^"]*)"')


def _add_root_class(html_text, cls):
    """给块的最外层标签加一个 class（已有 class 时追加）"""
    m = _ROOT_TAG.match(html_text or "")
    if not m:
        return html_text
    attrs = m.group(2)
    cm = _CLASS_ATTR.search(attrs)
    if cm:
        if cls in cm.group(1).split():
            return html_text
        attrs = attrs[:cm.start(1)] + (cm.group(1) + " " + cls).strip() + attrs[cm.end(1):]
    else:
        attrs += f' class="{cls}"'
    return m.group(1) + attrs + m.group(3) + html_text[m.end():]


def _has_body_content(it):
    return it.kind == "block" and bool(it.text.strip() or "<img" in it.html)


def mark_chapter_breaks(items, anchors):
    """不拆分文件时，让每个目录项另起一页：在它的第一个正文块上加 chapter-start（分页样式）。
    目录项前面还没有任何正文时（文件开头）不加，免得开头多出一张空白页。返回新列表，不改动原 Item（可能来自缓存）"""
    if not anchors:
        return items
    out = list(items)
    content = False
    pending = False
    for k, it in enumerate(out):
        if anchors & set(it.ids):
            pending = content
        if pending and it.kind == "block":
            out[k] = replace(it, html=_add_root_class(it.html, "chapter-start"))
            pending = False
        if _has_body_content(it):
            content = True
    return out


_ROOT_HEAD = re.compile(r"\s*<(h[1-6])\b", re.I)


def mark_page_tops(parts, anchors=()):
    """每一页开头的章节标题留出上方空白：给它加 chapter-top（见 BASE_CSS）。
    很多阅读器会吞掉页面顶部的 margin，所以用 padding。「页开头」= 每个拆分文件里的第一段正文，
    以及不拆分时加了分页样式（chapter-start）的段落。只处理标题（h1–h6）或目录项所在的段落。返回新列表"""
    anchors = set(anchors or ())

    def is_head(it):
        return bool(_ROOT_HEAD.match(it.html or "")) or bool(anchors & set(it.ids))

    out = []
    for part in parts:
        part = list(part)
        first = True
        for k, it in enumerate(part):
            if not _has_body_content(it):
                continue
            top = first or ('chapter-start' in (_ROOT_TAG.match(it.html or "") or [""])[0])
            first = False
            if top and is_head(it):
                part[k] = replace(it, html=_add_root_class(it.html, "chapter-top"))
        out.append(part)
    return out


def split_items(items, split_ids):
    """按目录锚点（split_ids）和手动插入的分页拆成多个文件。分页标记本身不输出（上面的 id 保留为空锚点）"""
    parts, content = [[]], False
    for it in items:
        if it.kind == "block" and is_page_break(it):
            if content:
                parts.append([])
                content = False
            for x in it.ids:
                parts[-1].append(make_item(new_tag("div", id=x, class_="anchor"), it.file, it.patch))
            continue
        if split_ids and content and (set(it.ids) & split_ids):
            parts.append([])
            content = False
        parts[-1].append(it)
        if _has_body_content(it):
            content = True
    return parts


def mark_page_breaks(items):
    """不拆分文件时的手动分页：去掉分页标记，在它后面的第一段正文上加 chapter-start（分页样式）。
    分页前面还没有正文（文件开头）时不加，免得多出空白页。返回新列表"""
    out, content, pending = [], False, False
    for it in items:
        if it.kind == "block" and is_page_break(it):
            pending = pending or content
            for x in it.ids:
                out.append(make_item(new_tag("div", id=x, class_="anchor"), it.file, it.patch))
            continue
        if pending and _has_body_content(it):
            it = replace(it, html=_add_root_class(it.html, "chapter-start"))
            pending = False
        out.append(it)
        if _has_body_content(it):
            content = True
    return out


# ----------------------------------------------------------------------------- 生成 EPUB
def _doc_or_source(files, opts, toc_entries, patches, rules, doc, progress, log):
    """生成 / 导出用的正文：有工作稿时直接用工作稿（导入后在软件里做的所有修改都已经在里面，不再读原文件、
    不再按原文定位修改，也就不会出现「修改套用不上」）；没有工作稿时按原文件生成（旧流程）。
    返回 (items, images, missing_images, anchor_of(e), title_of(e), stats)"""
    if doc is not None:
        items = [it for it in doc.items if not is_hidden_item(it)]     # 标成页眉 / 页脚 / 页码的不输出
        _dedupe_ids(items)
        ka = dict(getattr(doc, "key_anchor", None) or {})

        def anchor_of(e):
            k = str(e.get("key") or "")
            if k.startswith(PATCH_KEY):
                return str(e.get("anchor") or k[len(PATCH_KEY):]) or None
            return ka.get(k) or e.get("anchor")
        return (items, dict(getattr(doc, "images", None) or {}), int(getattr(doc, "missing_images", 0) or 0),
                anchor_of, lambda e: str(e.get("orig") or ""), {"rules_hits": 0, "patches_ok": 0, "patches_missing": 0})
    items, res = prepare_items(files, opts, toc_entries, want_images=opts.embed_images, progress=progress, log=log)
    items, rcounts = apply_rules(items, rules)
    for r in rules or []:
        if r.get("enabled", True) and rcounts.get(r.get("id")):
            log(f"ℹ 替换规则「{r.get('find')}」→「{r.get('repl')}」：影响 {rcounts[r.get('id')]} 段")
    items, preport = apply_patches(items, patches, rules)
    items = [it for it in items if not is_hidden_item(it)]
    p_ok = sum(1 for v in preport.values() if v == "ok")
    p_missing = [p.get("label") or p.get("id") for p in (patches or []) if preport.get(str(p.get("id"))) != "ok"]
    if p_ok:
        log(f"ℹ 已套用 {p_ok} 处手动修改")
    for lb in p_missing:
        log(f"⚠ 手动修改未能套用（原文已变化）：{lb}")
    cmap = {c.key: c for c in res.candidates}
    items, n_sync = apply_toc_sync(items, toc_entries, cmap, opts)
    if n_sync:
        log(f"ℹ 已把目录里的 {n_sync} 处改动同步到校对修改后的标题")
    _dedupe_ids(items)

    def title_of(e):
        c = cmap.get(e.get("key"))
        return (c.title or c.text) if c is not None else ""
    return (items, res.images, res.missing_images, lambda e: entry_anchor(e, cmap), title_of,
            {"rules_hits": sum(rcounts.values()), "patches_ok": p_ok, "patches_missing": len(p_missing)})


def build_epub(files, opts, meta, toc_entries, cover, out_path, patches=None, rules=None, progress=None, log=None,
               doc=None):
    """
    meta:  dict(title, author, language, publisher, description, tags(list), uuid)
    toc_entries: [dict(key, title, level, checked, htag)] —— 用户确认后的目录（htag：指定正文标题标签，如 "h1"）
    cover: None 或 dict(data, ext, mime, width, height)
    patches: 手动修改列表（见 apply_patches）——只在没有工作稿时使用
    rules:   全书查找替换规则（见 apply_rules）——只在没有工作稿时使用
    doc:     工作稿（PreviewData：items / images / key_anchor）。给了就直接用它，所见即所得
    """
    log = log or (lambda m: None)
    lang = (meta.get("language") or "zh-CN").strip()
    book_title = (meta.get("title") or "未命名").strip()
    author = (meta.get("author") or "").strip()
    book_id = meta.get("uuid") or "00000000-0000-0000-0000-000000000000"

    items, images, missing_images, anchor_of, title_of, bstats = _doc_or_source(
        files, opts, toc_entries, patches, rules, doc, progress, log)
    if progress:
        progress(len(files), len(files), "组装 EPUB")

    present = {x for it in items for x in it.ids}
    entries, missing = [], 0
    for e in toc_entries or []:
        if not e.get("checked"):
            continue
        anchor = anchor_of(e)
        if anchor is None or anchor not in present:
            missing += 1
            continue
        title = (e.get("title") or "").strip() or title_of(e) or "（无标题）"
        entries.append({"anchor": anchor, "title": title, "level": max(1, min(6, int(e.get("level") or 1)))})
    if missing:
        log(f"⚠ {missing} 个目录项在正文中已找不到（标题所在的段落已被删除），已跳过")

    mode = opts.split_mode
    if mode == "level1" and entries:
        top = min(e["level"] for e in entries)
        split_ids = {e["anchor"] for e in entries if e["level"] == top}
    elif mode == "all":
        split_ids = {e["anchor"] for e in entries}
    elif mode == "file":
        split_ids = {f"f{i}-start" for i in range(len(files))}
    else:
        split_ids = set()
    if opts.chapter_new_page and entries:
        # 目录中的每个章节都另起一页：每个目录项单独成一个文件（各家阅读器都会从新的一页开始）；
        # 选了「不拆分」时仍保持单个文件，改用分页样式（page-break-before）
        chap_ids = {e["anchor"] for e in entries}
        if mode == "none":
            items = mark_chapter_breaks(items, chap_ids)
        else:
            split_ids = split_ids | chap_ids
    if mode == "none":
        items = mark_page_breaks(items)          # 手动分页：不拆分时用分页样式；其余情况在 split_items 里拆成新文件
    parts = split_items(items, split_ids)
    parts = mark_page_tops(parts, {e["anchor"] for e in entries})

    names = [f"part{k + 1:04d}.xhtml" for k in range(len(parts))]
    idfile = {}
    for k, part in enumerate(parts):
        for it in part:
            for x in it.ids:
                idfile.setdefault(x, names[k])

    def fix_href(m):
        t = m.group(1)
        return f'href="{idfile[t]}#{t}"' if t in idfile else ""

    toc_items = []
    for e in entries:
        fn = idfile.get(e["anchor"])
        if fn is not None:
            toc_items.append({"title": e["title"], "href": f"text/{fn}#{e['anchor']}", "level": e["level"]})
    if not toc_items:
        toc_items = [{"title": book_title, "href": f"text/{names[0]}", "level": 1}]

    part_titles = [book_title] * len(parts)
    seen_part = set()
    for it in toc_items:
        fn = it["href"].split("/", 1)[1].split("#", 1)[0]
        if fn in names and fn not in seen_part:
            seen_part.add(fn)
            part_titles[names.index(fn)] = it["title"]

    files_out, manifest, spine = [], [], []
    files_out.append(("OEBPS/styles/book.css", book_css(opts)))
    manifest.append(("css", "styles/book.css", "text/css", ""))

    if cover:
        cname = f"cover.{cover['ext']}"
        files_out.append((f"OEBPS/images/{cname}", cover["data"]))
        manifest.append(("cover-image", f"images/{cname}", cover["mime"], "cover-image"))
        w, h = int(cover.get("width") or 1200), int(cover.get("height") or 1600)
        body = (f'<div class="cover-page"><svg xmlns="http://www.w3.org/2000/svg" '
                f'xmlns:xlink="http://www.w3.org/1999/xlink" version="1.1" width="100%" height="100%" '
                f'viewBox="0 0 {w} {h}" preserveAspectRatio="xMidYMid meet">'
                f'<image width="{w}" height="{h}" xlink:href="../images/{cname}"/></svg></div>')
        files_out.append(("OEBPS/text/cover.xhtml", xhtml_doc("封面", body, lang, body_class="cover")))
        manifest.append(("cover-page", "text/cover.xhtml", "application/xhtml+xml", "svg"))
        spine.append(("cover-page", "yes"))

    tree = _toc_tree(toc_items)
    landmarks = []
    if cover:
        landmarks.append('<li><a epub:type="cover" href="text/cover.xhtml">封面</a></li>')
    landmarks.append('<li><a epub:type="toc" href="nav.xhtml#toc">目录</a></li>')
    landmarks.append(f'<li><a epub:type="bodymatter" href="text/{names[0]}">正文</a></li>')
    nav_body = (f'<nav epub:type="toc" id="toc"><h1 class="toc-title">目录</h1>{_nav_ol(tree)}</nav>\n'
                f'<nav epub:type="landmarks" id="landmarks" hidden=""><ol>{"".join(landmarks)}</ol></nav>')
    files_out.append(("OEBPS/nav.xhtml", xhtml_doc("目录", nav_body, lang, css_href="styles/book.css")))
    manifest.append(("nav", "nav.xhtml", "application/xhtml+xml", "nav"))
    # 正文前面是书名页 / 版权页（第一部分里没有目录项、带书名页标记）：目录页放在它们后面
    front_first = bool(parts) and len(parts) > 1 and not any(x in {e["anchor"] for e in entries}
                                                             for it in parts[0] for x in it.ids) \
        and any('class="book-title' in it.html or 'class="copyright' in it.html for it in parts[0])
    toc_spine = None
    if opts.toc_page:
        # 可点击跳转的目录页：紧跟在封面之后（没有封面时为第一页）；有书名页 / 版权页时放在它们后面
        toc_body = f'<div class="toc-page"><h1 class="toc-title">目录</h1>{_nav_ol(tree, strip="text/")}</div>'
        files_out.append(("OEBPS/text/toc.xhtml", xhtml_doc("目录", toc_body, lang)))
        manifest.append(("toc-page", "text/toc.xhtml", "application/xhtml+xml", ""))
        toc_spine = ("toc-page", "yes")
        if not front_first:
            spine.append(toc_spine)

    used_images = set()
    for k, part in enumerate(parts):
        body = _HREF_HASH.sub(fix_href, "\n".join(it.html for it in part))
        doc = xhtml_doc(part_titles[k], body, lang)
        err = _xml_error(doc)
        if err:
            fixed = _repair_body(body)
            doc2 = xhtml_doc(part_titles[k], fixed, lang) if fixed is not None else None
            if doc2 is not None and _xml_error(doc2) is None:
                log(f"ℹ {names[k]} 存在不规范标记（{err}），已自动修复")
                doc = doc2
            else:
                log(f"⚠ {names[k]} 标记无法修复（{err}），已降级为纯文本段落")
                doc = xhtml_doc(part_titles[k], _text_only_body(body), lang)
        used_images.update(_IMG_NAME.findall(doc))
        files_out.append((f"OEBPS/text/{names[k]}", doc))
        pid = f"p{k + 1:04d}"
        manifest.append((pid, f"text/{names[k]}", "application/xhtml+xml", ""))
        spine.append((pid, "yes"))
        if k == 0 and front_first and toc_spine is not None:
            spine.append(toc_spine)

    img_count = 0
    for n_, (data, mime) in images.items():
        if n_ not in used_images:
            continue
        img_count += 1
        files_out.append((f"OEBPS/images/{n_}", data))
        manifest.append((f"img{img_count}", f"images/{n_}", mime, ""))

    counter = [0]
    points, depth = _ncx_points(tree, counter)
    ncx = ('<?xml version="1.0" encoding="utf-8"?>\n'
           '<ncx xmlns="http://www.daisy.org/z3986/2005/ncx/" version="2005-1">\n<head>\n'
           f'<meta name="dtb:uid" content="urn:uuid:{book_id}"/>\n<meta name="dtb:depth" content="{max(depth, 1)}"/>\n'
           '<meta name="dtb:totalPageCount" content="0"/>\n<meta name="dtb:maxPageNumber" content="0"/>\n</head>\n'
           f'<docTitle><text>{esc(book_title)}</text></docTitle>\n'
           + (f'<docAuthor><text>{esc(author)}</text></docAuthor>\n' if author else "")
           + f'<navMap>{points}</navMap>\n</ncx>\n')
    files_out.append(("OEBPS/toc.ncx", ncx))
    manifest.append(("ncx", "toc.ncx", "application/x-dtbncx+xml", ""))

    modified = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    md = [f'<dc:identifier id="bookid">urn:uuid:{book_id}</dc:identifier>',
          f"<dc:title>{esc(book_title)}</dc:title>",
          f"<dc:language>{esc(lang)}</dc:language>",
          f'<meta property="dcterms:modified">{modified}</meta>']
    if author:
        md.append(f'<dc:creator id="creator">{esc(author)}</dc:creator>')
        md.append('<meta refines="#creator" property="role" scheme="marc:relators">aut</meta>')
    if (meta.get("publisher") or "").strip():
        md.append(f"<dc:publisher>{esc(meta['publisher'].strip())}</dc:publisher>")
    if (meta.get("description") or "").strip():
        md.append(f"<dc:description>{esc(meta['description'].strip())}</dc:description>")
    for tag in meta.get("tags") or []:
        if tag.strip():
            md.append(f"<dc:subject>{esc(tag.strip())}</dc:subject>")
    if cover:
        md.append('<meta name="cover" content="cover-image"/>')
    md.append('<meta name="generator" content="html2epub"/>')
    # 书籍信息和输出设置随书保存：以后把这本 EPUB 重新导入编辑时自动恢复（META-INF 下的文件不进 manifest，阅读器会忽略）
    project = {"app": "html2epub", "version": 1,
               "meta": {k: meta.get(k) for k in ("title", "author", "language", "publisher", "description", "tags", "uuid")},
               "options": asdict(opts)}
    files_out.append((PROJECT_ENTRY, json.dumps(project, ensure_ascii=False, indent=1)))
    man = []
    for mid, href, mt, props in manifest:
        p = f' properties="{props}"' if props else ""
        man.append(f'<item id="{mid}" href="{esc(href)}" media-type="{mt}"{p}/>')
    sp = [f'<itemref idref="{i}" linear="{lin}"/>' for i, lin in spine]
    guide = []
    if cover:
        guide.append('<reference type="cover" title="封面" href="text/cover.xhtml"/>')
    guide.append(f'<reference type="toc" title="目录" href="{"text/toc.xhtml" if opts.toc_page else "nav.xhtml"}"/>')
    guide.append(f'<reference type="text" title="正文" href="text/{names[0]}"/>')
    opf = ('<?xml version="1.0" encoding="utf-8"?>\n'
           f'<package xmlns="http://www.idpf.org/2007/opf" version="3.0" unique-identifier="bookid" xml:lang="{esc(lang)}">\n'
           '<metadata xmlns:dc="http://purl.org/dc/elements/1.1/" xmlns:opf="http://www.idpf.org/2007/opf">\n'
           + "\n".join(md) + "\n</metadata>\n<manifest>\n" + "\n".join(man) + "\n</manifest>\n"
           '<spine toc="ncx">\n' + "\n".join(sp) + "\n</spine>\n<guide>\n" + "\n".join(guide) + "\n</guide>\n</package>\n")
    files_out.append(("OEBPS/content.opf", opf))

    container = ('<?xml version="1.0" encoding="utf-8"?>\n'
                 '<container version="1.0" xmlns="urn:oasis:names:tc:opendocument:xmlns:container">\n'
                 '<rootfiles><rootfile full-path="OEBPS/content.opf" media-type="application/oebps-package+xml"/>'
                 '</rootfiles>\n</container>\n')

    out_dir = os.path.dirname(os.path.abspath(out_path))
    os.makedirs(out_dir, exist_ok=True)
    existed = os.path.exists(out_path)
    tmp = out_path + ".part"
    with zipfile.ZipFile(tmp, "w", zipfile.ZIP_DEFLATED) as z:
        zi = zipfile.ZipInfo("mimetype")
        zi.compress_type = zipfile.ZIP_STORED
        z.writestr(zi, "application/epub+zip")
        z.writestr("META-INF/container.xml", container)
        for arc, data in files_out:
            z.writestr(arc, data.encode("utf-8") if isinstance(data, str) else data)
    os.replace(tmp, out_path)
    if existed:
        log(f"ℹ 已覆盖原文件：{out_path}")
    if progress:
        progress(len(files), len(files), "完成")
    return {"path": out_path, "parts": len(parts), "images": img_count, "toc": len(toc_items),
            "size": os.path.getsize(out_path), "missing_images": missing_images,
            "patches_ok": bstats["patches_ok"], "patches_missing": bstats["patches_missing"],
            "rules_hits": bstats["rules_hits"]}


# ----------------------------------------------------------------------------- 读取 EPUB（程序内预览）
@dataclass
class EpubInfo:
    path: str
    root: str
    title: str
    spine: list     # 各分段的本地绝对路径（按阅读顺序）
    toc: list       # [dict(title, path, frag, level)]


def open_epub(path, dest):
    os.makedirs(dest, exist_ok=True)
    with zipfile.ZipFile(path) as z:
        z.extractall(dest)          # zipfile 会自动过滤绝对路径与 “..”

    def res_path(href, base):
        return os.path.normpath(os.path.join(base, urllib.parse.unquote(href)))

    cont = ET.parse(os.path.join(dest, "META-INF", "container.xml")).getroot()
    rf = cont.find(".//{*}rootfile")
    opf_path = os.path.join(dest, *rf.get("full-path").split("/"))
    opf_dir = os.path.dirname(opf_path)
    opf = ET.parse(opf_path).getroot()
    t = opf.find(".//{*}metadata/{*}title")
    title = (t.text or "").strip() if t is not None else os.path.basename(path)
    manifest = {}
    for it in opf.findall(".//{*}manifest/{*}item"):
        manifest[it.get("id")] = (it.get("href") or "", it.get("media-type") or "", it.get("properties") or "")
    spine_el = opf.find(".//{*}spine")
    spine = []
    if spine_el is not None:
        for r in spine_el.findall("{*}itemref"):
            mid = r.get("idref")
            if mid in manifest:
                spine.append(res_path(manifest[mid][0], opf_dir))
    toc = []
    nav_id = next((k for k, (h, m, p) in manifest.items() if "nav" in p.split()), None)
    if nav_id:
        nav_path = res_path(manifest[nav_id][0], opf_dir)
        with open(nav_path, "rb") as fh:
            soup = BeautifulSoup(fh.read(), "html.parser")
        nav = None
        for n in soup.find_all("nav"):
            if "toc" in (n.get("epub:type") or "").split():
                nav = n
                break
        nav = nav or soup.find("nav")

        def walk(ol, level):
            for li in ol.find_all("li", recursive=False):
                a = li.find("a")
                if a is not None and a.get("href"):
                    p_, _, frag = a["href"].partition("#")
                    toc.append({"title": norm_ws(a.get_text()), "frag": frag, "level": level,
                                "path": res_path(p_, os.path.dirname(nav_path)) if p_ else nav_path})
                sub = li.find("ol", recursive=False)
                if sub is not None:
                    walk(sub, level + 1)

        if nav is not None and nav.find("ol") is not None:
            walk(nav.find("ol"), 1)
    if not toc:
        ncx_id = spine_el.get("toc") if spine_el is not None else None
        ncx_id = ncx_id or next((k for k, (h, m, p) in manifest.items() if m == "application/x-dtbncx+xml"), None)
        if ncx_id in manifest:
            ncx_path = res_path(manifest[ncx_id][0], opf_dir)
            root = ET.parse(ncx_path).getroot()

            def walk_np(parent, level):
                for np_ in parent.findall("{*}navPoint"):
                    lab = np_.find("{*}navLabel/{*}text")
                    c = np_.find("{*}content")
                    if c is not None and c.get("src"):
                        p_, _, frag = c.get("src").partition("#")
                        toc.append({"title": norm_ws(lab.text if lab is not None else ""), "frag": frag,
                                    "level": level, "path": res_path(p_, os.path.dirname(ncx_path))})
                    walk_np(np_, level + 1)

            nm = root.find("{*}navMap")
            if nm is not None:
                walk_np(nm, 1)
    return EpubInfo(path=path, root=dest, title=title, spine=spine, toc=toc)


# ----------------------------------------------------------------------------- 导出 JSON
def export_json(files, opts, meta, toc_entries, out_path, patches=None, rules=None, progress=None, log=None, doc=None):
    """
    把合并、校对后的全书导出为 JSON（与 EPUB 内容一致：按已勾选的目录分章）。有工作稿（doc）时直接导出工作稿。
    图片写到同名的 _images 文件夹。也可以作为源文件重新导入本程序。
    """
    log = log or (lambda m: None)
    items, images, _mi, anchor_of, title_of, _st = _doc_or_source(
        files, opts, toc_entries, patches, rules, doc, progress, log)
    present = {x for it in items for x in it.ids}
    heads = {}
    for e in toc_entries or []:
        anchor = anchor_of(e)
        if e.get("checked") and anchor is not None and anchor in present:
            heads[anchor] = ((e.get("title") or "").strip() or title_of(e),
                             max(1, min(6, int(e.get("level") or 1))))
    base = os.path.splitext(out_path)[0]
    img_dir_name = os.path.basename(base) + "_images"
    used_imgs = set()
    chapters = [{"title": "", "level": 1, "html": [], "text": []}]
    for it in items:
        hit = next((x for x in it.ids if x in heads), None)
        if hit is not None and (chapters[-1]["html"] or chapters[-1]["title"]):
            chapters.append({"title": heads[hit][0], "level": heads[hit][1], "html": [], "text": []})
        elif hit is not None:
            chapters[-1]["title"], chapters[-1]["level"] = heads[hit]
        if it.kind != "block" or is_page_break(it):
            continue
        h = _ID_ATTR.sub("", it.html)
        h = re.sub(r'\s(?:href)="#[^"]*"', "", h)
        for name in _IMG_NAME.findall(h):
            used_imgs.add(name)
        h = h.replace("../images/", img_dir_name + "/")
        chapters[-1]["html"].append(h)
        t = norm_ws(plain_of(it.html))
        if t and not (hit is not None and t == chapters[-1]["title"]):
            chapters[-1]["text"].append(t)
    chapters = [c for c in chapters if c["html"] or c["title"]]
    data = {
        "app": "html2epub", "format": "book", "version": 1,
        "title": meta.get("title") or "", "author": meta.get("author") or "",
        "language": meta.get("language") or "", "publisher": meta.get("publisher") or "",
        "description": meta.get("description") or "", "tags": list(meta.get("tags") or []),
        "chapters": [{"title": c["title"], "level": c["level"], "html": "\n".join(c["html"]), "text": "\n".join(c["text"])}
                     for c in chapters],
    }
    os.makedirs(os.path.dirname(os.path.abspath(out_path)), exist_ok=True)
    if used_imgs:
        d = os.path.join(os.path.dirname(os.path.abspath(out_path)), img_dir_name)
        os.makedirs(d, exist_ok=True)
        for name in used_imgs:
            if name in images:
                with open(os.path.join(d, name), "wb") as fh:
                    fh.write(images[name][0])
    tmp = out_path + ".part"
    with open(tmp, "w", encoding="utf-8") as fh:
        json.dump(data, fh, ensure_ascii=False, indent=1)
    os.replace(tmp, out_path)
    if progress:
        progress(len(files), len(files), "完成")
    return {"path": out_path, "chapters": len(data["chapters"]), "images": len(used_imgs),
            "size": os.path.getsize(out_path)}


# ============================================================================ 界面辅助（纯函数，便于测试）
def flow_lines(entries, width, hspace=6):
    """
    自动换行布局的排版计算（界面的 FlowLayout 调用它）。
    entries：[(宽度, 伸缩系数, 是否为间隔)]；width：可用宽度；hspace：横向间距。
    返回每一行的 [(序号, x, 宽度)]：
      · 一行放不下就换行；单个控件比整行还宽时压到整行宽（交给控件自己省略显示）
      · 行首、行尾的间隔省略
      · 行内剩余宽度按伸缩系数分给输入框等可伸缩控件 / 伸缩间隔
    """
    width = max(1, int(width))
    lines, cur, used = [], [], 0
    for i, (w, st, sp) in enumerate(entries):
        w = max(0, min(int(w), width))
        if sp and not cur:
            continue
        need = w if not cur else used + hspace + w
        if cur and need > width:
            lines.append(cur)
            cur, used = [], 0
            if sp:
                continue
            need = w
        cur.append((i, w))
        used = need
    if cur:
        lines.append(cur)
    out = []
    for line in lines:
        while line and entries[line[-1][0]][2]:
            line = line[:-1]
        if not line:
            continue
        used = sum(w for _i, w in line) + hspace * (len(line) - 1)
        extra = max(0, width - used)
        tot = sum(max(0, int(entries[i][1])) for i, _w in line)
        row, x, acc = [], 0, 0
        for i, w in line:
            st = max(0, int(entries[i][1]))
            add = 0
            if tot and st:
                add = extra * (acc + st) // tot - extra * acc // tot
                acc += st
            row.append((i, x, w + add))
            x += w + add + hspace
        out.append(row)
    return out


def text_line_blocks(text, line_map=None):
    """
    文本模式编辑区 → [(行号, 块 html)]，与 text_to_blocks 的结果逐块一致，另外给出每块来自编辑区的第几行
    （行号按 '\n' 计，与编辑器的行一致）。接缝标记行、空行不产生块。用于实时预览把改动对应到预览位置。
    """
    pool = {k: list(v) for k, v in (line_map or {}).items()}
    out = []
    for no, raw in enumerate((text or "").split("\n")):
        for sub in (raw.splitlines() or [raw]):
            line = sub.strip()
            if not line or line.startswith(SEAM_LINE_PREFIX):
                continue
            if pool.get(line):
                out.append((no, pool[line].pop(0)))
                continue
            for h in text_to_blocks(line):
                out.append((no, h))
    return out
