# -*- coding: utf-8 -*-
"""
html2epub.py —— 多个 HTML「直接拼接」合并为 EPUB（图形界面）

运行:   python html2epub.py  [HTML / JSON 文件 / 文件夹 / 工程.h2e.json ...]
依赖:   pip install PySide6 beautifulsoup4 lxml        （完整版，含 Chromium 预览引擎）
        或 pip install PySide6-Essentials beautifulsoup4 lxml（精简版，预览使用简易引擎）
        可选 pip install opencc-python-reimplemented     （繁简转换）
需与 epub_core.py 放在同一目录。

页面一「整理」（四栏平铺，尽量不弹窗）:
  ① 源文件   —— 拖入 HTML / JSON 文件或文件夹（导入后自动按数字排序）、拖动排序
  ② 书籍信息 —— 书名/作者自动提取（下拉可选候选）、封面（选图 / 正文首图 / 文字封面）
  ③ 处理选项 —— 正文提取与清理（含繁简转换）、目录识别、输出排版；改动后自动重新扫描
  ④ 目录确认 —— 勾选、改名、调整层级、筛选、批量替换、正文预览；误识别的标题改回正文、改字体格式；
                智能建议（哪些不像标题 / 漏选 / 级别不统一 / 章节号不连续）；右键加入识别 / 排除规则、跳转预览此处
界面自适应：窗口变窄时按钮自动换行、长标题省略显示，比最小尺寸还小时出现滚动条，不会文字重叠
页面二「预览校对」:
  导航（接缝 / 章节 / 文件 / EPUB 目录，可疑接缝自动标记） · 预览（合并结果 / 源 HTML / 生成的 EPUB）
  · 校对编辑（文本或 HTML 模式改字、调排版；边改边在预览中实时显示，改动标黄；光标与预览位置联动；
              修改按内容定位，生成时自动套用；生成 / 导出前如有未应用的修改会先提醒）
  · 查找替换（编辑区 / 全书，支持正则；全书替换保存为可停用的规则）· 修改记录
  · 体检（乱码 / 错误字符串定位、一键删除或自动修复；反复出现的页眉页脚批量删除）
自动保存：每 3 分钟及退出时保存当前工作，下次启动可一键恢复。
"""
from __future__ import annotations

import base64
import html
import json
import bisect
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
import traceback
import urllib.parse
import uuid
from collections import Counter
from dataclasses import asdict
from functools import partial
from types import SimpleNamespace

from PySide6.QtCore import (Qt, QThread, Signal, QTimer, QSettings, QBuffer, QByteArray, QIODevice, QUrl, QEvent, QRect,
                            QSize, QStandardPaths, QPointF)
from PySide6.QtGui import (QImage, QPixmap, QPainter, QColor, QFont, QFontMetrics, QLinearGradient, QPen, QBrush,
                           QDesktopServices, QKeySequence, QShortcut, QTextCursor, QTextCharFormat, QTextFormat, QAction,
                           QMouseEvent, QCursor)
from PySide6.QtWidgets import (
    QApplication, QMainWindow, QWidget, QVBoxLayout, QHBoxLayout, QFormLayout, QSplitter, QLabel, QPushButton,
    QToolButton, QLineEdit, QPlainTextEdit, QTextBrowser, QComboBox, QCheckBox, QSpinBox, QListWidget,
    QListWidgetItem, QTreeWidget, QTreeWidgetItem, QAbstractItemView, QHeaderView, QStyledItemDelegate,
    QStyleOptionViewItem, QStyle, QFileDialog, QScrollArea, QFrame, QProgressBar, QSizePolicy,
    QStackedWidget, QButtonGroup, QTabWidget, QTextEdit, QMenu, QLayout, QSpacerItem, QMessageBox,
    QDialog, QDialogButtonBox,
)

try:  # 完整版 PySide6 自带 Chromium 内核，预览效果与阅读器一致；没有时自动退回简易引擎
    from PySide6.QtWebEngineWidgets import QWebEngineView
    from PySide6.QtWebEngineCore import QWebEnginePage, QWebEngineSettings
    HAS_WEBENGINE = True
    WEBENGINE_ERROR = ""
except Exception as _e:  # noqa
    HAS_WEBENGINE = False
    WEBENGINE_ERROR = f"{type(_e).__name__}: {_e}"   # 打包后自检报告用：完整版 exe 里网页引擎为什么导入失败

import epub_core as core

APP_TITLE = "HTML → EPUB 合并工具"

_UR = int(Qt.ItemDataRole.UserRole)
PATH_ROLE = _UR + 1
KEY_ROLE = _UR + 2
ORIG_ROLE = _UR + 3
LEVEL_ROLE = _UR + 4
SNIP_ROLE = _UR + 5
FILE_ROLE = _UR + 6
NOTE_ROLE = _UR + 7
EDIT_ROLE = _UR + 8
CHK_ROLE = _UR + 9
TAG_ROLE = _UR + 10      # 原始标签（h2 / p …）
HTAG_ROLE = _UR + 11     # 用户指定的正文标题标签（"h1" 等；空 = 不改）
SRC_ROLE = _UR + 12      # 「来源」列的原始文字
OLV_ROLE = _UR + 13      # 识别时的默认级别（恢复原标签和级别时用）
FMT_ROLE = _UR + 14      # 用户指定的格式：["bold", "center", …]（见 core.FMT_ALL）
SUG_ROLE = _UR + 15      # 建议列表：对应的建议 dict
EXTRA_ROLE = _UR + 16    # 目录项附加状态（JSON）：校对接管记录 body / sync、校对新加标题的锚点等
EXTRA_KEYS = ("body", "sync", "anchor", "pid", "file", "note0")
# 这些处理选项决定「从原文件生成正文」的结果。工作稿里已有软件内的修改后，改它们不会自动重新生成（要「按原文件重置」）；
# 其余选项（目录识别、拆分、目录页、缩进、自定义 CSS…）随时生效：识别类在「重新扫描」时按工作稿重新识别，输出类在生成时套用
BODY_FIELDS = ("encoding", "content_selector", "remove_selectors", "remove_text_regex", "clean_nav_links", "br_to_p",
               "strip_leading_space", "join_broken", "file_separator", "drop_dup_headings", "notes_mode", "cjk_punct",
               "front_matter", "keep_fonts", "chinese_convert", "pseudo_heading", "embed_images", "download_remote",
               "keep_inline_style", "use_source_css")
HIST_KIND = {"edit": "校对", "batch": "体检", "rule": "规则", "toc": "目录", "page": "分页", "heading": "标题",
             "scan": "扫描", "legacy": "旧工程", "font": "字体", "cat": "分类"}
FMT_NAMES = [("bold", "粗体", "粗"), ("italic", "斜体", "斜"), ("underline", "下划线", "下划"),
             ("center", "居中", "居中"), ("left", "左对齐（取消居中）", "左"), ("large", "放大字号", "大"),
             ("small", "缩小字号", "小"), ("plain", "先清除原有格式（粗体 / 斜体 / 居中 / 字号）", "清格式")]
FMT_SHORT = {k: s for k, _n, s in FMT_NAMES}
NOTES_MODES = [("keep", "保留注释"), ("markers", "删除正文中的注释角标（[1]、①、上标数字）"),
               ("all", "删除角标和注释内容（脚注 / 尾注 / 「注：」段落）")]
PSEUDO_MODES = [("auto", "自动（PDF 识别稿按正文，网页保持原样）"), ("body", "按正文字体显示"),
                ("heading", "保留标题样式（按级别大小加粗，不进目录）"), ("quote", "当作引文 / 重点文字（楷体、缩进）")]
SUG_LABEL = {"body": "设为正文", "check": "勾选", "uncheck": "取消勾选", "level": "改级别", "info": "提示"}
OPTIONS_REV = "2"        # 处理选项默认值版本：升级后把新默认值（只识别 H1、封面后插入目录页）套用到已保存的设置

CHECKED = Qt.CheckState.Checked
UNCHECKED = Qt.CheckState.Unchecked
ITEM_FLAGS = (Qt.ItemFlag.ItemIsSelectable | Qt.ItemFlag.ItemIsEnabled
              | Qt.ItemFlag.ItemIsUserCheckable | Qt.ItemFlag.ItemIsEditable)
ITEM_FLAGS_LOCKED = Qt.ItemFlag.ItemIsSelectable | Qt.ItemFlag.ItemIsEnabled     # 沿用原书目录：不能勾选 / 改名

MSG_COLORS = {
    "info": ("#eef4ff", "#1e40af"),
    "ok": ("#ecfdf5", "#065f46"),
    "warn": ("#fffbeb", "#92400e"),
    "error": ("#fef2f2", "#991b1b"),
}

COVER_STYLES = [  # (渐变起, 渐变止, 文字色)
    ("#1e3a8a", "#3b82f6", "#ffffff"),
    ("#7c2d12", "#ea580c", "#fff7ed"),
    ("#064e3b", "#10b981", "#ecfdf5"),
    ("#3b0764", "#a855f7", "#faf5ff"),
    ("#111827", "#4b5563", "#f9fafb"),
    ("#efe6d2", "#d9c7a3", "#3f2d1d"),
]
SERIF_FAMILIES = ["Source Han Serif SC", "Noto Serif CJK SC", "Songti SC", "STSong", "SimSun", "serif"]
UI_FAMILIES = ["Microsoft YaHei UI", "PingFang SC", "Noto Sans CJK SC", "Source Han Sans SC"]

PV_HOST = "h2e.preview"     # 预览页内部链接： http://h2e.preview/<命令>/<参数>
PV_WINDOW = 150              # 预览窗口：目标位置前后各显示多少个块
PV_CSS = """
body { margin: 14px 5%; }
table.pv-seam { margin: 18px 0 10px 0; border-collapse: collapse; font-family: sans-serif; font-size: 13px; }
table.pv-seam td { padding: 6px 10px; text-indent: 0; text-align: left; }
p.pv-more { text-align: center; text-indent: 0; font-family: sans-serif; font-size: 13px; margin: 12px 0; }
div.pv-patched { background-color: #ecfdf5; }
p.pv-tool { text-indent: 0; text-align: right; font-size: 12px; margin: 0; font-family: sans-serif; }
a.pv-edit { color: #2563eb; text-decoration: none; }
div.pv-mk { margin: 0; padding: 0; height: 0; }
.pv-cur { background-color: #eaf2ff; outline: 2px solid #93c5fd; outline-offset: 2px; }
[data-pvbad] { background-color: #fff1f2; box-shadow: inset 3px 0 0 #f87171; }
[data-pvrep] { background-color: #fefce8; box-shadow: inset 3px 0 0 #facc15; }
div.pv-draft { box-shadow: inset 3px 0 0 #f59e0b; }
div.pv-chg { background-color: #fef9c3; }
table.pv-pb { margin: 14px 0; border-collapse: collapse; font-family: sans-serif; font-size: 12px; }
table.pv-pb td { padding: 3px 10px; text-indent: 0; text-align: center; color: #9a3412; border-top: 2px dashed #f59e0b; border-bottom: 2px dashed #f59e0b; }
hr.page-break { border: 0; border-top: 2px dashed #f59e0b; margin: 16px 0; height: 0; }
p.pv-cat { text-indent: 0; text-align: left; margin: 6px 0 0 0; font-family: sans-serif; font-size: 11px; line-height: 1.2; }
p.pv-gap { text-indent: 0; text-align: center; margin: 10px 0; font-family: sans-serif; font-size: 11px; color: #9ca3af; }
.x-header, .x-footer, .x-pagenum { color: #9ca3af; text-decoration: line-through; }
span.pv-cat { display: inline-block; font-family: sans-serif; font-size: 10px; line-height: 1.5; font-weight: normal;
  font-style: normal; text-indent: 0; text-decoration: none; color: #ffffff; border-radius: 3px; padding: 0 4px;
  margin-right: 6px; vertical-align: middle; }
"""
# 段落分类标签的颜色（预览里非正文段落前面的小标签）
CAT_COLORS = {"h1": "#1d4ed8", "h2": "#2563eb", "h3": "#3b82f6", "h4": "#60a5fa", "subhead": "#0891b2", "note": "#7c3aed",
              "caption": "#0d9488", "quote": "#a16207", "verse": "#b45309", "front": "#be185d", "dedication": "#db2777",
              "copyright": "#4b5563", "header": "#dc2626", "footer": "#dc2626", "pagenum": "#dc2626", "image": "#059669",
              "table": "#059669", "list": "#059669", "other": "#6b7280", "body": "#9ca3af", "sus": "#ea580c"}
CAT_SHOW_MAX = 5000                 # 分类列表最多列出多少段
BLANK_HTML = "<!DOCTYPE html><html><head><meta charset='utf-8'/></head><body style='background:#ffffff'></body></html>"
# 合并预览页内脚本：把指定块滚到「中央」、高亮光标所在段；单击段落 → 编辑区光标跳到该段，双击 → 在编辑区载入该处
PV_JS = """<script>
(function () {
  var cur = null;
  function find(k) { return document.querySelector('[data-pvk="' + k + '"]'); }
  window.h2eGo = function (k, mode, mark) {
    var e = find(k);
    if (!e) return false;
    if (cur && cur !== e) cur.classList.remove('pv-cur');
    cur = null;
    if (mark) { e.classList.add('pv-cur'); cur = e; }
    window.h2eK = k; window.h2eMark = !!mark;
    if (mode !== 2) e.scrollIntoView({block: 'center', inline: 'nearest', behavior: mode === 1 ? 'smooth' : 'auto'});
    return true;
  };
  if (/QtWebEngine/.test(navigator.userAgent)) {
    var send = function (ev, cmd) {
      if (ev.button !== 0) return;
      var t = ev.target;
      if (!t || !t.closest || t.closest('a[href]')) return;
      if (cmd === 'pick') { var s = window.getSelection(); if (s && !s.isCollapsed) return; }
      var e = t.closest('[data-pvk]');
      if (e) location.href = 'http://__HOST__/' + cmd + '/' + e.getAttribute('data-pvk');
    };
    document.addEventListener('click', function (ev) { send(ev, 'pick'); });
    document.addEventListener('contextmenu', function (ev) {   // 右键段落：设为目录标题 / 移出目录 / 插入分页…
      var t = ev.target;
      if (!t || !t.closest || t.closest('a[href]')) return;
      var e = t.closest('[data-pvk]');
      if (!e) return;
      ev.preventDefault();
      location.href = 'http://__HOST__/ctx/' + e.getAttribute('data-pvk');
    });
    document.addEventListener('dblclick', function (ev) {
      if (ev.button !== 0) return;
      var t = ev.target;
      if (!t || !t.closest || t.closest('a[href]')) return;
      var e = t.closest('[data-pvk]');
      if (!e) return;
      var off = -1, aft = '', bef = '';
      try {   // 双击处在这一段里的第几个字，以及前后各 8 个字（编辑区据此把光标放到同一位置）
        var r = document.caretRangeFromPoint ? document.caretRangeFromPoint(ev.clientX, ev.clientY) : null;
        if (r && e.contains(r.startContainer)) {
          var pre = document.createRange();
          pre.setStart(e, 0);
          pre.setEnd(r.startContainer, r.startOffset);
          var all = e.textContent || '', b = pre.toString();
          off = b.length; bef = b.slice(-8); aft = all.substr(off, 8);
        }
      } catch (x) {}
      location.href = 'http://__HOST__/edit/' + e.getAttribute('data-pvk') + '/' + off + '/'
        + encodeURIComponent(aft || '-') + '/' + encodeURIComponent(bef || '-');
    });
  }
  // 校对编辑实时预览：只替换编辑区对应的那一段，不重新加载页面
  window.h2eDraft = function (h, dirty, k, mark) {
    var r = document.getElementById('pv-region');
    if (!r) return false;
    if (cur) cur.classList.remove('pv-cur');
    cur = null;
    r.innerHTML = h;
    r.className = dirty ? 'pv-region pv-draft' : 'pv-region';
    if (k !== null) window.h2eGo(k, 2, mark);
    return true;
  };
  window.h2eGo(__K__, 0, __MARK__);
  window.addEventListener('load', function () {
    if (document.images.length && window.h2eK !== undefined) window.h2eGo(window.h2eK, 0, window.h2eMark);
  });
})();
</script>"""

FIND_PRESETS = [  # (名称, 查找, 替换, 正则)
    ("删除网址", r"(?:https?://|www\.)[A-Za-z0-9./?=&%#_\-]+", "", True),
    ("删除常见网站提示语", r"(?:本章未完[^。！？]{0,15}|未完待续|请记住本站[^。！？]{0,25}|手机(?:阅读|用户|版)[^。！？]{0,25}"
                    r"|最新章节[^。！？]{0,20}|加入书签[^。！？]{0,10}|求(?:月票|推荐票|收藏)[^。！？]{0,10})", "", True),
    ("合并连续空格", r"[ \u3000\xa0]{2,}", " ", True),
    ("省略号统一为“……”", r"\.{3,}|。{3,}|·{3,}", "……", True),
    ("中文间的英文逗号 → ，", r"(?<=[\u4e00-\u9fff]),(?=[\u4e00-\u9fff])", "，", True),
    ("中文后的英文问号 → ？", r"(?<=[\u4e00-\u9fff])\?", "？", True),
    ("中文后的英文感叹号 → ！", r"(?<=[\u4e00-\u9fff])!", "！", True),
    ("中文后的英文冒号 → ：", r"(?<=[\u4e00-\u9fff]):", "：", True),
    ("删除空括号", r"[（(]\s*[）)]", "", True),
]
HL_STYLE = "background-color:#fde047"

SPLIT_MODES = [
    ("level1", "按一级目录拆分（推荐）"),
    ("all", "按每个目录项拆分"),
    ("file", "按源文件拆分"),
    ("none", "不拆分（单个大文件）"),
]

QSS = """
QMainWindow, QWidget#Root { background: #f4f5f7; }
QScrollArea { background: transparent; border: none; }
QWidget#MidInner { background: transparent; }
QWidget#PageVP, QWidget#FlowBox { background: transparent; }
QFrame#Card { background: #ffffff; border: 1px solid #e2e5ea; border-radius: 8px; }
QLabel#Logo { font-size: 18px; font-weight: 700; color: #111827; }
QLabel#CardTitle { font-size: 14px; font-weight: 600; color: #111827; }
QLabel#Hint { color: #8a919c; }
QLabel#Banner { background: #fff7ed; color: #9a3412; border: 1px solid #fed7aa; border-radius: 5px; padding: 5px 8px; }
QPushButton { background: #ffffff; border: 1px solid #d4d8de; border-radius: 5px; padding: 4px 10px; color: #1f2937; }
QPushButton:hover { background: #eef3ff; border-color: #8fb0ff; }
QPushButton:pressed { background: #dfe8ff; }
QPushButton:disabled { color: #a3a8b0; background: #f3f4f6; border-color: #e5e7eb; }
QPushButton#Primary { background: #2563eb; color: #ffffff; border: none; font-weight: 600; padding: 7px 26px; font-size: 14px; }
QPushButton#Primary:hover { background: #1d4ed8; }
QPushButton#Primary:disabled { background: #a5b8e8; }
QLineEdit, QPlainTextEdit { background: #ffffff; border: 1px solid #d4d8de; border-radius: 5px; padding: 3px 6px; selection-background-color: #bfd4ff; }
QLineEdit:focus, QPlainTextEdit:focus { border-color: #2563eb; }
QComboBox QLineEdit { border: none; padding: 0px; background: transparent; }
QLineEdit[invalid="true"] { border: 1px solid #dc2626; background: #fff5f5; }
QListWidget, QTreeWidget, QTextBrowser { background: #ffffff; border: 1px solid #e2e5ea; border-radius: 6px; alternate-background-color: #fafbfc; }
QListWidget::item { padding: 3px 4px; }
QListWidget::item:selected, QTreeWidget::item:selected { background: #dbe7ff; color: #111827; }
QHeaderView::section { background: #f7f8fa; border: none; border-bottom: 1px solid #e2e5ea; padding: 4px 6px; color: #4b5563; }
QToolButton#Fold { border: none; font-weight: 600; color: #374151; padding: 3px 0px; }
QToolButton#LogBtn { border: 1px solid #d4d8de; border-radius: 5px; padding: 3px 10px; background: #ffffff; }
QToolButton#LogBtn:checked { background: #e5edff; }
QLabel#CoverView { border: 2px dashed #c9ced6; border-radius: 6px; background: #fafbfc; color: #9aa1ab; }
QProgressBar { border: 1px solid #d4d8de; border-radius: 5px; background: #ffffff; text-align: center; min-height: 18px; }
QProgressBar::chunk { background: #93c5fd; border-radius: 4px; }
QSplitter::handle { background: transparent; }
QPushButton#Seg { border-radius: 0px; padding: 5px 14px; }
QPushButton#Seg:checked { background: #2563eb; color: #ffffff; border-color: #2563eb; }
QPushButton#Page { border-radius: 6px; padding: 6px 18px; font-weight: 600; }
QPushButton#Page:checked { background: #111827; color: #ffffff; border-color: #111827; }
QPlainTextEdit#Editor { font-size: 14px; }
QLineEdit#TocEditor { padding: 0px 3px; border: 1px solid #2563eb; border-radius: 3px; background: #ffffff; }
"""


# ============================================================================ 工具函数
def esc(s):
    return html.escape(str(s), quote=True)


def human_size(n):
    n = float(n or 0)
    for unit in ("B", "KB", "MB", "GB"):
        if n < 1024 or unit == "GB":
            return f"{n:.0f} {unit}" if unit == "B" else f"{n:.1f} {unit}"
        n /= 1024
    return f"{n:.1f} GB"


def qimage_bytes(img, fmt="JPG", quality=92):
    ba = QByteArray()
    buf = QBuffer(ba)
    buf.open(QIODevice.OpenModeFlag.WriteOnly)
    img.save(buf, fmt, quality)
    buf.close()
    return bytes(ba.data())


def _qt_convert(data):
    """供 epub_core 使用：把 webp/bmp 等转成 png/jpeg（在工作线程中调用，QImage 是线程安全的）"""
    img = QImage()
    if not img.loadFromData(QByteArray(data)) or img.isNull():
        return None
    if img.hasAlphaChannel():
        return qimage_bytes(img, "PNG", -1), "png"
    return qimage_bytes(img, "JPG", 92), "jpeg"


core.IMAGE_CONVERTER = _qt_convert


def make_text_cover(title, author, style_idx=0, w=1200, h=1600):
    c1, c2, fg = COVER_STYLES[style_idx % len(COVER_STYLES)]
    img = QImage(w, h, QImage.Format.Format_RGB32)
    p = QPainter(img)
    p.setRenderHint(QPainter.RenderHint.Antialiasing)
    p.setRenderHint(QPainter.RenderHint.TextAntialiasing)
    g = QLinearGradient(0, 0, 0, h)
    g.setColorAt(0.0, QColor(c1))
    g.setColorAt(1.0, QColor(c2))
    p.fillRect(QRect(0, 0, w, h), QBrush(g))
    fgc = QColor(fg)
    line_c = QColor(fgc)
    line_c.setAlpha(110)
    p.setPen(QPen(line_c, 4))
    p.drawRect(60, 60, w - 120, h - 120)
    p.setPen(QPen(line_c, 2))
    p.drawRect(80, 80, w - 160, h - 160)

    flags = int(Qt.AlignmentFlag.AlignCenter) | int(Qt.TextFlag.TextWordWrap)
    font = QFont()
    font.setFamilies(SERIF_FAMILIES)
    font.setBold(True)
    rect = QRect(130, 260, w - 260, 760)
    size = 150
    while size > 40:
        font.setPixelSize(size)
        br = QFontMetrics(font).boundingRect(rect, flags, title)
        if br.height() <= rect.height() and br.width() <= rect.width():
            break
        size -= 8
    p.setFont(font)
    p.setPen(fgc)
    p.drawText(rect, flags, title)

    p.setPen(QPen(line_c, 3))
    p.drawLine(w // 2 - 120, 1080, w // 2 + 120, 1080)
    if author:
        f2 = QFont()
        f2.setFamilies(SERIF_FAMILIES)
        f2.setPixelSize(64)
        p.setFont(f2)
        p.setPen(fgc)
        p.drawText(QRect(130, 1130, w - 260, 200), flags, author)
    p.end()
    return img


def _ev(e):
    """PySide6 枚举 → 整数值（兼容新旧两种枚举实现）"""
    return getattr(e, "value", e)


def make_btn(text, tip=None, slot=None, obj=None):
    b = QPushButton(text)
    if tip:
        b.setToolTip(tip)
    if slot is not None:
        b.clicked.connect(slot)
    if obj:
        b.setObjectName(obj)
    return b


FLOW_STRETCH_MIN = 120      # 可伸缩控件（输入框等）在自动换行布局中的基准宽度


class ElideLabel(QLabel):
    """单行标签：空间不够时末尾显示“…”，鼠标悬停显示全文（长标题不会把面板撑宽，也不会和旁边的按钮重叠）"""

    def __init__(self, text="", parent=None):
        super().__init__(parent)
        self._full = ""
        self.setSizePolicy(QSizePolicy.Policy.Preferred, QSizePolicy.Policy.Fixed)
        self.setText(text)

    def setText(self, text):
        self._full = str(text or "")
        self._elide()
        self.updateGeometry()

    def text(self):
        return self._full

    def _elide(self):
        w = self.contentsRect().width()
        shown = self._full
        if w > 0:
            shown = self.fontMetrics().elidedText(self._full, Qt.TextElideMode.ElideRight, w)
        QLabel.setText(self, shown)
        self.setToolTip(self._full if shown != self._full else "")

    def resizeEvent(self, e):
        super().resizeEvent(e)
        self._elide()

    def changeEvent(self, e):
        super().changeEvent(e)
        if e.type() in (QEvent.Type.FontChange, QEvent.Type.StyleChange):
            self._elide()

    def sizeHint(self):
        s = super().sizeHint()
        m = self.contentsMargins()
        return QSize(self.fontMetrics().horizontalAdvance(self._full) + m.left() + m.right() + 4, s.height())

    def minimumSizeHint(self):
        s = super().minimumSizeHint()
        return QSize(min(s.width(), 40), s.height())


class FlowLayout(QLayout):
    """
    自动换行的横向布局：窗口变窄时，一行放不下的按钮自动换到下一行，不会互相挤压、文字重叠。
    用法与 QHBoxLayout 相同：addWidget(控件, 伸缩) / addLayout / addStretch / addSpacing / setSpacing。
    带伸缩系数的控件（输入框等）平分行内剩余宽度。排版计算见 core.flow_lines（有单元测试）。
    """

    def __init__(self, parent=None, spacing=6, vspacing=4):
        super().__init__(parent)
        self._items = []
        self._meta = []          # [伸缩系数, 类型]：w 控件 / gap 固定间隔 / stretch 伸缩间隔
        self._h = int(spacing)
        self._v = int(vspacing)
        self._last_h = -1
        self._relayout_pending = False
        self.setContentsMargins(0, 0, 0, 0)

    # ---- 与 QHBoxLayout 相同的添加方法
    def addItem(self, item):
        self._items.append(item)
        self._meta.append([0, "w"])
        self.invalidate()

    def addWidget(self, w, stretch=0, *_args):
        super().addWidget(w)
        if self._meta:
            self._meta[-1][0] = max(0, int(stretch or 0))

    def addLayout(self, layout, stretch=0):
        box = QWidget()
        box.setObjectName("FlowBox")
        layout.setContentsMargins(0, 0, 0, 0)
        box.setLayout(layout)
        self.addWidget(box, stretch)
        return box

    def addStretch(self, stretch=1):
        self.addItem(QSpacerItem(0, 0, QSizePolicy.Policy.Expanding, QSizePolicy.Policy.Minimum))
        self._meta[-1] = [max(1, int(stretch or 1)), "stretch"]

    def addSpacing(self, size):
        self.addItem(QSpacerItem(int(size), 0, QSizePolicy.Policy.Fixed, QSizePolicy.Policy.Minimum))
        self._meta[-1] = [0, "gap"]

    def setSpacing(self, s):
        self._h = int(s)
        self.invalidate()

    def spacing(self):
        return self._h

    # ---- QLayout 接口
    def count(self):
        return len(self._items)

    def itemAt(self, i):
        return self._items[i] if 0 <= i < len(self._items) else None

    def takeAt(self, i):
        if 0 <= i < len(self._items):
            self._meta.pop(i)
            return self._items.pop(i)
        return None

    def expandingDirections(self):
        return Qt.Orientation(0)

    def hasHeightForWidth(self):
        return True

    def heightForWidth(self, width):
        return self._do_layout(QRect(0, 0, width, 0), True)

    def setGeometry(self, rect):
        super().setGeometry(rect)
        h = self._do_layout(rect, False)
        if h != self._last_h:            # 换行数变了：通知上层重新分配高度，下面的控件不会被压住
            self._last_h = h
            if not self._relayout_pending:
                self._relayout_pending = True
                QTimer.singleShot(0, self._relayout)

    def _relayout(self):
        try:
            self._relayout_pending = False
            self.invalidate()
            w = self.parentWidget()
            if w is not None:
                w.updateGeometry()
        except RuntimeError:
            pass

    def _visible(self):
        for item, (st, kind) in zip(self._items, self._meta):
            if kind == "w" and item.isEmpty():      # 隐藏的控件不占位置
                continue
            yield item, st, kind

    def minimumSize(self):
        size = QSize(0, 0)
        for item, _st, kind in self._visible():
            if kind == "w":
                size = size.expandedTo(item.minimumSize())
        m = self.contentsMargins()
        return QSize(size.width() + m.left() + m.right(), max(size.height() + m.top() + m.bottom(), self._last_h))

    def sizeHint(self):
        w = h = 0
        for item, _st, kind in self._visible():
            s = item.sizeHint()
            w += s.width() + self._h
            if kind == "w":
                h = max(h, s.height())
        m = self.contentsMargins()
        return QSize(max(0, w - self._h) + m.left() + m.right(), max(h + m.top() + m.bottom(), self._last_h))

    def _do_layout(self, rect, test):
        m = self.contentsMargins()
        eff = rect.adjusted(m.left(), m.top(), -m.right(), -m.bottom())
        vis = list(self._visible())
        entries = []
        for item, st, kind in vis:
            if kind == "w":
                mn = item.minimumSize().width()
                entries.append((max(mn, FLOW_STRETCH_MIN) if st else max(mn, item.sizeHint().width()), st, False))
            elif kind == "gap":
                entries.append((item.sizeHint().width(), 0, True))
            else:
                entries.append((0, st, True))
        y = eff.y()
        first = True
        for row in core.flow_lines(entries, max(1, eff.width()), self._h):
            cells = []
            for j, x, w in row:
                item, _st, kind = vis[j]
                if kind != "w":
                    continue
                h = item.sizeHint().height()
                if item.hasHeightForWidth():
                    hf = item.heightForWidth(w)
                    if hf > 0:
                        h = hf
                cells.append((item, x, w, max(h, item.minimumSize().height())))
            if not cells:
                continue
            if not first:
                y += self._v
            first = False
            lh = max(c[3] for c in cells)
            if not test:
                for item, x, w, h in cells:
                    item.setGeometry(QRect(eff.x() + x, y + (lh - h) // 2, w, h))
            y += lh
        return y - rect.y() + m.bottom()


def elide_hint(text):
    lb = ElideLabel(text)
    lb.setObjectName("Hint")
    return lb


def make_form():
    """表单：窄的时候标签自动放到输入框上方"""
    f = QFormLayout()
    f.setRowWrapPolicy(QFormLayout.RowWrapPolicy.WrapLongRows)
    f.setFieldGrowthPolicy(QFormLayout.FieldGrowthPolicy.AllNonFixedFieldsGrow)
    return f


def make_card(title):
    card = QFrame()
    card.setObjectName("Card")
    lay = QVBoxLayout(card)
    lay.setContentsMargins(12, 10, 12, 12)
    lay.setSpacing(8)
    head = FlowLayout()
    head.setSpacing(6)
    lbl = ElideLabel(title)
    lbl.setObjectName("CardTitle")
    head.addWidget(lbl)
    head.addStretch(1)
    lay.addLayout(head)
    return card, lay, head, lbl


def hint_label(text):
    lb = QLabel(text)
    lb.setObjectName("Hint")
    lb.setWordWrap(True)
    return lb


# ============================================================================ 自定义控件
class Worker(QThread):
    """在后台线程运行 core.scan_files / core.build_epub"""
    progress = Signal(int, int, str)
    message = Signal(str)
    succeeded = Signal(object)
    failed = Signal(str, str)

    def __init__(self, fn, *args, parent=None):
        super().__init__(parent)
        self.fn = fn
        self.args = args

    def _progress(self, i, n, label):
        self.progress.emit(int(i), int(n), str(label))

    def run(self):
        try:
            r = self.fn(*self.args, progress=self._progress, log=self.message.emit)
            self.succeeded.emit(r)
        except Exception as e:  # noqa
            self.failed.emit(str(e) or e.__class__.__name__, traceback.format_exc())


class FileList(QListWidget):
    pathsDropped = Signal(list)
    orderChanged = Signal()

    def __init__(self):
        super().__init__()
        self.setSelectionMode(QAbstractItemView.SelectionMode.ExtendedSelection)
        self.setDragDropMode(QAbstractItemView.DragDropMode.InternalMove)
        self.setDefaultDropAction(Qt.DropAction.MoveAction)
        self.setAcceptDrops(True)
        self.setAlternatingRowColors(True)

    def _external(self, e):
        return e.mimeData().hasUrls() and e.source() is not self

    def dragEnterEvent(self, e):
        if self._external(e):
            e.acceptProposedAction()
        else:
            super().dragEnterEvent(e)

    def dragMoveEvent(self, e):
        if self._external(e):
            e.acceptProposedAction()
        else:
            super().dragMoveEvent(e)

    def dropEvent(self, e):
        if self._external(e):
            paths = [u.toLocalFile() for u in e.mimeData().urls() if u.isLocalFile()]
            e.acceptProposedAction()
            self.pathsDropped.emit(paths)
        else:
            super().dropEvent(e)
            self.orderChanged.emit()


class CoverView(QLabel):
    clicked = Signal()
    imageDropped = Signal(str)
    W, H = 150, 200

    def __init__(self):
        super().__init__()
        self.setObjectName("CoverView")
        self.setFixedSize(self.W, self.H)
        self.setAlignment(Qt.AlignmentFlag.AlignCenter)
        self.setAcceptDrops(True)
        self.setCursor(Qt.CursorShape.PointingHandCursor)
        self.setToolTip("点击选择封面图片，或直接把图片拖到这里")
        self.set_image(None)

    def set_image(self, img):
        if img is None or img.isNull():
            self.setPixmap(QPixmap())
            self.setText("点击或拖入\n封面图片")
            return
        pm = QPixmap.fromImage(img).scaled(self.W - 8, self.H - 8, Qt.AspectRatioMode.KeepAspectRatio,
                                           Qt.TransformationMode.SmoothTransformation)
        self.setText("")
        self.setPixmap(pm)

    def mousePressEvent(self, e):
        if e.button() == Qt.MouseButton.LeftButton:
            self.clicked.emit()
        super().mousePressEvent(e)

    def _image_path(self, e):
        for u in e.mimeData().urls():
            p = u.toLocalFile()
            if p and p.lower().endswith(core.IMAGE_EXTS):
                return p
        return None

    def dragEnterEvent(self, e):
        if self._image_path(e):
            e.acceptProposedAction()
        else:
            e.ignore()

    def dropEvent(self, e):
        p = self._image_path(e)
        if p:
            e.acceptProposedAction()
            self.imageDropped.emit(p)


class IndentDelegate(QStyledItemDelegate):
    """第 0 列按目录级别缩进显示（复选框跟着缩进，点击区域与编辑框同步偏移）"""
    STEP = 20

    def _dx(self, index):
        try:
            lv = int(index.data(LEVEL_ROLE) or 1)
        except (TypeError, ValueError):
            lv = 1
        return (max(1, lv) - 1) * self.STEP

    def paint(self, painter, option, index):
        opt = QStyleOptionViewItem(option)
        self.initStyleOption(opt, index)
        w = opt.widget
        style = w.style() if w is not None else QApplication.style()
        style.drawPrimitive(QStyle.PrimitiveElement.PE_PanelItemViewItem, opt, painter, w)
        opt.rect = opt.rect.adjusted(self._dx(index), 0, 0, 0)
        style.drawControl(QStyle.ControlElement.CE_ItemViewItem, opt, painter, w)

    def editorEvent(self, event, model, option, index):
        opt = QStyleOptionViewItem(option)
        opt.rect = option.rect.adjusted(self._dx(index), 0, 0, 0)
        return super().editorEvent(event, model, opt, index)

    def sizeHint(self, option, index):
        # 行高留足空间，编辑框才能完整显示文字（原来行太矮，编辑框的内边距把文字上下裁掉了）
        s = super().sizeHint(option, index)
        s.setHeight(max(s.height(), option.fontMetrics.height() + 10))
        s.setWidth(s.width() + self._dx(index))
        return s

    def createEditor(self, parent, option, index):
        ed = QLineEdit(parent)
        ed.setObjectName("TocEditor")     # 专用样式：无多余内边距
        ed.setFrame(True)
        return ed

    def updateEditorGeometry(self, editor, option, index):
        opt = QStyleOptionViewItem(option)
        self.initStyleOption(opt, index)
        opt.rect = option.rect.adjusted(self._dx(index), 0, 0, 0)
        w = opt.widget
        style = w.style() if w is not None else QApplication.style()
        r = style.subElementRect(QStyle.SubElement.SE_ItemViewItemText, opt, w)   # 复选框右侧的文字区
        if r.width() <= 0:
            r = QRect(opt.rect)
        h = max(option.rect.height(), editor.sizeHint().height())
        top = option.rect.top() + (option.rect.height() - h) // 2
        right = r.right()
        vp = w.viewport() if w is not None and hasattr(w, "viewport") else None
        if vp is not None:   # 标题较长时编辑框向右展开（可覆盖后面几列），尽量完整显示
            text = str(index.data(int(Qt.ItemDataRole.DisplayRole)) or "")
            need = r.left() + editor.fontMetrics().horizontalAdvance(text) + 28
            right = max(right, min(vp.width() - 2, need))
        editor.setGeometry(QRect(r.left(), top, max(40, right - r.left() + 1), h))


class TocTree(QTreeWidget):
    shiftLevel = Signal(int)
    toggleSelected = Signal()
    uncheckSelected = Signal()
    deleteRequested = Signal()
    renameRequested = Signal()
    headingRequested = Signal(int)

    def __init__(self):
        super().__init__()
        self.setColumnCount(5)
        self.setHeaderLabels(["标题", "级", "来源", "文件", "备注"])
        self.setRootIsDecorated(False)
        self.setIndentation(0)
        self.setUniformRowHeights(True)
        self.setAllColumnsShowFocus(True)
        self.setSelectionMode(QAbstractItemView.SelectionMode.ExtendedSelection)
        self.setSelectionBehavior(QAbstractItemView.SelectionBehavior.SelectRows)
        self.setEditTriggers(QAbstractItemView.EditTrigger.NoEditTriggers)
        self._delegate = IndentDelegate(self)
        self.setItemDelegateForColumn(0, self._delegate)
        self.setContextMenuPolicy(Qt.ContextMenuPolicy.CustomContextMenu)
        h = self.header()
        h.setStretchLastSection(False)
        h.setSectionResizeMode(0, QHeaderView.ResizeMode.Stretch)
        for col, width in ((1, 36), (2, 84), (3, 120), (4, 150)):
            h.setSectionResizeMode(col, QHeaderView.ResizeMode.Interactive)
            self.setColumnWidth(col, width)

    def event(self, e):
        if e.type() == QEvent.Type.KeyPress and self.state() != QAbstractItemView.State.EditingState:
            k = e.key()
            ctrl = bool(e.modifiers() & Qt.KeyboardModifier.ControlModifier)
            if k == Qt.Key.Key_Tab or (ctrl and k == Qt.Key.Key_Right):
                self.shiftLevel.emit(1)
                return True
            if k == Qt.Key.Key_Backtab or (ctrl and k == Qt.Key.Key_Left):
                self.shiftLevel.emit(-1)
                return True
            if k == Qt.Key.Key_Space:
                self.toggleSelected.emit()
                return True
            if k == Qt.Key.Key_Delete and ctrl:
                self.deleteRequested.emit()
                return True
            if k == Qt.Key.Key_Delete:
                self.uncheckSelected.emit()
                return True
            if k in (Qt.Key.Key_F2, Qt.Key.Key_Return, Qt.Key.Key_Enter) and not ctrl:
                self.renameRequested.emit()
                return True
            if bool(e.modifiers() & Qt.KeyboardModifier.AltModifier) and \
                    k in (Qt.Key.Key_0, Qt.Key.Key_1, Qt.Key.Key_2, Qt.Key.Key_3):
                self.headingRequested.emit({Qt.Key.Key_0: 0, Qt.Key.Key_1: 1, Qt.Key.Key_2: 2, Qt.Key.Key_3: 3}[k])
                return True
        return super().event(e)


def pv_url(cmd, arg=""):
    return f"http://{PV_HOST}/{cmd}/{arg}"


_ID_RE = re.compile(r'<([a-zA-Z][a-zA-Z0-9]*)(\s[^>]*?)\bid="([^"]+)"')


_PVK_RE = re.compile(r'<([a-zA-Z][a-zA-Z0-9]*)((?:\s[^>]*?)?)\sdata-pvk="(\d+)"')
_PVK_TAG = re.compile(r"^(\s*<[a-zA-Z][a-zA-Z0-9]*)")
_JS_HREF = re.compile(r"""(\shref\s*=\s*["']?)\s*javascript:""", re.I)
_META_CHARSET_RE = re.compile(r"<meta\b[^>]*charset[^>]*>", re.I)
_NL_RE = re.compile(r"\r\n?|[\u2028\u2029]")


def _inject_anchor_names(h):
    """简易引擎（QTextBrowser）只认 <a name>，为带 id / data-pvk 的元素补上锚点"""
    h = _ID_RE.sub(lambda m: f'<a name="{m.group(3)}"></a><{m.group(1)}{m.group(2)}id="{m.group(3)}"', h)
    return _PVK_RE.sub(lambda m: f'<a name="pvk-{m.group(3)}"></a><{m.group(1)}{m.group(2)} data-pvk="{m.group(3)}"', h)


def _tag_pvk(h, k, extra=""):
    """给块的第一个标签加上 data-pvk（序列中的位置），用于预览定位 / 高亮 / 点击联动；extra 为附加属性"""
    return _PVK_TAG.sub(lambda m: f'{m.group(1)} data-pvk="{k}"{extra}', h, count=1)


# ---- 简易引擎：按文字找出每一块（data-pvk）在预览文档里的位置
# Qt 把空的 <a name> 记在哪里并不固定：有时在下一个字上，有时在段落格式上，有时（表格之后、文档开头）
# 会顺延到再下一段。所以以文字为准：把每一块的文字和预览文档的文字按顺序对上；没有文字的块（图片、空标记）再参考锚点
_TB_IGNORE = "\ufffc\u00ad\u200b\u200c\u200d\u200e\u200f\u2060\ufeff\ufdd0\ufdd1"
_TB_RUN_RE = re.compile(r"[^\s" + _TB_IGNORE + r"]+")
_TB_PVK_RE = re.compile(r'<[a-zA-Z][a-zA-Z0-9]*\b[^>]*?\sdata-pvk="(\d+)"')
_TB_DROP_RE = re.compile(r"<(style|script|head|title)\b.*?</\1\s*>|<!--.*?-->", re.I | re.S)
_TB_TAG_RE = re.compile(r"<[^>]*>")
_TB_KEY_LEN = 24


def _tb_norm(s):
    """去掉空白和不可见字符（两边都这样处理，排版造成的空格、换行差异就不影响对齐）"""
    return "".join(_TB_RUN_RE.findall(s))


def _tb_block_texts(html_text):
    """预览 html → [(块序号, 该块的文字（已规范化）)]，按文档顺序"""
    ms = list(_TB_PVK_RE.finditer(html_text))
    out = []
    for i, m in enumerate(ms):
        seg = html_text[m.start():ms[i + 1].start() if i + 1 < len(ms) else len(html_text)]
        seg = _TB_TAG_RE.sub("", _TB_DROP_RE.sub("", seg))
        out.append((int(m.group(1)), _tb_norm(html.unescape(seg))))
    return out


def _tb_align(plain, keys, anchors=None):
    """plain：预览文档的纯文本（下标就是文档位置）；keys：_tb_block_texts 的结果；anchors：{块序号: 锚点所在位置}。
    返回按位置排好的 [(文档位置, 块序号)]"""
    runs = [(m.start(), m.group()) for m in _TB_RUN_RE.finditer(plain)]
    norm = "".join(t for _s, t in runs)
    offs, n = [], 0                         # 每一段连续文字在 norm 里的起点
    for _s, t in runs:
        offs.append(n)
        n += len(t)

    def doc_pos(h):
        j = bisect.bisect_right(offs, h) - 1
        return runs[j][0] + (h - offs[j])

    hits = {}
    cur = 0
    for k, txt in keys:
        if not txt:
            continue
        hit, mid = -1, False
        for m in (_TB_KEY_LEN, 8):          # 先用较长的开头找；对不上（如个别字没显示出来）再用短的
            hit = norm.find(txt[:m], cur)
            if hit >= 0:
                break
        if hit < 0 and len(txt) >= 12:       # 开头几个字没显示出来（如被样式隐藏）：用中间、结尾的字在附近找
            win = norm[cur:cur + len(txt) + 40]
            for st in (len(txt) // 3, len(txt) // 2, len(txt) - 8):
                h = win.find(txt[st:st + 8])
                if h >= 0:
                    hit, mid = cur + h, True
                    break
        if hit < 0:
            continue
        hits[k] = doc_pos(hit)              # 从中间找到的：后面会退到所在段落的开头
        cur = hit + 1 if mid else hit + max(1, len(txt) - max(2, len(txt) // 3))   # 下一块从这一块后面找（留些余量）
    order = [k for k, _t in keys]
    pos = {}
    prev = -1
    for i, k in enumerate(order):
        p = hits.get(k)
        if p is None and anchors and k in anchors:          # 没有文字 / 没对上的块：锚点在前后两块之间才采用
            a = anchors[k]
            nxt = next((hits[x] for x in order[i + 1:] if x in hits), len(plain))
            if prev <= a <= nxt:
                p = a
        if p is None or p < prev:
            continue
        if p > prev:                         # 段首的图片、项目符号等也算这一块：退到所在段落的开头
            s = plain.rfind("\n", 0, p) + 1
            if s > prev:
                p = s
        pos[k] = p
        prev = p
    return sorted((p, k) for k, p in pos.items())


def _patch_ok(st):
    return st in ("ok", "partial")


if HAS_WEBENGINE:
    class PvPage(QWebEnginePage):
        linkClicked = Signal(str)
        commandSeen = Signal()    # 页面发来点击 / 双击命令（被拦下的导航）：PreviewView 借此重新确认缩放比例

        def acceptNavigationRequest(self, url, nav_type, is_main_frame):
            if url.host() == PV_HOST:
                path = url.path(QUrl.ComponentFormattingOption.FullyEncoded)
                self.commandSeen.emit()
                QTimer.singleShot(0, lambda: self.linkClicked.emit(path))   # 异步处理，避免在导航回调中重新加载页面
                return False
            if url.scheme() in ("http", "https", "mailto"):
                if nav_type == QWebEnginePage.NavigationType.NavigationTypeLinkClicked:
                    QDesktopServices.openUrl(url)
                return False
            return super().acceptNavigationRequest(url, nav_type, is_main_frame)


ZOOM_MIN, ZOOM_MAX = 0.25, 5.0     # 预览缩放范围（与 Chromium 的 Ctrl+滚轮范围一致）


class PreviewView(QWidget):
    """预览控件：优先 Chromium（QWebEngineView），否则 QTextBrowser"""
    linkClicked = Signal(str)   # 内部命令路径，如 "/edit/12"

    def __init__(self, tmp_dir, simple=False):
        super().__init__()
        self.tmp_dir = tmp_dir
        self._n = 0
        self._zoom = 1.0          # 预览缩放比例（唯一可信的来源：Ctrl+滚轮、Ctrl+- / Ctrl+= 都经由 zoom() 修改它）
        self._wheel_acc = 0       # Ctrl+滚轮累计的滚动量（触控板一次只给很小的量，攒够一格再缩放）
        self.last_file = None
        self.kind = ""            # merged 合并预览 / source 源网页 / epub / message 提示
        self._ready = True
        self._pending = None      # 页面加载完成后再执行的定位 (k, mark)
        lay = QVBoxLayout(self)
        lay.setContentsMargins(0, 0, 0, 0)
        if HAS_WEBENGINE and not simple:       # simple=True：强制用简易引擎（自检用）
            self.web = QWebEngineView()
            self.page = PvPage(self.web)
            self.page.setBackgroundColor(QColor("#ffffff"))
            self.web.setPage(self.page)
            self.page.linkClicked.connect(self.linkClicked)
            self.page.commandSeen.connect(self._sync_zoom)
            self.web.loadFinished.connect(self._on_loaded)
            self.tb = None
            # Ctrl+滚轮不能交给 Chromium 自己缩放：那样改的只是页面内部的比例，Qt 记住的默认比例没变，
            # 一点段落（页面发出被拦下的导航）就会被恢复成旧比例。改为在这里拦下，与 Ctrl+- / Ctrl+= 走同一条路。
            # 显示网页的是 QWebEngineView 内部的子控件（渲染进程重启时还会换掉），所以装在应用上，按祖先关系判断
            app = QApplication.instance()
            if app is not None:
                app.installEventFilter(self)
            lay.addWidget(self.web)
            self.web.setHtml(BLANK_HTML)     # 先放空白页，避免第一次显示时闪现未初始化的内容
        else:
            self.web = None
            self.tb = QTextBrowser()
            self.tb.setOpenLinks(False)
            self.tb.anchorClicked.connect(self._tb_link)
            self.tb.viewport().installEventFilter(self)     # 单击 / 双击段落 → 编辑区联动（同 Chromium 预览）
            self._tb_idx = None                             # [(文档位置, 块序号)]，按需建立
            self._tb_keys = []                              # [(块序号, 文字)]：合并预览每一块的文字，用来对位置
            self._tb_plain = ""                             # 预览文档的纯文本（下标 = 文档位置）
            self._tb_gen = 0                                # 换页计数：丢弃上一页还没执行的居中
            self._tb_press = None
            lay.addWidget(self.tb)

    @property
    def engine(self):
        return "Chromium（Qt WebEngine）" if self.web is not None else "简易引擎（QTextBrowser）"

    def _on_loaded(self, _ok):
        self.web.setZoomFactor(self._zoom)      # 新页面沿用当前缩放（Chromium 换页时会恢复默认比例）
        self._ready = True
        p, self._pending = self._pending, None
        if p is not None and self.kind == "merged":
            self._run_go(p[0], 0, p[1])

    def _tb_link(self, url):
        if url.host() == PV_HOST:
            self.linkClicked.emit(url.path(QUrl.ComponentFormattingOption.FullyEncoded))
        elif url.scheme() in ("http", "https", "mailto"):
            QDesktopServices.openUrl(url)
        elif url.hasFragment():
            self.tb.scrollToAnchor(url.fragment())

    # ---- 简易引擎（QTextBrowser）里的单击 / 双击：Chromium 预览靠页面脚本，这里靠事件过滤
    def eventFilter(self, obj, ev):
        if self.web is not None:
            try:
                if ev.type() == QEvent.Type.Wheel and self._is_web_widget(obj) \
                        and ev.modifiers() & Qt.KeyboardModifier.ControlModifier:
                    self._wheel_zoom(ev)
                    ev.accept()
                    return True                  # 吃掉这个事件，不让 Chromium 再缩放一次
            except Exception:  # noqa  拦截失败就交给 Chromium 自己处理
                pass
            return False
        try:
            if self.tb is not None and obj is self.tb.viewport() and self.kind == "merged":
                t = ev.type()
                if t == QEvent.Type.MouseButtonPress and ev.button() == Qt.MouseButton.LeftButton:
                    self._tb_press = ev.position().toPoint()
                elif t == QEvent.Type.MouseButtonDblClick and ev.button() == Qt.MouseButton.LeftButton:
                    self._tb_press = None
                    self._tb_click(ev.position().toPoint(), "edit")
                    QTimer.singleShot(0, self._tb_unselect)  # 双击会顺带选中一个词，去掉，免得像是选中了什么
                elif t == QEvent.Type.MouseButtonRelease and ev.button() == Qt.MouseButton.LeftButton:
                    p0, self._tb_press = self._tb_press, None
                    pos = ev.position().toPoint()
                    if p0 is not None and (pos - p0).manhattanLength() < 5 and not self.tb.textCursor().hasSelection():
                        self._tb_click(pos, "pick")
                elif t == QEvent.Type.ContextMenu:
                    if self._tb_click(ev.pos(), "ctx"):
                        return True
        except Exception:  # noqa  联动失败不影响正常浏览
            pass
        return super().eventFilter(obj, ev)

    def _tb_index(self):
        """合并预览里每一块（data-pvk）在文档中的起始位置 [(文档位置, 块序号)]，换页后第一次用到时建立。
        以文字对位置为主（_tb_align）；有块没对上（如只有图片的段落、空的接缝标记）时再参考锚点"""
        if self._tb_idx is not None:
            return self._tb_idx
        idx = []
        try:
            self._tb_plain = self.tb.document().toPlainText()   # 段落分隔符换成 \n，长度与文档位置一一对应
            idx = _tb_align(self._tb_plain, self._tb_keys)
            if len(idx) < len(self._tb_keys):
                idx = _tb_align(self._tb_plain, self._tb_keys, self._tb_anchor_pos())
        except Exception:  # noqa  定位失败时单击 / 双击不起作用，但不影响浏览
            idx = []
        self._tb_idx = idx
        return idx

    def _tb_anchor_pos(self):
        """{块序号: 锚点 <a name="pvk-N"> 所在的文档位置}。查法和 Qt 自己的 scrollToAnchor 一样：
        段落格式、段落第一个字、段内每个片段都要看（Qt 把空锚点记在哪里不固定）"""
        found = {}

        def take(fmt, pos):
            try:
                if not fmt.isAnchor():
                    return
                names = fmt.anchorNames()
            except Exception:  # noqa
                return
            for nm in names or ():
                if nm.startswith("pvk-") and nm[4:].isdigit():
                    k = int(nm[4:])
                    if k not in found or pos < found[k]:
                        found[k] = pos

        def frags(b):
            try:                                   # PySide6：QTextBlock 本身可迭代
                for x in b:
                    yield x.fragment() if hasattr(x, "fragment") else x
                return
            except TypeError:
                pass
            it = b.begin()                         # 兼容写法
            while not it.atEnd():
                yield it.fragment()
                it += 1

        doc = self.tb.document()
        b = doc.begin()
        guard = 0
        while b.isValid() and guard < 500000:
            take(b.charFormat(), b.position())     # 段落格式（块前面的空锚点多半记在这里）
            if b.length() > 1:                     # 段落第一个字
                c = QTextCursor(doc)
                c.setPosition(b.position() + 1)
                take(c.charFormat(), b.position())
            try:                                   # 段落中间的锚点（如一段里含多块）
                for fr in frags(b):
                    if fr.isValid():
                        take(fr.charFormat(), fr.position())
                    guard += 1
                    if guard >= 500000:
                        break
            except Exception:  # noqa  个别版本不支持片段迭代
                pass
            b = b.next()
            guard += 1
        return found

    def _tb_range(self, k):
        """第 k 块在文档里的范围 (起, 止)；不在这一页时返回 None"""
        idx = self._tb_index()
        t = self._tb_plain
        for j, (p, kk) in enumerate(idx):
            if kk == k:
                e = idx[j + 1][0] if j + 1 < len(idx) else len(t)
                while e > p and t[e - 1] in "\n \u3000":
                    e -= 1
                return p, e
        return None

    def _tb_focus(self, k, mode=0, mark=False, gen=None):
        """简易引擎里的定位：mode 0 / 1 把第 k 块放到中央，2 只高亮不滚动；mark：淡蓝底色标出这一块"""
        if self.tb is None or self.kind != "merged" or k is None:
            return
        if gen is not None and gen != self._tb_gen:
            return                                  # 已经换页
        try:
            if mode != 2 and not self._tb_center_k(int(k)):
                self._tb_center(f"pvk-{int(k)}")
            self._tb_mark(int(k) if mark else None)
        except Exception:  # noqa  纯显示效果
            pass

    def _tb_center_k(self, k):
        rng = self._tb_range(k)
        if rng is None:
            return False
        c = QTextCursor(self.tb.document())
        c.setPosition(rng[0])
        r = self.tb.cursorRect(c)                   # 视口坐标
        bar = self.tb.verticalScrollBar()
        bar.setValue(max(0, bar.value() + r.top() - (self.tb.viewport().height() // 2 - 24)))
        return True

    def _tb_mark(self, k):
        """和 Chromium 预览一样，用淡蓝底色标出编辑区光标所在的那一块（k 为 None 时清除）"""
        sels = []
        rng = self._tb_range(k) if k is not None else None
        if rng and rng[1] > rng[0]:
            fmt = QTextCharFormat()
            fmt.setBackground(QColor("#eaf2ff"))
            fmt.setProperty(_ev(QTextFormat.Property.FullWidthSelection), True)
            sel = QTextEdit.ExtraSelection()
            sel.format = fmt
            c = QTextCursor(self.tb.document())
            c.setPosition(rng[0])
            c.setPosition(rng[1], QTextCursor.MoveMode.KeepAnchor)
            sel.cursor = c
            sels.append(sel)
        self.tb.setExtraSelections(sels)

    def _tb_unselect(self):
        try:
            c = self.tb.textCursor()
            if c.hasSelection():
                c.clearSelection()
                self.tb.setTextCursor(c)
        except Exception:  # noqa
            pass

    def _tb_click(self, pos, cmd):
        if self.tb.anchorAt(pos):
            return False                             # 点在链接上（如「✎ 编辑此处」）：交给链接处理
        idx = self._tb_index()
        if not idx:
            return False
        dpos = self.tb.cursorForPosition(pos).position()
        j = bisect.bisect_right([p for p, _k in idx], dpos) - 1
        if j < 0:
            return False
        start, k = idx[j]
        if cmd in ("pick", "ctx"):
            self.linkClicked.emit(f"/{cmd}/{k}")
            return True
        text = self._tb_plain                        # 与文档位置一一对应（段落分隔符换成 \n）
        end = idx[j + 1][0] if j + 1 < len(idx) else len(text)
        off = max(0, dpos - start)
        aft = text[dpos:min(end, dpos + 8)]
        bef = text[max(start, dpos - 8):dpos]
        q = urllib.parse.quote
        self.linkClicked.emit(f"/edit/{k}/{off}/{q(aft or '-', safe='')}/{q(bef or '-', safe='')}")
        return True

    def _write(self, prefix, text):
        d = os.path.join(self.tmp_dir, "text")
        os.makedirs(d, exist_ok=True)
        self._n = (self._n + 1) % 4          # 轮换文件名，避免覆盖正在加载的页面
        path = os.path.join(d, f"{prefix}_{self._n}.html")
        with open(path, "w", encoding="utf-8") as fh:
            fh.write(text)
        return path

    def show_html(self, html_text, focus=None, kind="merged", mark=False):
        """显示合并预览（图片位于 tmp_dir/images，引用写法 ../images/xxx）。focus：初始显示在中央的块序号；
        mark：高亮这一块（Chromium 预览由页内脚本处理，这里只用于简易引擎）"""
        self.kind = kind
        self._pending = None
        path = self._write("preview", html_text)
        self.last_file = path
        if self.web is not None:
            self._load(path, None, js=(kind == "merged"))
        else:
            img_url = QUrl.fromLocalFile(os.path.join(self.tmp_dir, "images")).toString()
            h = html_text.replace('src="../images/', f'src="{img_url}/')
            self._tb_set(_inject_anchor_names(h), None, None)
            self._tb_keys = _tb_block_texts(h) if kind == "merged" else []
            if focus is not None and kind == "merged":
                g = self._tb_gen
                QTimer.singleShot(0, lambda: self._tb_focus(focus, 0, mark, g))

    def show_file(self, path, anchor=None, trusted=False, kind="epub"):
        self.kind = kind
        self._pending = None
        self.last_file = path
        if self.web is not None:
            if not trusted:
                path = self._utf8_copy(path) or path
            self._load(path, anchor, js=trusted)
            return
        try:
            with open(path, "rb") as fh:
                raw = fh.read()
        except OSError as e:
            self.tb.setPlainText(f"无法打开：{path}\n{e}")
            return
        text, _enc = core.decode_bytes(raw)
        self._tb_set(_inject_anchor_names(text), os.path.dirname(path), anchor)

    def _utf8_copy(self, path):
        """源网页常是 GBK 等编码且未声明 charset，Chromium 会显示成乱码：按识别出的编码转成 UTF-8 副本显示
        （加 <base>，图片和样式等相对路径仍指向原文件夹）"""
        try:
            with open(path, "rb") as fh:
                raw = fh.read()
        except OSError:
            return None
        text, _enc = core.decode_bytes(raw)
        text = _META_CHARSET_RE.sub("", text.lstrip("\ufeff"))
        base = QUrl.fromLocalFile(os.path.dirname(os.path.abspath(path)) + os.sep).toString()
        head = f'<meta charset="utf-8"/><base href="{esc(base)}"/>'
        m = re.search(r"<head\b[^>]*>", text, re.I) or re.match(r"\s*<!DOCTYPE[^>]*>", text, re.I)
        text = text[:m.end()] + head + text[m.end():] if m else head + text
        try:
            return self._write("source", text)
        except OSError:
            return None

    def show_message(self, text):
        # 必须声明 UTF-8：否则 Chromium 按系统默认编码解读本地文件，中文会闪现成乱码
        self.show_html("<!DOCTYPE html><html><head><meta charset=\"utf-8\"/></head>"
                       "<body style='font-family:sans-serif;color:#6b7280;margin:40px;background:#ffffff'>"
                       f"<p style='text-indent:0'>{esc(text)}</p></body></html>", kind="message")

    def _is_web_widget(self, obj):
        if not isinstance(obj, QWidget):
            return False
        try:
            return obj is self.web or self.web.isAncestorOf(obj)
        except RuntimeError:                     # 子控件已被销毁
            return False

    def _wheel_zoom(self, ev):
        d = ev.angleDelta()
        dy = d.y() if d.y() else d.x()
        if not dy:
            return
        if (dy > 0) != (self._wheel_acc > 0) and self._wheel_acc:
            self._wheel_acc = 0                  # 换了方向：丢掉另一方向没攒够的量
        self._wheel_acc += dy
        steps = int(self._wheel_acc / 120)       # 鼠标滚轮一格 = 120
        if steps:
            self._wheel_acc -= steps * 120
            for _ in range(min(abs(steps), 10)):
                self.zoom(1 if steps > 0 else -1)

    def _sync_zoom(self):
        """页面发来点击命令时：确认 Qt 记住的比例与眼前的一致（兜底：万一有缩放绕过了 zoom()）"""
        if self.web is None or not self._ready:
            return
        z = self._cur_zoom()
        if abs(z - self._zoom) > 0.001:
            self._zoom = round(z, 2)
        self.web.setZoomFactor(self._zoom)       # 同时刷新 Qt 内部的默认比例，之后换页 / 拦下导航都按它恢复

    def _cur_zoom(self):
        """页面当前实际的缩放比例。Ctrl+滚轮由 Chromium 自己缩放、不经过 zoom()，只能从页面读回来"""
        try:
            z = float(self.web.zoomFactor())
        except Exception:  # noqa
            return self._zoom
        return z if ZOOM_MIN - 0.01 <= z <= ZOOM_MAX + 0.01 else self._zoom

    def _load(self, path, anchor, js):
        if self._ready:                 # 换页前记下当前比例（含 Ctrl+滚轮的缩放），加载完成后照此恢复
            self._zoom = self._cur_zoom()
        self._ready = False
        self.page.settings().setAttribute(QWebEngineSettings.WebAttribute.JavascriptEnabled, bool(js))
        url = QUrl.fromLocalFile(path)
        if anchor:
            url.setFragment(anchor)
        self.web.load(url)

    def scroll_to(self, k, mode=1, mark=False):
        """把合并预览中的第 k 块显示在中央。mode：0 立即 / 1 平滑 / 2 只高亮不滚动"""
        if self.kind != "merged" or k is None:
            return
        if self.web is not None:
            if not self._ready:
                self._pending = (int(k), bool(mark))
                return
            self._run_go(k, mode, mark)
        else:
            self._tb_focus(int(k), mode, mark)

    def _run_go(self, k, mode, mark):
        self.page.runJavaScript(f"window.h2eGo && window.h2eGo({int(k)}, {int(mode)}, {'true' if mark else 'false'});")

    def replace_region(self, inner, dirty, k, mark):
        """只替换合并预览中编辑区对应的那一段（校对编辑实时预览），不重新加载页面、不跳动"""
        if self.web is None or self.kind != "merged" or not self._ready:
            return False
        self.page.runJavaScript(
            f"window.h2eDraft && window.h2eDraft({json.dumps(inner)}, {'true' if dirty else 'false'}, "
            f"{int(k) if k is not None else 'null'}, {'true' if mark else 'false'});")
        return True

    def _tb_set(self, html_text, base_dir, anchor, center=False):
        if base_dir:
            self.tb.setSearchPaths([base_dir])
            self.tb.document().setBaseUrl(QUrl.fromLocalFile(base_dir + os.sep))
        self.tb.setExtraSelections([])
        self.tb.setHtml(html_text)
        self._tb_idx = None
        self._tb_keys = []
        self._tb_plain = ""
        self._tb_gen += 1
        if anchor:
            QTimer.singleShot(0, lambda: self._tb_center(anchor) if center else self.tb.scrollToAnchor(anchor))

    def _tb_center(self, anchor):
        tb = self.tb
        tb.scrollToAnchor(anchor)
        bar = tb.verticalScrollBar()
        if bar.value() < bar.maximum():      # 锚点已在顶端 → 往回滚半屏，让它位于中央
            bar.setValue(max(0, bar.value() - tb.viewport().height() // 2 + 24))

    def zoom(self, step):
        if self.web is not None:
            self._zoom = round(max(ZOOM_MIN, min(ZOOM_MAX, self._zoom + 0.1 * step)), 2)
            self.web.setZoomFactor(self._zoom)
        elif step > 0:
            self.tb.zoomIn(1)
        else:
            self.tb.zoomOut(1)


class Fold(QWidget):
    """可折叠分组（扁平，无边框）"""

    def __init__(self, title, expanded=True):
        super().__init__()
        lay = QVBoxLayout(self)
        lay.setContentsMargins(0, 0, 0, 0)
        lay.setSpacing(4)
        self.btn = QToolButton()
        self.btn.setObjectName("Fold")
        self.btn.setText(title)
        self.btn.setCheckable(True)
        self.btn.setChecked(expanded)
        self.btn.setToolButtonStyle(Qt.ToolButtonStyle.ToolButtonTextBesideIcon)
        self.btn.setSizePolicy(QSizePolicy.Policy.Expanding, QSizePolicy.Policy.Fixed)
        self.body = QWidget()
        self.body_lay = QVBoxLayout(self.body)
        self.body_lay.setContentsMargins(16, 0, 0, 6)
        self.body_lay.setSpacing(6)
        self.btn.toggled.connect(self._toggle)
        lay.addWidget(self.btn)
        lay.addWidget(self.body)
        self._toggle(expanded)

    def _toggle(self, on):
        self.body.setVisible(on)
        self.btn.setArrowType(Qt.ArrowType.DownArrow if on else Qt.ArrowType.RightArrow)

    def add(self, w):
        self.body_lay.addWidget(w)
        return w

    def add_layout(self, layout):
        self.body_lay.addLayout(layout)


# ============================================================================ 主窗口
class MainWindow(QMainWindow):
    def __init__(self):
        super().__init__()
        self.setWindowTitle(APP_TITLE)
        self.resize(1420, 900)
        self.setAcceptDrops(True)
        self.settings = QSettings("html2epub", "HTML2EPUB")

        self.book_uuid = str(uuid.uuid4())
        self.cover = None            # dict(data, ext, mime, width, height, source)
        self.cover_style = 0
        self.cover_cleared = False
        self.first_image = None
        self.meta_titles, self.meta_authors = [], []
        self.title_edited = self.author_edited = self.output_edited = False
        self.scan_sig = None
        self._running_sig = None
        self.scan_worker = None
        self.build_worker = None
        self.scan_pending = False
        self.pending_toc = {}
        self.toc_locked = False          # 沿用原书 EPUB 目录：目录不可编辑
        self._locked_stash = {}          # 锁定前目录里的编辑（取消「沿用原书目录」后恢复）
        self.toc_ignored = {}            # 在目录里手动删掉的条目 {key: {anchor, orig}}：重新扫描时不再识别回来
        self._pv_gen, self._running_gen = {}, {}
        self._recon_sig = None
        self._recon_stats = {}
        self._toc_edit_widgets = []
        self.project_path = None
        self.last_output = None
        self._preview_file = None
        self._loading = False
        self._warn_count = 0
        self._scan_t0 = self._build_t0 = self._pv_t0 = 0.0
        self._exporting = False
        self.last_export = None

        # 预览校对
        self.pv_tmp = tempfile.mkdtemp(prefix="h2e_")
        self.preview_worker = None
        self.preview_pending = False
        self._running_pv_sig = None
        self.pv = None                  # core.PreviewData（未套用手动修改）
        self.pv_items = []              # 套用手动修改后的序列
        self.pv_report = {}
        self.pv_sig = None
        self.seams = []
        self.id_index = {}
        self.patches = []               # 旧版工程里的手动修改：打开时一次性写进工作稿，之后清空
        self.rules = []                 # 全书替换规则：添加时直接写进工作稿（op = 对应的修改记录，可停用 / 撤销）
        # 工作稿：导入后的正文（self.pv.items）。校对、目录、规则、体检、分页都直接改它，生成时直接用它
        self.history = []               # 修改记录：工作稿上的每次改动 dict(id, label, kind, time, chain=[doc_diff…], toc)
        self.doc_dirty = False          # 工作稿里有软件内做的正文修改 → 此后不再自动按原文件重新生成
        self._doc_sig = None            # 生成工作稿时的文件列表 + 正文处理选项（见 BODY_FIELDS）
        self._toc_applied = {}          # 各目录项上次写进工作稿时的状态 {key: toc_tree_vals}
        self._running_toc = []
        self._running_body_sig = None
        self.rule_counts = {}
        self.find_hl = None             # 预览中高亮的查找结果
        self.checked_seams = set()      # 已检查的接缝（以接缝后文件的路径记录）
        self.nav_mode = "seam"
        self._prev_nav = "seam"
        self.view_mode = "merged"
        self.pv_target = None
        self.pv_before = self.pv_after = PV_WINDOW
        self.src_offset = 0
        self.edit_region = None
        self.edit_mode = "text"
        self.edit_dirty = False
        self._loading_editor = False
        self.epub = None
        self.epub_pos = 0
        self._epub_n = 0
        self._groups = []
        self.issues = []                # 体检：乱码 / 错误字符串
        self.repeats = []               # 体检：反复出现的页眉 / 页脚
        self.ignored_issues = set()     # 已忽略的问题段落（段落指纹）
        self.ignored_repeats = set()    # 已忽略的重复内容（比对键）
        self.health_stale = True
        self._bad_k, self._rep_k = set(), set()
        self._rep_pos = 0
        self._synced_k = None           # 预览中当前对准（居中 / 高亮）的块
        self._pv_range = (0, 0)         # 当前预览页包含的块范围 [lo, hi)
        self._pv_region_rng = None      # 当前预览页里编辑区所在的范围（实时预览只替换这一段）
        self._cat_cache = None          # 段落分类缓存（工作稿换了就重算）
        self._cat_key = ""              # 「分类」导航当前选的分类
        self._editor_ph = ""

        self.scan_timer = self._timer(600, self._auto_scan)
        self.toc_sync_timer = self._timer(0, self._toc_to_doc)          # 目录里的改动 → 立刻写进工作稿
        self.doc_timer = self._timer(700, self._auto_rebuild_doc)       # 工作稿还没改过时：正文处理选项变了 → 重新生成
        self.files_timer = self._timer(60, self.on_files_changed)
        self.count_timer = self._timer(40, self.update_toc_count)
        self.cover_timer = self._timer(400, self.regen_cover)
        self.sync_timer = self._timer(90, self._sync_preview_to_cursor)   # 编辑区光标 → 预览位置联动
        self.draft_timer = self._timer(350, self._update_draft_preview)   # 编辑区内容 → 预览实时显示
        self.health_timer = self._timer(400, lambda: self.run_health(quiet=True))

        self._build_ui()
        self._connect()
        self._restore_settings()
        self.on_files_changed()
        self.msg("把 HTML 文件或文件夹拖进窗口即可开始；书名、作者和目录会自动识别。", "info")
        self.autosave_timer = QTimer(self)
        self.autosave_timer.setInterval(180_000)
        self.autosave_timer.timeout.connect(self.autosave)
        self.autosave_timer.start()
        QTimer.singleShot(0, self.offer_restore)

    def _timer(self, ms, slot):
        t = QTimer(self)
        t.setSingleShot(True)
        t.setInterval(ms)
        t.timeout.connect(slot)
        return t

    # ------------------------------------------------------------------ 界面搭建
    def _build_ui(self):
        root = QWidget()
        root.setObjectName("Root")
        self.setCentralWidget(root)
        v = QVBoxLayout(root)
        v.setContentsMargins(12, 10, 12, 10)
        v.setSpacing(8)

        top = FlowLayout()
        top.setSpacing(8)
        logo = QLabel("📚 HTML → EPUB")
        logo.setObjectName("Logo")
        top.addWidget(logo)
        top.addSpacing(10)
        self.page_group = QButtonGroup(self)
        self.page_group.setExclusive(True)
        self.btn_page = []
        for k, text, tip in ((0, "① 整理", "文件、书籍信息、处理选项、目录（Ctrl+1）"),
                             (1, "② 预览校对", "查看合并效果、逐个检查接缝、手动修改、预览 EPUB（Ctrl+2）")):
            b = QPushButton(text)
            b.setObjectName("Page")
            b.setCheckable(True)
            b.setToolTip(tip)
            b.clicked.connect(lambda *_, i=k: self.set_page(i))
            self.page_group.addButton(b)
            self.btn_page.append(b)
            top.addWidget(b)
        self.btn_page[0].setChecked(True)
        top.addSpacing(8)
        top.addWidget(elide_hint("多个 HTML 无缝拼接成一本书 · 自动提取书名/作者 · 目录确认 · 接缝校对"))
        top.addStretch(1)
        self.chk_auto = QCheckBox("自动扫描")
        self.chk_auto.setChecked(True)
        self.chk_auto.setToolTip("文件或识别设置变化后自动重新扫描目录")
        top.addWidget(self.chk_auto)
        top.addWidget(make_btn("新建", "清空当前工程（保留处理选项）", self.new_project))
        top.addWidget(make_btn("打开工程…", "打开保存的 .h2e.json 工程（也可直接拖入窗口）", self.open_project_dialog))
        top.addWidget(make_btn("保存工程…", "保存文件列表、书籍信息、封面、选项与目录编辑结果（Ctrl+S）",
                               self.save_project_dialog))
        v.addLayout(top)

        self.split = QSplitter(Qt.Orientation.Horizontal)
        self.split.setChildrenCollapsible(False)
        self.split.setHandleWidth(8)
        self.split.addWidget(self._build_files_panel())
        self.split.addWidget(self._build_middle_panel())
        self.split.addWidget(self._build_toc_panel())
        self.split.setStretchFactor(0, 3)
        self.split.setStretchFactor(1, 3)
        self.split.setStretchFactor(2, 5)
        self.split.setSizes([330, 410, 660])
        self.stack = QStackedWidget()
        self.stack.addWidget(self._page_scroll(self.split))
        self.stack.addWidget(self._page_scroll(self._build_preview_page()))
        v.addWidget(self.stack, 1)
        v.addWidget(self._build_bottom())

    def _page_scroll(self, w):
        """整页放进滚动区：窗口比各面板的最小尺寸还小时出现滚动条，而不是把控件挤压到重叠"""
        sa = QScrollArea()
        sa.setWidgetResizable(True)
        sa.setFrameShape(QFrame.Shape.NoFrame)
        sa.viewport().setObjectName("PageVP")
        sa.setWidget(w)
        return sa

    def _build_files_panel(self):
        card, lay, head, self.lbl_files = make_card("① 源文件")
        card.setMinimumWidth(200)
        self.file_list = FileList()
        self.file_list.setToolTip("拖动调整顺序 · 双击用浏览器打开 · Delete 移除")
        lay.addWidget(self.file_list, 1)

        r1 = FlowLayout()
        r1.setSpacing(6)
        r1.addWidget(make_btn("＋ 文件…", "添加 HTML / JSON 文件（Ctrl+O）", self.add_files_dialog))
        r1.addWidget(make_btn("＋ 文件夹…", "添加文件夹内所有 HTML（含子文件夹，Ctrl+Shift+O）；文件夹里没有 HTML 时添加其中的 JSON",
                              self.add_folder_dialog))
        r1.addStretch(1)
        r1.addWidget(make_btn("移除", "移除选中的文件（Delete）", self.remove_selected))
        r1.addWidget(make_btn("清空", "清空列表", self.clear_files))
        lay.addLayout(r1)

        r2 = FlowLayout()
        r2.setSpacing(6)
        r2.addWidget(make_btn("↑", "上移选中项", lambda *_: self.move_selected(-1)))
        r2.addWidget(make_btn("↓", "下移选中项", lambda *_: self.move_selected(1)))
        r2.addWidget(make_btn("按数字排序", "按文件名中的数字排序（第2章 在 第10章 之前；支持全角数字和“第十二章”等中文数字）",
                              self.sort_files))
        r2.addWidget(make_btn("倒序", "反转顺序", self.reverse_files))
        r2.addStretch(1)
        self.chk_autosort = QCheckBox("导入后自动排序")
        self.chk_autosort.setChecked(True)
        self.chk_autosort.setToolTip("添加文件后自动按文件名中的数字排序。\n"
                                     "若列表顺序已手动调整过，新文件按数字排序后追加到末尾，不打乱已有顺序。")
        r2.addWidget(self.chk_autosort)
        lay.addLayout(r2)
        lay.addWidget(hint_label("拖入 HTML / JSON 文件或文件夹即可添加（自动按数字排序）。各文件按列表顺序直接拼接成连续正文（不是一个文件一章）。"
                                 "JSON 支持常见的章节列表 / 分卷结构和本程序导出的 JSON。"))
        return card

    def _build_middle_panel(self):
        scroll = QScrollArea()
        scroll.setWidgetResizable(True)
        scroll.setFrameShape(QFrame.Shape.NoFrame)
        scroll.setHorizontalScrollBarPolicy(Qt.ScrollBarPolicy.ScrollBarAsNeeded)
        scroll.setMinimumWidth(260)
        inner = QWidget()
        inner.setObjectName("MidInner")
        col = QVBoxLayout(inner)
        col.setContentsMargins(0, 0, 4, 0)
        col.setSpacing(8)

        # ---- 书籍信息
        card, lay, head, _ = make_card("② 书籍信息")
        head.addWidget(make_btn("↻ 重新提取", "丢弃手动修改，按扫描结果重新填入书名和作者", self.reextract_meta))
        form = make_form()
        form.setLabelAlignment(Qt.AlignmentFlag.AlignRight | Qt.AlignmentFlag.AlignVCenter)
        form.setHorizontalSpacing(8)
        form.setVerticalSpacing(6)
        self.cb_title = self._editable_combo("书名（自动提取，下拉可选其它候选）")
        self.cb_author = self._editable_combo("作者")
        self.cb_lang = QComboBox()
        self.cb_lang.setEditable(True)
        self.cb_lang.addItems(["zh-CN", "zh-TW", "zh-HK", "en", "ja", "ko"])
        self.ed_publisher = QLineEdit()
        self.ed_publisher.setPlaceholderText("可选")
        self.ed_tags = QLineEdit()
        self.ed_tags.setPlaceholderText("可选，多个用逗号分隔")
        self.ed_desc = QPlainTextEdit()
        self.ed_desc.setPlaceholderText("简介（可选）")
        self.ed_desc.setFixedHeight(64)
        form.addRow("书名", self.cb_title)
        form.addRow("作者", self.cb_author)
        form.addRow("语言", self.cb_lang)
        form.addRow("出版者", self.ed_publisher)
        form.addRow("标签", self.ed_tags)
        form.addRow("简介", self.ed_desc)
        lay.addLayout(form)

        crow = FlowLayout(spacing=10)
        self.cover_view = CoverView()
        crow.addWidget(self.cover_view)
        cbox = QVBoxLayout()
        cbox.setSpacing(6)
        lbc = QLabel("封面")
        lbc.setObjectName("CardTitle")
        cbox.addWidget(lbc)
        self.btn_cover_file = make_btn("选择图片…", "选择本地图片作为封面（也可拖入）", self.choose_cover)
        self.btn_cover_html = make_btn("使用正文首图", "使用 HTML 中第一张本地图片", self.cover_from_html)
        self.btn_cover_html.setEnabled(False)
        self.btn_cover_text = make_btn("生成文字封面", "根据书名/作者生成封面；再次点击切换配色", self.cover_generate)
        self.btn_cover_clear = make_btn("清除封面", "不使用封面", self.cover_clear)
        for b in (self.btn_cover_file, self.btn_cover_html, self.btn_cover_text, self.btn_cover_clear):
            cbox.addWidget(b)
        self.lbl_cover_info = hint_label("未设置（扫描后会自动生成文字封面）")
        cbox.addWidget(self.lbl_cover_info)
        cbox.addStretch(1)
        crow.addLayout(cbox, 1)
        lay.addLayout(crow)
        col.addWidget(card)

        # ---- 处理选项
        card2, lay2, head2, _ = make_card("③ 处理选项")
        head2.addWidget(make_btn("恢复默认", "把所有处理选项恢复为默认值", self.reset_options))

        f1 = Fold("正文提取与清理", True)
        g1 = make_form()
        g1.setLabelAlignment(Qt.AlignmentFlag.AlignRight | Qt.AlignmentFlag.AlignVCenter)
        g1.setHorizontalSpacing(8)
        g1.setVerticalSpacing(6)
        self.cb_enc = QComboBox()
        self.cb_enc.setEditable(True)
        self.cb_enc.addItems(["自动", "utf-8", "gb18030", "big5", "shift_jis", "euc-kr", "utf-16"])
        self.cb_enc.setToolTip("自动：按 BOM / meta 声明 / UTF-8 / GB18030 / Big5 依次尝试")
        self.ed_csel = QLineEdit()
        self.ed_csel.setPlaceholderText("CSS 选择器，如 #content；留空=整个页面")
        self.ed_csel.setToolTip("只提取每个页面中匹配该选择器的部分（例如小说站的正文 div）")
        self.ed_rsel = QLineEdit()
        self.ed_rsel.setPlaceholderText("如 .ad, .footer, #comments, nav")
        self.ed_rsel.setToolTip("这些元素会被整体删除")
        self.ed_rtext = QLineEdit()
        self.ed_rtext.setPlaceholderText("正则，如 本章未完|请点击下一页|手机阅读")
        self.ed_rtext.setToolTip("文字匹配该正则的短段落（≤300 字）会被删除")
        g1.addRow("编码", self.cb_enc)
        g1.addRow("正文选择器", self.ed_csel)
        g1.addRow("移除元素", self.ed_rsel)
        g1.addRow("删除段落", self.ed_rtext)
        self.cb_notes = QComboBox()
        for data, text in NOTES_MODES:
            self.cb_notes.addItem(text, data)
        self.cb_notes.setToolTip("不需要注释时选择：\n"
                                 "· 删除角标：去掉正文里的 [1]、①、上标数字、指向注释的链接，注释内容保留\n"
                                 "· 删除角标和注释内容：再删去脚注 / 尾注区、「[1] …」「注：…」开头的注释段和「注释」小标题")
        g1.addRow("注释", self.cb_notes)
        self.cb_chinese = QComboBox()
        for data, text in getattr(core, "CHINESE_MODES", (("none", "不转换"),)):
            self.cb_chinese.addItem(text, data)
        self.cb_chinese.setToolTip("把正文、目录、书名、作者、图片说明在繁体和简体之间转换（链接、图片路径、样式不动）\n"
                                   "· 「台湾繁体 → 大陆简体」会同时换掉常用词（滑鼠→鼠标、軟體→软件）\n"
                                   "· 选好后书籍语言会自动改成对应的 zh-CN / zh-TW\n"
                                   "需要 opencc-python-reimplemented（setup_env.bat 会自动安装）")
        g1.addRow("繁简转换", self.cb_chinese)
        f1.add_layout(g1)
        self.chk_navlinks = f1.add(QCheckBox("清理翻页链接（上一页 / 下一页 / 返回目录…）"))
        self.chk_br = f1.add(QCheckBox("<br> 分隔的文字转为段落"))
        self.chk_strip = f1.add(QCheckBox("去除段首空格（配合首行缩进）"))
        self.chk_srccss = f1.add(QCheckBox("保留源网页的粗体 / 斜体 / 下划线 / 居中"))
        self.chk_srccss.setToolTip("读取网页的 <style>、本地 CSS 文件和 style 属性，把这些格式转换为正文标记，避免生成后丢失")
        self.chk_dropdup = f1.add(QCheckBox("从正文删除未勾选的重复标题"))
        self.chk_dropdup.setToolTip("如分页续篇「第一章（2/3）」、每页都有的站名；只删除目录中未勾选且带“重复”备注的项")
        self.chk_sync = f1.add(QCheckBox("目录改名同步到正文标题"))
        self.chk_join = f1.add(QCheckBox("合并跨文件断开的段落"))
        self.chk_join.setToolTip("上一个文件最后一段没有以句末标点结尾时，与下一个文件第一段接成一段")
        self.chk_sep = f1.add(QCheckBox("文件之间插入分隔线"))
        self.chk_cjkp = f1.add(QCheckBox("PDF 识别稿：中文半角标点转全角"))
        self.chk_cjkp.setToolTip("只对 MinerU 等 PDF 识别生成的 JSON 生效：中文语境里的 , ? : ; ! ( ) 改为全角；数字、英文、网址不动")
        self.chk_front = f1.add(QCheckBox("PDF 识别稿：整理书名页和版权页"))
        self.chk_front.setToolTip("书名加粗放大、单独一页，不进目录；原书名、作者、译者依次排在书名下面，出版社放在最后；\n"
                                  "版权页（ISBN、CIP、定价、印次等）用小字、左对齐；推荐语、献词各自另起一页；目录页放在这些页后面")
        self.chk_fonts = f1.add(QCheckBox("保留 JSON 里的字体（字号 / 粗体 / 斜体 / 字体名）"))
        self.chk_fonts.setToolTip("JSON 带字体信息时（PyMuPDF、pdfplumber、Docling 等导出），按全书正文字号换算成相对大小，\n"
                                  "保留粗体、斜体、下划线和楷体 / 仿宋 / 黑体等字体；明显比正文大的短行识别为标题")
        gp = make_form()
        gp.setLabelAlignment(Qt.AlignmentFlag.AlignRight | Qt.AlignmentFlag.AlignVCenter)
        self.cb_pseudo = QComboBox()
        for data, text in PSEUDO_MODES:
            self.cb_pseudo.addItem(text, data)
        self.cb_pseudo.setToolTip("被识别成标题、但在目录里没有勾选的段落怎么显示：\n"
                                  "· 按正文字体：和普通段落一样\n"
                                  "· 保留标题样式：按原来的标题级别用不同字号加粗居中，但不进目录\n"
                                  "· 引文 / 重点文字：楷体、左右缩进（诗行保持分行）\n"
                                  "目录里勾选的标题不受影响；和书名相同的那一行始终按书名样式显示")
        gp.addRow("未进目录的标题", self.cb_pseudo)
        f1.add_layout(gp)
        lay2.addWidget(f1)

        f2 = Fold("目录识别", True)
        hrow = FlowLayout(spacing=6)
        hrow.addWidget(QLabel("标题标签"))
        self.chk_h = []
        for k in range(1, 7):
            cb = QCheckBox(f"H{k}")
            self.chk_h.append(cb)
            hrow.addWidget(cb)
        hrow.addStretch(1)
        f2.add_layout(hrow)
        rrow = FlowLayout()
        self.chk_regex = QCheckBox("用正则识别章节标题段落")
        rrow.addWidget(self.chk_regex)
        rrow.addStretch(1)
        rrow.addWidget(make_btn("默认正则", "恢复内置的章节正则", self.reset_regex))
        f2.add_layout(rrow)
        self.ed_regex = QLineEdit()
        mono = QFont("Consolas")
        mono.setStyleHint(QFont.StyleHint.Monospace)
        self.ed_regex.setFont(mono)
        self.ed_regex.setToolTip("匹配段落文字（忽略大小写），默认识别：第X章/节/回/卷、序章、楔子、番外、Chapter 等")
        f2.add(self.ed_regex)
        mrow = FlowLayout()
        mrow.addWidget(QLabel("段落最长"))
        self.sp_maxlen = QSpinBox()
        self.sp_maxlen.setRange(5, 200)
        self.sp_maxlen.setSuffix(" 字")
        mrow.addWidget(self.sp_maxlen)
        mrow.addWidget(hint_label("超过此长度的段落不视为标题"))
        mrow.addStretch(1)
        f2.add_layout(mrow)
        self.chk_promote = f2.add(QCheckBox("匹配到的段落转为标题样式（章 h2 / 卷 h1）"))
        self.chk_suggest = f2.add(QCheckBox("识别疑似标题（加粗 / 居中的短行、编号行），默认不勾选，供确认"))
        self.chk_suggest.setToolTip("这些条目在目录中备注「疑似标题」，不会自动进目录；「💡 智能建议」会把成批出现的同类编号推荐给你")
        self.chk_keeptoc = f2.add(QCheckBox("导入 EPUB 时沿用原书目录（不另外识别标题，目录不可编辑）"))
        self.chk_keeptoc.setToolTip("只想改 EPUB 的正文、不想动目录时勾选：\n"
                                    "· 目录完全照原书自带的目录（nav / toc.ncx），不按标签 / 章节正则 / 疑似标题另外识别\n"
                                    "· 正文里的标题标签也不改动\n"
                                    "· 目录不能勾选、改名、调级别；在「预览校对」里改了正文（包括标题文字），目录也保持原样\n"
                                    "只对带目录的 EPUB 起作用；导入的是 HTML / JSON 或没有目录的 EPUB 时照常识别、可以编辑")
        g2 = make_form()
        g2.setLabelAlignment(Qt.AlignmentFlag.AlignRight | Qt.AlignmentFlag.AlignVCenter)
        g2.setHorizontalSpacing(8)
        g2.setVerticalSpacing(6)
        irow = QHBoxLayout()
        irow.setSpacing(6)
        self.ed_inc = QLineEdit()
        self.ed_inc.setFont(mono)
        self.ed_inc.setPlaceholderText("正则，如 ^\\d+、|^【.+】$")
        self.ed_inc.setToolTip("匹配的短段落一律识别为标题（不受「标题标签」和章节正则限制）。\n"
                               "也可在目录中右键某个条目 →「把同类都识别为标题」自动生成。")
        irow.addWidget(self.ed_inc, 1)
        self.sp_inclv = QSpinBox()
        self.sp_inclv.setRange(1, 6)
        self.sp_inclv.setPrefix("级别 ")
        self.sp_inclv.setToolTip("按上面规则识别出的标题放在第几级目录")
        irow.addWidget(self.sp_inclv)
        g2.addRow("额外识别", irow)
        self.ed_exc = QLineEdit()
        self.ed_exc.setFont(mono)
        self.ed_exc.setPlaceholderText("正则，如 ^本章完|^（未完待续）")
        self.ed_exc.setToolTip("文字匹配的条目一律不作为标题（保持正文）。\n"
                               "也可在目录中右键某个条目 →「排除同类标题」自动生成。")
        g2.addRow("排除", self.ed_exc)
        f2.add_layout(g2)
        lay2.addWidget(f2)

        f3 = Fold("输出与排版", False)
        srow = QHBoxLayout()
        srow.addWidget(QLabel("内部分段"))
        self.cb_split = QComboBox()
        for data, text in SPLIT_MODES:
            self.cb_split.addItem(text, data)
        self.cb_split.setToolTip("只影响 EPUB 内部的文件划分（便于阅读器快速打开），阅读顺序始终连续。\n"
                                 "勾选下面的「每个章节都另起一页」时，每个目录项都会单独成一个文件，"
                                 "这里的「按一级目录」和「按每个目录项」效果相同；\n"
                                 "选「不拆分」时仍是单个文件，章节改用分页样式另起一页")
        srow.addWidget(self.cb_split, 1)
        f3.add_layout(srow)
        self.chk_chapnew = f3.add(QCheckBox("目录中的每个章节都另起一页"))
        self.chk_chapnew.setToolTip("目录里勾选的每一项（卷、章、节）在正文中都从新的一页开始。\n"
                                    "紧挨着的上下级标题（如「第一卷」后面直接是「第一章」）各占一页，"
                                    "「第一卷」那页只有卷名，和纸书的卷首页一样。\n"
                                    "不勾选时只有「内部分段」拆开的地方另起一页（默认只有一级目录）")
        self.chk_indent = f3.add(QCheckBox("段落首行缩进 2 字"))
        frow = QHBoxLayout()
        frow.addWidget(QLabel("正文字体"))
        self.cb_font = QComboBox()
        for key, name, _fam in core.BODY_FONTS:
            self.cb_font.addItem(name, key)
        self.cb_font.setToolTip("全书正文用这种字体（生成 EPUB 时写进样式；阅读器里用户自己选了字体的，以用户选的为准）。\n"
                                "正文里原有的楷体 / 黑体等混杂字体，用右边「一键统一…」清掉")
        frow.addWidget(self.cb_font, 1)
        frow.addWidget(make_btn("一键统一…", "清掉正文里混杂的字体（和字号），全书正文统一成一种字体；可在「修改记录」里撤销",
                                lambda *_: self.unify_font_dialog()))
        f3.add_layout(frow)
        self.chk_font_h = f3.add(QCheckBox("标题也用正文字体"))
        self.chk_font_front = f3.add(QCheckBox("书名页 / 版权页 / 献词也用正文字体"))
        self.chk_tocpage = f3.add(QCheckBox("封面后插入可跳转的目录页"))
        self.chk_tocpage.setToolTip("在封面之后（没有封面时为第一页）放一页目录，点击条目即可跳到对应章节")
        self.chk_embed = f3.add(QCheckBox("嵌入图片"))
        self.chk_remote = f3.add(QCheckBox("下载网络图片（较慢）"))
        self.chk_style = f3.add(QCheckBox("保留原始内联样式（style 属性）"))
        self.ed_css = QPlainTextEdit()
        self.ed_css.setPlaceholderText("附加 CSS（可选），如：\nbody { line-height: 1.9; }")
        self.ed_css.setFixedHeight(70)
        f3.add(self.ed_css)
        lay2.addWidget(f3)

        col.addWidget(card2)
        col.addStretch(1)
        scroll.setWidget(inner)
        return scroll

    def _editable_combo(self, placeholder):
        cb = QComboBox()
        cb.setEditable(True)
        cb.setInsertPolicy(QComboBox.InsertPolicy.NoInsert)
        cb.lineEdit().setPlaceholderText(placeholder)
        cb.setSizePolicy(QSizePolicy.Policy.Expanding, QSizePolicy.Policy.Fixed)
        return cb

    def _build_toc_panel(self):
        card, lay, head, _ = make_card("④ 目录（确认后生成）")
        card.setMinimumWidth(280)
        self.lbl_toc_count = hint_label("")
        self.lbl_toc_count.setWordWrap(False)
        head.addWidget(self.lbl_toc_count)
        self.btn_scan = make_btn("⟳ 重新扫描", "重新识别目录（F5）。\n"
                                 "· 在软件里改过正文后：按工作稿（你改过的内容）重新识别，不读原文件；你的勾选 / 改名 / 级别都保留\n"
                                 "· 还没改过正文时：按原文件识别", self.start_scan)
        head.addWidget(self.btn_scan)
        head.addWidget(make_btn("⟲ 按原文件重置", "丢弃在软件里做的所有正文修改，重新读取原文件生成正文（可选择是否保留目录设置）",
                                self.reset_to_source))
        head.addWidget(make_btn("👁 预览此处", "在「预览校对」页查看当前目录项处的合并效果", self.preview_current_toc))
        self.btn_sug = make_btn("💡 智能建议", "分析目录：哪些不像标题（建议设为正文）、哪些漏选、级别是否统一、章节号是否连续", 
                                lambda *_: self.run_suggest(show=True))
        head.addWidget(self._te(self.btn_sug))

        self.banner = QLabel()
        self.banner.setObjectName("Banner")
        self.banner.setWordWrap(True)
        self.banner.setTextFormat(Qt.TextFormat.RichText)
        self.banner.hide()
        lay.addWidget(self.banner)
        self.lbl_toc_lock = QLabel()
        self.lbl_toc_lock.setObjectName("Banner")
        self.lbl_toc_lock.setWordWrap(True)
        self.lbl_toc_lock.setTextFormat(Qt.TextFormat.RichText)
        self.lbl_toc_lock.setText("🔒 目录沿用原书 EPUB 自带的目录，不能编辑；在「预览校对」里改正文也不会动目录。"
                                  " <a href='unlock'>改为可编辑</a>（取消「③ 处理选项 → 目录识别 → 沿用原书目录」并重新扫描）")
        self.lbl_toc_lock.hide()
        lay.addWidget(self.lbl_toc_lock)

        r1 = FlowLayout(spacing=6)
        self.ed_filter = QLineEdit()
        self.ed_filter.setPlaceholderText("筛选标题…（Ctrl+F）")
        self.ed_filter.setClearButtonEnabled(True)
        r1.addWidget(self.ed_filter, 1)
        self.cb_show = QComboBox()
        self.cb_show.addItems(["显示全部", "仅已勾选", "仅未勾选", "仅有备注", "仅改为正文的", "仅改过格式的"])
        r1.addWidget(self.cb_show)
        r1.addWidget(self._te(make_btn("全选", "勾选当前显示的全部条目", self.check_all)))
        r1.addWidget(self._te(make_btn("全不选", "取消勾选当前显示的全部条目", self.check_none)))
        r1.addWidget(self._te(make_btn("反选", "反选当前显示的条目", self.check_invert)))
        self.cb_level_pick = QComboBox()
        self.cb_level_pick.addItems(["按级别勾选…", "只保留 1 级", "保留 ≤ 2 级", "保留 ≤ 3 级"])
        self.cb_level_pick.setToolTip("对当前显示的条目按级别批量勾选（带“重复”备注的保持原状）")
        r1.addWidget(self._te(self.cb_level_pick))
        lay.addLayout(r1)

        r2 = FlowLayout(spacing=6)
        r2.addWidget(self._te(make_btn("◀ 升级", "选中项级别 -1（Shift+Tab）", lambda *_: self.shift_level(-1))))
        r2.addWidget(self._te(make_btn("降级 ▶", "选中项级别 +1（Tab）", lambda *_: self.shift_level(1))))
        r2.addWidget(self._te(make_btn("恢复原标题", "把选中项的标题恢复为正文原文", self.restore_titles)))
        r2.addSpacing(10)
        self.ed_find = QLineEdit()
        self.ed_find.setPlaceholderText("查找（正则）")
        self.ed_repl = QLineEdit()
        self.ed_repl.setPlaceholderText("替换为（可用 \\1）")
        r2.addWidget(self._te(self.ed_find), 1)
        r2.addWidget(self._te(self.ed_repl), 1)
        r2.addWidget(self._te(make_btn("替换", "批量替换标题：多选时作用于选中项，否则作用于当前显示的全部条目", self.do_replace)))
        lay.addLayout(r2)

        r3 = FlowLayout(spacing=4)
        r3.addWidget(QLabel("设为"))
        for n in (1, 2, 3):
            r3.addWidget(self._te(make_btn(f"H{n}", f"把选中的目录项设为 {n} 级，正文中的标题也改为 <h{n}>（Alt+{n}）。\n"
                                         "原来是 H2 / H3 或正则识别的段落都可以改。", lambda *_, k=n: self.set_heading(k))))
        r3.addWidget(self._te(make_btn("正文", "把选中的条目还原成正文段落（Alt+0）：移出目录，正文中的标题标签改为普通段落 <p>。\n"
                                     "要改回标题，重新勾选或点 H1/H2/H3 即可。", self.set_body)))
        self.btn_fmt = QToolButton()
        self.btn_fmt.setText("格式 ▾")
        self.btn_fmt.setToolTip("给选中条目在正文中的文字设置格式（粗体、斜体、下划线、居中、字号…），再点一次取消。\n"
                                "改回正文的条目也可以设置，例如去掉粗体和居中，变成普通段落的样子。")
        self.btn_fmt.setPopupMode(QToolButton.ToolButtonPopupMode.InstantPopup)
        self.btn_fmt.setMenu(self._fmt_menu(self))
        r3.addWidget(self._te(self.btn_fmt))
        r3.addSpacing(6)
        self.cb_tag_bulk = QComboBox()
        self.cb_tag_bulk.addItems(["按原标签批量设置…", "所有 H2 → H1", "所有 H3 → H1", "所有 H3 → H2",
                                   "H2、H3 全部 → H1", "恢复原标签和级别"])
        self.cb_tag_bulk.setToolTip("对当前显示的目录项，按正文中原来的标签批量改级别和标题标签")
        r3.addWidget(self._te(self.cb_tag_bulk))
        r3.addStretch(1)
        lay.addLayout(r3)

        # ---- 智能建议面板（点「💡 智能建议」后显示）
        self.sug_panel = QFrame()
        self.sug_panel.setObjectName("SugPanel")
        self.sug_panel.setStyleSheet("#SugPanel { background: #fffbeb; border: 1px solid #fcd34d; border-radius: 6px; }")
        sv = QVBoxLayout(self.sug_panel)
        sv.setContentsMargins(8, 6, 8, 6)
        sv.setSpacing(4)
        self.lbl_sug = QLabel()
        self.lbl_sug.setWordWrap(True)
        sv.addWidget(self.lbl_sug)
        sh = FlowLayout(spacing=6)
        sh.addStretch(1)
        self.chk_numrule = QCheckBox("数字规则")
        self.chk_numrule.setChecked(True)
        self.chk_numrule.setToolTip(
            "书中带序号的标题较多（≥3 个且占 20% 以上）时：\n"
            "· 不含任何数字（汉字 / 大写 / 日文 / 阿拉伯 / 全角 / 罗马数字）的已勾选标题 → 建议剔除\n"
            "· 带序号（第N章 / 第N話 / Chapter N / 1、 / 一、 等）但未勾选的 → 建议加入，并给出级别\n"
            "· 含数字但不在序号位置（如「三年后」）→ 可选建议，默认不勾选\n"
            "序章 / 楔子 / 番外 / 后记 / プロローグ 等常见章节名，以及自定义规则识别的条目不会被剔除。\n"
            "作者感言 / 求票 / 请假 / 公告类标题无论是否开启都会建议剔除。")
        self.chk_numrule.toggled.connect(lambda *_: self.run_suggest(show=True))
        sh.addWidget(self.chk_numrule)
        sh.addWidget(make_btn("全选", "勾选全部建议", lambda *_: self._sug_check_all(True)))
        sh.addWidget(make_btn("全不选", "取消勾选全部建议", lambda *_: self._sug_check_all(False)))
        self.btn_sug_apply = make_btn("应用勾选的建议", "按勾选的建议修改目录（可再用「恢复原标签和级别」等撤回）",
                                      self.apply_suggestions, obj="Primary")
        sh.addWidget(self.btn_sug_apply)
        sh.addWidget(make_btn("重新分析", "按当前目录重新给出建议", lambda *_: self.run_suggest(show=True)))
        sh.addWidget(make_btn("✕", "关闭建议面板", lambda *_: self.sug_panel.hide()))
        sv.addLayout(sh)
        self.sug_tree = QTreeWidget()
        self.sug_tree.setColumnCount(3)
        self.sug_tree.setHeaderLabels(["建议", "标题", "原因"])
        self.sug_tree.setRootIsDecorated(False)
        self.sug_tree.setUniformRowHeights(True)
        self.sug_tree.setAllColumnsShowFocus(True)
        self.sug_tree.setMinimumHeight(120)
        self.sug_tree.setContextMenuPolicy(Qt.ContextMenuPolicy.CustomContextMenu)
        sgh = self.sug_tree.header()
        sgh.setStretchLastSection(True)
        self.sug_tree.setColumnWidth(0, 110)
        self.sug_tree.setColumnWidth(1, 220)
        sv.addWidget(self.sug_tree, 1)
        sv.addWidget(hint_label("单击建议可在目录中定位该条目，双击直接应用。标「可选」的把握不大，默认不勾选；"
                                "「提示」类只是提醒（如章节号缺失），不会修改目录。"))
        self.sug_panel.hide()
        self.suggestions = []

        self.tree = TocTree()
        self.preview = QTextBrowser()
        self.preview.setOpenLinks(False)
        self.preview.setPlaceholderText("选中目录项可在此预览标题后的正文内容")
        self.toc_vsplit = QSplitter(Qt.Orientation.Vertical)
        self.toc_vsplit.setChildrenCollapsible(False)
        self.toc_vsplit.addWidget(self.sug_panel)
        self.toc_vsplit.addWidget(self.tree)
        self.toc_vsplit.addWidget(self.preview)
        self.toc_vsplit.setStretchFactor(0, 2)
        self.toc_vsplit.setStretchFactor(1, 4)
        self.toc_vsplit.setStretchFactor(2, 1)
        self.toc_vsplit.setSizes([200, 540, 150])
        lay.addWidget(self.toc_vsplit, 1)
        lay.addWidget(hint_label("目录里的改动立刻写进正文（工作稿），预览校对里改的标题也会立刻反映到这里 · "
                                 "双击 / F2 改名 · 空格 勾选 · Delete 取消勾选 · Ctrl+Delete 从目录删除 · Tab / Shift+Tab 调整层级 · "
                                 "Alt+1/2/3 设为 H1/H2/H3 · Alt+0 改回正文 · 右键：跳转预览此处、删除、格式、排除同类、识别同类 · "
                                 "Shift/Ctrl 多选后点复选框可批量勾选"))
        return card

    def _te(self, w):
        """记下目录编辑用的控件（沿用原书目录时整体禁用）"""
        self._toc_edit_widgets.append(w)
        return w

    def _build_bottom(self):
        card = QFrame()
        card.setObjectName("Card")
        v = QVBoxLayout(card)
        v.setContentsMargins(12, 10, 12, 10)
        v.setSpacing(6)
        r = FlowLayout(spacing=8)
        r.addWidget(QLabel("输出文件"))
        self.ed_output = QLineEdit()
        self.ed_output.setPlaceholderText("自动：与第一个 HTML 同目录，以书名命名")
        self.ed_output.setMinimumWidth(220)
        r.addWidget(self.ed_output, 1)
        r.addWidget(make_btn("…", "选择保存位置", self.choose_output))
        self.chk_open_after = QCheckBox("完成后打开所在文件夹")
        r.addWidget(self.chk_open_after)
        self.btn_json = make_btn("导出 JSON…", "把合并、校对后的全书导出为 JSON（书籍信息 + 按目录分章的 HTML 和纯文本），\n"
                                              "与 EPUB 内容一致，也可以再作为源文件导入本程序", self.start_export_json)
        r.addWidget(self.btn_json)
        self.btn_build = make_btn("生成 EPUB", "按当前目录生成（Ctrl+Enter）", self.start_build, obj="Primary")
        r.addWidget(self.btn_build)
        v.addLayout(r)

        r2 = QHBoxLayout()
        r2.setSpacing(8)
        self.msgbar = QLabel()
        self.msgbar.setObjectName("MsgBar")
        self.msgbar.setWordWrap(True)
        self.msgbar.setTextFormat(Qt.TextFormat.RichText)
        self.msgbar.setTextInteractionFlags(Qt.TextInteractionFlag.TextBrowserInteraction)
        self.progress = QProgressBar()
        self.progress.setMinimumWidth(120)
        self.progress.setMaximumWidth(280)
        self.progress.hide()
        self.btn_log = QToolButton()
        self.btn_log.setObjectName("LogBtn")
        self.btn_log.setText("日志")
        self.btn_log.setCheckable(True)
        r2.addWidget(self.msgbar, 1)
        r2.addWidget(self.progress)
        r2.addWidget(self.btn_log)
        v.addLayout(r2)

        self.log_view = QPlainTextEdit()
        self.log_view.setReadOnly(True)
        self.log_view.setMaximumBlockCount(5000)
        self.log_view.setFixedHeight(150)
        self.log_view.hide()
        v.addWidget(self.log_view)
        return card

    # ------------------------------------------------------------------ 预览校对页：搭建
    def _seg_group(self, items, slot, obj="Seg"):
        row = QHBoxLayout()
        row.setSpacing(0)
        grp = QButtonGroup(self)
        grp.setExclusive(True)
        btns = {}
        for key, text, tip in items:
            b = QPushButton(text)
            b.setObjectName(obj)
            b.setCheckable(True)
            if tip:
                b.setToolTip(tip)
            b.clicked.connect(lambda *_, k=key: slot(k))
            grp.addButton(b)
            row.addWidget(b)
            btns[key] = b
        self._groups.append(grp)
        return row, btns

    def _build_preview_page(self):
        page = QSplitter(Qt.Orientation.Horizontal)
        page.setChildrenCollapsible(False)
        page.setHandleWidth(8)

        # ---- 导航
        card, lay, head, _ = make_card("导航")
        card.setMinimumWidth(200)
        row, self.nav_btns = self._seg_group([
            ("seam", "接缝", "按文件拼接处逐个检查"),
            ("chapter", "章节", "按目录跳转"),
            ("file", "文件", "按源文件跳转"),
            ("cat", "分类", "按段落分类筛选：正文 / 标题 / 注释 / 图注 / 页眉 / 页脚 / 页码…，可批量改分类"),
            ("epub", "EPUB", "已生成 EPUB 的目录"),
        ], self.set_nav_mode)
        row.addStretch(1)
        lay.addLayout(row)
        self.cat_bar = QWidget()
        cb_lay = QVBoxLayout(self.cat_bar)
        cb_lay.setContentsMargins(0, 0, 0, 0)
        cb_lay.setSpacing(4)
        self.cb_cat = QComboBox()
        self.cb_cat.setToolTip("选一类段落，下面列出这一类的全部段落；单击跳到预览 / 编辑区")
        self.cb_cat.currentIndexChanged.connect(lambda *_: self._on_cat_pick())
        cb_lay.addWidget(self.cb_cat)
        crow = QHBoxLayout()
        self.chk_cat_only = QCheckBox("预览只显示这一类")
        self.chk_cat_only.setToolTip("预览里只显示选中这一类的段落（中间省略的部分用 ⋯ 标出），方便一口气校对")
        self.chk_cat_only.toggled.connect(lambda *_: self.render_preview())
        crow.addWidget(self.chk_cat_only)
        crow.addStretch(1)
        self.btn_cat_set = make_btn("改为分类 ▾", "把列表里选中的段落（Ctrl / Shift 可多选）改成另一类")
        self.btn_cat_set.setMenu(self._cat_menu(None, lambda key: self.set_category_selected(key)))
        crow.addWidget(self.btn_cat_set)
        cb_lay.addLayout(crow)
        self.cat_bar.hide()
        lay.addWidget(self.cat_bar)
        self.chk_only_issue = QCheckBox("只看待查的可疑接缝")
        lay.addWidget(self.chk_only_issue)
        self.lbl_issue = hint_label("")
        lay.addWidget(self.lbl_issue)
        self.nav_list = QListWidget()
        self.nav_list.setWordWrap(True)
        lay.addWidget(self.nav_list, 1)
        r3 = FlowLayout(spacing=6)
        r3.addWidget(make_btn("◀", "上一处（Alt+↑）", lambda *_: self.nav_step(-1)))
        r3.addWidget(make_btn("▶", "下一处（Alt+↓）", lambda *_: self.nav_step(1)))
        r3.addWidget(make_btn("⚠ 下一个可疑", "跳到下一个待查的可疑接缝（F3；Shift+F3 上一个）",
                              lambda *_: self.next_issue(1)))
        r3.addWidget(make_btn("✓ 已检查", "标记当前接缝为已检查并跳到下一个（Ctrl+M）", self.toggle_checked))
        lay.addLayout(r3)
        lay.addWidget(hint_label("⚠ 可疑 · ✓ 已检查 · ✎ 有手动修改 · 预览里右键段落：设为目录标题 / 移出目录 / "
                                 "改段落分类 / 插入分页"))
        page.addWidget(card)

        # ---- 预览
        vcard, vlay, vhead, self.lbl_view = make_card("预览")
        row, self.view_btns = self._seg_group([
            ("merged", "合并预览", "合并后的正文（含手动修改），接缝处有醒目标记"),
            ("source", "源 HTML", "查看原始网页"),
            ("epub", "EPUB", "查看已生成的 EPUB 文件"),
        ], self.set_view_mode)
        vhead.addLayout(row)
        vhead.addSpacing(6)
        self.chk_marks = QCheckBox("标记")
        self.chk_marks.setChecked(True)
        self.chk_marks.setToolTip("显示接缝条、编辑链接、修改与查找高亮；关闭后为与 EPUB 一致的纯净排版")
        self.chk_marks.toggled.connect(lambda *_: self.render_preview(keep_cursor=True))
        vhead.addWidget(self.chk_marks)
        self.chk_cats = QCheckBox("分类")
        self.chk_cats.setToolTip("在非正文段落前面显示分类小标签（标题、注释、图注、版权页…）；"
                                 "页眉 / 页脚 / 页码始终标出（它们不会输出到 EPUB）")
        self.chk_cats.toggled.connect(lambda *_: self.render_preview(keep_cursor=True))
        vhead.addWidget(self.chk_cats)
        vhead.addWidget(make_btn("－", "缩小（Ctrl+-）", lambda *_: self.viewer.zoom(-1)))
        vhead.addWidget(make_btn("＋", "放大（Ctrl+=）", lambda *_: self.viewer.zoom(1)))
        vhead.addWidget(make_btn("⟳", "刷新预览（F5）：按工作稿重新显示，不读原文件", lambda *_: self.on_f5()))
        vhead.addWidget(make_btn("🔤 统一字体", "一键统一正文字体：清掉正文里混杂的字体（和字号），全书正文用同一种字体",
                                 lambda *_: self.unify_font_dialog()))
        vhead.addWidget(make_btn("⟲ 重置", "按原文件重置：丢弃在软件里做的所有正文修改，重新读取原文件", self.reset_to_source))
        vhead.addWidget(make_btn("浏览器", "在系统浏览器中打开当前预览", self.open_preview_in_browser))
        self.pv_banner = QLabel()
        self.pv_banner.setObjectName("Banner")
        self.pv_banner.setWordWrap(True)
        self.pv_banner.setTextFormat(Qt.TextFormat.RichText)
        self.pv_banner.linkActivated.connect(self.on_msg_link)
        self.pv_banner.hide()
        vlay.addWidget(self.pv_banner)

        self.src_bar = QWidget()
        sb = QHBoxLayout(self.src_bar)
        sb.setContentsMargins(0, 0, 0, 0)
        sb.addWidget(make_btn("◀ 前一个文件", "查看前一个源文件", lambda *_: self.src_step(-1)))
        self.lbl_src = hint_label("")
        sb.addWidget(self.lbl_src, 1)
        sb.addWidget(make_btn("后一个文件 ▶", "查看后一个源文件", lambda *_: self.src_step(1)))
        self.src_bar.hide()
        vlay.addWidget(self.src_bar)

        self.epub_bar = QWidget()
        eb = FlowLayout(self.epub_bar)
        eb.setContentsMargins(0, 0, 0, 0)
        eb.addWidget(make_btn("打开 EPUB…", "预览任意 EPUB 文件（默认显示刚生成的）", self.open_epub_dialog))
        eb.addWidget(make_btn("◀ 上一段", "上一个分段", lambda *_: self.epub_step(-1)))
        eb.addWidget(make_btn("下一段 ▶", "下一个分段", lambda *_: self.epub_step(1)))
        self.lbl_epub = hint_label("")
        eb.addWidget(self.lbl_epub, 1)
        self.epub_bar.hide()
        vlay.addWidget(self.epub_bar)

        self.viewer = PreviewView(self.pv_tmp)
        self.viewer.linkClicked.connect(self.on_pv_link)
        vlay.addWidget(self.viewer, 1)
        vlay.addWidget(hint_label("预览引擎：" + self.viewer.engine
                                  + ("" if HAS_WEBENGINE else "　—— 排版与阅读器略有差别（单击 / 双击段落照常联动编辑区）；"
                                                            "要和阅读器一致的排版，用完整版（打包 exe 时选「完整版」）")))
        page.addWidget(vcard)

        # ---- 右侧：共享查找栏 + 编辑 / 全书查找 / 修改记录
        ecard, elay, ehead, self.lbl_edit = make_card("校对编辑")
        ecard.setMinimumWidth(290)
        self.edit_card = ecard
        ff = make_form()
        ff.setHorizontalSpacing(6)
        ff.setVerticalSpacing(4)
        self.ed_find2 = QLineEdit()
        self.ed_find2.setPlaceholderText("查找（Ctrl+F，回车查找下一个）")
        self.ed_find2.setClearButtonEnabled(True)
        self.ed_repl2 = QLineEdit()
        self.ed_repl2.setPlaceholderText("替换为（留空 = 删除；正则可用 \\1）（Ctrl+H）")
        ff.addRow("查找", self.ed_find2)
        ff.addRow("替换", self.ed_repl2)
        elay.addLayout(ff)
        fo = FlowLayout(spacing=8)
        self.chk_f_regex = QCheckBox("正则")
        self.chk_f_case = QCheckBox("区分大小写")
        self.chk_f_html = QCheckBox("HTML 源码")
        self.chk_f_html.setToolTip("勾选后在 HTML 源码中查找替换（可改标签/排版）；默认只改文字、保留粗体等格式")
        for w in (self.chk_f_regex, self.chk_f_case, self.chk_f_html):
            fo.addWidget(w)
        fo.addStretch(1)
        self.cb_presets = QComboBox()
        self.cb_presets.addItem("常用规则…")
        for name, *_rest in FIND_PRESETS:
            self.cb_presets.addItem(name)
        self.cb_presets.setToolTip("填入常用的查找替换规则（不会立即执行）")
        fo.addWidget(self.cb_presets)
        elay.addLayout(fo)

        self.right_tabs = QTabWidget()
        self.right_tabs.setDocumentMode(True)
        elay.addWidget(self.right_tabs, 1)

        # Tab 1：编辑
        t1 = QWidget()
        l1 = QVBoxLayout(t1)
        l1.setContentsMargins(0, 6, 0, 0)
        l1.setSpacing(6)
        r = FlowLayout(spacing=6)
        row, self.mode_btns = self._seg_group([
            ("text", "文本", "每行一段：# 标题、![](图片)、可含 <b> 等行内标签；以 < 开头的行按 HTML 处理"),
            ("html", "HTML", "直接编辑 HTML（可调整任意排版）"),
        ], self.set_edit_mode)
        r.addLayout(row)
        r.addSpacing(6)
        r.addWidget(QLabel("前后各"))
        self.sp_ctx = QSpinBox()
        self.sp_ctx.setRange(1, 60)
        self.sp_ctx.setValue(4)
        self.sp_ctx.setSuffix(" 段")
        r.addWidget(self.sp_ctx)
        r.addWidget(make_btn("重新载入", "按当前范围重新载入（放弃未应用的修改）", self.reload_region))
        r.addWidget(make_btn("整个文件", "载入当前位置所在源文件的全部内容",
                             lambda *_: self.reload_region(whole=True)))
        r.addStretch(1)
        l1.addLayout(r)
        self.editor = QPlainTextEdit()
        self.editor.setObjectName("Editor")
        self._editor_ph = ("在左侧选择接缝或章节，这里会载入该处前后的段落。\n"
                           f"文本模式：每行一段；# / ## 开头为标题；⟦…⟧ 是接缝位置标记；单独一行「{core.PAGE_BREAK_LINE}」是分页。\n"
                           "光标所在段会在预览中居中高亮；单击预览中的段落，光标跳到这里；双击则载入该处。")
        self.editor.setPlaceholderText(self._editor_ph)
        l1.addWidget(self.editor, 1)
        q = FlowLayout(spacing=3)
        self.quick_btns = []
        for text, tip, op in (("H1", "设为一级标题", "h1"), ("H2", "设为二级标题", "h2"), ("H3", "设为三级标题", "h3"),
                              ("正文", "设为普通段落", "body"), ("粗", "加粗选中文字（无选中时整段加粗）", "bold"),
                              ("斜", "选中文字设为斜体（无选中时整段）", "italic"), ("居中", "整段居中", "center"),
                              ("引用", "设为引用段落", "quote")):
            b = make_btn(text, tip, lambda *_, o=op: self.quick(o))
            q.addWidget(b)
            self.quick_btns.append(b)
        b = make_btn("进目录", "把光标所在的段落加入目录（标题样式不变；普通段落请先点 H1/H2/H3 或在预览里右键）",
                     lambda *_: self.editor_toc(True))
        q.addWidget(b)
        b = make_btn("出目录", "把光标所在的标题移出目录（正文里的样子不变）", lambda *_: self.editor_toc(False))
        q.addWidget(b)
        q.addStretch(1)
        l1.addLayout(q)
        q2 = FlowLayout(spacing=3)
        for text, tip, op in (("合并下段", "把光标所在段与下一段合成一段", "join"),
                              ("合并接缝", "把接缝两侧的段落接成一段（修复断段）", "seam"),
                              ("删除段", "删除光标所在（或选中的）段落", "delete")):
            b = make_btn(text, tip, lambda *_, o=op: self.quick(o))
            q2.addWidget(b)
            self.quick_btns.append(b)
        q2.addWidget(make_btn("✂ 分页", f"在光标所在段的前面插入分页（文本模式是单独一行「{core.PAGE_BREAK_LINE}」）。\n"
                              "生成 EPUB 时从这里另起一页；删掉这一行就取消分页", self.editor_page_break))
        q2.addWidget(make_btn("↶", "撤销（Ctrl+Z）", lambda *_: self.editor.undo()))
        q2.addWidget(make_btn("↷", "重做（Ctrl+Y）", lambda *_: self.editor.redo()))
        q2.addStretch(1)
        q2.addWidget(make_btn("下一个", "在编辑区查找下一个", self.find_in_editor))
        q2.addWidget(make_btn("替换", "替换当前选中的匹配并查找下一个", self.replace_in_editor))
        q2.addWidget(make_btn("全部替换", "在编辑区内全部替换（点「应用修改」后生效）", self.replace_all_in_editor))
        l1.addLayout(q2)
        a = QHBoxLayout()
        self.btn_apply = make_btn("应用修改", "直接写进工作稿（Ctrl+Shift+Enter）：预览、目录立刻跟着变，生成 EPUB 就是这个样子。\n"
                                  "标题改了字 → 目录改名；# 改成 ## → 目录调级别；新加的 # 标题 → 自动进目录；标题改成普通段落 → 移出目录",
                                  self.apply_edit, obj="Primary")
        a.addWidget(self.btn_apply)
        a.addWidget(make_btn("放弃", "放弃未应用的修改", self.reload_region))
        a.addStretch(1)
        l1.addLayout(a)
        self.right_tabs.addTab(t1, "编辑")

        # Tab 2：全书查找
        t2 = QWidget()
        l2 = QVBoxLayout(t2)
        l2.setContentsMargins(0, 6, 0, 0)
        l2.setSpacing(6)
        g = FlowLayout()
        g.addWidget(make_btn("全书查找", "在合并结果中查找全部匹配（回车）", self.find_global))
        g.addWidget(make_btn("全书替换（保存为规则）", "对全书执行替换，并保存为可随时停用的规则", self.add_rule_from_find,
                             obj="Primary"))
        g.addStretch(1)
        l2.addLayout(g)
        self.lbl_find = hint_label("")
        l2.addWidget(self.lbl_find)
        self.find_list = QListWidget()
        self.find_list.setWordWrap(True)
        l2.addWidget(self.find_list, 1)
        l2.addWidget(hint_label("单击结果跳到该处（右侧编辑区同步载入）。全书替换默认只改文字、不破坏粗体等格式；"
                                "规则随工程保存，生成 EPUB 时自动套用，可在「修改记录」中停用或删除。"))
        self.right_tabs.addTab(t2, "全书查找")

        # Tab 3：修改记录
        t3 = QWidget()
        l3 = QVBoxLayout(t3)
        l3.setContentsMargins(0, 6, 0, 0)
        l3.setSpacing(6)
        self.lbl_rules = QLabel("替换规则（0）")
        self.lbl_rules.setObjectName("CardTitle")
        l3.addWidget(self.lbl_rules)
        self.rule_list = QListWidget()
        self.rule_list.setMaximumHeight(170)
        self.rule_list.setToolTip("勾选 = 启用；取消勾选可临时停用")
        l3.addWidget(self.rule_list)
        rr = FlowLayout()
        rr.addWidget(make_btn("载入到查找栏", "把所选规则填回查找栏，便于修改后重新添加", self.rule_to_find))
        rr.addWidget(make_btn("删除规则", "删除所选替换规则", self.delete_rule))
        rr.addStretch(1)
        l3.addLayout(rr)
        self.lbl_patches = QLabel("修改记录（0）")
        self.lbl_patches.setObjectName("CardTitle")
        l3.addWidget(self.lbl_patches)
        self.patch_list = QListWidget()
        l3.addWidget(self.patch_list, 1)
        pr = FlowLayout()
        pr.addWidget(make_btn("定位", "跳到所选修改的位置", self.goto_patch))
        pr.addWidget(make_btn("撤销所选修改", "把工作稿里这一处改回去（目录里跟着变的也一起恢复）；\n"
                              "之后同一位置又改过的，可以选择连同之后的修改一起撤销", self.delete_patch))
        pr.addStretch(1)
        l3.addLayout(pr)
        self.right_tabs.addTab(t3, "修改记录")

        # Tab 4：体检（乱码 / 错误字符串 / 重复页眉页脚）
        t4 = QWidget()
        l4 = QVBoxLayout(t4)
        l4.setContentsMargins(0, 6, 0, 0)
        l4.setSpacing(6)
        hr = FlowLayout()
        hr.addWidget(make_btn("⟳ 重新检查", "重新检查全书的乱码、错误字符串和重复内容", lambda *_: self.run_health()))
        self.lbl_health = hint_label("")
        hr.addWidget(self.lbl_health, 1)
        self.btn_unignore = make_btn("恢复忽略", "把已忽略的问题重新列出来", self.unignore_health)
        hr.addWidget(self.btn_unignore)
        l4.addLayout(hr)
        hsplit = QSplitter(Qt.Orientation.Vertical)
        hsplit.setChildrenCollapsible(False)
        wa = QWidget()
        la = QVBoxLayout(wa)
        la.setContentsMargins(0, 0, 0, 0)
        la.setSpacing(4)
        ra = QHBoxLayout()
        self.lbl_issues = QLabel("乱码与错误字符串")
        self.lbl_issues.setObjectName("CardTitle")
        ra.addWidget(self.lbl_issues)
        ra.addStretch(1)
        self.cb_issue_kind = QComboBox()
        self.cb_issue_kind.addItem("全部类别", "")
        for code, label, _fx in core.ISSUE_TYPES:
            self.cb_issue_kind.addItem(label, code)
        self.cb_issue_kind.setToolTip("只显示某一类问题")
        ra.addWidget(self.cb_issue_kind)
        la.addLayout(ra)
        self.issue_list = QListWidget()
        self.issue_list.setWordWrap(True)
        self.issue_list.setSelectionMode(QAbstractItemView.SelectionMode.ExtendedSelection)
        self.issue_list.setToolTip("单击：在预览和编辑区定位该段（编辑区会选中出问题的文字，可直接修改）\n"
                                   "勾选或多选后可批量删除 / 修复 / 忽略；Delete 删除所选段落")
        la.addWidget(self.issue_list, 1)
        rb = FlowLayout(spacing=4)
        rb.addWidget(make_btn("全选", "勾选列表中显示的全部问题", lambda *_: self._check_list(self.issue_list, True)))
        rb.addWidget(make_btn("全不选", None, lambda *_: self._check_list(self.issue_list, False)))
        rb.addWidget(make_btn("🗑 删除", "删除勾选（无勾选时为选中）的整个段落（记入「修改记录」，可撤销）",
                              self.delete_issues))
        rb.addWidget(make_btn("🔧 修复", "自动修复勾选（无勾选时为选中）段落中能修复的问题：还原乱码、去掉不可见/控制字符、"
                                       "解开残留转义、删除网址（记入「修改记录」，可撤销）", self.fix_issues))
        rb.addWidget(make_btn("忽略", "不再提示这些段落", self.ignore_issues))
        rb.addWidget(make_btn("✎ 去编辑", "切换到「编辑」页修改当前段落（也可双击列表项）", self.edit_current_issue))
        rb.addStretch(1)
        la.addLayout(rb)
        rb2 = FlowLayout()
        rb2.addWidget(make_btn("全书自动修复（保存为规则）", "对全书所有段落自动修复能修复的问题，保存为一条可停用的规则；"
                                                    "以后新增的文件也会自动修复", self.fix_all_rule))
        rb2.addStretch(1)
        la.addLayout(rb2)
        hsplit.addWidget(wa)
        wb = QWidget()
        lb = QVBoxLayout(wb)
        lb.setContentsMargins(0, 0, 0, 0)
        lb.setSpacing(4)
        rc = QHBoxLayout()
        self.lbl_repeats = QLabel("重复出现的内容（疑似页眉 / 页脚）")
        self.lbl_repeats.setObjectName("CardTitle")
        rc.addWidget(self.lbl_repeats)
        rc.addStretch(1)
        rc.addWidget(make_btn("◀", "该组的上一处", lambda *_: self.repeat_step(-1)))
        rc.addWidget(make_btn("▶", "该组的下一处", lambda *_: self.repeat_step(1)))
        lb.addLayout(rc)
        self.repeat_list = QListWidget()
        self.repeat_list.setWordWrap(True)
        self.repeat_list.setToolTip("每行是一组反复出现的相同文字（数字不同的页码视为同一组）。\n"
                                    "默认勾选很像页眉 / 页脚 / 站名的组；单击定位，◀ ▶ 逐处查看")
        lb.addWidget(self.repeat_list, 1)
        rd_ = FlowLayout(spacing=4)
        rd_.addWidget(make_btn("全选", None, lambda *_: self._check_list(self.repeat_list, True)))
        rd_.addWidget(make_btn("全不选", None, lambda *_: self._check_list(self.repeat_list, False)))
        rd_.addWidget(make_btn("🗑 批量删除勾选的组", "删除勾选各组在全书中的所有出现（保存为一条可停用的规则）",
                               self.delete_repeats, obj="Primary"))
        rd_.addWidget(make_btn("忽略", "不再提示勾选（无勾选时为选中）的组", self.ignore_repeats))
        rd_.addStretch(1)
        lb.addLayout(rd_)
        hsplit.addWidget(wb)
        hsplit.setSizes([320, 260])
        l4.addWidget(hsplit, 1)
        l4.addWidget(hint_label("预览中红色左边框 = 有问题的段落，黄色 = 勾选的重复内容。删除和修复都可在「修改记录」中撤销或停用。"))
        self.right_tabs.addTab(t4, "体检")
        self.right_tabs.currentChanged.connect(self._on_right_tab)
        page.addWidget(ecard)
        page.setStretchFactor(0, 2)
        page.setStretchFactor(1, 5)
        page.setStretchFactor(2, 3)
        page.setSizes([300, 660, 460])
        self.pv_split = page

        self.nav_list.currentItemChanged.connect(self.on_nav_changed)
        self.issue_list.currentItemChanged.connect(self.goto_issue)
        self.issue_list.itemDoubleClicked.connect(lambda *_: self.edit_current_issue())
        self.repeat_list.currentItemChanged.connect(self.goto_repeat)
        self.repeat_list.itemChanged.connect(lambda *_: self._update_rep_marks())
        self.cb_issue_kind.currentIndexChanged.connect(lambda *_: self.fill_issue_list())
        self.chk_only_issue.toggled.connect(lambda *_: self.populate_nav())
        self.editor.textChanged.connect(self.on_editor_changed)
        self.editor.cursorPositionChanged.connect(self._on_editor_cursor)
        self.patch_list.itemDoubleClicked.connect(lambda *_: self.goto_patch())
        self.find_list.currentItemChanged.connect(self.goto_find_result)
        self.rule_list.itemChanged.connect(self.on_rule_item_changed)
        self.ed_find2.returnPressed.connect(self.on_find_enter)
        self.ed_repl2.returnPressed.connect(lambda: self.replace_in_editor() if self.right_tabs.currentIndex() == 0 else None)
        self.ed_find2.textChanged.connect(self.on_find_text_changed)
        self.cb_presets.activated.connect(self.fill_preset)
        self.nav_btns["seam"].setChecked(True)
        self.view_btns["merged"].setChecked(True)
        self.mode_btns["text"].setChecked(True)
        return page

    # ------------------------------------------------------------------ 工作稿（导入后在软件里直接修改的正文）
    # 导入后正文就是一份工作稿（self.pv.items）。校对编辑、目录编辑、替换规则、体检、分页都直接改它，预览、目录、生成
    # 都直接用它，所以不会冲突、不会「套用不上」。只有「按原文件重置」才重新读原文件。
    def _body_sig(self):
        d = asdict(self.get_options())
        return json.dumps([self.files(), {k: d.get(k) for k in BODY_FIELDS}], ensure_ascii=False, sort_keys=True,
                          default=str)

    def _doc_locked(self):
        """工作稿里有在软件里做的正文修改：此后一切以工作稿为准，不再按原文件重新生成（除非点「按原文件重置」）"""
        return self.pv is not None and self.doc_dirty

    def _source_stale(self):
        """（工作稿还没改过时）文件或识别设置变了、需要按原文件重新扫描"""
        files = self.files()
        return bool(files) and not self._doc_locked() and self.scan_sig != core.scan_signature(files, self.get_options())

    def _doc_settings_changed(self):
        return self.pv is not None and self._doc_sig is not None and self._doc_sig != self._body_sig()

    def _auto_scan(self):
        """文件 / 选项变化后的自动重新扫描：工作稿里已有修改时不动它（只提示），否则照常按原文件扫描"""
        if self._doc_locked():
            self.update_stale()
            return
        self.start_scan(source=True)

    def _auto_rebuild_doc(self):
        """工作稿还没改过、正文处理选项变了：后台按原文件重新生成（和以前一样）"""
        if self.pv is not None and not self.doc_dirty and self._doc_settings_changed() and not self.is_busy() \
                and not self._source_stale() and self.chk_auto.isChecked():
            self.start_preview(force=True)

    def _entry_anchor(self, e):
        a = self._key_anchor(e.get("key"))
        if a:
            return a
        a = e.get("anchor")
        return str(a) if a else None

    def _entry_at(self, k):
        """锚点落在第 k 块上的目录项（toc_states 里的那一项）"""
        for e in self.toc_states():
            a = self._entry_anchor(e)
            if a and self.id_index.get(a) == k:
                return e
        return None

    def _toc_views(self, items, index, pred=None):
        """目录项在正文里的样子 {锚点: el_view}；pred(位置) 为 True 的才算（None = 全部）"""
        out = {}
        for e in self.toc_states():
            a = self._entry_anchor(e)
            k = index.get(a) if a else None
            if k is None or (pred is not None and not pred(k)):
                continue
            out[a] = core.el_view(items, index, a)
        return out

    def _hist(self, hid):
        return next((h for h in self.history if h.get("id") == hid), None) if hid else None

    def _commit(self, new_items, label, kind="edit", toc=None, pid=None, merge=False, hint=None):
        """把改动写进工作稿，并记入修改记录（可撤销）。toc：[(key, 改前目录状态或 None, 改后目录状态或 None)]"""
        if self.pv is None:
            return None
        segs = core.doc_diff(self.pv.items, new_items)
        if not segs and not toc:
            return None
        last = self.history[-1] if self.history else None
        if merge and last is not None and last.get("kind") == kind and last.get("chain") is not None \
                and time.time() - last.get("t", 0) < 90:
            last["chain"].append(segs)              # 连续的目录调整合并成一条记录（撤销时按顺序倒回去）
            have = {c[0]: i for i, c in enumerate(last["toc"])}
            for key, b, a in toc or []:
                if key in have:
                    last["toc"][have[key]] = (key, last["toc"][have[key]][1], a)
                else:
                    last["toc"].append((key, b, a))
            last["n"] = last.get("n", 1) + 1
            last["label"] = f"目录调整 {last['n']} 次（最近：{label.replace('目录：', '')}）"
            last["t"] = time.time()
            last["time"] = time.strftime("%m-%d %H:%M")
            h = last
        else:
            h = {"id": pid or uuid.uuid4().hex[:10], "label": label, "kind": kind, "time": time.strftime("%m-%d %H:%M"),
                 "t": time.time(), "chain": [segs], "toc": list(toc or []), "n": 1, "hint": hint}
            self.history.append(h)
        self.pv.items = new_items
        if kind != "toc":
            self.doc_dirty = True
        self.recompute_view()
        return h

    def _restore_toc(self, changes):
        """撤销时把目录项恢复到改动前（之后在目录里又改过的不动）"""
        if not changes or self.pv is None:
            return
        entries = self.toc_states()
        pos = {e["key"]: i for i, e in enumerate(entries)}
        vals = core.toc_tree_vals
        readd = []
        for key, before, after in reversed(changes):
            i = pos.get(key)
            cur = entries[i] if i is not None else None
            if cur is not None and after is not None and vals(cur) != vals(after):
                continue                                    # 之后又改过：保留现在的
            if before is None:
                if i is not None:
                    entries[i] = None
            elif cur is None:
                if all(e["key"] != key for e in readd):
                    readd.append(dict(before))              # 被移出目录的：放回正文里对应的位置
            else:
                entries[i] = dict(before)
        entries = [e for e in entries if e is not None]
        for e in readd:
            self.toc_ignored.pop(e["key"], None)
            self._insert_entry_ordered(entries, e)
        entries = core.order_doc_entries(entries, self.pv.items, self._entry_anchor)
        self._apply_toc_entries(entries)
        for key, before, _a in changes:
            if before is not None:
                self._toc_applied[key] = vals(before)
            else:
                self._toc_applied.pop(key, None)

    def _insert_entry_ordered(self, entries, e):
        """把目录项 e 插到 entries 里正文顺序对应的位置（找不到锚点时放在最后）"""
        idx = self.id_index
        a = self._entry_anchor(e)
        k = idx.get(a) if a else None
        if k is None:
            entries.append(e)
            return
        at = len(entries)
        for i, x in enumerate(entries):
            ax = self._entry_anchor(x)
            kx = idx.get(ax) if ax else None
            if kx is not None and kx > k:
                at = i
                break
        entries.insert(at, e)

    def _remove_toc_entries(self, keys, ignore=True):
        """把这些目录项从目录树里删掉。ignore=True：记下来，之后重新扫描不再识别回来。
        返回修改记录用的目录改动 [(key, 删除前的状态, None)]"""
        keys = set(keys)
        old = self.toc_states()
        gone = [e for e in old if e["key"] in keys]
        if not gone:
            return []
        self._apply_toc_entries([e for e in old if e["key"] not in keys])
        for e in gone:
            self._toc_applied.pop(e["key"], None)
            if ignore:
                self.toc_ignored[e["key"]] = {"anchor": self._entry_anchor(e) or "", "orig": str(e.get("orig") or "")}
        return [(e["key"], dict(e), None) for e in gone]

    def _prune_toc(self, why="刷新"):
        """清理目录里对应段落已不在工作稿里的条目（删掉的段落、锚点迁到了别的段落上的、旧版的「校对时已删除」项）。
        记入修改记录（可撤销）。返回移除了几项"""
        if self.pv is None or self.toc_locked:
            return 0
        _kept, gone = core.prune_doc_entries(self.pv_items, self.toc_states(), self._entry_anchor, self.id_index)
        if not gone:
            return 0
        toc = self._remove_toc_entries([e["key"] for e, _w in gone], ignore=False)
        self._commit(self.pv_items, f"{why}：移除 {len(gone)} 个已不在正文里的目录项", "toc", toc=toc)
        return len(gone)

    def _revert_entry(self, h, partial=False):
        """撤销一条修改记录。返回 (是否完全撤销, 说明)"""
        if self.pv is None:
            return False, "还没有工作稿"
        chain = h.get("chain")
        if chain is None:
            return False, "重新打开工程后，之前的修改已经写进工作稿，不能再单独撤销（要回到原文可以「按原文件重置」）"
        items, full = self.pv.items, True
        for segs in reversed(chain):
            new, ok, tot = core.doc_revert(items, segs, partial=partial)
            if ok < tot:
                full = False
                if not partial:
                    return False, "这处修改之后，同一位置又改过"
            items = new
        self.pv.items = items
        if h in self.history:
            self.history.remove(h)
        if h.get("font_before") is not None:          # 统一字体：选项也恢复
            self._set_font_opts(*h["font_before"])
        for r in self.rules:
            if r.get("op") == h.get("id"):
                r["enabled"] = False
                r["op"] = None
        self.recompute_view()
        self._restore_toc(h.get("toc") or [])
        return full, ""

    def _body_change(self, a, b, orig, new, pid, label, kind="edit"):
        """把工作稿 a..b（序列位置）这一段换成 new（块 html 列表），目录跟着正文变。返回修改记录"""
        items, index = self.pv_items, self.id_index
        before = self._toc_views(items, index, lambda k: a <= k <= b)
        ni = list(items)
        core._replace_span(ni, a, b, list(new), pid)
        hi = a + len(ni) - (len(items) - (b - a + 1))
        ni = core.doc_reuse(items[a:b + 1], ni, a, hi)
        heads = []
        if not self.toc_locked:
            known = {self._entry_anchor(e) for e in self.toc_states()} - {None}
            ni, heads = core.doc_new_headings(ni, a, hi, orig, new, known, pid)
        h = self._commit(ni, label, kind, pid=pid, hint=self._block_index(a))
        if h is None:
            return None
        h["toc"] = self._sync_toc_after_body(before, heads)
        h["orig"], h["new"] = list(orig or [])[:40], list(new or [])[:40]
        return h

    def _sync_toc_after_body(self, before, heads):
        """工作稿 → 目录：改动涉及的标题（改字、改级别、改回正文、删除）和新加的标题同步到目录。返回目录改动列表"""
        if self.toc_locked or self.pv is None:
            return []
        items, index = self.pv_items, self.id_index
        after = {a: core.el_view(items, index, a) for a in before}
        old = self.toc_states()
        entries, stats, touched, removed = core.doc_toc_after_edit(old, before, after, self._entry_anchor)
        added = []
        for k, anc, tag, title in heads:
            lv = core.doc_entry_level(items, index, entries, self._entry_anchor, k, tag)
            ne = core.new_doc_entry(anc, tag, title, lv, items[k].file)
            entries.append(ne)
            added.append(ne["key"])
        stats = dict(stats)
        if added:
            stats["added"] = len(added)
        self._recon_stats = stats
        if not touched and not added:
            return []
        entries = core.order_doc_entries(entries, items, self._entry_anchor)
        self._apply_toc_entries(entries)
        oldmap = {e["key"]: e for e in old}
        changes = []
        for e in entries:
            if e["key"] in touched or e["key"] in added:
                changes.append((e["key"], oldmap.get(e["key"]), dict(e)))
                self._toc_applied[e["key"]] = core.toc_tree_vals(e)
        for key, why in removed.items():                    # 删掉的 / 改成正文的标题：移出目录（撤销时放回）
            e = oldmap.get(key)
            if e is None:
                continue
            changes.append((key, dict(e), None))
            self._toc_applied.pop(key, None)
            if why == "demoted":                            # 改成了正文：以后重新扫描也不再当标题识别回来
                self.toc_ignored[key] = {"anchor": self._entry_anchor(e) or "", "orig": str(e.get("orig") or "")}
        return changes

    def _toc_to_doc(self):
        """目录里的改动（改名、勾选、H1~H6、改回正文、格式、智能建议…）立刻写进工作稿"""
        if self.pv is None or self.toc_locked:
            return False
        changes = []
        for e in self.toc_states():
            key = e["key"]
            tv = core.toc_tree_vals(e)
            pv = self._toc_applied.get(key)
            if pv is None:
                self._toc_applied[key] = tv
                continue
            if pv != tv:
                changes.append((e, pv, self._entry_anchor(e)))
        if not changes:
            return False
        new, n = core.doc_apply_toc(self.pv.items, changes, self.get_options())
        toc = []
        for e, pv, _a in changes:
            self._toc_applied[e["key"]] = core.toc_tree_vals(e)
            b = dict(e)
            b.update(pv)
            toc.append((e["key"], b, dict(e)))
        names = "、".join(f"「{e['title'][:12]}」" for e, _p, _a in changes[:2]) + (f" 等 {len(changes)} 项" if len(changes) > 2 else "")
        self._commit(new, f"目录：{names}", "toc", toc, merge=True)
        self._after_doc_change()
        return bool(n)

    def _region_stale(self, r):
        """编辑区载入之后，工作稿里这一段又被别处（目录 / 规则 / 体检）改过"""
        if not r or not r.get("objs"):
            return False
        items = self.pv_items
        return any(k >= len(items) or items[k] is not o for k, o in zip(r.get("region") or [], r["objs"]))

    def _reload_region_keep(self):
        """按工作稿重新载入编辑区（尽量停在原来那一段）"""
        r = self.edit_region
        if r is None or not self.pv_items or self.view_mode != "merged":
            return
        k = r.get("focus") or 0
        obj = r.get("focus_obj")
        if obj is not None:
            k2 = next((i for i, x in enumerate(self.pv_items) if x is obj), None)
            if k2 is not None:
                k = k2
        self.load_region(max(0, min(int(k), len(self.pv_items) - 1)))

    def _after_doc_change(self):
        """工作稿变了：导航、预览、编辑区、目录预览都按新内容刷新"""
        if hasattr(self, "nav_list"):
            self.populate_nav()
        if self.stack.currentIndex() == 1 and self.view_mode == "merged" and self.pv is not None:
            if not self.edit_dirty and self.edit_region is not None and self._region_stale(self.edit_region):
                self._reload_region_keep()
            self.render_preview(keep_cursor=True)
        self.show_preview(self.tree.currentItem())

    def _doc_snippet(self, it):
        """目录项后面的正文（取自工作稿）；没有工作稿或找不到时返回 None"""
        if self.pv is None or it is None:
            return None
        e = {"key": it.data(0, KEY_ROLE)}
        e.update(self._extra(it))
        a = self._entry_anchor(e)
        k = self.id_index.get(a) if a else None
        if k is None:
            return None
        out, n = [], 0
        for j in range(k + 1, min(len(self.pv_items), k + 40)):
            x = self.pv_items[j]
            if x.kind != "block":
                continue
            if re.match(r"\s*<h[1-6]\b", x.html) and out:
                break
            t = x.text.strip()
            if t:
                out.append(t)
                n += len(t)
            if n > 300:
                break
        return "\n".join(out)[:320]

    # ---- 重新扫描 / 重置
    def rescan_doc(self):
        """按工作稿重新识别目录（不读原文件）"""
        if self.pv is None:
            return
        if self.edit_dirty:
            self.apply_edit(auto=True)
        if self.toc_locked:
            self._toc_guard()
            return
        opts = self.get_options()
        old = self.toc_states()
        skip = {v.get("anchor") for v in self.toc_ignored.values() if v.get("anchor")}
        items, entries, st = core.scan_doc(self.pv_items, old, self._entry_anchor, opts, skip)
        oldk = {e["key"]: e for e in old}
        newk = {e["key"] for e in entries}
        toc = [(k, oldk[k], None) for k in oldk if k not in newk] + \
              [(e["key"], None, dict(e)) for e in entries if e["key"] not in oldk]
        self._commit(items, f"重新扫描：新增 {st['added']} 项、移除 {st['removed']} 项", "scan", toc=toc)
        self._apply_toc_entries(entries)
        for k in oldk:
            if k not in newk:
                self._toc_applied.pop(k, None)
        for e in entries:
            self._toc_applied.setdefault(e["key"], core.toc_tree_vals(e))
        self.scan_sig = core.scan_signature(self.files(), opts)
        self.update_stale()
        self._after_doc_change()
        nsug = self.run_suggest(show=False)
        sug_html = f" 💡 <a href='sug'>{nsug} 条目录优化建议</a>" if nsug else ""
        self.msg(f"已按工作稿（软件里改过的正文）重新扫描目录：新增 {st['added']} 项（其中 {st['added_checked']} 项已勾选）、"
                 f"移除 {st['removed']} 项（对应的段落已删掉、或已不是这个标题）；原有的勾选、改名、级别都保留。没有读取原文件。"
                 f"{sug_html}", "ok")

    def reset_to_source(self, *_):
        """按原文件重置：丢弃软件里做的正文修改，重新读取原文件"""
        if self.is_busy():
            self.msg("正在扫描 / 生成，请稍候再重置", "warn")
            return
        if not self.files():
            self.msg("还没有源文件", "info")
            return
        box = QMessageBox(self)
        box.setIcon(QMessageBox.Icon.Question)
        box.setWindowTitle("按原文件重置")
        n = len(self.history) + len(self.rules)
        box.setText("重新读取原文件，按当前的文件列表和处理选项重新生成正文。"
                    + (f"\n软件里做的 {n} 处修改（校对编辑、分页、替换规则、体检删除 / 修复等）都会丢弃。" if n else ""))
        box.setInformativeText("目录可以一起重新识别，也可以保留现在的勾选、改名和级别。")
        b_all = box.addButton("全部重置（目录也重新识别）", QMessageBox.ButtonRole.DestructiveRole)
        b_body = box.addButton("只重置正文（保留目录设置）", QMessageBox.ButtonRole.AcceptRole)
        b_cancel = box.addButton("取消", QMessageBox.ButtonRole.RejectRole)
        box.setDefaultButton(b_cancel)
        box.setEscapeButton(b_cancel)
        box.exec()
        clicked = box.clickedButton()
        if clicked not in (b_all, b_body):
            return
        self.edit_dirty = False
        self.patches, self.rules = [], []
        t = self.tree
        if clicked == b_all:
            t.clear()
            self.pending_toc, self._locked_stash = {}, {}
            self.toc_ignored = {}
        else:                                   # 软件里新加的标题（patch:: 开头）在原文件里没有，去掉
            t.blockSignals(True)
            try:
                for it in [x for x in self._all_items() if str(x.data(0, KEY_ROLE) or "").startswith(core.PATCH_KEY)]:
                    t.invisibleRootItem().removeChild(it)
                for it in self._all_items():
                    it.setData(0, EXTRA_ROLE, "")
            finally:
                t.blockSignals(False)
        self._reset_preview_state()
        core.clear_cache()
        self.scan_sig = None
        self.update_toc_count()
        self.start_scan(source=True)
        self.msg("正在按原文件重置：重新读取原文件、识别目录并生成正文…", "info")

    def unlock_toc_doc(self):
        """工作稿已有修改时取消「沿用原书目录」：直接把现在的目录改为可编辑（不重新读原文件）"""
        self.toc_locked = False
        for it in self._all_items():
            it.setFlags(ITEM_FLAGS)
        for e in self.toc_states():
            self._toc_applied[e["key"]] = core.toc_tree_vals(e)
        self._update_toc_lock_ui()
        self.msg("目录已改为可编辑（沿用的是原书目录的条目，在软件里改过的正文保持不变）。", "ok")

    # ---- 在预览 / 编辑区里直接设置目录标题、插入分页
    def _block_after_apply(self, k):
        """先把编辑区未应用的修改写进工作稿；返回第 k 块（按对象）现在的位置，找不到返回 None"""
        if not (0 <= k < len(self.pv_items)):
            return None
        obj = self.pv_items[k]
        if self.edit_dirty:
            self.apply_edit(auto=True)
        if k < len(self.pv_items) and self.pv_items[k] is obj:
            return k
        return next((i for i, x in enumerate(self.pv_items) if x is obj), None)

    def preview_context_menu(self, k):
        if self.view_mode != "merged" or self.pv is None or not (0 <= k < len(self.pv_items)):
            return
        it = self.pv_items[k]
        if it.kind not in ("block", "marker"):
            return
        m = QMenu(self)

        def add(text, fn, enabled=True):
            a = QAction(text, m)
            a.setEnabled(enabled)
            a.triggered.connect(lambda *_: fn())
            m.addAction(a)

        if it.kind == "block" and core.is_page_break(it):
            add("删除这个分页", lambda: self.remove_page_break(k))
        elif it.kind == "block":
            e = self._entry_at(k)
            is_h = bool(re.match(r"\s*<h[1-6]\b", it.html))
            locked = self.toc_locked
            for n in (1, 2, 3):
                add(f"设为 H{n} 标题，进目录（{n} 级）", lambda n=n: self.block_heading(k, n), not locked)
            if e is not None and e.get("checked"):
                add("移出目录（正文里的样子不变）", lambda: self.block_toc(k, False), not locked)
            elif is_h or e is not None:
                add("加入目录（正文里的样子不变）", lambda: self.block_toc(k, True), not locked)
            cat = self._cats()[k] if k < len(self._cats()) else None
            plain = cat == "body" and not is_h and e is None
            add("¶ 设为正文" + ("（移出目录）" if (is_h or e is not None) else "") + ("（已经是正文）" if plain else ""),
                lambda: self.block_set_body(k), not plain and not (locked and e is not None))
            if e is not None:
                add("在目录中定位这一项", lambda: self.locate_in_toc(e["key"]))
            m.addSeparator()
            sub = self._cat_menu(m, lambda key: self.set_category([k], key), cat)
            sub.setTitle(f"改段落分类（现在：{core.PARA_CAT_NAMES.get(cat, '其他')}）")
            m.addMenu(sub)
            m.addSeparator()
            add("✂ 在这段前面插入分页", lambda: self.insert_page_break(k))
            add("✂ 在这段后面插入分页", lambda: self.insert_page_break(k + 1))
            m.addSeparator()
            add("✎ 在编辑区编辑这一段", lambda: self.edit_from_preview(k))
        else:
            add("✎ 在编辑区编辑这里", lambda: self.edit_from_preview(k))
        m.exec(QCursor.pos())

    # ---- 段落分类：导航列表 / 预览标签 / 只显示一类 / 改分类
    def _cats(self):
        """工作稿每一项的分类键（缓存，工作稿换了就重算）"""
        items = self.pv_items
        c = self._cat_cache
        if c is None or c.get("items") is not items or len(c.get("cats", ())) != len(items):
            c = {"items": items, "cats": core.doc_categories(items), "sus": None}
            self._cat_cache = c
        return c["cats"]

    def _cat_sus(self):
        """还留在正文里的疑似页眉页脚 / 页码：{位置: 说明}"""
        cats = self._cats()
        c = self._cat_cache
        if c["sus"] is None:
            try:
                r = core.suspect_furniture(self.pv_items, cats)
                sus = dict(r["repeat"])
                for k in r["pagenum"]:
                    sus.setdefault(k, "像页码（很短，只有数字 / 页码格式）")
            except Exception as ex:                  # 检测出错不影响其他功能
                self.log(f"疑似页眉页脚检测出错：{ex}")
                sus = {}
            c["sus"] = sus
        return c["sus"]

    def _cat_positions(self, key):
        """属于分类 key 的位置（升序）；key == "sus"：疑似页眉页脚 / 页码"""
        if key == "sus":
            return sorted(self._cat_sus())
        return [k for k, c in enumerate(self._cats()) if c == key]

    def _cat_menu(self, parent, fn, cur=None):
        """「改为分类」菜单：fn(分类键)。cur：当前分类（打勾、不可选）"""
        m = QMenu(parent if parent is not None else self)
        m.setTitle("改段落分类")
        last_group = None
        for key, name, settable in core.PARA_CATS:
            if not settable:
                continue
            group = "hide" if key in core.HIDDEN_CATS else ("head" if key in ("h1", "h2", "h3", "subhead") else "body")
            if last_group is not None and group != last_group:
                m.addSeparator()
            last_group = group
            a = QAction(("✓ " if key == cur else "　 ") + name, m)
            a.setEnabled(key != cur)
            a.triggered.connect(lambda *_, key=key: fn(key))
            m.addAction(a)
        return m

    def _fill_cat_nav(self, lst):
        """「分类」导航：上面选分类，下面列出这一类的段落（单击跳转，可多选后批量改分类）"""
        cats = self._cats()
        cnt = Counter(c for c in cats if c is not None)
        sus = self._cat_sus()
        cb = self.cb_cat
        choices = []
        for key, name, _s in core.PARA_CATS:
            if cnt.get(key) or key == self._cat_key:
                tail = "，不输出" if key in core.HIDDEN_CATS else ""
                choices.append((key, f"{name.split('（')[0]}（{cnt.get(key, 0)} 段{tail}）"))
            if key == "pagenum" and (sus or self._cat_key == "sus"):
                choices.append(("sus", f"⚠ 疑似页眉页脚 / 页码，仍在正文里（{len(sus)} 段）"))
        keys = [c[0] for c in choices]
        if self._cat_key not in keys:
            pref = [x for x in ("header", "footer", "pagenum", "sus") if x in keys]
            self._cat_key = pref[0] if pref else (keys[0] if keys else "")
        cb.blockSignals(True)
        try:
            cb.clear()
            for key, label in choices:
                cb.addItem(label, key)
            cb.setCurrentIndex(max(0, keys.index(self._cat_key)) if self._cat_key in keys else -1)
        finally:
            cb.blockSignals(False)
        key = self._cat_key
        if not key:
            self.lbl_issue.setText("工作稿里没有段落")
            return
        ks = self._cat_positions(key)
        color = QColor(CAT_COLORS.get(key, "#374151")) if key not in ("body",) else None
        items = self.pv_items
        for k in ks[:CAT_SHOW_MAX]:
            it = items[k]
            t = re.sub(r"\s+", " ", it.text or "").strip()
            if not t:
                t = {"image": "［图片］", "table": "［表格］", "pagebreak": "［分页］"}.get(cats[k], "［无文字］")
            row = QListWidgetItem(f"{self._block_index(k) + 1:>6}　{t[:60]}{'…' if len(t) > 60 else ''}")
            row.setData(_UR, ("item", k))
            tip = f"第 {self._block_index(k) + 1} 段 · {core.PARA_CAT_NAMES.get(cats[k], '其他')}"
            if key == "sus":
                tip += "\n" + sus.get(k, "")
            row.setToolTip(tip + "\n" + t[:300])
            if color is not None and key in core.HIDDEN_CATS:
                row.setForeground(QBrush(QColor("#9ca3af")))
            elif key == "sus":
                row.setForeground(QBrush(QColor(CAT_COLORS["sus"])))
            lst.addItem(row)
        more = f"（只列出前 {CAT_SHOW_MAX} 段）" if len(ks) > CAT_SHOW_MAX else ""
        name = "疑似页眉页脚 / 页码" if key == "sus" else core.PARA_CAT_NAMES.get(key, key)
        hint = "；这一类生成 EPUB、导出时不输出" if key in core.HIDDEN_CATS else \
            ("；确认是页眉页脚的，多选后点「改为分类」" if key == "sus" else "")
        self.lbl_issue.setText(f"{name}：{len(ks)} 段{more}。Ctrl / Shift 可多选{hint}")

    def _on_cat_pick(self):
        key = self.cb_cat.currentData()
        if not key or key == self._cat_key:
            return
        self._cat_key = key
        self.populate_nav()
        if self.chk_cat_only.isChecked():
            ks = self._cat_positions(key)
            if ks:
                self.select_target(("item", ks[0]))
            else:
                self.render_preview()

    def _cat_filter(self):
        """「预览只显示这一类」打开时返回这一类的位置列表，否则 None"""
        if self.nav_mode != "cat" or not self.chk_cat_only.isChecked() or not self._cat_key or self.pv is None:
            return None
        return self._cat_positions(self._cat_key)

    def _cat_badge(self, k, h):
        """预览里非正文段落前面的分类小标签（页眉 / 页脚 / 页码始终标出；其他类要勾上「分类」）"""
        cats = self._cats()
        if not (0 <= k < len(cats)):
            return h
        cat = cats[k]
        show_all = self.chk_cats.isChecked()
        if cat in core.HIDDEN_CATS:
            label, color = core.PARA_CAT_NAMES[cat].split("（")[0] + " · 不输出", CAT_COLORS[cat]
        elif show_all and cat == "body" and k in self._cat_sus():
            label, color = "疑似页眉页脚", CAT_COLORS["sus"]
        elif show_all and cat not in (None, "body", "image", "table", "pagebreak", "other"):
            label, color = core.PARA_CAT_NAMES.get(cat, cat).split("（")[0], CAT_COLORS.get(cat, "#6b7280")
        else:
            return h
        badge = f'<span class="pv-cat" style="background-color:{color}">{esc(label)}</span>'
        return re.sub(r"^(\s*<[a-zA-Z][^>]*>)", lambda m: m.group(1) + badge, h, count=1)

    def _window_html_cat(self, center, focus, ks):
        """「预览只显示这一类」：只显示这一类的段落，中间省略的部分用 ⋯ 标出"""
        items = self.pv_items
        i = bisect.bisect_left(ks, center)
        lo, hi = max(0, i - self.pv_before), min(len(ks), i + self.pv_after + 1)
        show = ks[lo:hi]
        if show and (focus is None or focus not in set(show)):
            focus = show[max(0, min(i - lo, len(show) - 1))]
        if focus is None:
            focus = center
        self._pv_range = (show[0], show[-1] + 1) if show else (0, 0)
        self._pv_region_rng = None
        names = self._pv_names()
        seam_map = {s.index: s for s in self.seams}
        marks = self.chk_marks.isChecked()
        name = "疑似页眉页脚 / 页码" if self._cat_key == "sus" else core.PARA_CAT_NAMES.get(self._cat_key, "")
        out = ['<!DOCTYPE html><html><head><meta charset="utf-8"/><style>', core.book_css(self.get_options()), PV_CSS,
               '</style></head><body>',
               f'<p class="pv-gap">只显示「{esc(name)}」，共 {len(ks)} 段（取消「预览只显示这一类」恢复完整预览）</p>']
        if lo > 0:
            out.append(f'<p class="pv-more"><a class="pv-edit" href="{pv_url("up")}">⬆ 前面还有 {lo} 段这一类，点击加载更多</a></p>')
        prev = None
        for k in show:
            gap = k - (prev + 1) if prev is not None else 0
            if gap > 0:
                out.append(f'<p class="pv-gap">⋯ 中间省略 {gap} 块 ⋯</p>')
            out.extend(self._item_html(k, seam_map, names, marks))
            prev = k
        if not show:
            out.append('<p class="pv-gap">这一类现在没有段落</p>')
        if hi < len(ks):
            out.append(f'<p class="pv-more"><a class="pv-edit" href="{pv_url("down")}">⬇ 后面还有 {len(ks) - hi} 段这一类，点击加载更多</a></p>')
        if HAS_WEBENGINE and show:
            mark = marks and items[focus].kind == "block"
            out.append(PV_JS.replace("__HOST__", PV_HOST).replace("__K__", str(focus))
                       .replace("__MARK__", "true" if mark else "false"))
        out.append("</body></html>")
        return "\n".join(out), focus

    def set_category_selected(self, key):
        """「分类」导航里选中的段落（可多选）改成分类 key"""
        ks = sorted({d[1] for d in (self._nav_data(x) for x in self.nav_list.selectedItems())
                     if d and d[0] == "item"})
        if not ks:
            self.msg("先在左边列表里选中要改的段落（Ctrl / Shift 可多选，Ctrl+A 全选）", "info")
            return
        self.set_category(ks, key)

    def set_category(self, ks, key):
        """把 ks 这些位置的段落改成分类 key：写进工作稿、记入修改记录（可撤销），标题类同步目录"""
        if self.pv is None or not ks:
            return
        objs = [self.pv_items[k] for k in ks if 0 <= k < len(self.pv_items)]
        if self.edit_dirty:
            self.apply_edit(auto=True)
        pos = {id(x): i for i, x in enumerate(self.pv_items)}
        ks = sorted({pos[id(o)] for o in objs if id(o) in pos})
        if not ks:
            self.msg("这些段落刚刚改过，位置变了，请重新选择", "info")
            return
        name = core.PARA_CAT_NAMES.get(key, key)
        if key in ("h1", "h2", "h3"):            # 标题：和右键「设为 H1/H2/H3」一样，目录跟着加
            if self._toc_guard():
                return
            if len(ks) > 200 and QMessageBox.question(
                    self, "改为标题", f"要把 {len(ks)} 段都设为 {name} 并加入目录吗？") != QMessageBox.StandardButton.Yes:
                return
            objs = [self.pv_items[k] for k in ks]
            n = 0
            for o in objs:
                k = next((i for i, x in enumerate(self.pv_items) if x is o), None)
                if k is None:
                    continue
                before = self.pv_items
                self.block_heading(k, int(key[1]))
                n += int(self.pv_items is not before)
            if len(objs) > 1:
                self.msg(f"已把 {n} 段设为 {name} 并加入目录", "ok" if n else "info")
            return
        items, index = self.pv_items, self.id_index
        kset = set(ks)
        before = {} if self.toc_locked else self._toc_views(items, index, lambda k: k in kset)
        try:
            new, n, skipped = core.doc_set_category(items, ks, key)
        except ValueError as ex:
            self.msg(str(ex), "warn")
            return
        if not n:
            self.msg(f"没有段落需要改（{'已经是「' + name + '」，' if not skipped else ''}"
                     f"{f'{skipped} 段是图片 / 表格 / 列表 / 分页，不能改分类' if skipped else '无需修改'}）", "info")
            return
        first = (items[ks[0]].text or "").strip()[:16]
        label = f"改为{name.split('（')[0]}：「{first}」" + (f" 等 {n} 段" if n > 1 else "")
        h = self._commit(new, label, "cat", hint=self._block_index(ks[0]))
        if h is not None and before:
            h["toc"] = self._sync_toc_after_body(before, [])
        self._after_doc_change()
        tail = f"；{skipped} 段是图片 / 表格 / 列表 / 分页，没改" if skipped else ""
        extra = "。这一类生成 EPUB、导出时不输出，需要时可再改回正文或在「修改记录」里撤销" if key in core.HIDDEN_CATS else \
            "，可在「修改记录」里撤销"
        self.msg(f"✔ 已把 {n} 段改为「{esc(name)}」{tail}{extra}", "ok")

    def locate_in_toc(self, key):
        it = self._item_by_key(key)
        if it is None:
            return
        if it.isHidden():
            self.ed_filter.clear()
            self.cb_show.setCurrentIndex(0)
        self.set_page(0)
        self.tree.setCurrentItem(it)
        self.tree.scrollToItem(it, QAbstractItemView.ScrollHint.PositionAtCenter)

    def block_heading(self, k, n):
        """把第 k 块设为 H{n} 标题并进目录（n = 0：改回正文段落、移出目录）"""
        if self._toc_guard():
            return
        k = self._block_after_apply(k)
        if k is None:
            self.msg("这一段刚刚改过，位置变了，请再右键一次", "info")
            return
        e = self._entry_at(k)
        if e is not None:                       # 已有目录项：和目录里点 H1/H2/H3、「正文」完全一样
            item = self._item_by_key(e["key"])
            if item is not None:
                if n:
                    self._apply_heading([item], n)
                else:
                    self._set_body_items([item])
                self._toc_to_doc()
                self.tree.setCurrentItem(item)
                self.msg(f"已把「{esc(e['title'][:24])}」" + (f"设为 H{n}（目录 {n} 级）" if n else "改回正文段落、移出目录")
                         + "，目录和正文已同步", "ok")
                return
        tag = f"h{n}" if n else "p"
        res = core.doc_set_block(self.pv_items, k, tag)
        if res is None:
            self.msg("这一块不能设为标题（图片 / 表格 / 分页）", "info")
            return
        new, anc, _otag, title = res
        if not n:
            self._commit(new, f"改回正文：「{title[:20]}」", "heading")
            self._after_doc_change()
            self.msg(f"已把「{esc(title[:24])}」改回正文段落", "ok")
            return
        pid = uuid.uuid4().hex[:10]
        h = self._commit(new, f"设为 H{n} 标题：「{title[:20]}」", "heading", pid=pid, hint=self._block_index(k))
        ne = core.new_doc_entry(anc, tag, title, n, self.pv_items[k].file, note="在预览里设为标题", src="预览设为标题")
        entries = core.order_doc_entries(self.toc_states() + [ne], self.pv_items, self._entry_anchor)
        self._apply_toc_entries(entries)
        self._toc_applied[ne["key"]] = core.toc_tree_vals(ne)
        if h is not None:
            h["toc"] = [(ne["key"], None, dict(ne))]
        self._after_doc_change()
        item = self._item_by_key(ne["key"])
        if item is not None:
            self.tree.setCurrentItem(item)
        self.msg(f"已把「{esc(title[:24])}」设为 H{n} 标题并加入目录（{n} 级）", "ok")

    def block_set_body(self, k):
        """预览右键「设为正文」：这一段改为普通正文段落（标题 → 普通段落；注释、页眉页脚等分类也改回正文），
        在目录里的同时从目录移除（重新扫描也不再识别回来）。记入修改记录，可撤销"""
        if self.pv is None:
            return
        k = self._block_after_apply(k)
        if k is None:
            self.msg("这一段刚刚改过，位置变了，请再右键一次", "info")
            return
        e = self._entry_at(k)
        if e is not None and self._toc_guard():
            return
        items, index = self.pv_items, self.id_index
        before = {} if self.toc_locked else self._toc_views(items, index, lambda x: x == k)
        try:
            new, n, _sk = core.doc_set_category(items, [k], "body")
        except ValueError as ex:
            self.msg(str(ex), "warn")
            return
        title = re.sub(r"\s+", " ", items[k].text or "").strip()[:20]
        label = f"设为正文：「{title}」"
        h = None
        if n:
            h = self._commit(new, label, "cat", hint=self._block_index(k))
            if h is not None and before:
                h["toc"] = self._sync_toc_after_body(before, [])
        left = None                                   # 本来就是普通段落的目录项（如正则识别的「第X章」）：也移出目录
        if e is not None and not self.toc_locked:
            left = next((x for x in self.toc_states() if x["key"] == e["key"]), None)
        if left is not None:
            ch = self._remove_toc_entries([left["key"]])
            if h is not None:
                h["toc"] = list(h.get("toc") or []) + ch
            else:
                h = self._commit(self.pv_items, label + "（移出目录）", "toc", toc=ch)
        if h is None:
            self.msg("这一段已经是正文", "info")
            return
        self._after_doc_change()
        self.msg(f"已把「{esc(title)}」设为正文" + ("并移出目录" if e is not None else "") + "，可在「修改记录」里撤销", "ok")

    def block_toc(self, k, on):
        """第 k 块加入 / 移出目录，正文里的样子不变"""
        if self._toc_guard():
            return
        k = self._block_after_apply(k)
        if k is None:
            self.msg("这一段刚刚改过，位置变了，请再操作一次", "info")
            return
        e = self._entry_at(k)
        if e is not None:
            item = self._item_by_key(e["key"])
            if item is not None:
                self.tree.blockSignals(True)
                try:
                    if on and self._is_body(item):
                        item.setData(0, HTAG_ROLE, "")
                    self._set_checked(item, on)
                    item.setData(0, EDIT_ROLE, True)
                finally:
                    self.tree.blockSignals(False)
                self.update_toc_count()
                self._toc_to_doc()
                self._after_doc_change()
                self.msg(f"已把「{esc(e['title'][:24])}」{'加入' if on else '移出'}目录", "ok")
            return
        if not on:
            self.msg("这一段本来就不在目录里", "info")
            return
        res = core.doc_set_block(self.pv_items, k, None)
        if res is None:
            self.msg("这一块不能加入目录（图片 / 表格 / 分页）", "info")
            return
        new, anc, otag, title = res
        if not title:
            self.msg("这一段没有文字，不能作为目录项", "info")
            return
        h = self._commit(new, f"加入目录：「{title[:20]}」", "heading", hint=self._block_index(k))
        lv = core.doc_entry_level(self.pv_items, self.id_index, self.toc_states(), self._entry_anchor, k, otag)
        ne = core.new_doc_entry(anc, otag, title, lv, self.pv_items[k].file, note="在预览里加入目录", src="预览加入目录")
        entries = core.order_doc_entries(self.toc_states() + [ne], self.pv_items, self._entry_anchor)
        self._apply_toc_entries(entries)
        self._toc_applied[ne["key"]] = core.toc_tree_vals(ne)
        if h is not None:
            h["toc"] = [(ne["key"], None, dict(ne))]
        else:
            self._commit(self.pv_items, f"加入目录：「{title[:20]}」", "heading", toc=[(ne["key"], None, dict(ne))])
        self._after_doc_change()
        self.msg(f"已把「{esc(title[:24])}」加入目录（{lv} 级）", "ok")

    def insert_page_break(self, k):
        k2 = self._block_after_apply(min(k, len(self.pv_items) - 1)) if k < len(self.pv_items) else len(self.pv_items)
        if k2 is None:
            self.msg("这一段刚刚改过，位置变了，请再操作一次", "info")
            return
        if k >= len(self.pv_items):
            k2 = len(self.pv_items)
        if (k2 < len(self.pv_items) and core.is_page_break(self.pv_items[k2])) or \
                (k2 > 0 and core.is_page_break(self.pv_items[k2 - 1])):
            self.msg("这里已经有分页了", "info")
            return
        pid = uuid.uuid4().hex[:10]
        ref = self.pv_items[min(k2, len(self.pv_items) - 1)]
        pb = core.fragment_items(core.PAGE_BREAK_HTML, ref.file, pid)
        new = list(self.pv_items)
        new[k2:k2] = pb
        self._commit(new, "插入分页", "page", pid=pid, hint=self._block_index(k2))
        self._after_doc_change()
        self.msg("✔ 已插入分页（预览里是橙色虚线条），生成 EPUB 时从这里另起一页。右键它可以删除，也可在「修改记录」里撤销。", "ok")

    def remove_page_break(self, k):
        k = self._block_after_apply(k)
        if k is None or not core.is_page_break(self.pv_items[k]):
            return
        new = list(self.pv_items)
        it = new.pop(k)
        for x in it.ids:                       # 分页上带的锚点保留
            new.insert(k, core.make_item(core.new_tag("div", id=x, class_="anchor"), it.file))
        self._commit(new, "删除分页", "page", hint=self._block_index(k))
        self._after_doc_change()
        self.msg("已删除分页", "ok")

    def editor_page_break(self, *_):
        """编辑区：在光标所在段前面插入一行分页"""
        if self.edit_region is None:
            self.msg("请先在左侧或预览里选择要编辑的位置", "info")
            return
        doc = self.editor.document()
        blk = doc.findBlock(self.editor.textCursor().selectionStart())
        c = QTextCursor(blk)
        c.movePosition(QTextCursor.MoveOperation.StartOfBlock)
        c.insertText((core.PAGE_BREAK_LINE if self.edit_mode == "text" else core.PAGE_BREAK_HTML) + "\n")
        self.editor.setFocus()
        self.msg(f"已插入分页行「{core.PAGE_BREAK_LINE if self.edit_mode == 'text' else core.PAGE_BREAK_HTML}」"
                 "（预览里是橙色虚线条），点「应用修改」后生效；删掉这一行就取消分页", "info")

    def editor_toc(self, on):
        """编辑区：光标所在段加入 / 移出目录"""
        k = self._cursor_item()
        if k is None or self.pv_items[k].kind != "block":
            self.msg("请把光标放在要加入 / 移出目录的那一段上", "info")
            return
        line = self.editor.textCursor().block().text().strip()
        if self.edit_dirty:
            self.apply_edit(auto=True)
            last = self.history[-1] if self.history else None
            k = None
            if last is not None and line:          # 应用后按文字找回这一段（在刚改的那一段里找）
                for i, x in enumerate(self.pv_items):
                    if x.kind == "block" and x.patch == last.get("id") and core.block_to_line(x.html) == line:
                        k = i
                        break
            if k is None:
                self.msg("已先应用修改；请把光标放回这一段再点一次", "info")
                return
        self.block_toc(k, on)

    # ---- 一键统一正文字体
    def _font_opts(self):
        return (self.cb_font.currentData() or "", self.chk_font_h.isChecked(), self.chk_font_front.isChecked())

    def _set_font_opts(self, font, headings, front):
        self.cb_font.setCurrentIndex(max(0, self.cb_font.findData(font or "")))
        self.chk_font_h.setChecked(bool(headings))
        self.chk_font_front.setChecked(bool(front))

    def unify_font_dialog(self, *_):
        """弹出小窗口：选字体和范围，确定后一键统一"""
        if self.pv is None:
            self.msg("正文还没有生成（先添加源文件，扫描完成后再统一字体）", "info")
            return
        dlg = QDialog(self)
        dlg.setWindowTitle("一键统一正文字体")
        v = QVBoxLayout(dlg)
        v.addWidget(QLabel("把全书正文统一成一种字体：清掉正文里混杂的楷体 / 黑体等字体标记，再按下面选的字体排版。"))
        row = QHBoxLayout()
        row.addWidget(QLabel("字体"))
        cb = QComboBox()
        for key, name, _fam in core.BODY_FONTS:
            cb.addItem(name, key)
        cur = self.cb_font.currentData() or ""
        cb.setCurrentIndex(max(0, cb.findData(cur or "song")))
        row.addWidget(cb, 1)
        v.addLayout(row)
        c_size = QCheckBox("同时统一字号（去掉放大 / 缩小；注释、图注、版权页的小字保留）")
        c_size.setChecked(True)
        c_head = QCheckBox("标题也统一（默认标题保持原样）")
        c_head.setChecked(self.chk_font_h.isChecked())
        c_front = QCheckBox("书名页 / 版权页 / 献词也统一")
        c_front.setChecked(self.chk_font_front.isChecked())
        for c in (c_size, c_head, c_front):
            v.addWidget(c)
        v.addWidget(hint_label("粗体、斜体、下划线、居中这些不受影响。改完可在「预览校对 → 修改记录」里撤销。"))
        bb = QDialogButtonBox(QDialogButtonBox.StandardButton.Ok | QDialogButtonBox.StandardButton.Cancel)
        bb.accepted.connect(dlg.accept)
        bb.rejected.connect(dlg.reject)
        v.addWidget(bb)
        if not dlg.exec():
            return
        self.apply_unify_font(cb.currentData() or "", c_size.isChecked(), c_head.isChecked(), c_front.isChecked())

    def apply_unify_font(self, font, sizes=True, headings=False, front=False):
        if self.pv is None:
            return
        if self.edit_dirty:
            self.apply_edit(auto=True)
        before = self._font_opts()
        new, n = core.unify_fonts(self.pv_items, sizes=sizes, headings=headings, front=front)
        self._set_font_opts(font, headings, front)
        name = core.BODY_FONT_NAMES.get(font, font) or "不指定"
        h = self._commit(new, f"统一正文字体：{name}（{n} 段）", "font") if n else None
        if h is not None:
            h["font_before"] = before
        self.update_stale()
        self._after_doc_change()
        if self.stack.currentIndex() == 1 and self.view_mode == "merged":
            self.render_preview(keep_cursor=True)
        self.msg(f"✔ 已统一正文字体：{esc(name)}"
                 + (f"，清掉了 {n} 段里混杂的字体" + ("和字号" if sizes else "") if n else "（正文里没有混杂的字体标记）")
                 + ("；标题也一起统一了" if headings else "") + ("；书名页 / 版权页也一起统一了" if front else "")
                 + "。" + ("可在「修改记录」里撤销。" if n else ""), "ok")

    # ---- 旧版工程：把保存的手动修改 / 替换规则一次性写进工作稿
    def _rule_label(self, r):
        kind = r.get("kind") or "replace"
        if kind == "drop":
            return f"删除重复内容 {len(r.get('keys') or []) + len(r.get('dkeys') or [])} 种"
        if kind == "fix":
            return "全书自动修复"
        return f"替换「{r.get('find')}」→「{r.get('repl') or '（删除）'}」"

    def _apply_rule_op(self, rule):
        """把一条规则写进工作稿（记一条修改记录，停用规则 = 撤销这条记录）。返回影响的段数"""
        new, counts = core.apply_rules(self.pv_items, [rule])
        n = counts.get(rule["id"], 0)
        if not n:
            rule["count"] = 0
            return 0
        before = self._toc_views(self.pv_items, self.id_index)       # 全书：替换可能改到标题
        h = self._commit(new, "规则：" + self._rule_label(rule), "rule")
        if h is not None:
            h["toc"] = self._sync_toc_after_body(before, [])
            rule["op"] = h["id"]
        rule["count"] = n
        return n

    def _migrate_legacy(self):
        pend = [r for r in self.rules if r.pop("_pending", False)]
        for r in pend:
            if r.get("enabled", True):
                self._apply_rule_op(r)
        if not self.patches:
            return
        items, report = core.apply_patches(self.pv_items, self.patches, self.rules)
        ok = sum(1 for v in report.values() if v == "ok")
        miss = [p.get("label") or p.get("id") for p in self.patches if report.get(str(p.get("id"))) not in ("ok", "partial")]
        if ok or len(miss) < len(self.patches):
            self._commit(items, f"旧工程里的手动修改（{ok} 处）", "legacy")
        for lb in miss:
            self.log(f"⚠ 旧工程里的手动修改找不到对应的原文，没有写进工作稿：{lb}")
        self.patches = []
        self.msg(f"已把旧工程里的 {ok} 处手动修改写进工作稿" + (f"；{len(miss)} 处找不到对应原文（见日志）" if miss else "")
                 + "。以后的修改都直接改工作稿，不会再有「套用不上」。", "warn" if miss else "ok")

    # ---- 工程里保存的工作稿
    def _populate_from_states(self, entries):
        """按工程里保存的目录状态重建目录树（不扫描原文件）"""
        t = self.tree
        files = self.files()
        t.blockSignals(True)
        t.setUpdatesEnabled(False)
        try:
            t.clear()
            items = []
            for e in entries:
                if not e.get("key"):
                    continue
                it = self._make_toc_item(e, files, self.toc_locked)
                self._write_toc_state(it, e)
                items.append(it)
            t.addTopLevelItems(items)
        finally:
            t.setUpdatesEnabled(True)
            t.blockSignals(False)
        self._update_toc_lock_ui()
        self.apply_filter()
        self.update_toc_count()

    def _start_image_load(self):
        files = [p for p in self.files() if os.path.isfile(p)]
        if not files or self.pv is None:
            return
        w = Worker(core.load_images, files, self.get_options(), self.pv_tmp, parent=self)
        w.progress.connect(lambda i, n, s: self.on_progress(i, n, "读取图片 " + s))
        w.message.connect(lambda m: None)
        w.succeeded.connect(self._on_images_loaded)
        w.failed.connect(self.on_preview_failed)
        w.finished.connect(w.deleteLater)
        self.preview_worker = w
        self.progress.setRange(0, 0)
        w.start()
        self.refresh_busy()

    def _on_images_loaded(self, r):
        self.preview_worker = None
        if self.pv is not None:
            imgs, miss = r
            self.pv.images, self.pv.missing_images = dict(imgs), int(miss or 0)
            used = set()
            for it in self.pv.items:
                used.update(re.findall(r'src="\.\./images/([^"]+)"', it.html))
            lost = [x for x in used if x not in self.pv.images]
            if lost:
                self.log(f"⚠ 工作稿里有 {len(lost)} 张图片在原文件里找不到了（原文件被移动或修改），生成时会缺图")
            if self.stack.currentIndex() == 1 and self.view_mode == "merged":
                self.render_preview(keep_cursor=True)
        self._after_worker()

    # ------------------------------------------------------------------ 预览校对页：页面与数据
    def _on_pv(self, fn):
        if self.stack.currentIndex() == 1:
            fn()

    def set_page(self, idx):
        if idx == 1:
            self.btn_page[1].setChecked(True)
            if self.stack.currentIndex() != 1:
                self.stack.setCurrentIndex(1)
            if self.view_mode == "epub":
                self.set_view_mode("epub")
            else:
                self.nav_btns[self.nav_mode].setChecked(True)
                self.view_btns[self.view_mode].setChecked(True)
                self.ensure_preview()
        else:
            if self.edit_dirty:
                self.apply_edit(auto=True)
            self.btn_page[0].setChecked(True)
            self.stack.setCurrentIndex(0)

    def on_f5(self):
        if self.stack.currentIndex() != 1:
            self.start_scan()              # 工作稿有修改时：按工作稿重新扫描目录（不读原文件）
        elif self.view_mode == "epub":
            if self.epub is not None:
                self.load_epub(self.epub.path)
        else:
            self.start_preview()

    def _reset_preview_state(self):
        self.pv = None
        self.history = []
        self.doc_dirty = False
        self._doc_sig = None
        self._toc_applied = {}
        self.pv_items = []
        self.pv_report = {}
        self.pv_sig = None
        self.seams = []
        self.id_index = {}
        self.pv_target = None
        self.edit_region = None
        self.edit_dirty = False
        self.epub = None
        self.find_hl = None
        self.rule_counts = {}
        self._synced_k = None
        self._pv_range = (0, 0)
        self.issues, self.repeats = [], []
        self.health_stale = True
        self._bad_k, self._rep_k = set(), set()
        if hasattr(self, "issue_list"):
            self.issue_list.clear()
            self.repeat_list.clear()
            self.lbl_health.setText("")
            self.right_tabs.setTabText(3, "体检")
        if hasattr(self, "nav_list"):
            self.find_list.clear()
            self.lbl_find.setText("")
            self.nav_list.clear()
            self.refresh_patch_list()
            self._set_editor_region(None)

    def preview_signature(self):
        toc = [(e["key"], e["title"], e["checked"], e["level"], e.get("htag") or "", e.get("fmt") or [])
               for e in self.toc_states()]
        return json.dumps([self.scan_sig, asdict(self.get_options()), toc], ensure_ascii=False, sort_keys=True)

    def ensure_preview(self):
        files = self.files()
        if not files and self.pv is None:
            self.viewer.show_message("还没有源文件。请回到「① 整理」页添加 HTML 文件。")
            self.nav_list.clear()
            self.lbl_issue.setText("")
            return
        if self.is_busy():
            self.preview_pending = True
            return
        if self.pv is None:
            if self._source_stale():
                self.preview_pending = True
                self.start_scan(source=True)
                return
            self.start_preview(force=True)
            return
        if not self.doc_dirty and (self._source_stale() or self._doc_settings_changed()):
            # 工作稿还没改过：文件 / 选项变了就按原文件重新生成（和以前一样）
            if self._source_stale():
                self.preview_pending = True
                self.start_scan(source=True)
            else:
                self.start_preview(force=True)
            return
        self.update_pv_banner()
        if self.edit_region is not None and not self.edit_dirty and self._region_stale(self.edit_region):
            self._reload_region_keep()           # 目录 / 规则改了编辑区里的内容：按工作稿重新载入
        self.populate_nav()
        self.render_preview(keep_cursor=True)
        if self.view_mode == "merged" and self.edit_region is None:
            self._load_region_for_target()

    def start_preview(self, *_, force=False):
        """按原文件生成工作稿（导入 / 重置时）。工作稿里已经有软件内的修改时，只按工作稿刷新显示，不读原文件"""
        files = self.files()
        if self._doc_locked() and not force:
            if self.edit_dirty:
                self.apply_edit(auto=True)
            self.recompute_view()
            n = self._prune_toc("刷新")              # 目录里对应段落已删掉的条目一并清掉
            self.populate_nav()
            self.render_preview(keep_cursor=True)
            self.show_preview(self.tree.currentItem())
            self.msg("预览已按工作稿刷新（软件里改过的内容都在；没有读取原文件）"
                     + (f"；目录里 {n} 个已不在正文里的条目已移除（可在「修改记录」里撤销）" if n else ""), "info")
            return
        if not files:
            self.ensure_preview()
            return
        if self.is_busy():
            self.preview_pending = True
            return
        opts = self.get_options()
        if self.scan_sig != core.scan_signature(files, opts):
            self.preview_pending = True
            self.start_scan(source=True)
            return
        if self.edit_dirty:
            self.apply_edit(auto=True)
            if self._doc_locked():
                self.render_preview(keep_cursor=True)
                return
        self._running_pv_sig = self.preview_signature()
        self._running_toc = self.toc_states()
        self._running_body_sig = self._body_sig()
        self._pv_t0 = time.time()
        if self.pv is None:
            self.viewer.show_message("正在生成预览…")
        w = Worker(core.prepare_preview, files, opts, self._running_toc, self.pv_tmp, parent=self)
        w.progress.connect(lambda i, n, s: self.on_progress(i, n, "预览 " + s))
        w.message.connect(self.log)
        w.succeeded.connect(self.on_preview_done)
        w.failed.connect(self.on_preview_failed)
        w.finished.connect(w.deleteLater)
        self.preview_worker = w
        self.progress.setRange(0, 0)
        w.start()
        self.refresh_busy()

    def on_preview_done(self, data):
        self.preview_worker = None
        if self._doc_locked():             # 生成期间已在旧工作稿上改过：以工作稿为准，丢掉这次的结果
            self._after_worker()
            return
        self.pv = data
        self.pv_sig = self._running_pv_sig
        self.history = []
        self.doc_dirty = False
        self._doc_sig = self._running_body_sig
        self._toc_applied = {e["key"]: core.toc_tree_vals(e) for e in self._running_toc if e.get("key")}
        self.recompute_view()
        self._migrate_legacy()             # 旧版工程：保存的手动修改 / 替换规则一次性写进工作稿
        self._toc_to_doc()                 # 生成期间目录里又改过的
        self._normalize_target()
        if self.pv_target is None:
            first = next((s for s in self.seams if s.flags and self.pv.files[s.file] not in self.checked_seams), None)
            if first is not None:
                self.pv_target = ("seam", first.file)
            elif self.seams:
                self.pv_target = ("seam", self.seams[0].file)
            else:
                self.pv_target = ("item", 0)
        self.edit_region = None
        self.populate_nav()
        if self.stack.currentIndex() == 1 and self.view_mode != "epub":
            self.render_preview()
            if self.view_mode == "merged":
                self._load_region_for_target()
        bad = sum(1 for s in self.seams if s.flags and self.pv.files[s.file] not in self.checked_seams)
        QTimer.singleShot(50, lambda: self.run_health(quiet=True, announce=True))
        dt = time.time() - self._pv_t0
        if self.stack.currentIndex() == 1:
            self.msg(f"正文已生成（{dt:.1f} 秒）：{len(self.pv.files)} 个文件、{len(self.seams)} 处接缝，"
                     f"其中 {bad} 处待查。之后在软件里的修改都直接改这份正文，所见即所得。", "info")
        self.show_preview(self.tree.currentItem())
        self._after_worker()

    def on_preview_failed(self, err, tb):
        self.preview_worker = None
        self.log(tb)
        self.msg(f"✖ 生成预览出错：{esc(err)} &nbsp;<a href='log'>查看日志</a>", "error")
        self._after_worker()

    def recompute_view(self, rules_changed=False):
        """工作稿 → 预览用的序列、锚点索引、接缝（不再套用规则 / 手动修改：它们都已经写在工作稿里）"""
        if self.pv is None:
            self.pv_items, self.pv_report, self.seams, self.id_index = [], {}, [], {}
        else:
            self.pv_items = self.pv.items
            self.pv_report = {}
            self.id_index = core.doc_index(self.pv_items)
            self.seams = core.analyze_seams(self.pv_items)
        self.rule_counts = {r.get("id"): int(r.get("count") or 0) for r in self.rules}
        self.health_stale = True
        self._bad_k, self._rep_k = set(), set()
        self._cat_cache = None
        if self.pv is not None and hasattr(self, "right_tabs") and self.right_tabs.currentIndex() == 3:
            self.health_timer.start()
        self.refresh_patch_list()
        self.update_pv_banner()

    def update_pv_banner(self):
        if not hasattr(self, "pv_banner"):
            return
        if self._doc_locked() and self._doc_settings_changed():
            self.pv_banner.setText("ℹ 文件列表或正文处理选项改过了。工作稿保留你在软件里的全部修改，不受影响；"
                                   "新的文件 / 选项要 <a href='reset'>按原文件重置</a> 后才会用上（会丢弃软件里的修改）。")
            self.pv_banner.show()
        else:
            self.pv_banner.hide()

    def _pv_names(self):
        return [os.path.basename(p) for p in self.pv.files] if self.pv else []

    def _normalize_target(self):
        t = self.pv_target
        if t and t[0] == "key" and self.pv is not None:
            anchor = self._key_anchor(t[1])
            if anchor is not None and anchor in self.id_index:
                self.pv_target = ("anchor", anchor)
                return
            # 该目录项已不在正文中（如未勾选的重复标题已被删除）：定位到它所在文件的开头
            path = str(t[1]).rsplit("::", 1)[0]
            f = next((i for i, p in enumerate(self.pv.files) if p == path), None)
            self.pv_target = ("file", f) if f is not None else ("anchor", anchor)

    def _resolve_target(self):
        self._normalize_target()
        t, items = self.pv_target, self.pv_items
        if not items or not t:
            return 0
        kind, val = t[0], t[1]
        if kind in ("seam", "file"):
            for k, it in enumerate(items):
                if it.kind == "marker" and it.file == val:
                    return k
            return 0
        if kind == "anchor":
            return self.id_index.get(val, 0)
        if kind == "patch":
            k = next((k for k, it in enumerate(items) if it.patch == val), None)
            if k is not None:
                return k
            h = self._hist(val) or {}
            k = self._history_pos(h)
            if k is not None:
                return k
            return self._block_item(int(h.get("hint") or 0))
        if kind == "item":
            try:
                return max(0, min(int(val), len(items) - 1))
            except (TypeError, ValueError):
                return 0
        return 0

    def _block_item(self, n):
        """第 n 个正文块在序列中的位置"""
        c = -1
        for k, it in enumerate(self.pv_items):
            if it.kind == "block":
                c += 1
                if c >= n:
                    return k
        return max(0, len(self.pv_items) - 1)

    def _block_index(self, k):
        """序列位置 k 之前有多少个正文块（批量修改定位用）"""
        return sum(1 for j in range(min(k, len(self.pv_items))) if self.pv_items[j].kind == "block")

    @staticmethod
    def _nav_data(item):
        d = item.data(_UR) if item is not None else None
        return tuple(d) if isinstance(d, list) else d

    def _seam_patched(self, s):
        lo, hi = max(0, s.index - 4), min(len(self.pv_items), s.index + 5)
        return any(self.pv_items[k].patch for k in range(lo, hi))

    # ------------------------------------------------------------------ 预览校对页：导航
    def set_nav_mode(self, mode):
        if mode == "epub":
            if self.view_mode != "epub":
                self.set_view_mode("epub")
            return
        self.nav_mode = mode
        if self.view_mode == "epub":
            self.set_view_mode("merged")
            return
        self.nav_btns[mode].setChecked(True)
        self.populate_nav()

    def populate_nav(self):
        lst = self.nav_list
        lst.blockSignals(True)
        try:
            lst.clear()
            mode = self.nav_mode
            self.chk_only_issue.setVisible(mode == "seam")
            self.cat_bar.setVisible(mode == "cat")
            lst.setSelectionMode(QAbstractItemView.SelectionMode.ExtendedSelection if mode == "cat"
                                 else QAbstractItemView.SelectionMode.SingleSelection)
            if mode == "epub":
                if self.epub is None:
                    self.lbl_issue.setText("还没有打开 EPUB")
                    return
                entries = self.epub.toc or [{"title": f"分段 {k + 1}：{os.path.basename(p)}", "path": p,
                                             "frag": "", "level": 1} for k, p in enumerate(self.epub.spine)]
                for e in entries:
                    it = QListWidgetItem("　" * (int(e["level"]) - 1) + e["title"])
                    it.setData(_UR, ("epub", e["path"], e["frag"]))
                    lst.addItem(it)
                self.lbl_issue.setText(f"《{self.epub.title}》 · {len(self.epub.spine)} 个分段 · "
                                       f"{len(self.epub.toc)} 个目录项")
                return
            if self.pv is None:
                self.lbl_issue.setText("预览尚未生成")
                return
            self._normalize_target()
            names = self._pv_names()
            if mode == "seam":
                bad = 0
                only = self.chk_only_issue.isChecked()
                for s in self.seams:
                    checked = self.pv.files[s.file] in self.checked_seams
                    pending = bool(s.flags) and not checked
                    bad += int(pending)
                    if only and not pending:
                        continue
                    icon = "✓" if checked else ("⚠" if s.flags else "·")
                    mark = "  ✎" if self._seam_patched(s) else ""
                    txt = f"{icon} #{s.file}  {names[s.file - 1]} → {names[s.file]}{mark}"
                    if s.flags:
                        txt += "\n      " + "；".join(m for _c, m in s.flags)
                    it = QListWidgetItem(txt)
                    it.setData(_UR, ("seam", s.file))
                    if pending:
                        it.setForeground(QBrush(QColor("#b45309")))
                    elif checked:
                        it.setForeground(QBrush(QColor("#059669")))
                    lst.addItem(it)
                self.lbl_issue.setText(f"待查 {bad} 处 / 共 {len(self.seams)} 处接缝" if self.seams
                                       else "只有一个文件，没有接缝")
            elif mode == "chapter":
                n = 0
                for st in self.toc_states():
                    if not st["checked"]:
                        continue
                    anchor = self._entry_anchor(st)
                    it = QListWidgetItem("　" * (st["level"] - 1) + (st["title"] or st["orig"] or ""))
                    it.setData(_UR, ("anchor", anchor))
                    if anchor not in self.id_index:
                        it.setForeground(QBrush(QColor("#a0a6b0")))
                        it.setToolTip("正文中已找不到该标题（可能已被删除）")
                    lst.addItem(it)
                    n += 1
                self.lbl_issue.setText(f"{n} 个目录项（来自「整理」页已勾选的目录）")
            elif mode == "cat":
                self._fill_cat_nav(lst)
            else:
                for i, nm in enumerate(names):
                    it = QListWidgetItem(f"{i + 1:>3}.  {nm}")
                    it.setData(_UR, ("file", i))
                    lst.addItem(it)
                self.lbl_issue.setText(f"{len(names)} 个源文件")
            t = self.pv_target
            for r in range(lst.count()):
                if self._nav_data(lst.item(r)) == t:
                    lst.setCurrentRow(r)
                    lst.scrollToItem(lst.item(r))
                    break
        finally:
            lst.blockSignals(False)

    def on_nav_changed(self, cur, prev=None):
        if cur is None:
            return
        t = self._nav_data(cur)
        if t:
            self.go_target(t)

    def go_target(self, t):
        auto = False
        if self.edit_dirty:
            auto = self.apply_edit(auto=True)
        if t[0] == "epub":
            self.show_epub_entry(t[1], t[2])
            return
        self.pv_target = t
        self.pv_before = self.pv_after = PV_WINDOW
        self.src_offset = 0
        self.render_preview()
        if self.view_mode == "merged":
            self._load_region_for_target()
        if auto:
            QTimer.singleShot(0, self.populate_nav)

    def select_target(self, t):
        lst = self.nav_list
        for r in range(lst.count()):
            if self._nav_data(lst.item(r)) == t:
                if lst.currentRow() == r:
                    self.go_target(t)
                else:
                    lst.setCurrentRow(r)
                lst.scrollToItem(lst.item(r))
                return
        self.go_target(t)

    def nav_step(self, d):
        lst = self.nav_list
        if lst.count() == 0:
            return
        r = max(0, min(lst.count() - 1, lst.currentRow() + d))
        if r != lst.currentRow():
            lst.setCurrentRow(r)

    def next_issue(self, step=1):
        if self.pv is None or self.view_mode == "epub":
            return
        if self.nav_mode != "seam":
            self.set_nav_mode("seam")
        cands = [s for s in self.seams if s.flags and self.pv.files[s.file] not in self.checked_seams]
        if not cands:
            self.populate_nav()
            self.msg("🎉 没有待查的可疑接缝了", "ok")
            return
        t = self.pv_target
        cur = t[1] if t and t[0] == "seam" else (-1 if step > 0 else 10 ** 9)
        if step > 0:
            s = next((x for x in cands if x.file > cur), cands[0])
        else:
            s = next((x for x in reversed(cands) if x.file < cur), cands[-1])
        self.select_target(("seam", s.file))

    def toggle_checked(self, *_):
        t = self.pv_target
        if self.pv is None or not t or t[0] != "seam":
            self.msg("请先在左侧「接缝」列表中选择一个接缝", "info")
            return
        path = self.pv.files[t[1]]
        if path in self.checked_seams:
            self.checked_seams.discard(path)
            self.populate_nav()
            self.render_preview(keep_cursor=True)
            self.msg(f"已取消接缝 #{t[1]} 的「已检查」标记", "info")
        else:
            self.checked_seams.add(path)
            self.populate_nav()
            self.next_issue(1)

    def preview_current_toc(self, *_, item=None):
        """跳到「预览校对」页，把该目录项（勾选或未勾选都行）显示在预览中央并高亮"""
        it = item if item is not None else self.tree.currentItem()
        if it is None:
            self.msg("请先在目录中选中一项", "info")
            return
        if self.edit_dirty:            # 原来这里会直接丢掉编辑区未应用的修改
            self.apply_edit(auto=True)
        self.pv_target = ("key", it.data(0, KEY_ROLE))
        self.pv_before = self.pv_after = PV_WINDOW
        self.nav_mode = "chapter"
        if self.view_mode != "merged":
            self.view_mode = "merged"
            self.view_btns["merged"].setChecked(True)
            self.src_bar.setVisible(False)
            self.epub_bar.setVisible(False)
            self.edit_card.setEnabled(True)
        self.edit_region = None
        self.set_page(1)
        self.msg(f"已在预览中定位：「{esc(it.text(0))}」", "info")

    # ------------------------------------------------------------------ 预览校对页：显示
    def set_view_mode(self, mode):
        if self.edit_dirty:
            self.apply_edit(auto=True)
        self.view_mode = mode
        self.view_btns[mode].setChecked(True)
        self.src_bar.setVisible(mode == "source")
        self.epub_bar.setVisible(mode == "epub")
        self.edit_card.setEnabled(mode == "merged")
        if mode == "epub":
            if self.nav_mode != "epub":
                self._prev_nav = self.nav_mode
            self.nav_mode = "epub"
            self.nav_btns["epub"].setChecked(True)
            if self.epub is None:
                cand = self.last_output or self.ed_output.text().strip()
                if cand and os.path.isfile(cand):
                    self.load_epub(cand, quiet=True)
            self.populate_nav()
            if self.epub is None:
                self.viewer.show_message("还没有可预览的 EPUB：请先点「生成 EPUB」，或点上方「打开 EPUB…」选择文件。")
                self.lbl_view.setText("预览 · EPUB")
            else:
                self.show_epub_part(self.epub_pos)
            return
        if self.nav_mode == "epub":
            self.nav_mode = self._prev_nav or "seam"
        self.nav_btns[self.nav_mode].setChecked(True)
        if self.stack.currentIndex() == 1:
            self.ensure_preview()

    def render_preview(self, keep_cursor=False):
        """keep_cursor=True：预览中央对准编辑区光标所在段（切换标记、查找高亮等）；否则对准当前导航目标"""
        if self.view_mode == "epub":
            if self.epub is not None:
                self.show_epub_part(self.epub_pos)
            return
        if self.pv is None:
            self.viewer.show_message("预览尚未生成…")
            return
        center = self._resolve_target()
        if self.view_mode == "source":
            f = self.pv_items[center].file if self.pv_items else 0
            if self.pv_target and self.pv_target[0] == "seam":
                f = self.pv_target[1]
            f = max(0, min(len(self.pv.files) - 1, f + self.src_offset))
            path = self.pv.files[f]
            self.lbl_src.setText(f"源文件 {f + 1} / {len(self.pv.files)}：{os.path.basename(path)}")
            self.lbl_view.setText("预览 · 源 HTML")
            self.viewer.show_file(path, None, trusted=False, kind="source")
            return
        focus = self._cursor_item() if keep_cursor else None
        html_text, focus = self.window_html(center, focus)
        self._synced_k = focus
        mark = bool(self.chk_marks.isChecked() and focus is not None and 0 <= focus < len(self.pv_items)
                    and self.pv_items[focus].kind == "block")
        self.viewer.show_html(html_text, focus, mark=mark)
        self.lbl_view.setText(f"预览 · 合并结果（第 {center + 1} / {len(self.pv_items)} 块）")

    def _region_range(self):
        """校对编辑区在序列中的范围 (首块, 末块)；没有时返回 None"""
        r = self.edit_region
        reg = r.get("region") if r else None
        if not reg or not (0 <= reg[0] <= reg[-1] < len(self.pv_items)):
            return None
        return reg[0], reg[-1]

    def _item_html(self, k, seam_map, names, marks):
        it = self.pv_items[k]
        out = []
        if it.kind == "marker":
            out.append(self._seam_bar(k, it, seam_map.get(k), names) if marks
                       else f'<div class="pv-mk" data-pvk="{k}"></div>')
        elif it.kind == "block" and core.is_page_break(it):
            out.append(f'<table class="pv-pb" data-pvk="{k}" width="100%"><tr><td>✂ 分页 —— 生成 EPUB 时从这里另起一页'
                       f'（右键可删除）</td></tr></table>' if marks else f'<div class="pv-mk" data-pvk="{k}"></div>')
        elif it.kind == "block":
            extra = (' data-pvbad="1"' if k in self._bad_k else (' data-pvrep="1"' if k in self._rep_k else "")) \
                if marks else ""
            h = _JS_HREF.sub(lambda m: m.group(1) + "#", _tag_pvk(it.html, k, extra))
            if marks and self.find_hl is not None:
                h = self._highlight(h)
            if marks:
                h = self._cat_badge(k, h)
            if marks and it.patch:
                h = f'<div class="pv-patched" style="background-color:#ecfdf5">{h}</div>'
            out.append(h)
            if marks and re.match(r"<h[1-6]\b", it.html):
                out.append(f'<p class="pv-tool"><a class="pv-edit" href="{pv_url("edit", k)}">✎ 编辑此处</a></p>')
        else:
            out.append(_tag_pvk(it.html, k))
        return out

    def _region_inner_html(self, draft, seam_map=None, names=None, marks=None):
        """编辑区那一段的预览 html：没有未应用的修改时显示原文；有修改时显示编辑区里的内容，改动的段落标黄"""
        reg = self._region_range()
        if reg is None:
            return ""
        if seam_map is None:
            seam_map = {s.index: s for s in self.seams}
        if names is None:
            names = self._pv_names()
        if marks is None:
            marks = self.chk_marks.isChecked()
        if not draft:
            return "\n".join(x for k in range(reg[0], reg[1] + 1) for x in self._item_html(k, seam_map, names, marks))
        items = self.pv_items
        out = []
        for kind, k, h in draft:
            if kind == "marker":
                out.extend(self._item_html(k, seam_map, names, marks))
                continue
            x = _JS_HREF.sub(lambda m: m.group(1) + "#", _tag_pvk(h, k) if k is not None else h)
            if marks and self.find_hl is not None:
                x = self._highlight(x)
            orig = items[k].html if k is not None and 0 <= k < len(items) and items[k].kind == "block" else None
            if marks and (orig is None or core.block_hash(orig) != core.block_hash(h)):
                x = f'<div class="pv-chg" style="background-color:#fef9c3">{x}</div>'
            out.append(x)
        return "\n".join(out)

    def window_html(self, center, focus=None):
        """返回 (html, 实际居中的块序号)。每个块带 data-pvk，用于居中定位、高亮和点击联动；
        校对编辑区那一段包在 #pv-region 里，编辑时只替换这一段（实时预览）"""
        ks = self._cat_filter()
        if ks is not None:
            return self._window_html_cat(center, focus, ks)
        items = self.pv_items
        n = len(items)
        lo = max(0, center - self.pv_before)
        hi = min(n, center + self.pv_after + 1)
        reg = self._region_range()
        if reg is not None and reg[0] < hi and reg[1] >= lo:
            lo, hi = min(lo, reg[0]), max(hi, reg[1] + 1)
        else:
            reg = None
        if focus is None or not (lo <= focus < hi):
            focus = center
        self._pv_range = (lo, hi)
        self._pv_region_rng = reg
        names = self._pv_names()
        seam_map = {s.index: s for s in self.seams}
        marks = self.chk_marks.isChecked()
        out = ['<!DOCTYPE html><html><head><meta charset="utf-8"/><style>', core.book_css(self.get_options()), PV_CSS,
               '</style></head><body>']
        if lo > 0:
            out.append(f'<p class="pv-more"><a class="pv-edit" href="{pv_url("up")}">⬆ 前面还有 {lo} 块，点击加载更多</a></p>')
        k = lo
        while k < hi:
            if reg is not None and k == reg[0]:
                draft = self._draft_items()
                cls = "pv-region pv-draft" if (draft and marks) else "pv-region"
                out.append(f'<div id="pv-region" class="{cls}">')
                out.append(self._region_inner_html(draft, seam_map, names, marks))
                out.append("</div>")
                k = reg[1] + 1
                continue
            out.extend(self._item_html(k, seam_map, names, marks))
            k += 1
        if hi < n:
            out.append(f'<p class="pv-more"><a class="pv-edit" href="{pv_url("down")}">⬇ 后面还有 {n - hi} 块，点击加载更多</a></p>')
        if HAS_WEBENGINE and n:
            mark = marks and items[focus].kind == "block"
            out.append(PV_JS.replace("__HOST__", PV_HOST).replace("__K__", str(focus))
                       .replace("__MARK__", "true" if mark else "false"))
        out.append("</body></html>")
        return "\n".join(out), focus

    def _seam_bar(self, k, it, seam, names):
        f = it.file
        if seam is None:
            return (f'<table class="pv-seam" data-pvk="{k}" width="100%" bgcolor="#f3f4f6"><tr><td>'
                    f'▶ 文件 {f + 1} / {len(names)}：{esc(names[f] if f < len(names) else "")}</td></tr></table>')
        checked = self.pv.files[f] in self.checked_seams
        if seam.flags and not checked:
            bg, state = "#fee2e2", "⚠ " + "；".join(m for _c, m in seam.flags)
        elif checked:
            bg, state = "#dcfce7", "✓ 已检查"
        else:
            bg, state = "#fef3c7", "未发现问题"
        return (f'<table class="pv-seam" data-pvk="{k}" width="100%" bgcolor="{bg}"><tr><td>'
                f'<b>▼ 接缝 #{f}</b>　{esc(names[f - 1])} → {esc(names[f])}　{esc(state)}　'
                f'<a class="pv-edit" href="{pv_url("edit", k)}">✎ 编辑此处</a></td></tr></table>')

    def on_pv_link(self, path):
        parts = [p for p in str(path).split("/") if p]
        if not parts:
            return
        cmd = parts[0]
        if cmd == "up":
            self.pv_before += 300
            self.render_preview(keep_cursor=True)
        elif cmd == "down":
            self.pv_after += 300
            self.render_preview(keep_cursor=True)
        elif cmd == "pick" and len(parts) > 1:
            try:
                self.pick_from_preview(int(parts[1]))
            except ValueError:
                return
        elif cmd == "ctx" and len(parts) > 1:
            try:
                k = int(parts[1])
            except ValueError:
                return
            QTimer.singleShot(0, lambda: self.preview_context_menu(k))
        elif cmd == "edit" and len(parts) > 1:
            try:
                k = int(parts[1])
                off = int(parts[2]) if len(parts) > 2 else -1
            except ValueError:
                return
            un = urllib.parse.unquote
            aft = un(parts[3]) if len(parts) > 3 else ""
            bef = un(parts[4]) if len(parts) > 4 else ""
            self.edit_from_preview(k, off, "" if aft == "-" else aft, "" if bef == "-" else bef)

    def edit_from_preview(self, k, off=-1, after="", before=""):
        """双击预览中的段落 → 编辑区跳到这一段、光标放到双击的那个字前面，并把焦点交给编辑区。
        这一段不在编辑区范围内时，先在编辑区载入它附近的内容"""
        if self.edit_dirty:
            self.apply_edit(auto=True)
        if self.view_mode != "merged" or not (0 <= k < len(self.pv_items)):
            return
        if self._item_line(k) is None:
            it = self.pv_items[k]
            if it.kind == "marker":
                self.pv_target = ("seam", it.file) if it.file > 0 else ("file", 0)
            elif it.ids:
                self.pv_target = ("anchor", it.ids[0])
            else:
                self.pv_target = ("item", k)
            self._load_region_for_target()
            QTimer.singleShot(0, self.populate_nav)
        line = self._item_line(k)
        if line is None:
            return
        doc = self.editor.document()
        line = max(0, min(line, doc.blockCount() - 1))
        lines, n = [], line
        while n < doc.blockCount() and len(lines) < 400:     # 这一段在编辑区里占的行（诗歌、HTML 模式可能有多行）
            if lines and self._line_item(n) != k:
                break
            lines.append(doc.findBlockByNumber(n).text())
            n += 1
        pos = None
        try:
            pos = core.locate_click("\n".join(lines), off, after, before, is_html=self.edit_mode != "text")
        except Exception:  # noqa  定位不到具体的字时退回段首
            pos = None
        blk = doc.findBlockByNumber(line)
        cur = QTextCursor(blk)
        if pos:
            cur.setPosition(max(0, min(blk.position() + pos, doc.characterCount() - 1)))
        self._synced_k = k
        if self.edit_region is not None:
            self.edit_region["focus"] = k
        self.right_tabs.setCurrentIndex(0)
        self.editor.setTextCursor(cur)
        self.editor.centerCursor()
        self._highlight_cursor_line()
        self.editor.setFocus(Qt.FocusReason.MouseFocusReason)
        self.viewer.scroll_to(k, 2, self.chk_marks.isChecked() and self.pv_items[k].kind == "block")

    def src_step(self, d):
        self.src_offset += d
        self.render_preview()

    def open_preview_in_browser(self, *_):
        if self.viewer.last_file and os.path.isfile(self.viewer.last_file):
            QDesktopServices.openUrl(QUrl.fromLocalFile(self.viewer.last_file))
        else:
            self.msg("当前没有可打开的预览", "info")

    # ------------------------------------------------------------------ 预览校对页：EPUB
    def open_epub_dialog(self, *_):
        d = os.path.dirname(self.last_output) if self.last_output else self._last_dir()
        path, _f = QFileDialog.getOpenFileName(self, "打开 EPUB", d, "EPUB 电子书 (*.epub);;所有文件 (*)")
        if path:
            self.load_epub(path)
            if self.view_mode != "epub":
                self.set_view_mode("epub")

    def load_epub(self, path, quiet=False):
        self._epub_n += 1
        dest = os.path.join(self.pv_tmp, f"epub_{self._epub_n}")
        try:
            info = core.open_epub(path, dest)
        except Exception as e:
            self.msg(f"无法打开 EPUB：{esc(e)}", "error")
            return False
        if not info.spine:
            self.msg("这个 EPUB 没有正文分段", "error")
            return False
        self.epub = info
        self.epub_pos = 0
        self.lbl_epub.setText(os.path.basename(path))
        if self.view_mode == "epub":
            self.populate_nav()
            self.show_epub_part(0)
        if not quiet:
            self.msg(f"已打开 EPUB：《{esc(info.title)}》（{len(info.spine)} 个分段，{len(info.toc)} 个目录项）", "info")
        return True

    def show_epub_part(self, pos, frag=None):
        if self.epub is None:
            return
        pos = max(0, min(int(pos), len(self.epub.spine) - 1))
        self.epub_pos = pos
        path = self.epub.spine[pos]
        self.viewer.show_file(path, frag or None, trusted=True)
        self.lbl_view.setText(f"预览 · EPUB 第 {pos + 1} / {len(self.epub.spine)} 段（{os.path.basename(path)}）")

    def show_epub_entry(self, path, frag):
        if self.epub is None:
            return
        key = os.path.normcase(path)
        pos = next((k for k, p in enumerate(self.epub.spine) if os.path.normcase(p) == key), None)
        if pos is None:
            self.viewer.show_file(path, frag or None, trusted=True)
        else:
            self.show_epub_part(pos, frag)

    def epub_step(self, d):
        if self.epub is not None:
            self.show_epub_part(self.epub_pos + d)

    # ------------------------------------------------------------------ 预览校对页：校对编辑
    def _load_region_for_target(self):
        if self.view_mode == "merged" and self.pv_items:
            self.load_region(self._resolve_target())

    def load_region(self, center, whole=False):
        items = self.pv_items
        if not items:
            self._set_editor_region(None)
            return
        n = len(items)
        N = self.sp_ctx.value()
        center = max(0, min(int(center), n - 1))
        if whole:
            a = center
            while a > 0 and items[a].kind != "marker":
                a -= 1
            b = center + 1
            while b < n and items[b].kind != "marker":
                b += 1
            region = [k for k in range(a, b) if items[k].kind == "block"]
        else:
            before, k = [], center - 1
            while k >= 0 and len(before) < N:
                if items[k].kind == "block":
                    before.append(k)
                k -= 1
            limit = N + 1 if items[center].kind == "block" else N
            after, k = [], center
            while k < n and len(after) < limit:
                if items[k].kind == "block":
                    after.append(k)
                k += 1
            region = sorted(before) + after
        if not region:
            self._set_editor_region(None, "这里没有可编辑的正文")
            return
        names = self._pv_names()
        entries, eitems = [], []        # eitems[i]：第 i 个条目对应的序列位置（用于光标 ⇄ 预览联动）
        for k in range(region[0], region[-1] + 1):
            it = items[k]
            if it.kind == "block":
                entries.append(("block", it.html))
                eitems.append(k)
            elif it.kind == "marker" and it.file > 0:
                entries.append(("seam", f"接缝 #{it.file}：{names[it.file - 1]} → {names[it.file]}"))
                eitems.append(k)
        c = items[center]
        if whole:
            label = f"文件 {names[c.file]} 全文"
        elif c.kind == "marker" and c.file > 0:
            label = f"接缝 #{c.file}（{names[c.file - 1]} → {names[c.file]}）"
        elif re.match(r"<h[1-6]\b", c.html):
            label = f"「{c.text[:18]}」附近"
        else:
            label = f"第 {center + 1} 块附近"
        self._set_editor_region({
            "orig": [items[k].html for k in region],
            "hint": sum(1 for j in range(region[0]) if items[j].kind == "block"),
            "label": label,
            "entries": entries,
            "entry_items": eitems,
            "region": list(region),
            "objs": [items[k] for k in region],          # 载入时的块对象：工作稿之后被别处改过就能看出来
            "focus_obj": items[center],
            "focus": center,
            "line_map": None,
            "seam_file": c.file if (c.kind == "marker" and c.file > 0 and not whole) else None,
        })

    def _set_editor_region(self, r, placeholder=None):
        self.edit_region = r
        if r is None:
            self._loading_editor = True
            self.editor.setPlainText("")
            self.editor.setPlaceholderText(placeholder or self._editor_ph)
            self._loading_editor = False
            self.edit_dirty = False
            self._update_edit_label()
            self._highlight_cursor_line()
            return
        self._fill_editor()

    def _fill_editor(self):
        r = self.edit_region
        entries = r["entries"]
        if self.edit_mode == "text":
            text, lmap = core.blocks_to_text(entries)
            r["line_map"] = lmap
            nlines = text.count("\n") + 1
            if nlines == len(entries):
                line_entry = list(range(len(entries)))
            else:
                line_entry = [max(0, min(i, len(entries) - 1)) for i in range(nlines)] if entries else []
        else:
            pieces = [f"<!-- ⟦{v}⟧ -->" if k == "seam" else _NL_RE.sub("\n", v) for k, v in entries]
            text = "\n".join(pieces)
            line_entry = []
            for i, p in enumerate(pieces):
                line_entry += [i] * (p.count("\n") + 1)
            r["line_map"] = None
        first = {}
        for i, en in enumerate(line_entry):
            first.setdefault(en, i)
        r["line_entry"] = line_entry       # 原始文本每一行 → 条目序号
        r["entry_line"] = first            # 条目序号 → 原始文本中的首行
        r["base_lines"] = text.split("\n")
        r["_map"] = None
        r["_draft"] = None
        self._loading_editor = True
        self.editor.setPlainText(text)
        self._loading_editor = False
        self.edit_dirty = False
        for b in self.quick_btns:
            b.setEnabled(self.edit_mode == "text")
        self._update_edit_label()
        self._place_cursor(r.get("focus"))

    # ---- 编辑区光标 ⇄ 预览位置
    def _editor_map(self):
        """原始行 ⇄ 当前行 的对应关系（编辑增删行后也能就近对应），按文档版本缓存"""
        r = self.edit_region
        rev = self.editor.document().revision()
        m = r.get("_map")
        if m is not None and m[0] == rev:
            return m[1], m[2]
        a2b, b2a = core.align_index(r.get("base_lines") or [], self.editor.toPlainText().split("\n"))
        r["_map"] = (rev, a2b, b2a)
        return a2b, b2a

    def _line_item(self, line):
        """编辑区第 line 行 → 序列位置"""
        r = self.edit_region
        if r is None or not r.get("entry_items") or not r.get("line_entry"):
            return None
        _a2b, b2a = self._editor_map()
        if not b2a:
            return None
        bl = b2a[max(0, min(int(line), len(b2a) - 1))]
        le = r["line_entry"]
        en = le[max(0, min(bl, len(le) - 1))]
        ei = r["entry_items"]
        return ei[en] if 0 <= en < len(ei) else None

    def _item_line(self, k):
        """序列位置 → 编辑区当前行（不在编辑范围内返回 None）"""
        r = self.edit_region
        if r is None:
            return None
        en = next((i for i, x in enumerate(r.get("entry_items") or []) if x == k), None)
        if en is None:
            return None
        return self._base_to_cur(r.get("entry_line", {}).get(en, 0))

    def _base_to_cur(self, bl):
        a2b, _b2a = self._editor_map()
        return a2b[max(0, min(int(bl), len(a2b) - 1))] if a2b else 0

    def _cursor_item(self):
        if self.edit_region is None or self.view_mode != "merged":
            return None
        k = self._line_item(self.editor.textCursor().blockNumber())
        return k if k is not None and 0 <= k < len(self.pv_items) else None

    def _place_cursor(self, k):
        """把编辑区光标放到序列位置 k 对应的行（没有则放到其后最近的一行），并滚到编辑区中央"""
        r = self.edit_region
        if r is None:
            return
        ei = r.get("entry_items") or []
        line = 0
        if ei and k is not None:
            en = next((i for i, x in enumerate(ei) if x >= k), len(ei) - 1)
            line = self._base_to_cur(r.get("entry_line", {}).get(en, 0))
        doc = self.editor.document()
        blk = doc.findBlockByNumber(max(0, min(line, doc.blockCount() - 1)))
        self.editor.setTextCursor(QTextCursor(blk))
        self.editor.centerCursor()
        self._highlight_cursor_line()
        self.sync_timer.start()

    def _on_editor_cursor(self):
        self._highlight_cursor_line()
        if self.edit_region is not None and not self._loading_editor:
            self.sync_timer.start()

    def _highlight_cursor_line(self):
        """编辑区当前行淡蓝底色（编辑区没有焦点时也能看出光标在哪一段）"""
        try:
            if self.edit_region is None:
                self.editor.setExtraSelections([])
                return
            fmt = QTextCharFormat()
            fmt.setBackground(QColor("#eef4ff"))
            fmt.setProperty(_ev(QTextFormat.Property.FullWidthSelection), True)
            sel = QTextEdit.ExtraSelection()
            sel.format = fmt
            c = self.editor.textCursor()
            c.clearSelection()
            sel.cursor = c
            self.editor.setExtraSelections([sel])
        except Exception:  # noqa  纯显示效果，失败不影响功能
            pass

    def _sync_preview_to_cursor(self):
        """编辑区光标所在段 → 预览中居中显示并高亮"""
        if self.stack.currentIndex() != 1 or self.view_mode != "merged" or self.edit_region is None:
            return
        k = self._cursor_item()
        if k is None:
            return
        self.edit_region["focus"] = k
        if k == self._synced_k:
            return
        self._synced_k = k
        lo, hi = self._pv_range
        if not (lo <= k < hi):      # 超出当前预览页（如「整个文件」较长）：扩大窗口后重新显示
            center = self._resolve_target()
            if k < lo:
                self.pv_before = max(self.pv_before, center - k + 30)
            else:
                self.pv_after = max(self.pv_after, k - center + 30)
            self.render_preview(keep_cursor=True)
            return
        self.viewer.scroll_to(k, 1, self.chk_marks.isChecked() and self.pv_items[k].kind == "block")

    def pick_from_preview(self, k):
        """单击预览中的段落 → 编辑区光标跳到该段（不抢焦点，不滚动预览）"""
        if self.view_mode != "merged" or not (0 <= k < len(self.pv_items)):
            return
        it = self.pv_items[k]
        line = self._item_line(k)
        if line is None:
            if it.kind in ("block", "marker"):
                self.msg("这一段不在右侧编辑区的范围内。双击预览中的段落，可在右侧载入该处进行编辑。", "info")
            return
        self._synced_k = k
        self.edit_region["focus"] = k
        doc = self.editor.document()
        blk = doc.findBlockByNumber(max(0, min(line, doc.blockCount() - 1)))
        self.editor.setTextCursor(QTextCursor(blk))
        self.editor.centerCursor()
        self.right_tabs.setCurrentIndex(0)
        self.viewer.scroll_to(k, 2, self.chk_marks.isChecked() and it.kind == "block")

    def _reload_if_none(self):
        if (self.edit_region is None and self.stack.currentIndex() == 1 and self.view_mode == "merged"
                and self.pv_items and not self.is_previewing()):
            self._load_region_for_target()

    def _update_edit_label(self):
        r = self.edit_region
        if r is None:
            self.lbl_edit.setText("校对编辑")
            return
        label = r["label"] if len(r["label"]) <= 36 else r["label"][:34] + "…"
        state = ""
        if self.edit_dirty:      # 状态放在前面：标题太长被省略时也看得到
            state = " ● 未应用（内容有误，预览未更新）" if self._draft_items() is False else " ● 未应用（预览已同步，黄色为改动）"
        self.lbl_edit.setText(f"校对编辑{state} · {label} · {len(r['orig'])} 段")
        self.btn_apply.setText("应用修改 ●" if self.edit_dirty else "应用修改")

    def on_editor_changed(self):
        if self._loading_editor or self.edit_region is None:
            return
        if not self.edit_dirty:
            self.edit_dirty = True
            self._update_edit_label()
        self.draft_timer.start()

    def reload_region(self, *_, whole=False):
        self.edit_dirty = False
        if self.view_mode != "merged" or not self.pv_items:
            self._update_edit_label()
            return
        self.load_region(self._resolve_target(), whole=whole)
        self.draft_timer.start()        # 预览恢复为原文

    def _draft_items(self):
        """编辑区未应用的内容 → [(类型, 序列位置, html)]（实时预览用，按编辑器版本缓存）。
        没有未应用的修改返回 None，内容暂时无法解析返回 False"""
        r = self.edit_region
        if r is None or not self.edit_dirty or not self.pv_items:
            return None
        key = (self.editor.document().revision(), self.edit_mode)
        c = r.get("_draft")
        if c is not None and c[0] == key:
            return c[1]
        items = self.pv_items
        text = self.editor.toPlainText()
        try:
            rows = []                     # (排序位置, 序列位置或 None, html)
            if self.edit_mode == "text":
                for no, h in core.text_line_blocks(text, r.get("line_map")):
                    k = self._line_item(no)
                    if k is not None and items[k].kind == "marker":   # 紧跟接缝标记新加的行：排在标记之后
                        rows.append((k + 0.5, None, h))
                    else:
                        rows.append((k if k is not None else -1, k, h))
            else:
                blocks = core.html_to_blocks(text)
                region = r.get("region") or []
                n2o, _o2n = core.align_index([core.block_hash(h) for h in blocks],
                                             [core.block_hash(h) for h in r["orig"]])
                for i, h in enumerate(blocks):
                    k = region[n2o[i]] if region and i < len(n2o) and 0 <= n2o[i] < len(region) else None
                    rows.append((k if k is not None else -1, k, h))
            out = []
            reg = self._region_range()
            mk = [m for m in range(reg[0], reg[1] + 1) if items[m].kind == "marker"] if reg else []
            mi = 0
            for pos, k, h in rows:        # 接缝标记按位置插回
                if pos >= 0:
                    while mi < len(mk) and mk[mi] < pos:
                        out.append(("marker", mk[mi], None))
                        mi += 1
                out.append(("block", k, h))
            out += [("marker", m, None) for m in mk[mi:]]
        except Exception:  # noqa  编辑到一半（如 HTML 标签没写完）时先不更新预览
            out = False
        r["_draft"] = (key, out)
        return out

    def _update_draft_preview(self):
        """校对编辑区的内容变化 → 预览实时显示（未应用的改动标黄）；只替换编辑区那一段，不整页重载"""
        self._update_edit_label()
        reg = self._region_range()
        if self.stack.currentIndex() != 1 or self.view_mode != "merged" or self.pv is None or reg is None:
            return
        v = self.viewer
        if v.web is not None and v.kind == "merged" and v._ready and reg == self._pv_region_rng:
            draft = self._draft_items()
            k = self._cursor_item()
            marks = self.chk_marks.isChecked()
            mark = bool(k is not None and marks and self.pv_items[k].kind == "block")
            v.replace_region(self._region_inner_html(draft), bool(draft) and marks, k, mark)
            self._synced_k = k
        else:
            self.render_preview(keep_cursor=True)

    def set_edit_mode(self, mode):
        if mode == self.edit_mode:
            self.mode_btns[mode].setChecked(True)
            return
        r = self.edit_region
        if r is not None and self.edit_dirty:
            text = self.editor.toPlainText()
            try:
                blocks = (core.text_to_blocks(text, r.get("line_map")) if self.edit_mode == "text"
                          else core.html_to_blocks(text))
            except Exception:
                blocks = None
            self.edit_mode = mode
            if blocks is not None:
                reg = r.get("region") or []
                n2o, _o2n = core.align_index([core.block_hash(h) for h in blocks],
                                             [core.block_hash(h) for h in r["orig"]])
                r["entry_items"] = [reg[i] for i in n2o if 0 <= i < len(reg)] if reg and len(n2o) == len(blocks) else []
                r["entries"] = [("block", h) for h in blocks]
                self._fill_editor()
                self.edit_dirty = True
                self._update_edit_label()
                self.msg("已切换编辑模式，未应用的修改已保留（接缝标记行已省略）", "info")
        else:
            self.edit_mode = mode
            if r is not None:
                self._fill_editor()
        self.mode_btns[mode].setChecked(True)
        for b in self.quick_btns:
            b.setEnabled(mode == "text")
        self.draft_timer.start()

    def apply_edit(self, *_, auto=False):
        r = self.edit_region
        if r is None or self.pv is None:
            if not auto:
                self.msg("请先在左侧选择要修改的位置", "info")
            return False
        if not self.edit_dirty:
            if not auto:
                self.msg("没有需要应用的修改", "info")
            return False
        text = self.editor.toPlainText()
        try:
            new = (core.text_to_blocks(text, r.get("line_map")) if self.edit_mode == "text"
                   else core.html_to_blocks(text))
        except Exception as e:
            self.msg(f"修改内容无法解析：{esc(e)}", "error")
            return False
        orig = r["orig"]
        new_h = [core.block_hash(h) for h in new]
        if new_h == [core.block_hash(h) for h in orig] or (
                self.edit_mode == "html" and new_h == [core.block_hash(h) for h in core.html_to_blocks("\n".join(orig))]):
            self.edit_dirty = False
            self._update_edit_label()
            if not auto:
                self.msg("内容没有变化", "info")
            return False
        region = r.get("region") or []
        if not region:
            return False
        if self._region_stale(r):
            loc = core.doc_locate(self.pv_items, orig, r.get("hint"))
            if loc is None:
                self.msg("编辑区载入之后，这一段在别处（目录 / 规则 / 体检）又被改过，没法确定要改到哪里。"
                         "请先复制你改的内容，点「重新载入」后再改。", "error")
                return False
            a, b = loc
        else:
            a, b = region[0], region[-1]
        pid = uuid.uuid4().hex[:10]
        h = self._body_change(a, b, orig, new, pid, r["label"], "edit")
        if h is None:
            self.edit_dirty = False
            self._update_edit_label()
            return False
        self.edit_dirty = False
        if r.get("seam_file") is not None:
            self.checked_seams.add(self.pv.files[r["seam_file"]])
        if self.pv_target and self.pv_target[0] == "item":
            self.pv_target = ("patch", pid)
        note = self._recon_note()
        if auto:
            # 序列已变化，旧编辑区的位置失效：清空，稍后（若调用方没有载入新位置）按当前目标重新载入
            self._set_editor_region(None)
            QTimer.singleShot(0, self._reload_if_none)
            self.msg(f"已应用上一处的修改（{esc(r['label'])}），已写进工作稿{note}", "info")
        else:
            self.populate_nav()
            self.render_preview()
            self._load_region_for_target()
            self.msg(f"✔ 已应用修改：{esc(r['label'])}（{len(orig)} 段 → {len(new)} 段），已写进工作稿{note}。"
                     "可在「修改记录」中撤销。", "ok")
        self.show_preview(self.tree.currentItem())
        return True

    def refresh_patch_list(self):
        if not hasattr(self, "patch_list"):
            return
        lst = self.patch_list
        lst.clear()
        for h in self.history:
            live = h.get("chain") is not None
            kind = HIST_KIND.get(h.get("kind"), "修改")
            it = QListWidgetItem(f"{'✔' if live else '·'}  {h.get('time', '')}  [{kind}] {h.get('label', '')}")
            it.setData(_UR, h.get("id"))
            tip = []
            try:
                if h.get("orig") is not None:
                    old = "\n".join(core.block_to_line(x) for x in (h.get("orig") or [])[:6])
                    new = "\n".join(core.block_to_line(x) for x in (h.get("new") or [])[:6])
                    tip.append(f"原来：\n{old[:600]}\n\n改为：\n{new[:600]}")
                if h.get("toc"):
                    tip.append("目录跟着变了：" + "、".join(str((a or b or {}).get("title") or "")[:16]
                                                     for _k, b, a in h["toc"][:6]))
            except Exception:  # noqa
                pass
            if not live:
                tip.append("重新打开工程前做的修改：已写进工作稿，不能单独撤销")
                it.setForeground(QBrush(QColor("#6b7280")))
            it.setToolTip("\n\n".join(tip))
            lst.addItem(it)
        self.lbl_patches.setText(f"修改记录（{len(self.history)}）")
        self.refresh_rule_list()

    def _history_pos(self, h):
        """这条修改在工作稿里现在的位置（它改出来的内容已经不在时返回 None）"""
        chain = (h or {}).get("chain")
        if not chain:
            return None
        pos = {id(x): k for k, x in enumerate(self.pv_items)}
        for segs in reversed(chain):
            for prev, _o, n in segs:
                for x in n:
                    if id(x) in pos:
                        return pos[id(x)]
                if prev is not None and id(prev) in pos:
                    return min(pos[id(prev)] + 1, len(self.pv_items) - 1)
        return None

    def goto_patch(self, *_):
        it = self.patch_list.currentItem()
        if it is None:
            self.msg("请先在列表中选择一处修改", "info")
            return
        h = self._hist(it.data(_UR))
        if h is None:
            return
        if self.edit_dirty:
            self.apply_edit(auto=True)
        k = self._history_pos(h)
        if k is None:
            self.msg("这处修改改出来的内容现在已不在工作稿里（之后又被改过或删掉了）", "info")
            return
        if self.view_mode != "merged":
            self.set_view_mode("merged")
        self.pv_target = ("item", k)
        self.pv_before = self.pv_after = PV_WINDOW
        self.render_preview()
        self._load_region_for_target()

    def delete_patch(self, *_):
        it = self.patch_list.currentItem()
        if it is None:
            self.msg("请先在列表中选择要撤销的修改", "info")
            return
        h = self._hist(it.data(_UR))
        if h is None:
            return
        if h.get("chain") is None:
            self.msg("这处修改是重新打开工程之前做的，已经写进工作稿，不能单独撤销。要回到原文可以「按原文件重置」。", "info")
            return
        self.edit_dirty = False
        ok, why = self._revert_entry(h, partial=h.get("kind") == "rule")
        if not ok:
            idx = self.history.index(h)
            later = self.history[idx + 1:]
            box = QMessageBox(self)
            box.setIcon(QMessageBox.Icon.Question)
            box.setWindowTitle("撤销修改")
            box.setText(f"「{h.get('label', '')}」之后，同一位置又改过，不能单独撤销。")
            box.setInformativeText(f"要连同之后的 {len(later)} 处修改一起撤销吗？（从最近的一处开始倒回去）")
            b_yes = box.addButton(f"一起撤销（共 {len(later) + 1} 处）", QMessageBox.ButtonRole.DestructiveRole)
            b_no = box.addButton("取消", QMessageBox.ButtonRole.RejectRole)
            box.setDefaultButton(b_no)
            box.exec()
            if box.clickedButton() != b_yes:
                return
            for x in list(reversed(later)) + [h]:            # 从最近的一处开始倒回去
                self._revert_entry(x, partial=True)
        if self.pv_target and self.pv_target[0] == "patch" and self.pv_target[1] == h.get("id"):
            self.pv_target = ("item", self._block_item(int(h.get("hint") or 0)))
        self.populate_nav()
        if self.stack.currentIndex() == 1 and self.view_mode == "merged":
            self.render_preview()
            self._load_region_for_target()
        self.show_preview(self.tree.currentItem())
        self.msg(f"已撤销：{esc(h.get('label', ''))}（目录里跟着变的也已恢复）", "info")

    # ------------------------------------------------------------------ 预览校对页：查找替换
    def on_ctrl_f(self):
        if self.stack.currentIndex() == 1:
            self.ed_find2.setFocus()
            self.ed_find2.selectAll()
        else:
            self.focus_filter()

    def on_ctrl_h(self):
        if self.stack.currentIndex() == 1:
            self.ed_repl2.setFocus()
            self.ed_repl2.selectAll()

    def on_find_enter(self):
        if self.right_tabs.currentIndex() == 1:
            self.find_global()
        else:
            self.find_in_editor()

    def on_find_text_changed(self, text):
        if not text and self.find_hl is not None:
            self.find_hl = None
            if self.stack.currentIndex() == 1 and self.view_mode == "merged":
                self.render_preview(keep_cursor=True)

    def fill_preset(self, idx):
        if idx <= 0:
            return
        name, pat, repl, rx = FIND_PRESETS[idx - 1]
        self.ed_find2.setText(pat)
        self.ed_repl2.setText(repl)
        self.chk_f_regex.setChecked(rx)
        self.chk_f_html.setChecked(False)
        self.cb_presets.setCurrentIndex(0)
        self.right_tabs.setCurrentIndex(1)
        self.msg(f"已填入常用规则「{esc(name)}」。可先点「全书查找」确认命中，再「全书替换」。", "info")

    def _find_rule(self):
        return {"find": self.ed_find2.text(), "repl": self.ed_repl2.text(),
                "regex": self.chk_f_regex.isChecked(), "case": self.chk_f_case.isChecked(),
                "scope": "html" if self.chk_f_html.isChecked() else "text"}

    def _find_rx(self):
        r = self._find_rule()
        if not r["find"]:
            self.msg("请先在「查找」框中输入内容", "info")
            self.ed_find2.setFocus()
            return None, r
        rx = core.compile_rule(r)
        if rx is None:
            self._mark(self.ed_find2, False, "正则表达式有误")
            self.msg("查找的正则表达式有误", "error")
            return None, r
        self._mark(self.ed_find2, True, "")
        return rx, r

    @staticmethod
    def _q_index(text, i):
        return len(text[:i].encode("utf-16-le")) // 2

    @staticmethod
    def _py_index(text, q):
        if len(text.encode("utf-16-le")) // 2 == len(text):
            return q
        n = 0
        for i, ch in enumerate(text):
            if n >= q:
                return i
            n += 2 if ord(ch) > 0xFFFF else 1
        return len(text)

    def find_in_editor(self, *_):
        rx, r = self._find_rx()
        if rx is None:
            return
        if self.edit_region is None:
            self.msg("编辑区还没有内容：先在左侧选择一个位置，或用「全书查找」", "info")
            return
        self.right_tabs.setCurrentIndex(0)
        text = self.editor.toPlainText()
        cur = self.editor.textCursor()
        start = self._py_index(text, cur.selectionEnd() if cur.hasSelection() else cur.position())
        m = rx.search(text, start)
        wrapped = False
        if m is None or m.end() == m.start():
            m = rx.search(text, 0)
            wrapped = True
        if m is None or m.end() == m.start():
            self.msg("编辑区内没有找到", "info")
            return
        c = self.editor.textCursor()
        c.setPosition(self._q_index(text, m.start()))
        c.setPosition(self._q_index(text, m.end()), QTextCursor.MoveMode.KeepAnchor)
        self.editor.setTextCursor(c)
        self.editor.ensureCursorVisible()
        if wrapped and start > 0:
            self.msg("已回到编辑区开头继续查找", "info")

    def replace_in_editor(self, *_):
        rx, r = self._find_rx()
        if rx is None or self.edit_region is None:
            return
        cur = self.editor.textCursor()
        if cur.hasSelection():
            sel = cur.selectedText()
            m = rx.fullmatch(sel)
            if m is not None:
                try:
                    cur.insertText(m.expand(r["repl"]) if r["regex"] else r["repl"])
                except (re.error, IndexError) as e:
                    self.msg(f"替换内容有误：{esc(e)}", "error")
                    return
        self.find_in_editor()

    def replace_all_in_editor(self, *_):
        rx, r = self._find_rx()
        if rx is None:
            return
        if self.edit_region is None:
            self.msg("编辑区还没有内容；要替换全书请用「全书查找」页的「全书替换」", "info")
            return
        text = self.editor.toPlainText()
        try:
            new, n = rx.subn((lambda m: m.expand(r["repl"])) if r["regex"] else (lambda m: r["repl"]), text)
        except (re.error, IndexError) as e:
            self.msg(f"替换内容有误：{esc(e)}", "error")
            return
        if not n:
            self.msg("编辑区内没有找到", "info")
            return
        c = QTextCursor(self.editor.document())
        c.beginEditBlock()
        c.select(QTextCursor.SelectionType.Document)
        c.insertText(new)
        c.endEditBlock()
        self.right_tabs.setCurrentIndex(0)
        self.msg(f"编辑区内替换了 {n} 处（点「应用修改」后生效；Ctrl+Z 可撤销）", "ok")

    def find_global(self, *_):
        rx, r = self._find_rx()
        if rx is None:
            return
        if self.pv is None:
            self.msg("预览还没有生成，生成后再查找", "info")
            self.ensure_preview()
            return
        self.right_tabs.setCurrentIndex(1)
        html_scope = r["scope"] == "html"
        lst = self.find_list
        lst.blockSignals(True)
        lst.clear()
        names = self._pv_names()
        total = blocks = 0
        limit = 1000
        for k, it in enumerate(self.pv_items):
            if it.kind != "block":
                continue
            hay = it.html if html_scope else core.plain_of(it.html)
            ms = [m for m in rx.finditer(hay) if m.end() > m.start()]
            if not ms:
                continue
            blocks += 1
            total += len(ms)
            if lst.count() < limit:
                m = ms[0]
                s, e = max(0, m.start() - 20), min(len(hay), m.end() + 20)
                snip = ("…" if s else "") + hay[s:m.start()] + "【" + m.group(0) + "】" + hay[m.end():e] + \
                       ("…" if e < len(hay) else "")
                item = QListWidgetItem(f"{names[it.file]} · 第 {k + 1} 块" + (f"（{len(ms)} 处）" if len(ms) > 1 else "")
                                       + "\n" + snip.replace("\n", " "))
                item.setData(_UR, k)
                lst.addItem(item)
        lst.blockSignals(False)
        self.find_hl = None if html_scope else rx
        self.lbl_find.setText(f"找到 {total} 处，分布在 {blocks} 段" + ("（列表只显示前 1000 段）" if blocks > limit else "")
                              if total else "全书没有找到匹配的内容")
        if self.view_mode == "merged":
            self.render_preview(keep_cursor=True)

    def goto_find_result(self, cur, prev=None):
        if cur is None:
            return
        k = cur.data(_UR)
        if self.edit_dirty:
            self.apply_edit(auto=True)
            QTimer.singleShot(0, self.find_global)   # 序列已变化，刷新结果
            return
        if not isinstance(k, int) or not (0 <= k < len(self.pv_items)):
            return
        if self.view_mode != "merged":
            self.set_view_mode("merged")
        it = self.pv_items[k]
        self.pv_target = ("anchor", it.ids[0]) if it.ids else ("item", k)
        self.pv_before = self.pv_after = PV_WINDOW
        self.render_preview()
        self._load_region_for_target()
        line = self._item_line(k)
        if line is not None:
            self._select_match_in_line(line)
        QTimer.singleShot(0, self.populate_nav)

    def _select_match_in_line(self, line):
        """在编辑区第 line 行选中第一个查找匹配"""
        rx = self.find_hl
        if rx is None:
            return
        blk = self.editor.document().findBlockByNumber(line)
        t = blk.text()
        m = next((x for x in rx.finditer(t) if x.end() > x.start()), None)
        if m is None:
            return
        c = QTextCursor(blk)
        c.setPosition(blk.position() + self._q_index(t, m.start()))
        c.setPosition(blk.position() + self._q_index(t, m.end()), QTextCursor.MoveMode.KeepAnchor)
        self.editor.setTextCursor(c)

    def _highlight(self, h):
        rx = self.find_hl
        parts = core._TAG_SPLIT.split(h)
        for i in range(0, len(parts), 2):
            seg = html.unescape(parts[i])
            if not seg or not rx.search(seg):
                continue
            out, pos = [], 0
            for m in rx.finditer(seg):
                if m.end() == m.start():
                    continue
                out.append(core._min_escape(seg[pos:m.start()]))
                out.append(f'<span style="{HL_STYLE}">{core._min_escape(m.group(0))}</span>')
                pos = m.end()
            out.append(core._min_escape(seg[pos:]))
            parts[i] = "".join(out)
        return "".join(parts)

    def add_rule_from_find(self, *_):
        rx, r = self._find_rx()
        if rx is None:
            return
        if self.pv is None:
            self.msg("预览还没有生成，生成后再替换", "info")
            self.ensure_preview()
            return
        if self.edit_dirty:
            self.apply_edit(auto=True)
        rule = dict(r, id=uuid.uuid4().hex[:8], enabled=True, time=time.strftime("%m-%d %H:%M"))
        self.rules.append(rule)
        n = self._apply_rule_op(rule)
        if not n:
            self.rules.remove(rule)
            self.refresh_rule_list()
            self.msg("全书没有可替换的内容，未添加规则", "warn")
            return
        self.find_hl = None
        self.find_list.clear()
        self.recompute_view()
        self.populate_nav()
        self.render_preview()
        self._load_region_for_target()
        self.lbl_find.setText(f"已替换 {n} 段。规则已保存，可在「修改记录」中停用或删除。")
        self.msg(f"✔ 全书替换完成：「{esc(rule['find'])}」→「{esc(rule['repl']) or '（删除）'}」，影响 {n} 段，已写进工作稿"
                 f"{self._recon_note()}。在「修改记录」里取消勾选这条规则就能撤销。", "ok")

    def refresh_rule_list(self):
        if not hasattr(self, "rule_list"):
            return
        lst = self.rule_list
        lst.blockSignals(True)
        lst.clear()
        for rl in self.rules:
            tags = ("［正则］" if rl.get("regex") else "") + ("［HTML］" if rl.get("scope") == "html" else "") + \
                   ("［区分大小写］" if rl.get("case") else "")
            cnt = self.rule_counts.get(rl.get("id"), 0) if self.pv is not None else None
            kind = rl.get("kind") or "replace"
            if kind == "drop":
                samples = rl.get("samples") or []
                n = len(rl.get("keys") or []) + len(rl.get("dkeys") or [])
                txt = f"［删除重复内容 {n} 种］「{(samples[0] if samples else '')[:24]}」" + ("等" if n > 1 else "")
            elif kind == "fix":
                txt = "［全书自动修复］" + "、".join(core.ISSUE_LABEL.get(c, c).split("（")[0]
                                               for c in (rl.get("codes") or core.FIX_CODES))
            else:
                txt = f"「{rl.get('find')}」→「{rl.get('repl') or '（删除）'}」{tags}"
            if cnt is not None and rl.get("enabled", True):
                txt += f" · 影响 {cnt} 段" if rl.get("op") else " · 已写进工作稿"
            it = QListWidgetItem(txt)
            it.setFlags(Qt.ItemFlag.ItemIsSelectable | Qt.ItemFlag.ItemIsEnabled | Qt.ItemFlag.ItemIsUserCheckable)
            it.setCheckState(CHECKED if rl.get("enabled", True) else UNCHECKED)
            it.setData(_UR, rl.get("id"))
            if (rl.get("kind") or "replace") == "drop":
                it.setToolTip("删除以下内容的所有出现：\n" + "\n".join("· " + s for s in (rl.get("samples") or [])[:30]))
            lst.addItem(it)
        lst.blockSignals(False)
        self.lbl_rules.setText(f"替换规则（{len(self.rules)}）")
        self.right_tabs.setTabText(2, f"修改记录（{len(self.rules) + len(self.history)}）")

    def _after_rules_changed(self, what=None):
        self.recompute_view(rules_changed=True)
        if self.right_tabs.currentIndex() == 3:
            self.run_health(quiet=True, rerender=False)
        self.populate_nav()
        if self.stack.currentIndex() == 1 and self.view_mode == "merged":
            self.render_preview()
            self._load_region_for_target()
        self.show_preview(self.tree.currentItem())
        return False

    def on_rule_item_changed(self, it):
        """勾选 = 写进工作稿；取消勾选 = 把这条规则改过的段落改回去（之后又手动改过的段落保持不变）"""
        rid = it.data(_UR)
        rl = next((x for x in self.rules if x.get("id") == rid), None)
        if rl is None or self.pv is None:
            return
        on = it.checkState() == CHECKED
        if on == bool(rl.get("enabled", True)):
            return
        if self.edit_dirty:
            self.apply_edit(auto=True)
        if not on:
            h = self._hist(rl.get("op"))
            if h is None:
                QTimer.singleShot(0, self.refresh_rule_list)
                self.msg("这条规则是重新打开工程之前加的，替换结果已经写进工作稿，不能再停用（要回到原文可以「按原文件重置」）", "info")
                return
            full, _why = self._revert_entry(h, partial=True)
            rl["enabled"], rl["op"] = False, None
            self._after_rules_changed(rid)
            self.msg(f"已停用规则「{esc(self._rule_label(rl))}」，它改过的段落已改回去"
                     + ("（之后又手动改过的段落保持现在的样子）" if not full else ""), "info")
        else:
            rl["enabled"] = True
            n = self._apply_rule_op(rl)
            self._after_rules_changed(rid)
            self.msg(f"已启用规则「{esc(self._rule_label(rl))}」：影响 {n} 段，已写进工作稿", "info")

    def rule_to_find(self, *_):
        it = self.rule_list.currentItem()
        rl = next((x for x in self.rules if it is not None and x.get("id") == it.data(_UR)), None)
        if rl is None:
            self.msg("请先选择一条规则", "info")
            return
        if (rl.get("kind") or "replace") != "replace":
            self.msg("这条是「体检」生成的规则，不是查找替换规则；可以勾选停用或删除", "info")
            return
        self.ed_find2.setText(rl.get("find") or "")
        self.ed_repl2.setText(rl.get("repl") or "")
        self.chk_f_regex.setChecked(bool(rl.get("regex")))
        self.chk_f_case.setChecked(bool(rl.get("case")))
        self.chk_f_html.setChecked(rl.get("scope") == "html")
        self.right_tabs.setCurrentIndex(1)

    def delete_rule(self, *_):
        it = self.rule_list.currentItem()
        if it is None:
            self.msg("请先选择要删除的规则", "info")
            return
        rid = it.data(_UR)
        rl = next((x for x in self.rules if x.get("id") == rid), None)
        if rl is None:
            return
        if self.edit_dirty:
            self.apply_edit(auto=True)
        h = self._hist(rl.get("op"))
        if h is not None:
            self._revert_entry(h, partial=True)
        self.rules = [x for x in self.rules if x.get("id") != rid]
        self._after_rules_changed(rid)
        self.msg(f"已删除规则「{esc(self._rule_label(rl))}」" + ("，它改过的段落已改回去" if h is not None else
                                                          "（替换结果已经在工作稿里，保持不变）"), "info")

    # ------------------------------------------------------------------ 预览校对页：体检（乱码 / 错误字符串 / 重复页眉页脚）
    def _active_rule_ids(self):
        return [x.get("id") for x in self.rules if x.get("enabled", True)]

    def _on_right_tab(self, idx):
        if idx == 3 and self.health_stale and self.pv is not None:
            self.run_health(quiet=True)

    def run_health(self, *_, quiet=False, announce=False, rerender=True):
        self.health_timer.stop()
        if self.pv is None:
            if not quiet:
                self.msg("预览还没有生成，生成后会自动检查", "info")
                self.ensure_preview()
            return
        t0 = time.time()
        protect = {self._entry_anchor(e) for e in self.toc_states() if e["checked"]} - {None}
        self.issues = core.scan_issues(self.pv_items, self.ignored_issues)
        self.repeats = core.find_repeats(self.pv_items, protect, self.ignored_repeats)
        self.health_stale = False
        old_marks = (self._bad_k, self._rep_k)
        self._bad_k = {x["k"] for x in self.issues}
        self.fill_issue_list()
        self.fill_repeat_list()
        n_fix = sum(1 for x in self.issues if x["fix"] is not None)
        self.lbl_health.setText(f"{len(self.issues)} 段有问题（{n_fix} 段可自动修复）· {len(self.repeats)} 组重复内容 · "
                                f"用时 {time.time() - t0:.1f} 秒")
        total = len(self.issues) + len(self.repeats)
        self.right_tabs.setTabText(3, f"体检（{total}）" if total else "体检 ✓")
        ign = len(self.ignored_issues) + len(self.ignored_repeats)
        self.btn_unignore.setText(f"恢复忽略（{ign}）" if ign else "恢复忽略")
        self.btn_unignore.setEnabled(bool(ign))
        if announce and total:
            self.msg(f"体检：发现 {len(self.issues)} 段疑似乱码 / 错误字符串、{len(self.repeats)} 组反复出现的内容"
                     f"（疑似页眉页脚）。 <a href='health'>查看并处理</a>", "warn")
        elif not quiet:
            self.msg("体检完成：" + (f"{len(self.issues)} 段有问题、{len(self.repeats)} 组重复内容" if total
                                    else "没有发现乱码、错误字符串或重复的页眉页脚 🎉"), "info" if total else "ok")
        if rerender and (self._bad_k, self._rep_k) != old_marks and self.stack.currentIndex() == 1 \
                and self.view_mode == "merged" and self.chk_marks.isChecked():
            self.render_preview(keep_cursor=True)

    def fill_issue_list(self):
        lst = self.issue_list
        code = self.cb_issue_kind.currentData() or ""
        lst.blockSignals(True)
        try:
            lst.clear()
            names = self._pv_names()
            shown = 0
            for idx, x in enumerate(self.issues):
                if code and code not in x["codes"]:
                    continue
                if shown >= 3000:
                    break
                shown += 1
                it = self.pv_items[x["k"]]
                labels = "、".join(core.ISSUE_LABEL[c].split("（")[0] for c in x["codes"])
                fixable = x["fix"] is not None
                item = QListWidgetItem(f"{'🔧' if fixable else '⚠'} {labels}\n"
                                       f"    {names[it.file] if it.file < len(names) else ''} · 第 {x['k'] + 1} 块：{x['snippet']}")
                item.setFlags(Qt.ItemFlag.ItemIsSelectable | Qt.ItemFlag.ItemIsEnabled | Qt.ItemFlag.ItemIsUserCheckable)
                item.setCheckState(UNCHECKED)
                item.setData(_UR, idx)
                if fixable:
                    after = core.plain_of(x["fix"])[:200] if x["fix"] else "（整段删除）"
                    item.setToolTip("可自动修复。修复后：\n" + after)
                    item.setForeground(QBrush(QColor("#b45309")))
                else:
                    item.setToolTip("无法自动修复：可删除整段，或双击后在编辑区手动修改")
                    item.setForeground(QBrush(QColor("#b91c1c")))
                lst.addItem(item)
        finally:
            lst.blockSignals(False)
        extra = f"，列表显示前 {lst.count()} 段" if lst.count() < len(self.issues) and not code else ""
        self.lbl_issues.setText(f"乱码与错误字符串（{len(self.issues)} 段{extra}）")

    def fill_repeat_list(self):
        lst = self.repeat_list
        lst.blockSignals(True)
        try:
            lst.clear()
            for idx, gr in enumerate(self.repeats):
                tag = "（页码类，数字不同也算）" if gr["use_dkey"] else ""
                item = QListWidgetItem(f"{gr['kind']} · ×{gr['count']}（{gr['files']} 个文件）{tag}\n"
                                       f"    「{gr['sample'][:70]}」")
                item.setFlags(Qt.ItemFlag.ItemIsSelectable | Qt.ItemFlag.ItemIsEnabled | Qt.ItemFlag.ItemIsUserCheckable)
                item.setCheckState(CHECKED if gr["checked"] else UNCHECKED)
                item.setData(_UR, idx)
                item.setToolTip(f"出现 {gr['count']} 次，分布在 {gr['files']} 个文件；"
                                f"{int(gr['edge'] * 100)}% 位于文件开头 / 结尾 3 段内"
                                + ("；含网址 / 推广语等特征" if gr["noise"] else ""))
                if gr["checked"]:
                    item.setForeground(QBrush(QColor("#92400e")))
                lst.addItem(item)
        finally:
            lst.blockSignals(False)
        self.lbl_repeats.setText(f"重复出现的内容（{len(self.repeats)} 组，默认勾选 "
                                 f"{sum(1 for g in self.repeats if g['checked'])} 组）")
        self._update_rep_marks()

    def _update_rep_marks(self):
        ks = set()
        for r in range(self.repeat_list.count()):
            it = self.repeat_list.item(r)
            idx = it.data(_UR)
            if it.checkState() == CHECKED and isinstance(idx, int) and idx < len(self.repeats):
                ks.update(self.repeats[idx]["items"])
        self._rep_k = ks

    def _check_list(self, lst, on):
        lst.blockSignals(True)
        try:
            for r in range(lst.count()):
                lst.item(r).setCheckState(CHECKED if on else UNCHECKED)
        finally:
            lst.blockSignals(False)
        if lst is self.repeat_list:
            self._update_rep_marks()

    @staticmethod
    def _targets(lst):
        """勾选的项；没有勾选时用选中的项"""
        out = [lst.item(r).data(_UR) for r in range(lst.count()) if lst.item(r).checkState() == CHECKED]
        if not out:
            out = [it.data(_UR) for it in lst.selectedItems()]
        return [x for x in out if isinstance(x, int)]

    def _health_guard(self):
        """先把编辑区未应用的修改应用掉；应用后序列位置变了，需要重新检查，本次操作取消"""
        if self.edit_dirty:
            self.apply_edit(auto=True)
            self.run_health(quiet=True)
            self.msg("已先应用编辑区的修改，体检结果已刷新，请重新选择后再操作", "info")
            return False
        if self.health_stale:
            self.run_health(quiet=True)
            self.msg("内容已变化，体检结果已刷新，请重新选择后再操作", "info")
            return False
        return True

    def _goto_block(self, k):
        if self.edit_dirty:
            self.apply_edit(auto=True)
            self.run_health(quiet=True)
            return
        if not (0 <= k < len(self.pv_items)):
            return
        if self.view_mode != "merged":
            self.set_view_mode("merged")
        it = self.pv_items[k]
        self.pv_target = ("anchor", it.ids[0]) if it.ids else ("item", k)
        self.pv_before = self.pv_after = PV_WINDOW
        self.render_preview()
        self._load_region_for_target()
        line = self._item_line(k)
        if line is not None:
            self._select_issue_in_line(line)
        QTimer.singleShot(0, self.populate_nav)

    def _select_issue_in_line(self, line):
        blk = self.editor.document().findBlockByNumber(line)
        t = blk.text()
        span = core.line_issue_span(t, core.all_ids(self.pv_items))      # 已链接到注释的角标不算问题
        if span is None:
            return
        a, b = span
        c = QTextCursor(blk)
        c.setPosition(blk.position() + self._q_index(t, a))
        c.setPosition(blk.position() + self._q_index(t, b), QTextCursor.MoveMode.KeepAnchor)
        self.editor.setTextCursor(c)

    def goto_issue(self, cur, prev=None):
        if cur is None or self.health_stale:
            return
        idx = cur.data(_UR)
        if isinstance(idx, int) and idx < len(self.issues):
            self._goto_block(self.issues[idx]["k"])

    def edit_current_issue(self, *_):
        if self.issue_list.currentItem() is None:
            self.msg("请先在列表中选择一段", "info")
            return
        self.right_tabs.setCurrentIndex(0)
        self.editor.setFocus()

    def _add_batch(self, label, changes):
        """体检的批量删除 / 修复：changes = [(序列位置, [新块 html…])]，直接改工作稿（目录跟着变）"""
        if self.pv is None or not changes:
            return False
        ks = {k for k, _n in changes}
        items = self.pv_items
        before = self._toc_views(items, self.id_index, lambda k: k in ks)
        pid = uuid.uuid4().hex[:10]
        ni = list(items)
        for k, newl in sorted(changes, key=lambda x: -x[0]):
            if 0 <= k < len(ni) and ni[k].kind == "block":
                core._replace_span(ni, k, k, list(newl), pid)
        h = self._commit(ni, label, "batch", pid=pid, hint=self._block_index(min(ks)))
        if h is None:
            self.msg("没有需要改的内容", "info")
            return False
        h["toc"] = self._sync_toc_after_body(before, [])
        self.pv_target = ("patch", pid)
        self._refresh_after_health_change()
        self.show_preview(self.tree.currentItem())
        return True

    def _refresh_after_health_change(self):
        self.run_health(quiet=True, rerender=False)
        self.populate_nav()
        if self.stack.currentIndex() == 1 and self.view_mode == "merged":
            self.render_preview()
            self._load_region_for_target()

    def delete_issues(self, *_):
        idxs = self._targets(self.issue_list)
        if not idxs:
            self.msg("请先勾选或选中要删除的段落", "info")
            return
        if not self._health_guard():
            return
        ks = sorted({self.issues[i]["k"] for i in idxs if i < len(self.issues)})
        if self._add_batch(f"删除 {len(ks)} 个问题段落", [(k, []) for k in ks]):
            self.msg(f"✔ 已删除 {len(ks)} 个段落。可在「修改记录」中撤销。", "ok")

    def fix_issues(self, *_):
        idxs = self._targets(self.issue_list)
        if not idxs:
            self.msg("请先勾选或选中要修复的段落", "info")
            return
        if not self._health_guard():
            return
        sel = [self.issues[i] for i in idxs if i < len(self.issues)]
        ok = [x for x in sel if x["fix"] is not None]
        if not ok:
            self.msg("所选段落都无法自动修复（如 �、私用区字符、残留代码），可以删除或双击后手动修改", "warn")
            return
        changes = [(x["k"], [x["fix"]] if x["fix"] else []) for x in sorted(ok, key=lambda x: x["k"])]
        if self._add_batch(f"自动修复 {len(ok)} 个段落", changes):
            skipped = len(sel) - len(ok)
            self.msg(f"✔ 已自动修复 {len(ok)} 个段落" + (f"；{skipped} 段无法自动修复，已保留在列表中" if skipped else "")
                     + "。可在「修改记录」中撤销。", "ok")

    def fix_all_rule(self, *_):
        if self.pv is None:
            self.msg("预览还没有生成", "info")
            return
        if not self._health_guard():
            return
        codes = sorted({c for x in self.issues for c in x["codes"] if c in core.FIX_CODES},
                       key=lambda c: core.FIX_CODES.index(c))
        if not codes:
            self.msg("没有可以自动修复的问题", "info")
            return
        rl = {"id": uuid.uuid4().hex[:8], "kind": "fix", "codes": codes, "enabled": True,
              "time": time.strftime("%m-%d %H:%M")}
        self.rules.append(rl)
        n = self._apply_rule_op(rl)
        self.recompute_view(rules_changed=True)
        self._refresh_after_health_change()
        self.msg(f"✔ 全书自动修复：改动 {n} 段（" + "、".join(core.ISSUE_LABEL[c].split("（")[0] for c in codes)
                 + "）。已保存为规则，可在「修改记录」中停用。", "ok")

    def ignore_issues(self, *_):
        idxs = self._targets(self.issue_list)
        if not idxs:
            self.msg("请先勾选或选中要忽略的段落", "info")
            return
        for i in idxs:
            if i < len(self.issues):
                self.ignored_issues.add(self.pv_items[self.issues[i]["k"]].hash)
        self.run_health(quiet=True)
        self.msg(f"已忽略 {len(idxs)} 段（随工程保存，可点「恢复忽略」）", "info")

    def unignore_health(self, *_):
        self.ignored_issues, self.ignored_repeats = set(), set()
        self.run_health(quiet=True)
        self.msg("已恢复所有忽略的项目", "info")

    def goto_repeat(self, cur, prev=None):
        if cur is None or self.health_stale:
            return
        idx = cur.data(_UR)
        if isinstance(idx, int) and idx < len(self.repeats):
            self._rep_pos = 0
            self._goto_block(self.repeats[idx]["items"][0])

    def repeat_step(self, d):
        cur = self.repeat_list.currentItem()
        idx = cur.data(_UR) if cur is not None else None
        if not isinstance(idx, int) or idx >= len(self.repeats) or self.health_stale:
            self.msg("请先在列表中选择一组", "info")
            return
        ks = self.repeats[idx]["items"]
        self._rep_pos = (self._rep_pos + d) % len(ks)
        self._goto_block(ks[self._rep_pos])
        self.msg(f"第 {self._rep_pos + 1} / {len(ks)} 处：「{esc(self.repeats[idx]['sample'][:40])}」", "info")

    def delete_repeats(self, *_):
        idxs = [i for i in self._targets(self.repeat_list) if i < len(self.repeats)]
        if not idxs:
            self.msg("请先勾选要删除的重复内容", "info")
            return
        if not self._health_guard():
            return
        keys, dkeys, samples = [], [], []
        for i in idxs:
            gr = self.repeats[i]
            if gr["use_dkey"]:
                dkeys.append(gr["gkey"])
            else:
                keys.extend(gr["keys"])
            samples.append(gr["sample"][:60])
        rl = {"id": uuid.uuid4().hex[:8], "kind": "drop", "keys": sorted(set(keys)), "dkeys": sorted(set(dkeys)),
              "samples": samples, "enabled": True, "time": time.strftime("%m-%d %H:%M")}
        self.rules.append(rl)
        n = self._apply_rule_op(rl)
        self.recompute_view(rules_changed=True)
        self._refresh_after_health_change()
        self.msg(f"✔ 已批量删除 {len(idxs)} 组重复内容，共 {n} 段，已写进工作稿。"
                 f"在「修改记录」里取消勾选这条规则就能恢复。", "ok")

    def ignore_repeats(self, *_):
        idxs = [i for i in self._targets(self.repeat_list) if i < len(self.repeats)]
        if not idxs:
            self.msg("请先勾选或选中要忽略的组", "info")
            return
        for i in idxs:
            self.ignored_repeats.add(self.repeats[i]["gkey"])
        self.run_health(quiet=True)
        self.msg(f"已忽略 {len(idxs)} 组（随工程保存，可点「恢复忽略」）", "info")

    def quick(self, op):
        if self.edit_mode != "text":
            self.msg("快捷排版只用于「文本」模式；HTML 模式请直接修改标签", "info")
            return
        if self.edit_region is None:
            return
        ed = self.editor
        doc = ed.document()
        cur = ed.textCursor()
        b0 = doc.findBlock(cur.selectionStart()).blockNumber()
        b1 = doc.findBlock(cur.selectionEnd()).blockNumber()
        if op in ("bold", "italic") and cur.hasSelection() and b0 == b1:
            sel = cur.selectedText()
            tag = "b" if op == "bold" else "i"
            if sel.strip():
                cur.insertText(f"<{tag}>{sel}</{tag}>")
                ed.setFocus()
            return
        lines = ed.toPlainText().split("\n")
        res = self._line_op(op, lines, b0, b1)
        if res is None:
            return
        new_lines, focus = res
        c = QTextCursor(doc)
        c.beginEditBlock()
        c.select(QTextCursor.SelectionType.Document)
        c.insertText("\n".join(new_lines))
        c.endEditBlock()
        blk = doc.findBlockByNumber(max(0, min(focus, doc.blockCount() - 1)))
        ed.setTextCursor(QTextCursor(blk))
        ed.setFocus()

    @staticmethod
    def _plain_line(l):
        s = re.sub(r"^#{1,6}\s+", "", l.strip())
        if s.startswith("\\"):
            s = s[1:]
        m = re.fullmatch(r"<p[^>]*>(.*)</p>", s)
        if m and "<" not in m.group(1):
            s = html.unescape(m.group(1))
        return s

    @staticmethod
    def _inline_html(line):
        """文本模式的一行 → 可放进 <p> 的行内 HTML（纯文字转义，已含行内标签的保留）"""
        s = re.sub(r"^#{1,6}\s+", "", line.strip())
        m = re.fullmatch(r"<p[^>]*>(.*)</p>", s)
        if m:
            return m.group(1)
        if s.startswith("\\"):
            return esc(s[1:])
        return s if core._INLINE_TAG_RE.search(s) else esc(s)

    def _join_text(self, a, b):
        a = a.rstrip()
        b = self._plain_line(b)
        sep = " " if (a and b and re.match(r"[A-Za-z0-9]", a[-1]) and re.match(r"[A-Za-z0-9]", b[0])) else ""
        return a + sep + b

    def _line_op(self, op, lines, b0, b1):
        def is_content(l):
            s = l.strip()
            return bool(s) and not s.startswith(core.SEAM_LINE_PREFIX)

        rng = range(b0, min(b1, len(lines) - 1) + 1)
        if op in ("h1", "h2", "h3"):
            n = int(op[1])
            for i in rng:
                if is_content(lines[i]) and not lines[i].lstrip().startswith("!["):
                    lines[i] = "#" * n + " " + self._plain_line(lines[i])
            return lines, b0
        if op == "body":
            for i in rng:
                if is_content(lines[i]) and not lines[i].lstrip().startswith("!["):
                    lines[i] = core._escape_line(self._plain_line(lines[i]))
            return lines, b0
        if op == "center":
            for i in rng:
                if is_content(lines[i]) and not lines[i].lstrip().startswith("!["):
                    lines[i] = f'<p class="center">{self._inline_html(lines[i])}</p>'
            return lines, b0
        if op == "quote":
            for i in rng:
                if is_content(lines[i]) and not lines[i].lstrip().startswith("!["):
                    lines[i] = f'<blockquote><p>{self._inline_html(lines[i])}</p></blockquote>'
            return lines, b0
        if op in ("bold", "italic"):
            tag = "b" if op == "bold" else "i"
            for i in rng:
                s = lines[i].strip()
                if is_content(s) and not s.startswith(("#", "![", "<p", "<h", "<div", "<blockquote", "<table")):
                    lines[i] = f"<{tag}>{self._inline_html(s)}</{tag}>"
            return lines, b0
        if op == "delete":
            keep = [l for i, l in enumerate(lines) if not (b0 <= i <= b1 and is_content(l))]
            return keep, b0
        if op == "join":
            i = b1
            if i >= len(lines) or not is_content(lines[i]):
                self.msg("请把光标放在要合并的段落上", "info")
                return None
            j = next((k for k in range(i + 1, len(lines)) if is_content(lines[k])), None)
            if j is None:
                self.msg("后面没有可合并的段落了", "info")
                return None
            lines[i] = self._join_text(lines[i], lines[j])
            del lines[j]
            return lines, i
        if op == "seam":
            s = next((k for k, l in enumerate(lines) if l.strip().startswith(core.SEAM_LINE_PREFIX)), None)
            if s is None:
                self.msg("当前范围内没有接缝标记（⟦…⟧）", "info")
                return None
            i = next((k for k in range(s - 1, -1, -1) if is_content(lines[k])), None)
            j = next((k for k in range(s + 1, len(lines)) if is_content(lines[k])), None)
            if i is None or j is None:
                self.msg("接缝某一侧没有段落", "info")
                return None
            lines[i] = self._join_text(lines[i], lines[j])
            del lines[j]
            return lines, i
        return None

    # ------------------------------------------------------------------ 信号连接
    def _connect(self):
        fl = self.file_list
        fl.pathsDropped.connect(self.add_paths)
        fl.orderChanged.connect(self.files_changed)
        m = fl.model()
        m.rowsInserted.connect(self.files_changed)
        m.rowsRemoved.connect(self.files_changed)
        m.rowsMoved.connect(self.files_changed)
        fl.itemDoubleClicked.connect(self.open_file_item)

        self.cb_title.lineEdit().textEdited.connect(self._title_edited)
        self.cb_title.activated.connect(self._title_edited)
        self.cb_title.editTextChanged.connect(self.on_meta_changed)
        self.cb_author.lineEdit().textEdited.connect(self._author_edited)
        self.cb_author.activated.connect(self._author_edited)
        self.cb_author.editTextChanged.connect(self.on_meta_changed)
        self.ed_output.textEdited.connect(self._output_edited)

        self.cover_view.clicked.connect(self.choose_cover)
        self.cover_view.imageDropped.connect(self.set_cover_from_file)

        for w in (self.ed_csel, self.ed_rsel, self.ed_rtext, self.ed_regex, self.ed_inc, self.ed_exc):
            w.textChanged.connect(self.on_options_changed)
        self.cb_notes.currentIndexChanged.connect(self.on_options_changed)
        self.cb_pseudo.currentIndexChanged.connect(self.on_options_changed)
        self.cb_chinese.currentIndexChanged.connect(self.on_chinese_changed)
        self.cb_chinese.currentIndexChanged.connect(self.on_options_changed)
        self.sp_inclv.valueChanged.connect(self.on_options_changed)
        self.cb_enc.currentTextChanged.connect(self.on_options_changed)
        for w in (self.chk_navlinks, self.chk_br, self.chk_strip, self.chk_srccss, self.chk_dropdup, self.chk_sync, self.chk_join,
                  self.chk_sep, self.chk_cjkp, self.chk_front, self.chk_fonts, self.chk_regex, self.chk_promote, self.chk_suggest, self.chk_keeptoc, self.chk_indent, self.chk_tocpage,
                  self.chk_chapnew, self.chk_embed, self.chk_remote, self.chk_style, *self.chk_h):
            w.toggled.connect(self.on_options_changed)
        self.sp_maxlen.valueChanged.connect(self.on_options_changed)
        self.cb_split.currentIndexChanged.connect(self.on_options_changed)
        self.cb_font.currentIndexChanged.connect(self.on_options_changed)
        self.chk_font_h.toggled.connect(self.on_options_changed)
        self.chk_font_front.toggled.connect(self.on_options_changed)
        self.ed_css.textChanged.connect(self.on_options_changed)
        self.chk_auto.toggled.connect(self.on_auto_toggled)

        t = self.tree
        t.itemChanged.connect(self.on_tree_item_changed)
        t.currentItemChanged.connect(self.show_preview)
        t.itemDoubleClicked.connect(lambda it, col: None if self._toc_guard() else self.tree.editItem(it, 0))
        t.shiftLevel.connect(self.shift_level)
        t.toggleSelected.connect(self.toggle_selected)
        t.uncheckSelected.connect(self.uncheck_selected)
        t.deleteRequested.connect(self.delete_toc_items)
        t.renameRequested.connect(self.rename_current)
        t.headingRequested.connect(self.set_heading)
        t.customContextMenuRequested.connect(self.toc_context_menu)
        self.sug_tree.currentItemChanged.connect(self.goto_suggestion)
        self.sug_tree.itemDoubleClicked.connect(lambda it, col: self.apply_suggestions(items=[it]))
        self.sug_tree.customContextMenuRequested.connect(self.sug_context_menu)
        self.cb_tag_bulk.activated.connect(self.bulk_heading)
        self.ed_filter.textChanged.connect(self.apply_filter)
        self.cb_show.currentIndexChanged.connect(self.apply_filter)
        self.cb_level_pick.activated.connect(self.pick_level)
        self.ed_find.returnPressed.connect(self.do_replace)
        self.ed_repl.returnPressed.connect(self.do_replace)
        self.preview.anchorClicked.connect(self.on_preview_link)
        self.banner.linkActivated.connect(self.on_msg_link)
        self.lbl_toc_lock.linkActivated.connect(lambda *_: self.unlock_toc())
        self.msgbar.linkActivated.connect(self.on_msg_link)
        self.btn_log.toggled.connect(self.log_view.setVisible)

        def sc(key, fn, widget=None):
            s = QShortcut(QKeySequence(key), widget or self)
            if widget is not None:
                s.setContext(Qt.ShortcutContext.WidgetShortcut)
            s.activated.connect(fn)
            return s

        sc("Ctrl+O", self.add_files_dialog)
        sc("Ctrl+Shift+O", self.add_folder_dialog)
        sc("Ctrl+S", self.save_project_dialog)
        sc("Ctrl+Return", self.start_build)
        sc("Ctrl+Enter", self.start_build)
        sc("F5", self.on_f5)
        sc("Ctrl+1", lambda: self.set_page(0))
        sc("Ctrl+2", lambda: self.set_page(1))
        sc("F3", lambda: self._on_pv(lambda: self.next_issue(1)))
        sc("Shift+F3", lambda: self._on_pv(lambda: self.next_issue(-1)))
        sc("Ctrl+M", lambda: self._on_pv(self.toggle_checked))
        sc("Ctrl+Shift+Return", lambda: self._on_pv(self.apply_edit))
        sc("Ctrl+Shift+Enter", lambda: self._on_pv(self.apply_edit))
        sc("Alt+Down", lambda: self._on_pv(lambda: self.nav_step(1)))
        sc("Alt+Up", lambda: self._on_pv(lambda: self.nav_step(-1)))
        sc("Ctrl+=", lambda: self._on_pv(lambda: self.viewer.zoom(1)))
        sc("Ctrl+-", lambda: self._on_pv(lambda: self.viewer.zoom(-1)))
        sc("Ctrl+F", self.on_ctrl_f)
        sc("Ctrl+H", self.on_ctrl_h)
        sc("Delete", self.remove_selected, self.file_list)
        sc("Delete", self.delete_issues, self.issue_list)

    # ------------------------------------------------------------------ 消息 / 日志
    def msg(self, text, kind="info"):
        bg, fg = MSG_COLORS.get(kind, MSG_COLORS["info"])
        self.msgbar.setStyleSheet(
            f"QLabel#MsgBar {{ background: {bg}; color: {fg}; border-radius: 5px; padding: 6px 10px; }}")
        self.msgbar.setText(text)
        plain = html.unescape(re.sub(r"<[^>]+>", "", text))
        self.log(plain)

    def log(self, text):
        text = str(text)
        if text.startswith(("⚠", "✖")):
            self._warn_count += 1
        self.log_view.appendPlainText(time.strftime("%H:%M:%S  ") + text)

    def on_msg_link(self, link):
        if link == "scan":
            self.start_scan()
        elif link == "reset":
            self.reset_to_source()
        elif link == "log":
            self.btn_log.setChecked(True)
        elif link == "folder" and self.last_output:
            self.reveal(self.last_output)
        elif link == "file" and self.last_output:
            QDesktopServices.openUrl(QUrl.fromLocalFile(self.last_output))
        elif link == "preview" and self.last_output:
            self.epub = None
            self.load_epub(self.last_output, quiet=True)
            self.set_view_mode("epub")
            self.set_page(1)
        elif link == "patches":
            self.set_page(1)
            self.right_tabs.setCurrentIndex(2)
            self.patch_list.setFocus()
        elif link == "health":
            self.set_page(1)
            self.right_tabs.setCurrentIndex(3)
        elif link == "sug":
            self.set_page(0)
            self.run_suggest(show=True)
        elif link == "xfolder" and self.last_export:
            self.reveal(self.last_export)
        elif link == "xfile" and self.last_export:
            QDesktopServices.openUrl(QUrl.fromLocalFile(self.last_export))
        elif link == "restore":
            self.load_project(self.session_path())
            self.project_path = None

    def reveal(self, path):
        try:
            if sys.platform.startswith("win"):
                subprocess.Popen(["explorer", "/select,", os.path.normpath(path)])
            elif sys.platform == "darwin":
                subprocess.Popen(["open", "-R", path])
            else:
                QDesktopServices.openUrl(QUrl.fromLocalFile(os.path.dirname(path)))
        except Exception:
            QDesktopServices.openUrl(QUrl.fromLocalFile(os.path.dirname(path)))

    # ------------------------------------------------------------------ 文件列表
    def files(self):
        fl = self.file_list
        return [fl.item(i).data(PATH_ROLE) for i in range(fl.count())]

    def files_changed(self, *_):
        self.files_timer.start()

    def on_files_changed(self):
        fl = self.file_list
        n = fl.count()
        for i in range(n):
            it = fl.item(i)
            p = it.data(PATH_ROLE)
            it.setText(f"{i + 1:>3}.  {os.path.basename(p)}")
            if not os.path.isfile(p):
                it.setForeground(QBrush(QColor("#dc2626")))
                it.setToolTip(f"{p}\n⚠ 文件不存在")
            else:
                it.setData(int(Qt.ItemDataRole.ForegroundRole), None)
                if "⚠" in (it.toolTip() or ""):
                    it.setToolTip(p)
        self.lbl_files.setText(f"① 源文件（{n}）")
        self.update_output_default()
        self.update_stale()
        if self._loading:
            return
        if self.chk_auto.isChecked() and not self._doc_locked():
            if n == 0 or core.scan_signature(self.files(), self.get_options()) != self.scan_sig:
                self.scan_timer.start()

    def _last_dir(self):
        d = self.settings.value("last_dir") or ""
        return d if d and os.path.isdir(d) else os.path.expanduser("~")

    def _walk_dir(self, d):
        """文件夹内的 HTML（含子文件夹）；没有 HTML 时取其中的 JSON 源文件（不含工程文件），再没有取 EPUB"""
        out, jsons, epubs = [], [], []
        for dp, dns, fns in os.walk(d):
            dns[:] = sorted([x for x in dns if not re.search(r"[._](files|archivos|fichiers|dateien|images)$", x, re.I)],
                            key=core.file_sort_key)
            for f in sorted(fns, key=core.file_sort_key):
                low = f.lower()
                if low.endswith(core.HTML_EXTS):
                    out.append(os.path.join(dp, f))
                elif low.endswith(core.JSON_EXTS) and not low.endswith(".h2e.json"):
                    jsons.append(os.path.join(dp, f))
                elif low.endswith(core.EPUB_EXTS):
                    epubs.append(os.path.join(dp, f))
        if not out:
            out = [p for p in jsons if not self._is_project_file(p)]
        if not out:
            out = epubs
        return out

    @staticmethod
    def _is_project_file(path):
        """区分本程序的工程文件（.h2e.json，含 files 列表）和 JSON 源文件（章节内容）"""
        low = path.lower()
        if low.endswith(".h2e.json"):
            return True
        if not low.endswith(".json"):
            return False
        try:
            if os.path.getsize(path) > 30 * 1024 * 1024:
                return False
            with open(path, encoding="utf-8-sig") as fh:
                d = json.load(fh)
        except Exception:  # noqa
            return False
        return isinstance(d, dict) and isinstance(d.get("files"), list) and d.get("app") == "html2epub" \
            and "chapters" not in d

    def add_paths(self, paths):
        htmls, images, projects = [], [], []
        for p in paths:
            if not p:
                continue
            if os.path.isdir(p):
                htmls.extend(self._walk_dir(p))
                continue
            low = p.lower()
            if low.endswith(core.HTML_EXTS):
                htmls.append(p)
            elif low.endswith(core.IMAGE_EXTS):
                images.append(p)
            elif low.endswith(core.JSON_EXTS):
                (projects if self._is_project_file(p) else htmls).append(p)
            elif low.endswith(core.EPUB_EXTS):
                htmls.append(p)
        if projects:
            self.load_project(projects[0])
            return
        old = self.files()
        existing = {core._norm_path(x) for x in old}
        new_paths = []
        for p in htmls:
            k = core._norm_path(p)
            if k in existing:
                continue
            existing.add(k)
            new_paths.append(os.path.abspath(p))
        added = len(new_paths)
        note = ""
        # 列表原本是空的、加进来的第一个是 EPUB：重新编辑这本书 → 书名、作者、封面、上次的输出设置都从 EPUB 里取
        epub_first = bool(not old and new_paths and new_paths[0].lower().endswith(core.EPUB_EXTS))
        if new_paths and self.chk_autosort.isChecked():
            key = core.file_sort_key
            if old == sorted(old, key=key):      # 原列表本来就是按数字排好的 → 整体重排
                self._reorder(sorted(old + new_paths, key=key))
                note = "，已按数字排序"
            else:                                # 原列表手动调整过顺序 → 不打乱，新文件排序后追加
                self._reorder(old + sorted(new_paths, key=key))
                note = "（列表顺序曾手动调整，新文件已按数字排序后追加到末尾）"
        else:
            for p in new_paths:
                it = QListWidgetItem(os.path.basename(p))
                it.setData(PATH_ROLE, p)
                it.setToolTip(p)
                self.file_list.addItem(it)
        epub_note = self.import_epub_info(self.files()[0]) if epub_first else ""
        if images:
            self.set_cover_from_file(images[0])
        if added:
            self.settings.setValue("last_dir", os.path.dirname(new_paths[0]))
            skipped = len(htmls) - added
            kset = []
            for exts, name in ((core.HTML_EXTS, "HTML"), (core.JSON_EXTS, "JSON"), (core.EPUB_EXTS, "EPUB")):
                if any(p.lower().endswith(exts) for p in new_paths):
                    kset.append(name)
            kinds = " / ".join(kset) or "源"
            self.msg(f"已添加 {added} 个 {kinds} 文件" + (f"（跳过 {skipped} 个重复）" if skipped else "") + note
                     + epub_note + "，正在自动识别…" * self.chk_auto.isChecked(), "info")
        elif htmls:
            self.msg("这些文件已经在列表中了", "warn")
        elif not images:
            self.msg("没有找到可添加的源文件（支持 .html / .htm / .xhtml / .shtml / .json / .jsonl / .epub）", "warn")
        self.files_changed()

    # 随 EPUB 保存的设置里，重新导入时只恢复「输出」这部分：
    # 识别设置（正文选择器、章节正则等）是针对原始网页的，套到 EPUB 上反而会出错
    EPUB_RESTORE_FIELDS = ("split_mode", "chapter_new_page", "text_indent", "toc_page", "embed_images", "keep_inline_style", "custom_css")

    def import_epub_info(self, path):
        """导入 EPUB 重新编辑：填好书名、作者、语言、出版者、简介、标签、UUID、封面；
        本程序生成的 EPUB 还恢复上次的输出设置。输出路径默认就是原文件（生成前会确认覆盖）。返回给提示栏的说明文字"""
        try:
            info = core.epub_book_info(path)
        except Exception as e:  # noqa
            self.log(f"⚠ 读取 EPUB 书籍信息失败：{os.path.basename(path)}（{e}）")
            return "（没能读取书籍信息）"
        m = info.get("meta") or {}
        restored = False
        prev = self._loading
        self._loading = True
        try:
            if m.get("title"):
                self.meta_titles = [m["title"]] + [t for t in self.meta_titles if t != m["title"]]
                self.title_edited = True
                self._fill_combo(self.cb_title, self.meta_titles, False)
            if m.get("author"):
                self.meta_authors = [m["author"]] + [a for a in self.meta_authors if a != m["author"]]
                self.author_edited = True
                self._fill_combo(self.cb_author, self.meta_authors, False)
            if m.get("language"):
                self.cb_lang.setCurrentText(m["language"])
            self.ed_publisher.setText(m.get("publisher") or "")
            self.ed_tags.setText("，".join(m.get("tags") or []))
            self.ed_desc.setPlainText(m.get("description") or "")
            if m.get("uuid"):
                self.book_uuid = m["uuid"]          # 沿用原书 UUID：阅读器里的阅读进度、书架条目不会丢
            proj = info.get("project") or {}
            po = proj.get("options") if isinstance(proj, dict) else None
            if isinstance(po, dict):
                cur = self.get_options()
                for k in self.EPUB_RESTORE_FIELDS:
                    if k in po and hasattr(cur, k):
                        setattr(cur, k, po[k])
                        restored = True
                self.set_options(cur)
            self.output_edited = True
            self.ed_output.setText(os.path.abspath(path))
        finally:
            self._loading = prev
        got_cover = False
        cov = info.get("cover")
        if cov:
            got_cover = self._set_cover_data(cov[0], "file", "来自原 EPUB：" + os.path.basename(path))
        self.on_meta_changed()
        parts = ["书名、作者、简介"] + ["封面"] * got_cover + ["上次的输出设置"] * restored
        note = "；已从 EPUB 读取" + "、".join(parts)
        if not info.get("own"):
            note += "（这本不是本程序生成的，目录按它自带的目录识别）"
        return note + "；默认保存回原文件，生成前会先确认"

    @staticmethod
    def _backup_path(path):
        base, ext = os.path.splitext(path)
        cand = f"{base}.bak{ext}"
        k = 2
        while os.path.exists(cand):
            cand = f"{base}.bak{k}{ext}"
            k += 1
        return cand

    def add_files_dialog(self, *_):
        paths, _f = QFileDialog.getOpenFileNames(
            self, "添加 HTML / JSON / EPUB 文件", self._last_dir(),
            "源文件 (*.html *.htm *.xhtml *.xht *.shtml *.json *.jsonl *.epub);;HTML 文件 (*.html *.htm *.xhtml *.xht *.shtml);;"
            "JSON 文件 (*.json *.jsonl);;EPUB 电子书（重新编辑） (*.epub);;所有文件 (*)")
        if paths:
            self.add_paths(paths)

    def add_folder_dialog(self, *_):
        d = QFileDialog.getExistingDirectory(self, "添加文件夹（包含子文件夹）", self._last_dir())
        if d:
            self.add_paths([d])

    def _selected_rows(self):
        return sorted(self.file_list.row(it) for it in self.file_list.selectedItems())

    def move_selected(self, delta):
        fl = self.file_list
        rows = self._selected_rows()
        n = fl.count()
        if not rows or (delta < 0 and rows[0] == 0) or (delta > 0 and rows[-1] == n - 1):
            return
        for r in (rows if delta < 0 else list(reversed(rows))):
            it = fl.takeItem(r)
            fl.insertItem(r + delta, it)
        fl.clearSelection()
        for r in rows:
            fl.item(r + delta).setSelected(True)
        self.files_changed()

    def _reorder(self, paths):
        fl = self.file_list
        items = {fl.item(i).data(PATH_ROLE): fl.item(i).toolTip() for i in range(fl.count())}
        fl.clear()
        for p in paths:
            it = QListWidgetItem(os.path.basename(p))
            it.setData(PATH_ROLE, p)
            it.setToolTip(items.get(p, p))
            fl.addItem(it)
        self.files_changed()

    def sort_files(self, *_):
        self._reorder(sorted(self.files(), key=core.file_sort_key))
        self.msg("已按文件名中的数字排序", "info")

    def reverse_files(self, *_):
        self._reorder(list(reversed(self.files())))

    def remove_selected(self, *_):
        rows = self._selected_rows()
        for r in reversed(rows):
            self.file_list.takeItem(r)
        if rows:
            self.msg(f"已移除 {len(rows)} 个文件", "info")
        self.files_changed()

    def clear_files(self, *_):
        self.file_list.clear()
        self.files_changed()

    def open_file_item(self, it):
        QDesktopServices.openUrl(QUrl.fromLocalFile(it.data(PATH_ROLE)))

    # ------------------------------------------------------------------ 选项
    def get_options(self):
        o = core.Options()
        o.encoding = self.cb_enc.currentText().strip() or "自动"
        o.content_selector = self.ed_csel.text().strip()
        o.remove_selectors = self.ed_rsel.text().strip()
        o.remove_text_regex = self.ed_rtext.text().strip()
        o.notes_mode = self.cb_notes.currentData() or "keep"
        o.clean_nav_links = self.chk_navlinks.isChecked()
        o.br_to_p = self.chk_br.isChecked()
        o.strip_leading_space = self.chk_strip.isChecked()
        o.use_source_css = self.chk_srccss.isChecked()
        o.drop_dup_headings = self.chk_dropdup.isChecked()
        o.sync_titles = self.chk_sync.isChecked()
        o.join_broken = self.chk_join.isChecked()
        o.file_separator = self.chk_sep.isChecked()
        o.cjk_punct = self.chk_cjkp.isChecked()
        o.front_matter = self.chk_front.isChecked()
        o.keep_fonts = self.chk_fonts.isChecked()
        o.pseudo_heading = self.cb_pseudo.currentData() or "auto"
        o.chinese_convert = self.cb_chinese.currentData() or "none"
        o.heading_levels = [k + 1 for k, cb in enumerate(self.chk_h) if cb.isChecked()]
        o.use_regex = self.chk_regex.isChecked()
        o.chapter_regex = self.ed_regex.text()
        o.regex_max_len = self.sp_maxlen.value()
        o.promote_regex = self.chk_promote.isChecked()
        o.suggest_headings = self.chk_suggest.isChecked()
        o.keep_epub_toc = self.chk_keeptoc.isChecked()
        o.heading_include = self.ed_inc.text().strip()
        o.include_level = self.sp_inclv.value()
        o.heading_exclude = self.ed_exc.text().strip()
        o.split_mode = self.cb_split.currentData() or "level1"
        o.chapter_new_page = self.chk_chapnew.isChecked()
        o.text_indent = self.chk_indent.isChecked()
        o.body_font = self.cb_font.currentData() or ""
        o.body_font_headings = self.chk_font_h.isChecked()
        o.body_font_front = self.chk_font_front.isChecked()
        o.toc_page = self.chk_tocpage.isChecked()
        o.embed_images = self.chk_embed.isChecked()
        o.download_remote = self.chk_remote.isChecked()
        o.keep_inline_style = self.chk_style.isChecked()
        o.custom_css = self.ed_css.toPlainText()
        return o

    def set_options(self, o):
        prev = self._loading
        self._loading = True
        try:
            self.cb_enc.setCurrentText(o.encoding or "自动")
            self.ed_csel.setText(o.content_selector or "")
            self.ed_rsel.setText(o.remove_selectors or "")
            self.ed_rtext.setText(o.remove_text_regex or "")
            self.cb_notes.setCurrentIndex(max(0, self.cb_notes.findData(getattr(o, "notes_mode", "keep") or "keep")))
            self.chk_navlinks.setChecked(bool(o.clean_nav_links))
            self.chk_br.setChecked(bool(o.br_to_p))
            self.chk_strip.setChecked(bool(o.strip_leading_space))
            self.chk_srccss.setChecked(bool(getattr(o, "use_source_css", True)))
            self.chk_dropdup.setChecked(bool(o.drop_dup_headings))
            self.chk_sync.setChecked(bool(o.sync_titles))
            self.chk_join.setChecked(bool(o.join_broken))
            self.chk_sep.setChecked(bool(o.file_separator))
            self.chk_cjkp.setChecked(bool(getattr(o, "cjk_punct", True)))
            self.chk_front.setChecked(bool(getattr(o, "front_matter", True)))
            self.chk_fonts.setChecked(bool(getattr(o, "keep_fonts", True)))
            self.cb_pseudo.setCurrentIndex(max(0, self.cb_pseudo.findData(getattr(o, "pseudo_heading", "auto") or "auto")))
            self.cb_chinese.setCurrentIndex(max(0, self.cb_chinese.findData(getattr(o, "chinese_convert", "none") or "none")))
            levels = {int(x) for x in (o.heading_levels or [])}
            for k, cb in enumerate(self.chk_h):
                cb.setChecked(k + 1 in levels)
            self.chk_regex.setChecked(bool(o.use_regex))
            self.ed_regex.setText(o.chapter_regex or "")
            self.sp_maxlen.setValue(int(o.regex_max_len or 40))
            self.chk_promote.setChecked(bool(o.promote_regex))
            self.chk_suggest.setChecked(bool(getattr(o, "suggest_headings", True)))
            self.chk_keeptoc.setChecked(bool(getattr(o, "keep_epub_toc", False)))
            self.ed_inc.setText(getattr(o, "heading_include", "") or "")
            self.sp_inclv.setValue(max(1, min(6, int(getattr(o, "include_level", 1) or 1))))
            self.ed_exc.setText(getattr(o, "heading_exclude", "") or "")
            idx = self.cb_split.findData(o.split_mode)
            self.cb_split.setCurrentIndex(max(0, idx))
            self.chk_chapnew.setChecked(bool(getattr(o, "chapter_new_page", True)))
            self.chk_indent.setChecked(bool(o.text_indent))
            self.cb_font.setCurrentIndex(max(0, self.cb_font.findData(getattr(o, "body_font", "") or "")))
            self.chk_font_h.setChecked(bool(getattr(o, "body_font_headings", False)))
            self.chk_font_front.setChecked(bool(getattr(o, "body_font_front", False)))
            self.chk_tocpage.setChecked(bool(o.toc_page))
            self.chk_embed.setChecked(bool(o.embed_images))
            self.chk_remote.setChecked(bool(o.download_remote))
            self.chk_style.setChecked(bool(o.keep_inline_style))
            self.ed_css.setPlainText(o.custom_css or "")
        finally:
            self._loading = prev
        self.chk_remote.setEnabled(self.chk_embed.isChecked())
        self.ed_regex.setEnabled(self.chk_regex.isChecked())
        self._validate_regex_fields()

    def reset_options(self, *_):
        self.set_options(core.Options())
        self.on_options_changed()
        self.msg("处理选项已恢复默认", "info")

    def reset_regex(self, *_):
        self.ed_regex.setText(core.DEFAULT_CHAPTER_RE)
        self.chk_regex.setChecked(True)

    def _mark(self, w, ok, tip=None):
        if bool(w.property("invalid")) != (not ok):
            w.setProperty("invalid", not ok)
            w.style().unpolish(w)
            w.style().polish(w)
        if tip is not None:
            w.setToolTip(tip)

    def _validate_regex_fields(self):
        ok_all = True
        for w, tip in ((self.ed_regex, "匹配段落文字（忽略大小写）"), (self.ed_rtext, "文字匹配该正则的短段落会被删除"),
                       (self.ed_inc, "匹配的短段落一律识别为标题"), (self.ed_exc, "文字匹配的条目一律不作为标题")):
            t = w.text()
            if not t.strip():
                self._mark(w, True, tip)
                continue
            try:
                re.compile(t)
                self._mark(w, True, tip)
            except re.error as e:
                self._mark(w, False, f"正则错误：{e}")
                ok_all = False
        return ok_all

    def on_options_changed(self, *_):
        if self._loading:
            return
        self.chk_remote.setEnabled(self.chk_embed.isChecked())
        self.ed_regex.setEnabled(self.chk_regex.isChecked())
        ok = self._validate_regex_fields()
        self.update_stale()
        if ok and self.chk_auto.isChecked() and self.files() and not self._doc_locked() and \
                core.scan_signature(self.files(), self.get_options()) != self.scan_sig:
            self.scan_timer.start()
        elif ok and not self._doc_locked() and self._doc_settings_changed():
            self.doc_timer.start()

    def on_chinese_changed(self, *_):
        """用户切换繁简转换：没装 OpenCC 时马上提示；书籍语言跟着改成 zh-CN / zh-TW（只改中文语言代码）"""
        if self._loading:
            return
        mode = self.cb_chinese.currentData() or "none"
        if mode == "none":
            return
        err = core.chinese_error(mode)
        if err:
            self.msg(f"⚠ {esc(err)}，这次不会做繁简转换。请运行 setup_env.bat（或 start.bat 里的「准备环境」）补装，"
                     "或执行 pip install opencc-python-reimplemented，装好后重新打开程序。", "warn")
            return
        lang = getattr(core, "CHINESE_LANG", {}).get(mode)
        cur = self.cb_lang.currentText().strip()
        if lang and cur != lang and (not cur or cur.lower().startswith("zh")):
            self.cb_lang.setCurrentText(lang)
            self.log(f"ℹ 繁简转换：书籍语言改为 {lang}")

    def on_auto_toggled(self, on):
        if on:
            self.on_options_changed()

    def update_stale(self):
        files = self.files()
        self.update_pv_banner()
        if self._doc_locked():
            if self._doc_settings_changed():
                self.banner.setText("ℹ 文件列表或正文处理选项改过了。工作稿保留你在软件里的全部修改，不受影响；新的文件 / 选项要 "
                                    "<a href='reset'>按原文件重置</a> 后才会用上（会丢弃软件里的修改）。")
                self.banner.show()
            elif files and self.scan_sig != core.scan_signature(files, self.get_options()):
                self.banner.setText("ℹ 目录识别设置改过了。点 <a href='scan'>重新扫描</a>（F5）按工作稿（软件里改过的正文）"
                                    "重新识别目录，不读原文件、不丢修改。")
                self.banner.show()
            else:
                self.banner.hide()
            return
        if not files or self.is_scanning():
            self.banner.hide()
            return
        if self.scan_sig != core.scan_signature(files, self.get_options()):
            self.banner.setText("⚠ 文件或识别设置已改变，目录尚未更新。 <a href='scan'>立即重新扫描</a>（F5）")
            self.banner.show()
        else:
            self.banner.hide()

    # ------------------------------------------------------------------ 扫描
    def _alive(self, w):
        try:
            return w is not None and w.isRunning()
        except RuntimeError:
            return False

    def is_scanning(self):
        return self._alive(self.scan_worker)

    def is_building(self):
        return self._alive(self.build_worker)

    def is_previewing(self):
        return self._alive(self.preview_worker)

    def is_busy(self):
        return self.is_scanning() or self.is_building() or self.is_previewing()

    def refresh_busy(self):
        scanning, building, previewing = self.is_scanning(), self.is_building(), self.is_previewing()
        self.progress.setVisible(scanning or building or previewing)
        self.btn_scan.setEnabled(not scanning)
        self.btn_build.setEnabled(not building and not scanning and not previewing)
        self.btn_build.setText("生成中…" if building and not self._exporting else "生成 EPUB")
        self.btn_json.setEnabled(not building and not scanning and not previewing)
        self.btn_json.setText("导出中…" if building and self._exporting else "导出 JSON…")

    def on_progress(self, i, n, label):
        self.progress.setRange(0, max(1, n))
        self.progress.setValue(min(i, max(1, n)))
        label = label if len(label) <= 28 else label[:26] + "…"
        self.progress.setFormat(f"{label}  {i}/{n}")

    def start_scan(self, *_, source=False):
        """重新扫描目录。工作稿里有软件内的修改时（且不是 source=True），按工作稿重新识别，不读原文件"""
        self.scan_timer.stop()
        if self._doc_locked() and not source:
            self.rescan_doc()
            return
        files = self.files()
        if not files:
            self.tree.clear()
            self.preview.clear()
            self.scan_sig = None
            self.update_toc_count()
            self.update_stale()
            return
        if self.is_busy():
            self.scan_pending = True
            return
        opts = self.get_options()
        self._running_sig = core.scan_signature(files, opts)
        self._scan_t0 = time.time()
        w = Worker(core.scan_files, files, opts, parent=self)
        w.progress.connect(lambda i, n, s: self.on_progress(i, n, "扫描 " + s))
        w.message.connect(self.log)
        w.succeeded.connect(self.on_scan_done)
        w.failed.connect(self.on_scan_failed)
        w.finished.connect(w.deleteLater)
        self.scan_worker = w
        self.progress.setRange(0, 0)
        self.banner.hide()
        w.start()
        self.refresh_busy()

    def _after_worker(self):
        self.refresh_busy()
        self.update_stale()
        if self.scan_pending:
            self.scan_pending = False
            if self._source_stale():
                self.start_scan(source=True)
        if self.preview_pending and not self.is_busy():
            self.preview_pending = False
            if self.stack.currentIndex() == 1 and self.view_mode != "epub":
                self.ensure_preview()
            elif self.pv is None and self.files() and not self._source_stale():
                self.start_preview(force=True)       # 扫描完就在后台生成工作稿：目录和正文从此联动

    def on_scan_done(self, res):
        self.scan_worker = None
        self.scan_sig = self._running_sig
        locked = bool(getattr(res, "toc_locked", False))
        self.populate_toc(res.candidates, res.files, locked=locked)
        self.toc_locked = locked
        self._update_toc_lock_ui()

        enc = dict(zip(res.files, res.encodings))
        for i in range(self.file_list.count()):
            it = self.file_list.item(i)
            p = it.data(PATH_ROLE)
            if p in enc:
                it.setToolTip(f"{p}\n编码：{enc[p]}")

        self.meta_titles, self.meta_authors = list(res.titles), list(res.authors)
        self.apply_meta_candidates()
        self.first_image = res.first_image
        self.btn_cover_html.setEnabled(bool(self.first_image))
        if self.cover is None and not self.cover_cleared and self.cb_title.currentText().strip():
            self._generate_cover(cycle=False)

        n = len(res.candidates)
        k = sum(1 for c in res.candidates if c.checked)
        dt = time.time() - self._scan_t0
        nsug = self.run_suggest(show=False) if n and not locked else 0
        if self.sug_panel.isVisible():
            self.sug_panel.setVisible(nsug > 0)
        sug_html = f" 💡 <a href='sug'>{nsug} 条目录优化建议</a>" if nsug else ""
        if n and locked:
            self.msg(f"扫描完成（{dt:.1f} 秒）：目录沿用原书 EPUB 自带的目录，共 {n} 项，不能编辑。"
                     "可以在「预览校对」页修改正文，目录保持原样。", "info")
        elif n:
            self.msg(f"扫描完成（{dt:.1f} 秒）：{len(res.files)} 个文件，识别到 {n} 个目录候选，默认勾选 {k} 个。"
                     f"请在右侧确认目录后点击「生成 EPUB」。{sug_html}", "info")
        else:
            self.msg("扫描完成：未识别到章节标题。可在「目录识别」中勾选更多标题级别或调整章节正则；"
                     "不设目录也可以直接生成。", "warn")
        if not self._doc_locked():                 # 按原文件重新生成工作稿（还没在软件里改过正文时）
            self._reset_preview_state()
            self.preview_pending = True
        self._after_worker()

    def on_scan_failed(self, err, tb):
        self.scan_worker = None
        self.log(tb)
        self.msg(f"✖ 扫描出错：{esc(err)} &nbsp;<a href='log'>查看日志</a>", "error")
        self._after_worker()

    # ------------------------------------------------------------------ 目录树
    def _all_items(self):
        t = self.tree
        return [t.topLevelItem(i) for i in range(t.topLevelItemCount())]

    def _visible_items(self):
        return [it for it in self._all_items() if not it.isHidden()]

    @staticmethod
    def _level(it):
        try:
            return int(it.data(0, LEVEL_ROLE) or 1)
        except (TypeError, ValueError):
            return 1

    @staticmethod
    def _is_checked(it):
        return it.checkState(0) == CHECKED

    @staticmethod
    def _is_body(it):
        return (it.data(0, HTAG_ROLE) or "") == "p"

    @staticmethod
    def _fmt(it):
        return [f for f in (it.data(0, FMT_ROLE) or []) if f in core.FMT_ALL]

    def _style_item(self, it):
        on = self._is_checked(it)
        body = self._is_body(it)
        brush = QBrush(QColor("#111827") if on else QColor("#7c8594") if body else QColor("#a0a6b0"))
        for k in range(4):
            it.setForeground(k, brush)
        it.setForeground(4, QBrush(QColor("#c2410c")))
        f = it.font(0)
        f.setBold(on and self._level(it) == 1)
        f.setItalic(body)
        it.setFont(0, f)

    def _set_level(self, it, lv):
        lv = max(1, min(6, int(lv)))
        it.setData(0, LEVEL_ROLE, lv)
        it.setText(1, str(lv))
        it.setTextAlignment(1, Qt.AlignmentFlag.AlignCenter)
        self._style_item(it)

    def _set_checked(self, it, on):
        if on and self._is_body(it):          # 改回正文的条目被重新勾选 → 恢复为标题
            it.setData(0, HTAG_ROLE, "")
            self._show_htag(it)
        it.setCheckState(0, CHECKED if on else UNCHECKED)
        it.setData(0, CHK_ROLE, bool(on))
        self._style_item(it)

    def toc_states(self):
        out = []
        for it in self._all_items():
            out.append({
                "key": it.data(0, KEY_ROLE),
                "orig": it.data(0, ORIG_ROLE),
                "title": it.text(0).strip(),
                "level": self._level(it),
                "checked": self._is_checked(it),
                "edited": bool(it.data(0, EDIT_ROLE)),
                "htag": it.data(0, HTAG_ROLE) or "",
                "fmt": self._fmt(it),
                "otag": it.data(0, TAG_ROLE) or "",
                "note": it.data(0, NOTE_ROLE) or "",
                "src": it.data(0, SRC_ROLE) or "",
                "olv": it.data(0, OLV_ROLE),
                "path": it.data(0, FILE_ROLE) or "",
            })
            out[-1].update(self._extra(it))
        return out

    @staticmethod
    def _extra(it):
        """目录项的附加状态（校对接管记录、校对新加标题的锚点…），见 core.reconcile_toc"""
        raw = it.data(0, EXTRA_ROLE)
        if not raw:
            return {}
        try:
            d = json.loads(raw) if isinstance(raw, str) else dict(raw)
        except Exception:
            return {}
        return {k: d[k] for k in EXTRA_KEYS if k in d} if isinstance(d, dict) else {}

    @staticmethod
    def _set_extra(it, e):
        d = {k: e[k] for k in EXTRA_KEYS if k in e and e[k] is not None}
        it.setData(0, EXTRA_ROLE, json.dumps(d, ensure_ascii=False) if d else "")

    def _key_anchor(self, key):
        """目录 key 在正文中的锚点：识别出的候选查预览数据；校对时新加的标题直接带着锚点"""
        key = str(key or "")
        if key.startswith(core.PATCH_KEY):
            return key[len(core.PATCH_KEY):] or None
        return self.pv.key_anchor.get(key) if self.pv is not None else None

    def _toc_live_sig(self):
        return json.dumps([(e["key"], e["title"], e["checked"], e["level"], e.get("htag") or "", e.get("fmt") or [])
                           for e in self.toc_states()], ensure_ascii=False)

    def _toc_guard(self):
        """沿用原书目录时目录不可编辑：返回 True 并提示"""
        if not self.toc_locked:
            return False
        self.msg("目录沿用原书 EPUB 自带的目录，现在不能编辑。要编辑目录，点目录上方提示里的「改为可编辑」"
                 "（或在「③ 处理选项 → 目录识别」里取消「导入 EPUB 时沿用原书目录」）。", "info")
        return True

    def unlock_toc(self):
        """取消「沿用原书目录」并重新扫描"""
        if self._doc_locked():
            self.chk_keeptoc.blockSignals(True)
            self.chk_keeptoc.setChecked(False)
            self.chk_keeptoc.blockSignals(False)
            self.unlock_toc_doc()
            return
        self.chk_keeptoc.setChecked(False)
        if not self.chk_auto.isChecked():
            self.start_scan()
        self.msg("已取消「沿用原书目录」，正在重新识别目录，完成后就可以编辑了。", "info")

    def _update_toc_lock_ui(self):
        locked = bool(self.toc_locked)
        self.lbl_toc_lock.setVisible(locked)
        for w in self._toc_edit_widgets:
            w.setEnabled(not locked)
        if locked:
            self.sug_panel.hide()
            self.btn_sug.setText("💡 智能建议")

    def _make_toc_item(self, e, files, locked=False):
        """校对时新加的标题在目录树中的条目（没有对应的识别候选）"""
        it = QTreeWidgetItem()
        it.setFlags(ITEM_FLAGS_LOCKED if locked else ITEM_FLAGS)
        fi = e.get("file")
        path = e.get("path") or (files[fi] if isinstance(fi, int) and 0 <= fi < len(files) else "")
        src = str(e.get("src") or "校对新加")
        it.setData(0, KEY_ROLE, e["key"])
        it.setData(0, ORIG_ROLE, e.get("orig") or e.get("title") or "")
        it.setData(0, SNIP_ROLE, "")
        it.setData(0, FILE_ROLE, path)
        it.setData(0, TAG_ROLE, e.get("otag") or "")
        it.setData(0, OLV_ROLE, int(e.get("olv") or e.get("level") or 1))
        it.setData(0, SRC_ROLE, src)
        it.setText(2, src)
        if str(e.get("key") or "").startswith(core.PATCH_KEY):
            it.setToolTip(2, "在软件里加的标题（校对编辑 / 预览右键 / 按工作稿重新扫描）；撤销那处修改，这一项会自动移除")
        it.setText(3, os.path.basename(path))
        it.setToolTip(3, path)
        return it

    def _write_toc_state(self, it, e):
        """把一个目录状态写到目录树条目上（调用方负责 blockSignals）"""
        title = str(e.get("title") or "").strip() or (it.data(0, ORIG_ROLE) or "")
        if it.text(0) != title:
            it.setText(0, title)
        self._set_level(it, max(1, min(6, int(e.get("level") or 1))))
        on = bool(e.get("checked"))
        it.setCheckState(0, CHECKED if on else UNCHECKED)
        it.setData(0, CHK_ROLE, on)
        it.setData(0, HTAG_ROLE, str(e.get("htag") or ""))
        it.setData(0, FMT_ROLE, [f for f in (e.get("fmt") or []) if f in core.FMT_ALL])
        it.setData(0, EDIT_ROLE, bool(e.get("edited")))
        note = str(e.get("note") or "")
        it.setData(0, NOTE_ROLE, note)
        it.setText(4, note)
        it.setToolTip(4, note)
        it.setToolTip(0, f"原文：{it.data(0, ORIG_ROLE) or ''}")
        self._set_extra(it, e)
        self._show_htag(it)
        self._style_item(it)

    def _apply_toc_entries(self, entries):
        """把 core.reconcile_toc 算出的目录写回目录树：改名 / 级别 / 勾选，新增或移除校对时新加的标题。返回是否有变化"""
        dump = lambda x: json.dumps(x, ensure_ascii=False, sort_keys=True, default=str)
        if self.toc_ignored:                         # 又回到目录里的条目不再算「删掉的」
            for e in entries:
                self.toc_ignored.pop(e.get("key"), None)
        old = self.toc_states()
        if dump(old) == dump(entries):
            return False
        t = self.tree
        cur = t.currentItem()
        cur_key = cur.data(0, KEY_ROLE) if cur is not None else None
        sel_keys = {it.data(0, KEY_ROLE) for it in t.selectedItems()}
        by_key = {it.data(0, KEY_ROLE): it for it in self._all_items()}
        old_by_key = {e["key"]: e for e in old}
        files = self.files()
        t.blockSignals(True)
        t.setUpdatesEnabled(False)
        try:
            new_items = []
            for e in entries:
                it = by_key.get(e["key"])
                if it is None:
                    it = self._make_toc_item(e, files, self.toc_locked)
                    self._write_toc_state(it, e)
                elif dump(old_by_key.get(e["key"])) != dump(e):
                    self._write_toc_state(it, e)
                new_items.append(it)
            if [e["key"] for e in entries] != [e["key"] for e in old]:
                t.invisibleRootItem().takeChildren()
                t.addTopLevelItems(new_items)
                restore = next((it for it in new_items if it.data(0, KEY_ROLE) == cur_key), None)
                if restore is not None:
                    t.setCurrentItem(restore)
                for it in new_items:
                    if it.data(0, KEY_ROLE) in sel_keys:
                        it.setSelected(True)
        finally:
            t.setUpdatesEnabled(True)
            t.blockSignals(False)
        t.viewport().update()
        self.apply_filter()
        self.update_toc_count()
        self.show_preview(t.currentItem())
        return True

    def _recon_note(self):
        """「应用修改 / 撤销」后目录跟着变了什么（给消息条用）"""
        s = self._recon_stats or {}
        names = (("renamed", "改名"), ("relevel", "调整级别"), ("added", "新增"), ("demoted", "改为正文、移出目录"),
                 ("deleted", "标题已删除、移出目录"), ("removed", "移除校对新加的"), ("restored", "恢复原样"))
        parts = [f"{nm} {s[k]} 项" for k, nm in names if s.get(k)]
        return ("；目录已按校对结果同步：" + "、".join(parts)) if parts else ""

    def populate_toc(self, cands, files, locked=False):
        cur_states = self.toc_states()
        keep = lambda e: e.get("edited") or any(k in e for k in ("body", "sync"))
        old = {e["key"]: e for e in cur_states if keep(e)}
        if locked:
            # 沿用原书目录：目录照原书，不套用之前的目录编辑；先存起来，取消「沿用原书目录」后恢复
            if not self.toc_locked or not self._locked_stash:
                stash = dict(old)
                stash.update(self._locked_stash)
                self._locked_stash = stash
            self._locked_stash.update(self.pending_toc)
            self.pending_toc = {}
            old = {}
            src_order = []
        else:
            src_order = cur_states + list(self._locked_stash.values()) + list(self.pending_toc.values())
            old.update(self._locked_stash)
            old.update(self.pending_toc)
            self._locked_stash = {}
        keys = {c.key for c in cands}
        # 工程里保存的目录编辑：匹配上的用掉，没匹配上的留到下次扫描（校对新加的标题直接放进目录）
        self.pending_toc = {k: v for k, v in self.pending_toc.items()
                            if k not in keys and not str(k).startswith(core.PATCH_KEY)}
        # 校对时新加的标题：跟在原来排在它前面的那个目录项后面
        follow, head, last, seen = {}, [], None, set()
        for e in src_order:
            k = str(e.get("key") or "")
            if k.startswith(core.PATCH_KEY):
                if k not in seen:
                    seen.add(k)
                    (follow.setdefault(last, []) if last is not None else head).append(old.get(k) or e)
            elif k in keys:
                last = k
        t = self.tree
        cur = t.currentItem()
        cur_key = cur.data(0, KEY_ROLE) if cur is not None else None
        t.blockSignals(True)
        t.setUpdatesEnabled(False)
        try:
            t.clear()
            items, restore = [], None

            def add_patch_items(lst):
                for e in lst:
                    pit = self._make_toc_item(e, files, locked)
                    self._write_toc_state(pit, dict(e, edited=True))
                    items.append(pit)

            add_patch_items(head)
            ign = {} if locked else self.toc_ignored
            for c in cands:
                ig = ign.get(c.key)
                if ig is not None and (not ig.get("orig") or ig.get("orig") == c.text):
                    add_patch_items(follow.get(c.key, []))   # 在目录里删掉的：不再显示
                    continue
                it = QTreeWidgetItem()
                it.setFlags(ITEM_FLAGS_LOCKED if locked else ITEM_FLAGS)
                title, level, checked, edited, htag, fmt = c.title or c.text, c.level, c.checked, False, "", []
                st = old.get(c.key)
                extra = {}
                if st and st.get("orig") == c.text:
                    if st.get("edited"):
                        title = st.get("title") or title
                        level = int(st.get("level") or level)
                        checked = bool(st.get("checked"))
                        htag = str(st.get("htag") or "")
                        fmt = [f for f in (st.get("fmt") or []) if f in core.FMT_ALL]
                        edited = True
                    extra = st
                path = files[c.file_index] if 0 <= c.file_index < len(files) else ""
                it.setData(0, KEY_ROLE, c.key)
                it.setData(0, ORIG_ROLE, c.text)
                it.setData(0, SNIP_ROLE, c.snippet)
                it.setData(0, FILE_ROLE, path)
                it.setData(0, NOTE_ROLE, c.note)
                it.setData(0, EDIT_ROLE, edited)
                it.setData(0, TAG_ROLE, c.tag)
                it.setData(0, OLV_ROLE, c.level)      # 识别时的默认级别（恢复用）
                src = c.source if (c.source != "正则" or c.tag not in ("h1", "h2", "h3", "h4", "h5", "h6")) \
                    else f"正则·{c.tag.upper()}"
                it.setData(0, SRC_ROLE, src)
                it.setData(0, HTAG_ROLE, htag)
                it.setData(0, FMT_ROLE, fmt)
                it.setText(0, title)
                it.setText(2, src)
                it.setText(3, c.file_name)
                it.setText(4, c.note)
                it.setToolTip(0, f"原文：{c.text}")
                it.setToolTip(3, path)
                it.setToolTip(4, c.note)
                it.setCheckState(0, CHECKED if checked else UNCHECKED)
                it.setData(0, CHK_ROLE, checked)
                self._set_level(it, level)
                self._set_extra(it, extra)
                if "note0" in extra and extra.get("note"):      # 校对时删掉的标题：保留「校对时已删除」备注
                    it.setData(0, NOTE_ROLE, extra["note"])
                    it.setText(4, extra["note"])
                    it.setToolTip(4, extra["note"])
                self._show_htag(it)
                items.append(it)
                if c.key == cur_key:
                    restore = it
                add_patch_items(follow.get(c.key, []))
            for it in items:
                if it.data(0, KEY_ROLE) == cur_key:
                    restore = it
            t.addTopLevelItems(items)
            if restore is not None:
                t.setCurrentItem(restore)
        finally:
            t.setUpdatesEnabled(True)
            t.blockSignals(False)
        self.apply_filter()
        self.update_toc_count()
        self.show_preview(t.currentItem())

    def update_toc_count(self):
        items = self._all_items()
        k = sum(1 for it in items if self._is_checked(it))
        self.lbl_toc_count.setText(f"已选 {k} / 共 {len(items)}")

    def on_tree_item_changed(self, it, col):
        if col != 0:
            return
        t = self.tree
        t.blockSignals(True)
        try:
            it.setData(0, EDIT_ROLE, True)
            if not it.text(0).strip():
                it.setText(0, it.data(0, ORIG_ROLE) or "")
            now = self._is_checked(it)
            if bool(it.data(0, CHK_ROLE)) != now:  # 复选框被点击
                it.setData(0, CHK_ROLE, now)
                if now and self._is_body(it):      # 重新勾选改回正文的条目 → 恢复为标题
                    it.setData(0, HTAG_ROLE, "")
                    self._show_htag(it)
                sel = t.selectedItems()
                if it.isSelected() and len(sel) > 1:
                    for s in sel:
                        self._set_checked(s, now)
                        s.setData(0, EDIT_ROLE, True)
            self._style_item(it)
        finally:
            t.blockSignals(False)
        self.count_timer.start()
        if it is t.currentItem():
            self.show_preview(it)
        self.toc_sync_timer.start()

    def _bulk(self, items, fn):
        t = self.tree
        t.blockSignals(True)
        try:
            for it in items:
                self._set_checked(it, fn(it))
                it.setData(0, EDIT_ROLE, True)
        finally:
            t.blockSignals(False)
        self.update_toc_count()
        self.toc_sync_timer.start()

    def check_all(self, *_):
        if self._toc_guard():
            return
        # 已改回正文的条目不受「全选」影响（要恢复请单独勾选或点 H1/H2/H3）
        self._bulk([it for it in self._visible_items() if not self._is_body(it)], lambda it: True)

    def check_none(self, *_):
        if self._toc_guard():
            return
        self._bulk(self._visible_items(), lambda it: False)

    def check_invert(self, *_):
        if self._toc_guard():
            return
        self._bulk([it for it in self._visible_items() if not self._is_body(it)], lambda it: not self._is_checked(it))

    def _sel_or_current(self):
        sel = self.tree.selectedItems()
        if not sel and self.tree.currentItem() is not None:
            sel = [self.tree.currentItem()]
        return sel

    def toggle_selected(self):
        if self._toc_guard():
            return
        sel = self._sel_or_current()
        if sel:
            target = not all(self._is_checked(it) for it in sel)
            self._bulk(sel, lambda it: target)

    def uncheck_selected(self):
        if self._toc_guard():
            return
        self._bulk(self._sel_or_current(), lambda it: False)

    def pick_level(self, idx):
        if idx <= 0:
            return
        if self._toc_guard():
            self.cb_level_pick.setCurrentIndex(0)
            return
        n = idx

        def fn(it):
            if self._level(it) > n:
                return False
            if it.data(0, NOTE_ROLE) or self._is_body(it):
                return self._is_checked(it)
            return True

        self._bulk(self._visible_items(), fn)
        self.cb_level_pick.setCurrentIndex(0)
        self.msg(f"已按级别勾选：保留 ≤ {n} 级的目录项", "info")

    def shift_level(self, delta):
        if self._toc_guard():
            return
        sel = self._sel_or_current()
        if not sel:
            return
        t = self.tree
        t.blockSignals(True)
        try:
            for it in sel:
                self._set_level(it, self._level(it) + int(delta))
                if str(it.data(0, HTAG_ROLE) or "").startswith("h"):   # 已指定标题标签的，标签跟着级别走
                    it.setData(0, HTAG_ROLE, f"h{self._level(it)}")
                    self._show_htag(it)
                it.setData(0, EDIT_ROLE, True)
        finally:
            t.blockSignals(False)
        t.viewport().update()
        self.show_preview(t.currentItem())
        self.toc_sync_timer.start()

    def _show_htag(self, it):
        src = it.data(0, SRC_ROLE) or ""
        tg = it.data(0, HTAG_ROLE) or ""
        fmt = self._fmt(it)
        txt = src
        tip = []
        if tg == "p":
            txt = f"{src} → 正文"
            tip.append("已还原为正文段落（不进目录，正文中改为 <p>）")
        elif tg:
            txt = f"{src} → {tg.upper()}"
            tip.append(f"正文中将改为 <{tg}>")
        if fmt:
            txt += " ·" + "/".join(FMT_SHORT.get(f, f) for f in fmt)
            tip.append("格式：" + "、".join(n for k, n, _s in FMT_NAMES if k in fmt))
        it.setText(2, txt)
        it.setToolTip(2, "\n".join(tip))

    def _apply_heading(self, items, n):
        t = self.tree
        t.blockSignals(True)
        try:
            for it in items:
                was_body = self._is_body(it)
                self._set_level(it, n)
                orig = str(it.data(0, TAG_ROLE) or "")
                it.setData(0, HTAG_ROLE, "" if orig == f"h{n}" else f"h{n}")
                if was_body:                       # 改回正文的条目 → 重新作为标题
                    self._set_checked(it, True)
                self._show_htag(it)
                it.setData(0, EDIT_ROLE, True)
        finally:
            t.blockSignals(False)
        t.viewport().update()
        self.show_preview(t.currentItem())
        self.toc_sync_timer.start()

    def set_heading(self, n):
        """把选中的目录项设为 n 级，正文中的标题标签也改为 <hn>；n = 0 表示改回正文"""
        if self._toc_guard():
            return
        if int(n) == 0:
            self.set_body()
            return
        sel = self._sel_or_current()
        if not sel:
            self.msg("请先在目录中选中要修改的条目（可多选）", "info")
            return
        self._apply_heading(sel, int(n))
        self.msg(f"已把 {len(sel)} 个目录项设为 H{n}（{n} 级），正文里的标题已同步改为 &lt;h{n}&gt;", "ok")

    def bulk_heading(self, idx):
        self.cb_tag_bulk.setCurrentIndex(0)
        if idx <= 0 or self._toc_guard():
            return
        vis = self._visible_items()
        if idx == 5:
            t = self.tree
            t.blockSignals(True)
            try:
                for it in vis:
                    if self._is_body(it):
                        it.setData(0, HTAG_ROLE, "")
                        self._set_checked(it, True)
                    it.setData(0, HTAG_ROLE, "")
                    self._set_level(it, int(it.data(0, OLV_ROLE) or self._level(it)))
                    self._show_htag(it)
                    it.setData(0, EDIT_ROLE, True)
            finally:
                t.blockSignals(False)
            t.viewport().update()
            self.show_preview(t.currentItem())
            self.toc_sync_timer.start()
            self.msg(f"已恢复 {len(vis)} 个目录项的原标签和级别", "info")
            return
        src_tags, n = {1: ({"h2"}, 1), 2: ({"h3"}, 1), 3: ({"h3"}, 2), 4: ({"h2", "h3"}, 1)}[idx]
        items = [it for it in vis if str(it.data(0, TAG_ROLE) or "") in src_tags]
        if not items:
            self.msg("当前显示的目录项中没有符合条件的标题", "info")
            return
        self._apply_heading(items, n)
        self.msg(f"已把 {len(items)} 个 {'/'.join(sorted(x.upper() for x in src_tags))} 标题设为 H{n}", "ok")

    # ---------------- 改回正文 / 格式
    def delete_toc_items(self, *_, demote=False):
        """右键「从目录删除」：选中的条目从目录（候选列表）里删掉，之后重新扫描也不再识别回来。
        demote=False：正文不变；demote=True：正文里的标题同时改为普通段落。都记入修改记录，可撤销"""
        if self._toc_guard():
            return
        sel = self._sel_or_current()
        if not sel:
            self.msg("请先在目录中选中要删除的条目（可多选）", "info")
            return
        self.toc_sync_timer.stop()
        self._toc_to_doc()                           # 目录里还没写进正文的改动先写进去
        states = {e["key"]: e for e in self.toc_states()}
        keys = [k for k in (it.data(0, KEY_ROLE) for it in sel) if k in states]
        if not keys:
            return
        if len(keys) > 50 and QMessageBox.question(
                self, "从目录删除", f"要从目录里删除 {len(keys)} 个条目吗？（可在「修改记录」里撤销）") \
                != QMessageBox.StandardButton.Yes:
            return
        new, nb = (self.pv.items if self.pv is not None else None), 0
        if demote and self.pv is not None:
            idx = core.doc_index(new)
            ks = sorted({idx[a] for a in (self._entry_anchor(states[k]) for k in keys) if a and a in idx})
            ks = [x for x in ks if new[x].kind == "block" and re.match(r"\s*<h[1-6]\b", new[x].html)]
            if ks:
                new, nb, _sk = core.doc_set_category(new, ks, "body")
        toc = self._remove_toc_entries(keys)
        names = "、".join(f"「{states[k]['title'][:12]}」" for k in keys[:2]) + (f" 等 {len(keys)} 项" if len(keys) > 2 else "")
        if self.pv is not None:
            self._commit(new, f"从目录删除：{names}" + ("（正文改为普通段落）" if nb else ""),
                         "heading" if nb else "toc", toc=toc)
            self._after_doc_change()
        if self.sug_panel.isVisible():
            self.run_suggest(show=False)
        tail = f"；正文里 {nb} 个标题已改为普通段落" if nb else "；正文没有改动"
        self.msg(f"已从目录删除 {len(keys)} 项{tail}。重新扫描也不会再加回来；"
                 f"要恢复可在「预览校对 → 修改记录」里撤销，或在预览里右键该段「设为 H1/H2/H3」", "ok")

    def set_body(self, *_):
        """把选中的条目还原成正文段落：移出目录，正文中的标题标签改为 <p>"""
        if self._toc_guard():
            return
        sel = self._sel_or_current()
        if not sel:
            self.msg("请先在目录中选中要还原成正文的条目（可多选）", "info")
            return
        self._set_body_items(sel)
        self.msg(f"已把 {len(sel)} 个条目还原为正文（不进目录，正文中改为普通段落）。"
                 f"如需去掉粗体、居中等，点「格式 ▾」→「先清除原有格式」。重新勾选即可恢复为标题。", "ok")

    def _set_body_items(self, sel):
        t = self.tree
        t.blockSignals(True)
        try:
            for it in sel:
                it.setData(0, HTAG_ROLE, "p")
                it.setCheckState(0, UNCHECKED)
                it.setData(0, CHK_ROLE, False)
                it.setData(0, EDIT_ROLE, True)
                self._show_htag(it)
                self._style_item(it)
        finally:
            t.blockSignals(False)
        t.viewport().update()
        self.update_toc_count()
        self.apply_filter()
        self.show_preview(t.currentItem())
        self.toc_sync_timer.start()

    def _fmt_menu(self, parent):
        m = QMenu(parent)
        for key, name, _s in FMT_NAMES:
            if key == "plain":
                m.addSeparator()
            act = QAction(name, m)
            act.triggered.connect(lambda *_, k=key: self.toggle_fmt(k))
            m.addAction(act)
        m.addSeparator()
        act = QAction("清除格式设置（恢复原样）", m)
        act.triggered.connect(lambda *_: self.clear_fmt())
        m.addAction(act)
        return m

    def toggle_fmt(self, key):
        """给选中条目切换一种格式：全部已有 → 去掉，否则 → 全部加上（居中/左对齐、放大/缩小互斥）"""
        if self._toc_guard():
            return
        sel = self._sel_or_current()
        if not sel:
            self.msg("请先在目录中选中要设置格式的条目（可多选）", "info")
            return
        on = not all(key in self._fmt(it) for it in sel)
        excl = {"center": "left", "left": "center", "large": "small", "small": "large"}
        for it in sel:
            fmt = [f for f in self._fmt(it) if f != key]
            if on:
                fmt = [f for f in fmt if f != excl.get(key)] + [key]
            it.setData(0, FMT_ROLE, fmt)
            it.setData(0, EDIT_ROLE, True)
            self._show_htag(it)
        self.apply_filter()
        self.show_preview(self.tree.currentItem())
        self.toc_sync_timer.start()
        name = next(n for k, n, _s in FMT_NAMES if k == key)
        self.msg(f"已{'设置' if on else '取消'}「{esc(name)}」：{len(sel)} 个条目（已写进正文）", "ok")

    def clear_fmt(self):
        if self._toc_guard():
            return
        sel = self._sel_or_current()
        for it in sel:
            it.setData(0, FMT_ROLE, [])
            it.setData(0, EDIT_ROLE, True)
            self._show_htag(it)
        self.apply_filter()
        self.show_preview(self.tree.currentItem())
        self.toc_sync_timer.start()
        if sel:
            self.msg(f"已清除 {len(sel)} 个条目的格式设置", "info")

    # ---------------- 右键菜单 / 筛选规则
    def toc_context_menu(self, pos):
        t = self.tree
        it = t.itemAt(pos)
        if it is None:
            return
        if not it.isSelected():
            t.setCurrentItem(it)
        sel = self._sel_or_current()
        m = QMenu(t)

        def add(text, fn, enabled=True):
            a = QAction(text, m)
            a.setEnabled(enabled)
            a.triggered.connect(lambda *_: fn())
            m.addAction(a)
            return a

        n = len(sel)
        add("👁 跳转预览此处（在「预览校对」页查看）", lambda: self.preview_current_toc(item=it))
        if self.toc_locked:                  # 沿用原书目录：只能跳转查看
            m.addSeparator()
            add("🔒 目录沿用原书，不能编辑（点此改为可编辑）", self.unlock_toc)
            m.exec(t.viewport().mapToGlobal(pos))
            return
        m.addSeparator()
        add(f"改回正文（{n} 项）\tAlt+0", self.set_body)
        for k in (1, 2, 3):
            add(f"设为 H{k}\tAlt+{k}", lambda k=k: self.set_heading(k))
        fm = self._fmt_menu(m)
        fm.setTitle("格式")
        m.addMenu(fm)
        m.addSeparator()
        add(f"🗑 从目录删除（{n} 项，正文不变）\tCtrl+Del", lambda: self.delete_toc_items())
        add(f"🗑 从目录删除，正文也改为普通段落（{n} 项）", lambda: self.delete_toc_items(demote=True))
        m.addSeparator()
        add("改名\tF2", self.rename_current)
        add("恢复原标题", self.restore_titles)
        m.addSeparator()
        pat = core.title_rule_pattern(it.data(0, ORIG_ROLE) or it.text(0))
        add(f"排除同类标题（不再识别：{pat[:40]}）", lambda: self.add_title_rule("exclude", it), bool(pat))
        add(f"把同类都识别为标题（{pat[:40]}）", lambda: self.add_title_rule("include", it), bool(pat))
        m.exec(t.viewport().mapToGlobal(pos))

    def add_title_rule(self, kind, it):
        if self._toc_guard():
            return
        pat = core.title_rule_pattern(it.data(0, ORIG_ROLE) or it.text(0))
        if not pat:
            return
        ed = self.ed_exc if kind == "exclude" else self.ed_inc
        cur = ed.text().strip()
        parts = [p for p in cur.split("|") if p] if cur else []
        if pat in parts or cur == pat:
            self.msg(f"规则已存在：<code>{esc(pat)}</code>", "info")
            return
        if kind == "include":
            self.sp_inclv.setValue(self._level(it))
        ed.setText(f"{cur}|{pat}" if cur else pat)      # 文本变化会触发自动重新扫描
        what = "排除（不作为标题）" if kind == "exclude" else f"额外识别为 {self._level(it)} 级标题"
        auto = "，正在重新扫描…" if self.chk_auto.isChecked() else "，按 F5 重新扫描后生效"
        self.msg(f"已加入「目录识别 → {what}」规则：<code>{esc(pat)}</code>{auto}（可在左侧「处理选项」中修改或删除）", "ok")

    # ---------------- 智能建议
    def _item_by_key(self, key):
        for it in self._all_items():
            if it.data(0, KEY_ROLE) == key:
                return it
        return None

    def run_suggest(self, show=False):
        if self.toc_locked:
            if show:
                self._toc_guard()
            return 0
        entries = []
        for it in self._all_items():
            if self._is_body(it):
                continue
            entries.append({"key": it.data(0, KEY_ROLE), "title": it.text(0).strip(), "orig": it.data(0, ORIG_ROLE) or "",
                            "level": self._level(it), "checked": self._is_checked(it),
                            "source": it.data(0, SRC_ROLE) or "", "tag": it.data(0, TAG_ROLE) or "",
                            "note": it.data(0, NOTE_ROLE) or ""})
        stats = {}
        try:
            sugs = core.suggest_toc(entries, num_rule=self.chk_numrule.isChecked(), stats=stats) if entries else []
        except Exception as e:  # noqa
            self.log(traceback.format_exc())
            self.msg(f"分析目录出错：{esc(e)}", "error")
            return 0
        self.suggestions = sugs
        st = self.sug_tree
        st.clear()
        act = 0
        for s in sugs:
            it = self._item_by_key(s["key"])
            if it is None:
                continue
            row = QTreeWidgetItem()
            label = SUG_LABEL.get(s["action"], s["action"])
            if s["action"] == "check" and s.get("value"):
                label = f"勾选（{s['value']} 级）"
            elif s["action"] == "level":
                label = f"改为 {s['value']} 级"
            weak = bool(s.get("weak"))
            if weak and s["action"] != "info":
                label += "（可选）"
            row.setText(0, label)
            row.setText(1, it.text(0))
            row.setText(2, s.get("reason") or "")
            row.setToolTip(1, it.data(0, ORIG_ROLE) or "")
            row.setToolTip(2, s.get("reason") or "")
            row.setData(0, SUG_ROLE, s)
            if s["action"] == "info":
                row.setForeground(0, QBrush(QColor("#6b7280")))
                row.setFlags(Qt.ItemFlag.ItemIsSelectable | Qt.ItemFlag.ItemIsEnabled)
            else:
                act += 1
                row.setFlags(Qt.ItemFlag.ItemIsSelectable | Qt.ItemFlag.ItemIsEnabled | Qt.ItemFlag.ItemIsUserCheckable)
                row.setCheckState(0, UNCHECKED if weak else CHECKED)
                color = {"body": "#7c3aed", "check": "#047857", "uncheck": "#b45309", "level": "#1d4ed8"}.get(s["action"])
                if weak:
                    color = "#9ca3af"
                if color:
                    row.setForeground(0, QBrush(QColor(color)))
            st.addTopLevelItem(row)
        info = st.topLevelItemCount() - act
        if not stats.get("num_rule"):
            rule = "数字规则：已关闭"
        elif stats.get("num_rule_on"):
            rule = f"数字规则：已启用（{stats.get('numbered', 0)}/{stats.get('considered', 0)} 个标题带序号）"
        else:
            rule = (f"数字规则：未启用（带序号的标题只有 {stats.get('numbered', 0)} 个，"
                    f"需 ≥3 个且占 20% 以上）")
        if st.topLevelItemCount():
            self.lbl_sug.setText(f"💡 目录优化建议：<b>{act}</b> 条可应用" + (f"，{info} 条提示" if info else "")
                                 + f"<br><span style='color:#6b7280'>{rule}</span>")
        else:
            self.lbl_sug.setText(f"✔ 目录看起来没有问题，暂无建议。<br><span style='color:#6b7280'>{rule}</span>")
        self.lbl_sug.setTextFormat(Qt.TextFormat.RichText)
        self.btn_sug_apply.setEnabled(act > 0)
        self.btn_sug.setText(f"💡 智能建议（{act}）" if act else "💡 智能建议")
        if show:
            self.sug_panel.show()
            if not st.topLevelItemCount():
                self.msg("目录分析完成：暂无优化建议", "ok")
        return act

    def _sug_check_all(self, on):
        st = self.sug_tree
        for i in range(st.topLevelItemCount()):
            row = st.topLevelItem(i)
            if row.flags() & Qt.ItemFlag.ItemIsUserCheckable:
                row.setCheckState(0, CHECKED if on else UNCHECKED)

    def goto_suggestion(self, row, prev=None):
        if row is None:
            return
        s = row.data(0, SUG_ROLE) or {}
        it = self._item_by_key(s.get("key"))
        if it is None:
            return
        t = self.tree
        if it.isHidden():
            self.ed_filter.clear()
            self.cb_show.setCurrentIndex(0)
        t.setCurrentItem(it)
        t.scrollToItem(it, QAbstractItemView.ScrollHint.PositionAtCenter)

    def sug_context_menu(self, pos):
        row = self.sug_tree.itemAt(pos)
        if row is None:
            return
        it = self._item_by_key((row.data(0, SUG_ROLE) or {}).get("key"))
        if it is None:
            return
        m = QMenu(self.sug_tree)
        a = QAction("👁 跳转预览此处", m)
        a.triggered.connect(lambda *_: self.preview_current_toc(item=it))
        m.addAction(a)
        b = QAction("在目录中定位", m)
        b.triggered.connect(lambda *_: self.goto_suggestion(row))
        m.addAction(b)
        m.exec(self.sug_tree.viewport().mapToGlobal(pos))

    def apply_suggestions(self, *_, items=None):
        if self._toc_guard():
            return
        st = self.sug_tree
        rows = items if items is not None else [st.topLevelItem(i) for i in range(st.topLevelItemCount())
                                                if st.topLevelItem(i).checkState(0) == CHECKED]
        n = Counter()
        t = self.tree
        t.blockSignals(True)
        try:
            for row in rows:
                s = row.data(0, SUG_ROLE) or {}
                it = self._item_by_key(s.get("key"))
                a = s.get("action")
                if it is None or a in (None, "info"):
                    continue
                if a == "body":
                    it.setData(0, HTAG_ROLE, "p")
                    it.setCheckState(0, UNCHECKED)
                    it.setData(0, CHK_ROLE, False)
                elif a == "check":
                    self._set_checked(it, True)
                    if s.get("value"):
                        self._set_level(it, int(s["value"]))
                elif a == "uncheck":
                    self._set_checked(it, False)
                elif a == "level":
                    self._set_level(it, int(s["value"]))
                    if str(it.data(0, HTAG_ROLE) or "").startswith("h"):
                        it.setData(0, HTAG_ROLE, f"h{self._level(it)}")
                it.setData(0, EDIT_ROLE, True)
                self._show_htag(it)
                self._style_item(it)
                n[a] += 1
        finally:
            t.blockSignals(False)
        t.viewport().update()
        self.update_toc_count()
        self.apply_filter()
        self.show_preview(t.currentItem())
        self.toc_sync_timer.start()
        total = sum(n.values())
        if not total:
            self.msg("没有勾选可应用的建议", "info")
            return
        parts = [f"{SUG_LABEL[k]} {v}" for k, v in n.items()]
        self.msg(f"已应用 {total} 条目录建议（{'，'.join(parts)}）。改错了可以重新勾选、点 H1/H2/H3，"
                 f"或用「按原标签批量设置… → 恢复原标签和级别」。", "ok")
        self.run_suggest(show=True)

    def rename_current(self):
        if self._toc_guard():
            return
        it = self.tree.currentItem()
        if it is not None:
            self.tree.editItem(it, 0)

    def restore_titles(self, *_):
        if self._toc_guard():
            return
        sel = self._sel_or_current()
        t = self.tree
        t.blockSignals(True)
        try:
            for it in sel:
                it.setText(0, it.data(0, ORIG_ROLE) or it.text(0))
                it.setData(0, EDIT_ROLE, True)
        finally:
            t.blockSignals(False)
        self.toc_sync_timer.start()
        if sel:
            self.msg(f"已恢复 {len(sel)} 个标题为原文", "info")

    def do_replace(self, *_):
        if self._toc_guard():
            return
        pat = self.ed_find.text()
        if not pat:
            self.msg("请先在「查找」框中填写要替换的内容（支持正则）", "warn")
            self.ed_find.setFocus()
            return
        try:
            rx = re.compile(pat)
        except re.error as e:
            self._mark(self.ed_find, False, f"正则错误：{e}")
            self.msg(f"查找正则有误：{esc(e)}", "error")
            return
        self._mark(self.ed_find, True, "")
        repl = self.ed_repl.text()
        sel = self.tree.selectedItems()
        items = sel if len(sel) > 1 else self._visible_items()
        n = 0
        t = self.tree
        t.blockSignals(True)
        try:
            for it in items:
                old = it.text(0)
                new = rx.sub(repl, old).strip()
                if new and new != old:
                    it.setText(0, new)
                    it.setData(0, EDIT_ROLE, True)
                    n += 1
        except (re.error, IndexError) as e:
            self.msg(f"替换出错：{esc(e)}", "error")
            return
        finally:
            t.blockSignals(False)
        self.toc_sync_timer.start()
        scope = f"选中的 {len(items)} 项" if len(sel) > 1 else f"当前显示的 {len(items)} 项"
        self.msg(f"已替换 {n} 个标题（范围：{scope}）", "ok" if n else "info")
        self.show_preview(t.currentItem())

    def apply_filter(self, *_):
        q = self.ed_filter.text().strip().lower()
        mode = self.cb_show.currentIndex()
        for it in self._all_items():
            ok = True
            if q:
                ok = q in it.text(0).lower() or q in (it.data(0, ORIG_ROLE) or "").lower()
            on = self._is_checked(it)
            if mode == 1:
                ok = ok and on
            elif mode == 2:
                ok = ok and not on
            elif mode == 3:
                ok = ok and bool(it.data(0, NOTE_ROLE))
            elif mode == 4:
                ok = ok and self._is_body(it)
            elif mode == 5:
                ok = ok and bool(self._fmt(it))
            it.setHidden(not ok)

    def focus_filter(self):
        self.ed_filter.setFocus()
        self.ed_filter.selectAll()

    def show_preview(self, cur, prev=None):
        if cur is None:
            self.preview.clear()
            self._preview_file = None
            return
        self._preview_file = cur.data(0, FILE_ROLE)
        ds = self._doc_snippet(cur)                    # 有工作稿时显示工作稿里的正文（含软件里改过的内容）
        snip = esc(ds if ds is not None else (cur.data(0, SNIP_ROLE) or "")).replace("\n", "<br/>")
        fname = esc(os.path.basename(self._preview_file or ""))
        note = cur.data(0, NOTE_ROLE)
        note_html = f" · <span style='color:#c2410c'>{esc(note)}</span>" if note else ""
        if self._is_body(cur):
            note_html += " · <span style='color:#7c3aed'>已改回正文</span>"
        if self._fmt(cur):
            note_html += " · 格式：" + esc("、".join(n for k, n, _s in FMT_NAMES if k in self._fmt(cur)))
        self.preview.setHtml(
            f"<div style='font-size:15px;font-weight:600;color:#111827'>{esc(cur.text(0))}</div>"
            f"<div style='color:#6b7280;margin:3px 0 8px 0'>原文：{esc(cur.data(0, ORIG_ROLE))} · "
            f"{self._level(cur)} 级 · 原标签 &lt;{esc(cur.data(0, TAG_ROLE) or '')}&gt; · {esc(cur.text(2))}{note_html}"
            f" · <a href='open'>{fname}</a></div>"
            f"<div style='color:#374151;line-height:150%'>{snip}{'…' if snip else '（标题后没有正文）'}</div>")

    def on_preview_link(self, url):
        if url.toString() == "open" and self._preview_file:
            QDesktopServices.openUrl(QUrl.fromLocalFile(self._preview_file))

    # ------------------------------------------------------------------ 书籍信息
    def _title_edited(self, *_):
        self.title_edited = True

    def _author_edited(self, *_):
        self.author_edited = True

    def _output_edited(self, *_):
        self.output_edited = True

    def _fill_combo(self, cb, cands, keep):
        cur = cb.currentText()
        cb.blockSignals(True)
        try:
            cb.clear()
            cb.addItems(cands)
            if keep and cur:
                cb.setEditText(cur)
            elif cands:
                cb.setCurrentIndex(0)
                cb.setEditText(cands[0])
            else:
                cb.setEditText(cur)
        finally:
            cb.blockSignals(False)

    def apply_meta_candidates(self):
        self._fill_combo(self.cb_title, self.meta_titles, self.title_edited)
        self._fill_combo(self.cb_author, self.meta_authors, self.author_edited)
        self.on_meta_changed()

    def reextract_meta(self, *_):
        if not self.meta_titles and not self.meta_authors:
            self.msg("还没有扫描结果，请先添加文件", "warn")
            return
        self.title_edited = self.author_edited = False
        self.apply_meta_candidates()
        self.msg("已按扫描结果重新填入书名和作者（下拉框里还有其它候选）", "info")

    def on_meta_changed(self, *_):
        title = self.cb_title.currentText().strip()
        self.setWindowTitle(f"{title} — {APP_TITLE}" if title else APP_TITLE)
        self.update_output_default()
        if self.cover and self.cover.get("source") == "generated":
            self.cover_timer.start()

    def default_output(self):
        files = self.files()
        d = os.path.dirname(files[0]) if files else self._last_dir()
        name = core.safe_filename(self.cb_title.currentText().strip() or "未命名")
        return os.path.join(d, name + ".epub")

    def update_output_default(self):
        if self.output_edited and self.ed_output.text().strip():
            return
        self.output_edited = False
        self.ed_output.setText(self.default_output() if (self.files() or self.cb_title.currentText().strip()) else "")

    def choose_output(self, *_):
        path, _f = QFileDialog.getSaveFileName(self, "保存 EPUB", self.ed_output.text().strip() or self.default_output(),
                                               "EPUB 电子书 (*.epub)")
        if path:
            if not path.lower().endswith(".epub"):
                path += ".epub"
            self.ed_output.setText(path)
            self.output_edited = True

    # ------------------------------------------------------------------ 封面
    def _set_cover_data(self, data, source, label):
        img = QImage()
        if not data or not img.loadFromData(QByteArray(data)) or img.isNull():
            self.msg("无法识别该图片格式，请换一张 JPG / PNG 图片", "error")
            return False
        kind = core.sniff_image(data)
        if kind not in ("jpeg", "png", "gif"):
            alpha = img.hasAlphaChannel()
            data = qimage_bytes(img, "PNG" if alpha else "JPG", -1 if alpha else 92)
            kind = "png" if alpha else "jpeg"
        ext, mime = core.IMAGE_TYPES[kind]
        self.cover = {"data": data, "ext": ext, "mime": mime, "width": img.width(), "height": img.height(),
                      "source": source}
        self.cover_cleared = False
        self.cover_view.set_image(img)
        self.lbl_cover_info.setText(f"{label}\n{img.width()}×{img.height()} · {ext.upper()} · {human_size(len(data))}")
        return True

    def set_cover_from_file(self, path):
        try:
            with open(path, "rb") as fh:
                data = fh.read()
        except OSError as e:
            self.msg(f"无法读取图片：{esc(e)}", "error")
            return
        if self._set_cover_data(data, "file", "来自图片：" + os.path.basename(path)):
            self.settings.setValue("last_cover_dir", os.path.dirname(path))
            self.msg(f"已设置封面：{esc(os.path.basename(path))}", "ok")

    def choose_cover(self, *_):
        d = self.settings.value("last_cover_dir") or self._last_dir()
        path, _f = QFileDialog.getOpenFileName(self, "选择封面图片", d,
                                               "图片 (*.jpg *.jpeg *.png *.gif *.webp *.bmp);;所有文件 (*)")
        if path:
            self.set_cover_from_file(path)

    def cover_from_html(self, *_):
        if not self.first_image:
            self.msg("正文中没有找到可用的本地图片", "warn")
            return
        if self._set_cover_data(self.first_image[0], "html", "来自正文首图"):
            self.msg("已使用正文中的第一张图片作为封面", "ok")

    def cover_generate(self, *_):
        cycle = bool(self.cover and self.cover.get("source") == "generated")
        self._generate_cover(cycle=cycle)

    def _generate_cover(self, cycle=False):
        if cycle:
            self.cover_style = (self.cover_style + 1) % len(COVER_STYLES)
        title = self.cb_title.currentText().strip() or "未命名"
        author = self.cb_author.currentText().strip()
        img = make_text_cover(title, author, self.cover_style)
        self._set_cover_data(qimage_bytes(img, "JPG", 92), "generated",
                             f"文字封面 · 配色 {self.cover_style + 1}/{len(COVER_STYLES)}（随书名自动更新）")

    def regen_cover(self):
        if self.cover and self.cover.get("source") == "generated":
            self._generate_cover(cycle=False)

    def cover_clear(self, *_):
        self.cover = None
        self.cover_cleared = True
        self.cover_view.set_image(None)
        self.lbl_cover_info.setText("未设置封面（生成的 EPUB 将没有封面）")

    # ------------------------------------------------------------------ 生成
    def collect_meta(self):
        tags = [t.strip() for t in re.split(r"[,，;；、]", self.ed_tags.text()) if t.strip()]
        return {
            "title": self.cb_title.currentText().strip(),
            "author": self.cb_author.currentText().strip(),
            "language": self.cb_lang.currentText().strip() or "zh-CN",
            "publisher": self.ed_publisher.text().strip(),
            "description": self.ed_desc.toPlainText().strip(),
            "tags": tags,
            "uuid": self.book_uuid,
        }

    def start_build(self, *_):
        if self.is_building():
            return
        if self.is_scanning() or self.is_previewing():
            self.msg("正在扫描 / 生成预览，请稍候再生成…", "warn")
            return
        if not self._confirm_pending("生成 EPUB"):
            return
        files = self.files()
        if not files and not self._doc_locked():
            self.msg("请先添加 HTML / JSON / EPUB 文件（可以直接拖进窗口）", "warn")
            return
        missing = [p for p in files if not os.path.isfile(p)]
        if missing and not self._doc_locked():
            self.msg(f"有 {len(missing)} 个源文件不存在（列表中红色条目），请移除后再生成", "error")
            return
        doc = self._build_doc("生成 EPUB")
        if doc is False:
            return
        meta = self.collect_meta()
        if not meta["title"]:
            self.msg("请填写书名", "warn")
            self.cb_title.setFocus()
            return
        if not self._validate_regex_fields():
            self.msg("有正则表达式写错了（红框处），请修正后再生成", "error")
            return
        opts = self.get_options()
        if self._source_stale():
            self.msg("文件或识别设置已变化，已自动重新扫描。请确认右侧目录后再次点击「生成 EPUB」。", "warn")
            self.start_scan(source=True)
            return
        out = self.ed_output.text().strip() or self.default_output()
        if not out.lower().endswith(".epub"):
            out += ".epub"
        self.ed_output.setText(out)
        src_keys = {core._norm_path(p) for p in files}
        if core._norm_path(out) in src_keys:
            box = QMessageBox(self)
            box.setIcon(QMessageBox.Icon.Question)
            box.setWindowTitle("保存回原 EPUB")
            box.setText(f"输出文件就是正在编辑的源文件：\n{os.path.basename(out)}")
            box.setInformativeText("覆盖后原来的内容就没有了。可以先备份一份再覆盖，或者另存为新文件。")
            b_bak = box.addButton("备份后覆盖", QMessageBox.ButtonRole.AcceptRole)
            b_over = box.addButton("直接覆盖", QMessageBox.ButtonRole.DestructiveRole)
            b_as = box.addButton("另存为…", QMessageBox.ButtonRole.ActionRole)
            b_cancel = box.addButton("取消", QMessageBox.ButtonRole.RejectRole)
            box.setDefaultButton(b_bak)
            box.setEscapeButton(b_cancel)
            box.exec()
            clicked = box.clickedButton()
            if clicked == b_bak:
                bak = self._backup_path(out)
                try:
                    shutil.copy2(out, bak)
                except OSError as e:
                    self.msg(f"备份失败（{esc(e)}），没有覆盖原文件", "error")
                    return
                self.log(f"ℹ 已备份原文件：{bak}")
            elif clicked == b_as:
                self.choose_output()
                out = self.ed_output.text().strip()
                if not out or core._norm_path(out) in src_keys:
                    self.msg("没有选新的保存位置，已取消生成", "info")
                    return
            elif clicked != b_over:
                return
        self._overwrote_source = core._norm_path(out) in src_keys

        toc = self.toc_states()
        cover = dict(self.cover) if self.cover else None
        self._warn_count = 0
        self._build_t0 = time.time()
        if doc is not None:                        # 工作稿：所见即所得，不读原文件、不再套用修改
            w = Worker(partial(core.build_epub, doc=doc), list(doc.files), opts, meta, toc, cover, out, [], [],
                       parent=self)
        else:
            w = Worker(core.build_epub, files, opts, meta, toc, cover, out, list(self.patches), list(self.rules),
                       parent=self)
        w.progress.connect(lambda i, n, s: self.on_progress(i, n, "处理 " + s))
        w.message.connect(self.log)
        w.succeeded.connect(self.on_build_done)
        w.failed.connect(self.on_build_failed)
        w.finished.connect(w.deleteLater)
        self.build_worker = w
        self.progress.setRange(0, 0)
        self.msg(f"正在生成《{esc(meta['title'])}》…", "info")
        w.start()
        self.refresh_busy()
        self.save_settings()

    def _build_doc(self, what):
        """生成 / 导出用的工作稿快照。None = 没有工作稿（按原文件生成）；False = 先等一等（已提示）"""
        self.toc_sync_timer.stop()
        self._toc_to_doc()
        if self.pv is None:
            if self.is_previewing():
                self.msg(f"正在生成正文，请稍候再{what}…", "warn")
                return False
            return None
        if not self.doc_dirty and (self._source_stale() or self._doc_settings_changed()):
            self.msg(f"处理选项改过了，正在按新设置重新生成正文，完成后请再点一次「{what}」", "warn")
            self.ensure_preview() if self.stack.currentIndex() == 1 else (
                self.start_scan(source=True) if self._source_stale() else self.start_preview(force=True))
            return False
        p = self.pv
        return SimpleNamespace(items=list(p.items), images=dict(p.images or {}), key_anchor=dict(p.key_anchor or {}),
                               missing_images=p.missing_images, files=list(p.files))

    def _confirm_pending(self, what):
        """生成 / 导出前检查：校对编辑区还有未应用的修改、或有手动修改套用不上时，先提醒。返回 False = 取消本次操作"""
        if self.edit_dirty and self.edit_region is not None:
            box = QMessageBox(self)
            box.setIcon(QMessageBox.Icon.Warning)
            box.setWindowTitle("有未应用的修改")
            box.setText(f"「校对编辑」里还有没应用的修改（{self.edit_region.get('label', '')}）。")
            box.setInformativeText(f"不应用的话，{what}的结果里不会包含这些修改。要怎么处理？")
            b_apply = box.addButton(f"应用修改，然后{what}", QMessageBox.ButtonRole.AcceptRole)
            b_drop = box.addButton(f"放弃修改，直接{what}", QMessageBox.ButtonRole.DestructiveRole)
            b_back = box.addButton("返回查看", QMessageBox.ButtonRole.RejectRole)
            box.setDefaultButton(b_apply)
            box.setEscapeButton(b_back)
            box.exec()
            clicked = box.clickedButton()
            if clicked == b_apply:
                self.apply_edit(auto=True)
                if self.edit_dirty:          # 没能应用（内容无法解析 / 原文已变化），提示已由 apply_edit 给出
                    self._show_editor()
                    return False
            elif clicked == b_drop:
                self.reload_region()
                self.msg("已放弃校对编辑区未应用的修改", "info")
            else:
                self._show_editor()
                return False
        return True

    def _show_editor(self):
        self.set_page(1)
        self.right_tabs.setCurrentIndex(0)
        self.editor.setFocus()

    def on_build_done(self, st):
        self.build_worker = None
        warns = self._warn_count
        path = st["path"]
        self.last_output = path
        dt = time.time() - self._build_t0
        extra = f"，{st['missing_images']} 张图片缺失" if st.get("missing_images") else ""
        if st.get("rules_hits"):
            extra += f"，替换规则改动 {st['rules_hits']} 段"
        if st.get("patches_ok") or st.get("patches_missing"):
            extra += f"，套用手动修改 {st.get('patches_ok', 0)} 处"
            if st.get("patches_missing"):
                extra += f"（{st['patches_missing']} 处未匹配）"
        warn_html = f" · <a href='log'>{warns} 条提示</a>" if warns else ""
        self.msg(f"✔ 已生成 <b>{esc(os.path.basename(path))}</b>（{human_size(st['size'])}，{st['toc']} 个目录项，"
                 f"{st['parts']} 个分段，{st['images']} 张图片{extra}，用时 {dt:.1f} 秒）{warn_html} &nbsp; "
                 f"<a href='preview'>在程序中预览</a> · <a href='folder'>打开文件夹</a> · <a href='file'>打开文件</a>",
                 "ok")
        self.epub = None
        if self.stack.currentIndex() == 1 and self.view_mode == "epub":
            self.load_epub(path, quiet=True)
            self.populate_nav()
        if self.chk_open_after.isChecked():
            self.reveal(path)
        if getattr(self, "_overwrote_source", False):
            self._overwrote_source = False
            self._rebase_after_overwrite()
        self.autosave()
        self._after_worker()

    def _rebase_after_overwrite(self):
        """保存回了原 EPUB：这次的目录改动、手动修改、替换规则都已经写进文件。
        清掉它们并重新扫描，以保存后的内容为新起点——否则下次生成会再套用一遍（规则重复替换、修改对不上原文）。"""
        core.clear_cache()
        if self._doc_locked():
            self.log("ℹ 已保存回原 EPUB。工作稿保持不变（里面就是你改过的内容）；以后「按原文件重置」读到的就是这次保存的内容")
            return
        n = len(self.patches) + len(self.rules)
        self.patches = []
        self.rules = []
        self.pending_toc = {}
        self.checked_seams = set()
        self.ignored_issues = set()
        self.ignored_repeats = set()
        self._reset_preview_state()
        self.scan_sig = None
        self.log("ℹ 已保存回原 EPUB，改动已写进文件" + (f"（含 {n} 条手动修改 / 替换规则，已清空，避免重复套用）" if n else "")
                 + "，正在按新内容重新扫描")
        self.start_scan()

    def on_build_failed(self, err, tb):
        self.build_worker = None
        self._exporting = False
        self.log(tb)
        self.msg(f"✖ 生成失败：{esc(err)} &nbsp;<a href='log'>查看日志</a>", "error")
        self._after_worker()

    # ------------------------------------------------------------------ 导出 JSON
    def start_export_json(self, *_):
        if self.is_building():
            return
        if self.is_scanning() or self.is_previewing():
            self.msg("正在扫描 / 生成预览，请稍候再导出…", "warn")
            return
        if not self._confirm_pending("导出 JSON"):
            return
        files = self.files()
        if not files and not self._doc_locked():
            self.msg("请先添加 HTML / JSON / EPUB 文件（可以直接拖进窗口）", "warn")
            return
        missing = [p for p in files if not os.path.isfile(p)]
        if missing and not self._doc_locked():
            self.msg(f"有 {len(missing)} 个源文件不存在（列表中红色条目），请移除后再导出", "error")
            return
        if not self._validate_regex_fields():
            self.msg("有正则表达式写错了（红框处），请修正后再导出", "error")
            return
        opts = self.get_options()
        if self._source_stale():
            self.msg("文件或识别设置已变化，已自动重新扫描。请确认右侧目录后再次点击「导出 JSON」。", "warn")
            self.start_scan(source=True)
            return
        doc = self._build_doc("导出 JSON")
        if doc is False:
            return
        meta = self.collect_meta()
        epub_out = self.ed_output.text().strip() or self.default_output()
        default = os.path.splitext(epub_out)[0] + ".json"
        if self.last_export and os.path.dirname(self.last_export):
            default = os.path.join(os.path.dirname(self.last_export), os.path.basename(default))
        out, _f = QFileDialog.getSaveFileName(self, "导出 JSON", default, "JSON 文件 (*.json)")
        if not out:
            return
        if not out.lower().endswith(".json"):
            out += ".json"
        if out.lower().endswith(".h2e.json"):
            out = out[:-9] + ".book.json"      # 避免与工程文件混淆
        self._warn_count = 0
        self._build_t0 = time.time()
        self._exporting = True
        if doc is not None:
            w = Worker(partial(core.export_json, doc=doc), list(doc.files), opts, meta, self.toc_states(), out, [], [],
                       parent=self)
        else:
            w = Worker(core.export_json, files, opts, meta, self.toc_states(), out, list(self.patches), list(self.rules),
                       parent=self)
        w.progress.connect(lambda i, n, s: self.on_progress(i, n, "导出 " + s))
        w.message.connect(self.log)
        w.succeeded.connect(self.on_export_done)
        w.failed.connect(self.on_build_failed)
        w.finished.connect(w.deleteLater)
        self.build_worker = w
        self.progress.setRange(0, 0)
        self.msg(f"正在导出 JSON：{esc(os.path.basename(out))}…", "info")
        w.start()
        self.refresh_busy()

    def on_export_done(self, st):
        self.build_worker = None
        self._exporting = False
        self.last_export = st["path"]
        dt = time.time() - self._build_t0
        img = f"，{st['images']} 张图片（在同名 _images 文件夹）" if st.get("images") else ""
        self.msg(f"✔ 已导出 <b>{esc(os.path.basename(st['path']))}</b>（{human_size(st['size'])}，{st['chapters']} 章{img}，"
                 f"用时 {dt:.1f} 秒）。可再拖回本程序作为源文件。 &nbsp;<a href='xfolder'>打开文件夹</a> · "
                 f"<a href='xfile'>打开文件</a>", "ok")
        self._after_worker()

    # ------------------------------------------------------------------ 工程
    def project_dict(self):
        meta = self.collect_meta()
        locked = self._doc_locked()
        d = {
            "app": "html2epub", "version": 2,
            "files": self.files(),
            "uuid": self.book_uuid,
            "meta": meta,
            "options": asdict(self.get_options()),
            "toc": [dict(e, edited=True) for e in self.toc_states()],
            "output": self.ed_output.text().strip() if self.output_edited else "",
            "cover": None,
            "cover_cleared": self.cover_cleared,
            "cover_style": self.cover_style,
            "patches": self.patches,                 # 旧版工程里还没写进工作稿的手动修改（一般为空）
            "rules": [{k: v for k, v in r.items() if k != "op"} for r in self.rules],
            "rules_baked": True,                     # 规则的结果已经写在工作稿里（打开时不再套用）
            # 工作稿：在软件里改过的正文。打开工程时直接恢复，不重新读原文件（只从原文件读取图片数据）
            "doc": core.doc_to_json(self.pv.items) if locked else None,
            "doc_files": list(self.pv.files) if locked else None,
            "doc_key_anchor": dict(self.pv.key_anchor or {}) if locked else None,
            "doc_sig": self._doc_sig if locked else None,
            "toc_applied": dict(self._toc_applied) if locked else None,
            "toc_locked": bool(self.toc_locked),
            "toc_ignored": dict(self.toc_ignored),
            "history": [{k: h.get(k) for k in ("id", "label", "kind", "time")} for h in self.history] if locked else [],
            "checked_seams": sorted(self.checked_seams),
            "ignored_issues": sorted(self.ignored_issues),
            "ignored_repeats": sorted(self.ignored_repeats),
        }
        if self.cover:
            c = dict(self.cover)
            c["data"] = base64.b64encode(c["data"]).decode("ascii")
            d["cover"] = c
        return d

    def save_project_dialog(self, *_):
        title = self.cb_title.currentText().strip() or "未命名"
        default = self.project_path or os.path.join(
            os.path.dirname(self.files()[0]) if self.files() else self._last_dir(),
            core.safe_filename(title) + ".h2e.json")
        path, _f = QFileDialog.getSaveFileName(self, "保存工程", default, "HTML2EPUB 工程 (*.h2e.json);;JSON (*.json)")
        if not path:
            return
        if not path.lower().endswith(".json"):
            path += ".h2e.json"
        try:
            with open(path, "w", encoding="utf-8") as fh:
                json.dump(self.project_dict(), fh, ensure_ascii=False, indent=1)
        except OSError as e:
            self.msg(f"保存工程失败：{esc(e)}", "error")
            return
        self.project_path = path
        self.msg(f"工程已保存：{esc(os.path.basename(path))}", "ok")

    def open_project_dialog(self, *_):
        path, _f = QFileDialog.getOpenFileName(self, "打开工程", self._last_dir(),
                                               "HTML2EPUB 工程 (*.h2e.json *.json);;所有文件 (*)")
        if path:
            self.load_project(path)

    def load_project(self, path):
        if self.is_building():
            self.msg("正在生成中，请稍后再打开工程", "warn")
            return
        try:
            with open(path, encoding="utf-8") as fh:
                d = json.load(fh)
        except Exception as e:
            self.msg(f"无法读取工程文件：{esc(e)}", "error")
            return
        if not isinstance(d, dict) or not isinstance(d.get("files"), list):
            self.msg("这不是有效的 HTML2EPUB 工程文件", "error")
            return
        self._loading = True
        try:
            self.file_list.clear()
            self.tree.clear()
            for p in d["files"]:
                it = QListWidgetItem(os.path.basename(p))
                it.setData(PATH_ROLE, p)
                it.setToolTip(p)
                self.file_list.addItem(it)
            self.set_options(core.Options.from_dict(d.get("options")))
            m = d.get("meta") or {}
            self.meta_titles = [m["title"]] if m.get("title") else []
            self.meta_authors = [m["author"]] if m.get("author") else []
            self.title_edited = bool(m.get("title"))
            self.author_edited = bool(m.get("author"))
            self._fill_combo(self.cb_title, self.meta_titles, False)
            self._fill_combo(self.cb_author, self.meta_authors, False)
            self.cb_lang.setCurrentText(m.get("language") or "zh-CN")
            self.ed_publisher.setText(m.get("publisher") or "")
            self.ed_tags.setText("，".join(m.get("tags") or []))
            self.ed_desc.setPlainText(m.get("description") or "")
            self.book_uuid = d.get("uuid") or str(uuid.uuid4())
            self.cover_style = int(d.get("cover_style") or 0)
            cov = d.get("cover")
            self.cover = None
            self.cover_view.set_image(None)
            if cov and cov.get("data"):
                try:
                    self._set_cover_data(base64.b64decode(cov["data"]), cov.get("source") or "file", "来自工程文件")
                except Exception:
                    self.log("⚠ 工程中的封面数据无法读取")
            else:
                self.cover_cleared = bool(d.get("cover_cleared"))
                self.lbl_cover_info.setText("未设置封面")
            doc_rows = d.get("doc") if isinstance(d.get("doc"), list) else None
            self.patches = [p for p in (d.get("patches") or []) if isinstance(p, dict) and p.get("id")]
            self.rules = [x for x in (d.get("rules") or []) if isinstance(x, dict) and x.get("id")]
            if not d.get("rules_baked") or not doc_rows:
                for x in self.rules:                 # 旧版工程：规则还没写进正文，生成工作稿后套用一次
                    x["_pending"] = True
            self.checked_seams = set(d.get("checked_seams") or [])
            self.toc_ignored = {str(k): dict(v) for k, v in (d.get("toc_ignored") or {}).items() if isinstance(v, dict)}
            self.ignored_issues = set(d.get("ignored_issues") or [])
            self.ignored_repeats = set(d.get("ignored_repeats") or [])
            self._reset_preview_state()
            out = d.get("output") or ""
            self.output_edited = bool(out)
            self.ed_output.setText(out)
            self.scan_sig = None
            if doc_rows:
                # 恢复工作稿：正文、目录都按工程里保存的来，不扫描原文件
                opts = self.get_options()
                self.pending_toc = {}
                self.toc_locked = bool(d.get("toc_locked"))
                self.pv = core.PreviewData(files=list(d.get("doc_files") or d["files"]), items=core.doc_from_json(doc_rows),
                                           css=core.book_css(opts), key_anchor=dict(d.get("doc_key_anchor") or {}),
                                           out_dir=self.pv_tmp, missing_images=0, images={})
                self.doc_dirty = True
                self._doc_sig = d.get("doc_sig")
                self.history = [dict(h, chain=None, toc=[]) for h in d.get("history") or [] if isinstance(h, dict)]
                self._populate_from_states([e for e in d.get("toc") or [] if isinstance(e, dict)])
                self._toc_applied = {k: v for k, v in (d.get("toc_applied") or {}).items() if isinstance(v, dict)}
                for e in self.toc_states():
                    self._toc_applied.setdefault(e["key"], core.toc_tree_vals(e))
                self.scan_sig = core.scan_signature(d["files"], opts)
                self.recompute_view()
                self._prune_toc("打开工程时清理目录")   # 旧版留下的「校对时已删除」等已不在正文里的目录项
            else:
                self.pending_toc = {e["key"]: dict(e, edited=True) for e in d.get("toc") or [] if e.get("key")}
        finally:
            self._loading = False
        self.project_path = path
        self.settings.setValue("last_dir", os.path.dirname(os.path.abspath(path)))
        self.on_meta_changed()
        self.on_files_changed()
        missing = sum(1 for p in d["files"] if not os.path.isfile(p))
        if self._doc_locked():
            self._update_toc_lock_ui()
            self._start_image_load()
            self.update_stale()
            self.msg(f"已打开工程：{esc(os.path.basename(path))}，恢复了工作稿（软件里改过的正文，{len(self.pv.items)} 块）和目录，"
                     "没有重新读取原文件" + (f"；{missing} 个原文件不存在，其中的图片可能缺失" if missing else "") + "。",
                     "warn" if missing else "ok")
            return
        self.msg(f"已打开工程：{esc(os.path.basename(path))}（{len(d['files'])} 个文件"
                 + (f"，其中 {missing} 个不存在" if missing else "") + "），正在恢复目录…",
                 "warn" if missing else "info")
        self.start_scan(source=True)

    def new_project(self, *_):
        if self.is_building():
            self.msg("正在生成中，请稍后再新建", "warn")
            return
        self._loading = True
        try:
            self.file_list.clear()
            self.tree.clear()
            self.preview.clear()
            self.meta_titles, self.meta_authors = [], []
            self.title_edited = self.author_edited = self.output_edited = False
            self._fill_combo(self.cb_title, [], False)
            self._fill_combo(self.cb_author, [], False)
            self.cb_title.setEditText("")
            self.cb_author.setEditText("")
            self.ed_publisher.clear()
            self.ed_tags.clear()
            self.ed_desc.clear()
            self.ed_output.clear()
            self.cover = None
            self.cover_cleared = False
            self.cover_view.set_image(None)
            self.lbl_cover_info.setText("未设置（扫描后会自动生成文字封面）")
            self.first_image = None
            self.btn_cover_html.setEnabled(False)
            self.book_uuid = str(uuid.uuid4())
            self.pending_toc = {}
            self.project_path = None
            self.scan_sig = None
            self.patches = []
            self.rules = []
            self.toc_locked = False
            self.toc_ignored = {}
            self.checked_seams = set()
            self.ignored_issues, self.ignored_repeats = set(), set()
            self._reset_preview_state()
            self.sug_tree.clear()
            self.sug_panel.hide()
            self.btn_sug.setText("💡 智能建议")
        finally:
            self._loading = False
        self.on_meta_changed()
        self.on_files_changed()
        self.update_toc_count()
        self.msg("已新建空白工程（处理选项保持不变）", "info")

    # ------------------------------------------------------------------ 自动保存 / 恢复
    def session_path(self):
        d = QStandardPaths.writableLocation(QStandardPaths.StandardLocation.AppDataLocation) or os.path.expanduser("~")
        try:
            os.makedirs(d, exist_ok=True)
        except OSError:
            d = os.path.expanduser("~")
        return os.path.join(d, "last_session.h2e.json")

    def autosave(self):
        if not self.files():
            return
        try:
            tmp = self.session_path() + ".tmp"
            with open(tmp, "w", encoding="utf-8") as fh:
                json.dump(self.project_dict(), fh, ensure_ascii=False)
            os.replace(tmp, self.session_path())
        except Exception as e:  # noqa
            self.log(f"⚠ 自动保存失败：{e}")

    def offer_restore(self):
        p = self.session_path()
        if self.files() or not os.path.isfile(p):
            return
        try:
            with open(p, encoding="utf-8") as fh:
                d = json.load(fh)
            n = len(d.get("files") or [])
            k = len(d.get("patches") or []) + len(d.get("rules") or []) + len(d.get("history") or [])
            title = (d.get("meta") or {}).get("title") or ""
        except Exception:
            return
        if n:
            self.msg(f"上次的工作已自动保存：{esc(title) + ' · ' if title else ''}{n} 个文件"
                     + (f"、{k} 处修改/替换规则" if k else "") + "。 <a href='restore'>恢复上次的工作</a>", "info")

    # ------------------------------------------------------------------ 设置 / 拖放 / 关闭
    def _restore_settings(self):
        s = self.settings
        geo = s.value("geometry")
        if geo:
            self.restoreGeometry(geo)
        st = s.value("split")
        if st:
            self.split.restoreState(st)
        vs = s.value("toc_split3")
        if vs:
            self.toc_vsplit.restoreState(vs)
        try:
            d = json.loads(s.value("options") or "{}")
            if not isinstance(d, dict):
                d = {}
        except Exception:
            d = {}
        if d and str(s.value("options_rev", "")) != OPTIONS_REV:
            d["heading_levels"] = [1]        # 新默认：标题标签只识别 H1（「第X章」等仍由章节正则识别）
            d["toc_page"] = True             # 新默认：封面后插入可跳转目录页
        self.set_options(core.Options.from_dict(d))
        self.chk_auto.setChecked(str(s.value("auto_scan", "true")).lower() == "true")
        self.chk_open_after.setChecked(str(s.value("open_after", "false")).lower() == "true")
        self.chk_autosort.setChecked(str(s.value("auto_sort", "true")).lower() == "true")
        self.chk_numrule.blockSignals(True)
        self.chk_numrule.setChecked(str(s.value("sug_num_rule", "true")).lower() == "true")
        self.chk_numrule.blockSignals(False)
        lang = s.value("language")
        if lang:
            self.cb_lang.setCurrentText(str(lang))

    def save_settings(self):
        s = self.settings
        s.setValue("geometry", self.saveGeometry())
        s.setValue("split", self.split.saveState())
        s.setValue("toc_split3", self.toc_vsplit.saveState())
        s.setValue("options", json.dumps(asdict(self.get_options()), ensure_ascii=False))
        s.setValue("options_rev", OPTIONS_REV)
        s.setValue("auto_scan", "true" if self.chk_auto.isChecked() else "false")
        s.setValue("open_after", "true" if self.chk_open_after.isChecked() else "false")
        s.setValue("auto_sort", "true" if self.chk_autosort.isChecked() else "false")
        s.setValue("sug_num_rule", "true" if self.chk_numrule.isChecked() else "false")
        s.setValue("language", self.cb_lang.currentText().strip())

    def dragEnterEvent(self, e):
        if e.mimeData().hasUrls():
            e.acceptProposedAction()

    def dropEvent(self, e):
        paths = [u.toLocalFile() for u in e.mimeData().urls() if u.isLocalFile()]
        if paths:
            e.acceptProposedAction()
            self.add_paths(paths)

    def closeEvent(self, e):
        if self.edit_dirty:
            self.apply_edit(auto=True)
        self.autosave()
        self.save_settings()
        for w in (self.scan_worker, self.build_worker, self.preview_worker):
            try:
                if w is not None and w.isRunning():
                    w.wait(8000)
            except RuntimeError:
                pass
        shutil.rmtree(self.pv_tmp, ignore_errors=True)
        super().closeEvent(e)


# ============================================================================ 入口
def main():
    try:  # WebEngine 要求在创建 QApplication 之前设置
        QApplication.setAttribute(Qt.ApplicationAttribute.AA_ShareOpenGLContexts)
    except Exception:
        pass
    app = QApplication(sys.argv)
    app.setApplicationName("HTML2EPUB")
    app.setStyle("Fusion")
    try:  # Qt 6.8+：强制浅色，避免与样式表冲突
        app.styleHints().setColorScheme(Qt.ColorScheme.Light)
    except Exception:
        pass
    app.setPalette(app.style().standardPalette())
    f = app.font()
    f.setFamilies(UI_FAMILIES + [f.family()])
    app.setFont(f)
    app.setStyleSheet(QSS)
    w = MainWindow()
    w.show()
    args = [a for a in sys.argv[1:] if os.path.exists(a)]
    if args:
        QTimer.singleShot(0, lambda: w.add_paths(args))
    if os.environ.get("H2E_SELFTEST"):      # 打包后自检（build_exe.py 调用）：跑一遍转换后自动退出
        QTimer.singleShot(1500, lambda: _selftest(app, os.environ["H2E_SELFTEST"]))
    sys.exit(app.exec())


def _selftest(app, report):
    """打包后自检：跑一遍转换；有网页引擎时再确认它能显示页面、页面里的点击能传回程序（双击跳转靠它）。
    报告最后一行是 OK 表示转换成功；网页引擎的结果在 web_render / web_click 两行"""
    lines = [f"webengine={HAS_WEBENGINE}"]
    if not HAS_WEBENGINE and WEBENGINE_ERROR:
        lines.append("webengine_error=" + WEBENGINE_ERROR.replace("\n", " ")[:500])
    tail = "OK"
    try:
        d = tempfile.mkdtemp(prefix="h2e_selftest_")
        src = os.path.join(d, "a.html")
        with open(src, "w", encoding="utf-8") as f:
            f.write('<html><head><meta charset="utf-8"><title>自检</title></head><body>'
                    '<h1>第一章 测试</h1><p>正文<sup>[1]</sup>。</p><h1>第二章 测试</h1><p>结束。</p></body></html>')
        js = os.path.join(d, "b.json")
        with open(js, "w", encoding="utf-8") as f:
            json.dump({"title": "自检", "chapters": [{"title": "第三章", "content": "内容"}]}, f, ensure_ascii=False)
        opts = core.Options(notes_mode="markers")
        res = core.scan_files([src, js], opts)
        toc = [dict(key=c.key, title=c.title, level=c.level, checked=c.checked) for c in res.candidates]
        out = os.path.join(d, "out.epub")
        core.build_epub([src, js], opts, dict(title="自检", author="", language="zh"), toc, None, out)
        core.export_json([src, js], opts, dict(title="自检", author="", language="zh"), toc, os.path.join(d, "out.json"))
        lines.append(f"chapters={sum(1 for t in toc if t['checked'])}")
        lines.append(f"epub_bytes={os.path.getsize(out)}")
        try:
            cc_err = core.chinese_error("t2s")
            cc_out = core.convert_chinese_text("測試國家", "t2s")
            lines.append("chinese=" + ("ok" if not cc_err and cc_out == "测试国家" else (cc_err or f"结果不对：{cc_out}")))
        except Exception as e:  # noqa  繁简转换是可选功能，出错不算自检失败
            lines.append(f"chinese=检查出错：{type(e).__name__}: {e}")
        shutil.rmtree(d, ignore_errors=True)
    except Exception:
        tail = traceback.format_exc()

    def finish(web_lines):
        try:
            with open(report, "w", encoding="utf-8") as f:
                f.write("\n".join(lines + list(web_lines) + [tail]))
        finally:
            app.exit(0)

    if HAS_WEBENGINE:
        try:
            _selftest_web(finish)
        except Exception as e:  # noqa
            finish([f"web_render=检查出错：{type(e).__name__}: {e}", "web_click=未运行"])
    else:
        try:
            _selftest_lite(finish)
        except Exception as e:  # noqa
            finish([f"tb_click=检查出错：{type(e).__name__}: {e}"])


# 简易预览自检用的页面：故意包含 Qt 放锚点容易出错的地方（文档开头、表格后面、空标记后面、只有图片的段落、
# 带 <br> 的多行、重复的文字）。(块序号, html, 要点的字)
_LITE_TEST_BLOCKS = [
    (0, '<h1 data-pvk="0">第一章 开头</h1>', "开头"),
    (1, '<p data-pvk="1">甲乙丙丁戊己庚辛。</p>', "戊己"),
    (2, '<table class="pv-seam" data-pvk="2" width="100%" bgcolor="#fef3c7"><tr><td>▼ 接缝 #1　a → b</td></tr></table>', "接缝"),
    (3, '<p data-pvk="3">表格后面的一段话。</p>', "后面"),
    (4, '<div class="pv-mk" data-pvk="4"></div>', None),
    (5, '<p data-pvk="5">空标记后面的一段。</p>', "标记后"),
    (6, '<p data-pvk="6">＊＊＊</p>', "＊＊"),
    (7, '<p data-pvk="7">春眠不觉晓，<br/>处处闻啼鸟。</p>', "啼鸟"),
    (8, '<p data-pvk="8">＊＊＊</p>', "＊＊"),
    (9, '<p data-pvk="9"><b>粗体</b>开头的<span>一段</span>文字。</p>', "开头的"),
]


def _selftest_lite(done):
    """简易预览（精简版 exe 用它）：显示一页合并预览，对几个段落模拟真实的鼠标单击和双击，
    看能不能认出点的是哪一块（单击选中 / 双击跳到编辑区靠它）。结果交给 done([...])"""
    d = tempfile.mkdtemp(prefix="h2e_selftest_tb_")
    v = PreviewView(d, simple=True)
    v.setAttribute(Qt.WidgetAttribute.WA_DontShowOnScreen, True)
    v.resize(420, 320)
    v.show()
    got = []
    v.linkClicked.connect(got.append)
    body = "\n".join(h for _k, h, _w in _LITE_TEST_BLOCKS)
    v.show_html('<!DOCTYPE html><html><head><meta charset="utf-8"/><style>p { margin: 0 0 10px; }</style></head>'
                f'<body>{body}</body></html>', 0)
    want = [k for k, _h, _w in _LITE_TEST_BLOCKS]

    def mouse(kind, pt):
        vp = v.tb.viewport()
        btns = Qt.MouseButton.NoButton if kind == QEvent.Type.MouseButtonRelease else Qt.MouseButton.LeftButton
        ev = QMouseEvent(kind, QPointF(pt), QPointF(vp.mapToGlobal(pt)), Qt.MouseButton.LeftButton, btns,
                         Qt.KeyboardModifier.NoModifier)
        QApplication.sendEvent(vp, ev)

    def run():
        res = []
        try:
            idx = v._tb_index()
            ks = {k for _p, k in idx}
            anchors = v._tb_anchor_pos()
            res.append(f"tb_index={len(ks & set(want))}/{len(want)}"
                       f"（锚点 {len(anchors)} 个；文字 {len(v._tb_plain)} 字）")
            bad = []
            plain = v._tb_plain
            seen = 0
            for k, _h, word in _LITE_TEST_BLOCKS:
                if not word:
                    continue
                i = plain.find(word, seen)
                if i < 0:
                    bad.append(f"{k}:页面里找不到「{word}」")
                    continue
                seen = i + len(word)
                c = QTextCursor(v.tb.document())
                c.setPosition(i + 1)
                v.tb.setTextCursor(c)
                v.tb.ensureCursorVisible()
                c.clearSelection()
                v.tb.setTextCursor(c)
                pt = v.tb.cursorRect(c).center()
                got.clear()
                mouse(QEvent.Type.MouseButtonPress, pt)
                mouse(QEvent.Type.MouseButtonRelease, pt)
                mouse(QEvent.Type.MouseButtonDblClick, pt)
                mouse(QEvent.Type.MouseButtonRelease, pt)
                picks = [x for x in got if x.startswith("/pick/")]
                edits = [x for x in got if x.startswith("/edit/")]
                if picks != [f"/pick/{k}"]:
                    bad.append(f"{k}:单击→{picks or '没反应'}")
                if len(edits) != 1 or not edits[0].startswith(f"/edit/{k}/"):
                    bad.append(f"{k}:双击→{edits or '没反应'}")
            res.append("tb_click=ok" if not bad else "tb_click=" + "；".join(bad)[:600])
        except Exception as e:  # noqa
            res.append(f"tb_click=检查出错：{type(e).__name__}: {e}")
        finally:
            try:
                v.hide()
                v.deleteLater()
            except Exception:  # noqa
                pass
            shutil.rmtree(d, ignore_errors=True)
        done(res)

    _selftest_lite.keep = v                     # 防止被回收
    QTimer.singleShot(400, run)


def _selftest_web(done, timeout_ms=60000):
    """用和预览同样的 PvPage 加载一个小页面：读回页面文字（渲染进程正常），再让页面跳到内部命令地址
    （预览里单击 / 双击段落就是这样通知程序的），看 linkClicked 能不能收到。结果交给 done([...])"""
    st = {"render": f"超时：{timeout_ms // 1000} 秒内页面没有显示出来", "click": "未运行", "fin": False}
    view = QWebEngineView()
    page = PvPage(view)
    view.setPage(page)
    view.resize(320, 200)
    timer = QTimer()
    timer.setSingleShot(True)

    def js(code, cb=None):
        if cb is None:
            page.runJavaScript(code)
            return
        try:
            page.runJavaScript(code, 0, cb)
        except TypeError:
            page.runJavaScript(code, cb)

    def finish():
        if st["fin"]:
            return
        st["fin"] = True
        timer.stop()
        res = [f"web_render={st['render']}", f"web_click={st['click']}"]
        QTimer.singleShot(0, view.deleteLater)
        done(res)

    def on_click(path):
        st["click"] = "ok" if path.startswith("/selftest/7") else f"收到意外的命令 {path}"
        finish()

    def on_text(v):
        if v == "h2e-ok":
            st["render"] = "ok"
            st["click"] = "超时：页面发出的点击没有传回程序"
            js(f"location.href = 'http://{PV_HOST}/selftest/7';")
        else:
            st["render"] = f"页面内容不对（读到 {v!r}）"
            finish()

    def on_loaded(ok):
        if st["fin"] or st["render"] == "ok":     # 被拦下的跳转也可能再触发一次 loadFinished
            return
        if not ok:
            st["render"] = "页面加载失败"
            finish()
            return
        js("(document.getElementById('t') || {}).textContent || ''", on_text)

    def on_crash(status, code):
        st["render"] = f"网页渲染进程退出（{status}，代码 {code}）"
        finish()

    page.linkClicked.connect(on_click)
    page.loadFinished.connect(on_loaded)
    try:
        page.renderProcessTerminated.connect(on_crash)
    except Exception:  # noqa
        pass
    timer.timeout.connect(finish)
    timer.start(timeout_ms)
    _selftest_web.keep = (view, page, timer)     # 防止被回收
    page.setHtml('<html><head><meta charset="utf-8"></head><body><p id="t">h2e-ok</p></body></html>')


if __name__ == "__main__":
    main()
