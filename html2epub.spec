# -*- mode: python ; coding: utf-8 -*-
# PyInstaller 打包配置（精简版 / 完整版）
# 用法：python build_exe.py         （推荐，会自动建干净的虚拟环境）
#   或：pyinstaller html2epub.spec --noconfirm --clean
# 环境变量：
#   H2E_FULL=1       完整版：带 Chromium 网页引擎（Qt WebEngine），预览排版与阅读器一致（精简版的简易预览同样支持双击段落跳到编辑区）；
#                    体积大很多。打包环境里必须装的是完整版 PySide6（build_exe.py --full 会自动准备）
#   H2E_ONEDIR=1     生成文件夹版（启动更快，总体积略大）；默认生成单个 exe
#   H2E_KEEP_D3D=1   保留 d3dcompiler_47.dll（极少数电脑去掉后界面打不开时再用；完整版总是保留）
#   H2E_KEEP_ALL=1   不裁剪 Qt 文件（打包后打不开时对比排查）
#   H2E_UPX=1        用 UPX 压缩（build_exe.py 找到 upx.exe 时自动设置；用 .spec 时不能用 --noupx 参数）
import os

APP_NAME = "HTML2EPUB"
FULL = os.environ.get("H2E_FULL") == "1"
ONEDIR = os.environ.get("H2E_ONEDIR") == "1"
KEEP_D3D = os.environ.get("H2E_KEEP_D3D") == "1" or FULL   # 网页引擎（ANGLE）用它做 GPU 渲染
KEEP_ALL = os.environ.get("H2E_KEEP_ALL") == "1"   # 不裁剪 Qt 文件（排查用）
USE_UPX = os.environ.get("H2E_UPX") == "1"         # build_exe.py 找到 upx.exe 时才设为 1

# ---------------------------------------------------------------- 不打包的 Python 模块
QT_UNUSED = [
    # 网页引擎及其依赖（完整版会把这一组留下，见下面 WEB_NEEDS）
    "PySide6.QtWebEngineCore", "PySide6.QtWebEngineWidgets", "PySide6.QtWebChannel", "PySide6.QtWebSockets",
    "PySide6.QtNetwork", "PySide6.QtQml", "PySide6.QtQuick", "PySide6.QtQuickWidgets", "PySide6.QtPositioning",
    "PySide6.QtOpenGL", "PySide6.QtOpenGLWidgets", "PySide6.QtPrintSupport",
    # 两个版本都用不到的 Qt 模块
    "PySide6.QtWebEngineQuick", "PySide6.QtQuickControls2", "PySide6.QtPdf", "PySide6.QtPdfWidgets",
    "PySide6.QtSvg", "PySide6.QtSvgWidgets", "PySide6.QtSql", "PySide6.QtTest", "PySide6.QtXml",
    "PySide6.QtConcurrent", "PySide6.QtDBus", "PySide6.QtMultimedia", "PySide6.QtMultimediaWidgets",
    "PySide6.QtCharts", "PySide6.QtDataVisualization", "PySide6.Qt3DCore", "PySide6.QtBluetooth",
    "PySide6.QtSensors", "PySide6.QtSerialPort", "PySide6.QtDesigner", "PySide6.QtHelp", "PySide6.QtUiTools",
    "PySide6.QtStateMachine", "PySide6.QtSpatialAudio", "PySide6.QtTextToSpeech",
]
# 网页引擎的 Python 绑定在导入时会连带导入这些模块，缺一个 HAS_WEBENGINE 就会变成 False（悄悄退回简易预览）
WEB_NEEDS = {
    "PySide6.QtWebEngineCore", "PySide6.QtWebEngineWidgets", "PySide6.QtWebChannel", "PySide6.QtWebSockets",
    "PySide6.QtNetwork", "PySide6.QtQml", "PySide6.QtQuick", "PySide6.QtQuickWidgets", "PySide6.QtPositioning",
    "PySide6.QtOpenGL", "PySide6.QtOpenGLWidgets", "PySide6.QtPrintSupport",
}
if FULL and KEEP_ALL:
    QT_UNUSED = []                                       # 完整版排查：Qt 模块一个都不排除
elif FULL:
    QT_UNUSED = [m for m in QT_UNUSED if m not in WEB_NEEDS]

EXCLUDES = QT_UNUSED + [
    # 其他界面库 / 大型库（装在同一环境里时不要被顺带打进去）
    "PyQt5", "PyQt6", "PySide2", "tkinter", "_tkinter", "PIL.ImageTk", "PIL.ImageQt",
    "PIL._tkinter_finder", "numpy", "scipy", "pandas", "matplotlib", "IPython", "jupyter",
    "html5lib", "cchardet", "chardet", "charset_normalizer",
    # 用不到的标准库
    "unittest", "doctest", "pydoc", "pydoc_data", "lib2to3", "xmlrpc", "sqlite3", "test",
    "distutils", "setuptools", "pkg_resources", "pip", "venv", "ensurepip", "turtle",
    "turtledemo", "idlelib", "curses",
]

HIDDEN = ["epub_core", "lxml.etree", "lxml.html", "bs4.builder._lxml", "bs4.builder._htmlparser"]
if FULL:
    HIDDEN += ["PySide6.QtWebEngineCore", "PySide6.QtWebEngineWidgets"]

# ---------------------------------------------------------------- 繁简转换（可选）
# opencc-python-reimplemented 的词典（dictionary/*.txt）和配置（config/*.json）是数据文件，
# PyInstaller 不会自动带上，缺了 exe 里的繁简转换就用不了。打包环境里没装它时跳过（exe 照样能用，只是不能繁简转换）
DATAS = []
OPENCC_INFO = "没有（打包环境里没装 opencc-python-reimplemented，exe 不带繁简转换）"
try:
    import importlib.util
    if importlib.util.find_spec("opencc") is not None:
        from PyInstaller.utils.hooks import collect_data_files
        _cc = collect_data_files("opencc")
        DATAS += _cc
        HIDDEN += ["opencc"]
        OPENCC_INFO = f"已打包 {len(_cc)} 个文件" if _cc else "装了 opencc，但没找到词典文件（exe 里的繁简转换可能用不了）"
except Exception as _e:
    OPENCC_INFO = f"收集失败：{type(_e).__name__}: {_e}"

a = Analysis(
    ["html2epub.py"],
    pathex=["."],
    binaries=[],
    datas=DATAS,
    hiddenimports=HIDDEN,
    hookspath=[],
    hooksconfig={},
    runtime_hooks=[],
    excludes=EXCLUDES,
    noarchive=False,
    optimize=1,          # 去掉 assert，模块略小
)

# ---------------------------------------------------------------- 不打包的 Qt 文件（DLL / 插件 / 语言包）
# 插件：只保留 Windows 平台插件、Windows 样式和常用图片格式（jpg / png / gif / ico / webp）
DROP_PLUGINS = (
    "platforms/qminimal", "platforms/qoffscreen", "platforms/qdirect2d",
    "imageformats/qtiff", "imageformats/qicns", "imageformats/qtga", "imageformats/qwbmp",
    "imageformats/qpdf", "imageformats/qsvg",
    "plugins/iconengines/", "plugins/generic/", "plugins/networkinformation/", "plugins/tls/",
    "plugins/platforminputcontexts/", "plugins/sqldrivers/", "plugins/multimedia/",
    "plugins/position/", "plugins/qmltooling/",
)
if FULL:
    # 完整版不删任何 Qt6*.dll（网页引擎依赖哪些由 PyInstaller 自动分析，删错一个就打不开），
    # 也保留 opengl32sw.dll（没有可用显卡驱动时的软件渲染）和网页引擎的 resources
    DROP = DROP_PLUGINS + ("/qml/",)
else:
    DROP = DROP_PLUGINS + (
        "qt6webengine", "qtwebengine", "qt6quick", "qt6qml", "qt6pdf", "qt6network", "qt6svg",
        "qt6opengl", "qt6virtualkeyboard", "qt6printsupport", "qt6sql", "qt6dbus", "qt6multimedia",
        "opengl32sw.dll",                     # 约 20MB 的软件 OpenGL，精简版的界面不用 OpenGL
        "/qml/", "resources/qtwebengine",
    )
if not KEEP_D3D:
    DROP += ("d3dcompiler_47.dll",)

# 网页引擎的界面语言包（qtwebengine_locales，几十个 .pak）只留中文和英文（其他语言自动退回英文）
WEB_LOCALES = ("en-us.pak", "zh-cn.pak", "zh-tw.pak")


def _keep(entry):
    if KEEP_ALL:
        return True
    name = "/" + str(entry[0] or "").lower().replace("\\", "/")
    src = str(entry[1] or "").lower().replace("\\", "/") if len(entry) > 1 else ""
    for p in (name, src):
        if "/qtwebengine_locales/" in p:
            return FULL and p.rsplit("/", 1)[-1] in WEB_LOCALES
    if "/translations/" in name or "/translations/" in src:   # Qt 自带的 .qm 语言包，本工具没有加载
        return False
    return not any(k in name or k in src for k in DROP)


before = sum(1 for _ in a.binaries) + sum(1 for _ in a.datas)
a.binaries = [e for e in a.binaries if _keep(e)]
a.datas = [e for e in a.datas if _keep(e)]
after = len(a.binaries) + len(a.datas)

# 体积清单：打包后看 build/bundle_sizes.txt，就知道还剩哪些大文件
try:
    rows = []
    for e in list(a.binaries) + list(a.datas):
        try:
            rows.append((os.path.getsize(e[1]), e[0]))
        except Exception:
            pass
    rows.sort(reverse=True)
    names = " ".join(str(r[1]).lower() for r in rows)
    os.makedirs("build", exist_ok=True)
    with open(os.path.join("build", "bundle_sizes.txt"), "w", encoding="utf-8") as fh:
        fh.write(f"{'完整版（带网页引擎）' if FULL else '精简版'}：去掉 {before - after} 个文件；剩余 {after} 个，"
                 f"合计 {sum(r[0] for r in rows) / 1048576:.1f} MB（压缩前）\n")
        fh.write(f"繁简转换词典：{OPENCC_INFO}\n")
        if FULL:
            miss = [k for k in ("qtwebengineprocess", "qt6webenginecore", "icudtl.dat", "qtwebengine_resources")
                    if k not in names]
            fh.write("网页引擎文件：" + ("齐全" if not miss else "缺少 " + "、".join(miss)) + "\n")
        fh.write("\n")
        for size, name in rows[:60]:
            fh.write(f"{size / 1048576:8.2f} MB  {name}\n")
except Exception:
    pass

pyz = PYZ(a.pure)

# UPX 压缩这些文件容易导致打不开，跳过
UPX_EXCLUDE = ["vcruntime140.dll", "vcruntime140_1.dll", "msvcp140.dll", "ucrtbase.dll",
               "python3.dll", "python310.dll", "python311.dll", "python312.dll", "python313.dll",
               "qwindows.dll", "qmodernwindowsstyle.dll", "qwindowsvistastyle.dll",
               "Qt6Core.dll", "Qt6Gui.dll", "Qt6Widgets.dll", "shiboken6.abi3.dll", "pyside6.abi3.dll",
               "Qt6WebEngineCore.dll", "Qt6WebEngineWidgets.dll", "QtWebEngineProcess.exe",
               "Qt6Quick.dll", "Qt6Qml.dll", "Qt6QuickWidgets.dll", "Qt6OpenGL.dll", "opengl32sw.dll",
               "d3dcompiler_47.dll"]

if ONEDIR:
    exe = EXE(pyz, a.scripts, [], exclude_binaries=True, name=APP_NAME, debug=False,
              bootloader_ignore_signals=False, strip=False, upx=USE_UPX, upx_exclude=UPX_EXCLUDE,
              console=False, disable_windowed_traceback=False)
    coll = COLLECT(exe, a.binaries, a.datas, strip=False, upx=USE_UPX, upx_exclude=UPX_EXCLUDE, name=APP_NAME)
else:
    exe = EXE(pyz, a.scripts, a.binaries, a.datas, [], name=APP_NAME, debug=False,
              bootloader_ignore_signals=False, strip=False, upx=USE_UPX, upx_exclude=UPX_EXCLUDE,
              runtime_tmpdir=None, console=False, disable_windowed_traceback=False)
