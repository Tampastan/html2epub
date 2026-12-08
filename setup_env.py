# -*- coding: utf-8 -*-
"""HTML2EPUB 运行环境准备

一般不用直接运行它，双击这些 .bat 即可：
    start.bat        菜单：启动程序 / 准备环境 / 打包 / 环境检查 …
    setup_env.bat    准备或修复运行环境（.venv）
    run_app.bat      启动程序（第一次会自动准备环境）
    build_exe.bat    打包 exe

命令行（setup_env.bat 后面也可以跟这些参数）：
    python setup_env.py                   交互式准备环境
    python setup_env.py --auto            不提问，按上次的选择（没有就用默认值）准备
    python setup_env.py --ensure          快速检查，缺什么补什么（run_app.bat 每次启动时调用）
    python setup_env.py --lite            精简版：简易预览（默认）
    python setup_env.py --full            完整版：带网页引擎预览（多下载一百多 MB）
    python setup_env.py --mirror tuna     清华镜像；aliyun = 阿里云；也可以直接写地址；off = 不用镜像
    python setup_env.py --proxy http://代理:端口      off = 不用代理
    python setup_env.py --download wheels             在能上网的电脑上下载离线安装包
    python setup_env.py --download wheels --target-py 3.12   给装了别的 Python 版本的电脑下载
    python setup_env.py --offline wheels              用离线安装包安装（不联网）
    python setup_env.py --fresh           删掉 .venv 重新建
    python setup_env.py --check           环境检查报告（同时保存为 env_report.txt）
    python setup_env.py --shortcut        在桌面创建快捷方式
    python setup_env.py --uninstall       卸载 Python 环境，只保留打包好的 exe（版本稳定后用）
    python setup_env.py --clean-build     只删打包时的临时文件（.venv-build / .venv-build-full / build），保留运行环境和 exe
    python setup_env.py --clean           全部删除：.venv / .venv-build / .venv-build-full / build / dist（含 exe）
    python setup_env.py --menu            菜单

只用 Python 标准库；build_exe.py 也调用这里的函数。
"""
import argparse
import base64
import hashlib
import json
import os
import platform
import re
import shutil
import stat
import struct
import subprocess
import sys
import tempfile
import time
import venv
from urllib.parse import urlparse

HERE = os.path.dirname(os.path.abspath(__file__))
VENV = os.path.join(HERE, ".venv")
STAMP_NAME = "h2e_env.json"
SETTINGS = os.path.join(HERE, ".h2e_setup.json")
REQ = os.path.join(HERE, "requirements.txt")
REPORT = os.path.join(HERE, "env_report.txt")
BUILD_VENVS = (os.path.join(HERE, ".venv-build"), os.path.join(HERE, ".venv-build-full"))  # 精简版 / 完整版打包环境
EXE_ONLY = os.path.join(HERE, ".h2e_exe_only")   # 有这个文件：已卸载 Python 环境，run_app.bat / start.bat 直接启动 exe
WIN = os.name == "nt"
MIN_PY = (3, 9)
GOOD_PY = ((3, 10), (3, 13))          # PySide6 各版本都有安装包的区间（推荐 3.12）
MIRRORS = {"tuna": ("清华镜像", "https://pypi.tuna.tsinghua.edu.cn/simple"),
           "aliyun": ("阿里云镜像", "https://mirrors.aliyun.com/pypi/simple/")}
DEFAULT_REQ = ["PySide6-Essentials>=6.5", "beautifulsoup4>=4.11", "lxml>=4.9", "Pillow>=9.0"]
BUILD_REQ = ["pyinstaller>=6.0"]
# 可选组件：装不上不影响其他功能（单独安装，失败只提示）。opencc-python-reimplemented = 繁简转换，纯 Python，不用编译
OPTIONAL_REQ = ["opencc-python-reimplemented>=0.1.6"]
APP_FILES = ("html2epub.py", "epub_core.py")
VCREDIST = "https://aka.ms/vs/17/release/vc_redist.x64.exe"


# ============================================================================ 输出
def setup_console():
    """输出被重定向到文件时，遇到 √ 之类的字符不要崩溃。"""
    for st in (sys.stdout, sys.stderr):
        try:
            st.reconfigure(errors="replace")
        except Exception:
            pass


def info(msg=""):
    print(msg, flush=True)


def warn(msg):
    print("！ " + msg, flush=True)


def fail(msg, code=1):
    print("× " + msg, flush=True)
    sys.exit(code)


def mask(url):
    """不在屏幕和报告里显示代理密码。"""
    return re.sub(r"//[^/@\s]+@", "//***@", url or "")


def q(s):
    return f'"{s}"' if (" " in s or not s) else s


# ============================================================================ 设置
def load_settings():
    s = {"mode": "lite", "mirror": "", "proxy": "", "offline": ""}
    try:
        with open(SETTINGS, encoding="utf-8") as f:
            s.update({k: v for k, v in json.load(f).items() if k in s})
    except Exception:
        pass
    if s["mode"] not in ("lite", "full"):
        s["mode"] = "lite"
    return s


def save_settings(s):
    try:
        with open(SETTINGS, "w", encoding="utf-8") as f:
            json.dump(s, f, ensure_ascii=False, indent=1)
    except Exception as e:
        warn(f"保存设置失败：{e}")


def describe(s):
    if s.get("offline"):
        src = f"离线包 {s['offline']}"
    elif s.get("mirror"):
        src = MIRRORS.get(s["mirror"], (s["mirror"],))[0]
    else:
        src = "官方 pypi.org（连不上时自动改用清华镜像）"
    if s.get("proxy") and not s.get("offline"):
        src += f"，代理 {mask(s['proxy'])}"
    return src


def read_requirements(mode="lite"):
    pkgs = []
    if os.path.exists(REQ):
        with open(REQ, encoding="utf-8") as f:
            for line in f:
                line = line.split("#", 1)[0].strip()
                if line:
                    pkgs.append(line)
    pkgs = pkgs or list(DEFAULT_REQ)
    if mode == "full":   # 完整版 PySide6 = Essentials + Addons（网页引擎在 Addons 里）
        pkgs = [re.sub(r"(?i)^pyside6-essentials", "PySide6", p) for p in pkgs]
    return pkgs


def _req_name(p):
    return re.split(r"[<>=!~\[; ]", p.strip(), 1)[0].lower().replace("_", "-")


def optional_requirements(pkgs=()):
    """还没写进 requirements.txt 的可选组件"""
    have = {_req_name(p) for p in pkgs}
    return [p for p in OPTIONAL_REQ if _req_name(p) not in have]


def install_optional(py, s, pkgs=(), interactive=False):
    """逐个安装可选组件；失败只提示，返回没装上的列表"""
    failed = []
    for p in optional_requirements(pkgs):
        info(f"安装可选组件 {_req_name(p)}（繁简转换）…")
        if not pip_install(py, [p], s, interactive=interactive):
            failed.append(p)
            warn(f"{_req_name(p)} 没装上：繁简转换用不了，其他功能不受影响。"
                 f"以后可以重新运行 setup_env.bat，或手动执行 pip install {_req_name(p)}")
    return failed


def stamp_key(mode, pkgs):
    return hashlib.sha1("|".join([mode] + list(pkgs)).encode("utf-8")).hexdigest()[:12]


# ============================================================================ Python / 路径检查
def python_problems(ver=None, bits=None):
    ver = tuple(ver or sys.version_info[:2])
    bits = bits or struct.calcsize("P") * 8
    probs = []
    if ver < MIN_PY:
        probs.append(f"Python {ver[0]}.{ver[1]} 太旧，需要 3.9 或更高（推荐 3.12 64 位）")
    if bits != 64:
        probs.append("当前是 32 位 Python，界面库 PySide6 只有 64 位版本，请安装 64 位的 Python 3.12")
    return probs


def python_notes(ver=None):
    ver = tuple(ver or sys.version_info[:2])
    if ver > GOOD_PY[1]:
        return [f"Python {ver[0]}.{ver[1]} 比较新，PySide6 可能还没有对应的安装包；装不上时请改装 Python 3.12"]
    if ver < GOOD_PY[0] and ver >= MIN_PY:
        return [f"Python {ver[0]}.{ver[1]} 偏旧，新版 PySide6 已不支持，会装较早的版本；建议以后换成 3.12"]
    return []


def path_warnings():
    w = []
    if "onedrive" in HERE.lower():
        w.append("程序放在 OneDrive 同步文件夹里。运行环境有上万个小文件，同步会很慢甚至出错，"
                 "建议把整个文件夹挪到例如 D:\\HTML2EPUB")
    if len(HERE) > 120:
        w.append(f"文件夹路径太长（{len(HERE)} 个字符），安装时可能超出 Windows 的路径长度限制，建议挪到浅一点的位置")
    if re.search(r"[&%!^]", HERE):
        w.append("文件夹路径里有 & % ! ^ 这类符号，.bat 可能出错，建议改个文件夹名")
    try:
        free = shutil.disk_usage(HERE).free
        if free < 1.5 * 1024 ** 3:
            w.append(f"磁盘剩余空间只有 {free / 1024 ** 3:.1f} GB，建议至少留 1.5 GB")
    except Exception:
        pass
    return w


# ============================================================================ 虚拟环境
def venv_python(path=VENV, windowed=False):
    if WIN:
        return os.path.join(path, "Scripts", "pythonw.exe" if windowed else "python.exe")
    return os.path.join(path, "bin", "python")


def same_path(a, b):
    return os.path.normcase(os.path.abspath(a)) == os.path.normcase(os.path.abspath(b))


def running_inside(path):
    return same_path(sys.prefix, path)


def venv_works(path=VENV):
    py = venv_python(path)
    if not os.path.exists(py):
        return False
    try:
        r = subprocess.run([py, "-c", "import sys"], capture_output=True, timeout=60)
        return r.returncode == 0
    except Exception:
        return False


def has_pip(py):
    try:
        return subprocess.run([py, "-m", "pip", "--version"], capture_output=True, timeout=120).returncode == 0
    except Exception:
        return False


def base_python():
    b = getattr(sys, "_base_executable", "") or sys.executable
    return b if os.path.exists(b) else sys.executable


def pip_cmd(py):
    """给 py 这个环境装库用的 pip 命令。环境里没有 pip 时先补装；补不上就借用原来那个 Python 的 pip。"""
    if has_pip(py):
        return [py, "-m", "pip"]
    try:
        subprocess.run([py, "-m", "ensurepip", "--upgrade", "--default-pip"], capture_output=True, timeout=300)
    except Exception:
        pass
    if has_pip(py):
        return [py, "-m", "pip"]
    b = base_python()
    if not same_path(b, py) and has_pip(b):
        v = subprocess.run([b, "-m", "pip", "--version"], capture_output=True, text=True).stdout or ""
        m = re.search(r"pip (\d+)\.(\d+)", v)
        if m and (int(m.group(1)), int(m.group(2))) >= (22, 3):
            return [b, "-m", "pip", "--python", py]
    fail("虚拟环境里没有 pip，也没法补装。请从 python.org 安装完整版 Python 3.12（64 位），"
         "然后运行 setup_env.bat --fresh")


def rmtree(path):
    def onerr(func, p, _exc):
        try:
            os.chmod(p, stat.S_IWRITE)
            func(p)
        except Exception:
            raise
    try:
        shutil.rmtree(path, onerror=onerr)
    except Exception as e:
        fail(f"删不掉 {path}：{e}\n  多半是文件正被占用：请先关闭正在运行的 HTML2EPUB 和用这个环境的命令行窗口，再试一次")


def make_venv(path=VENV, fresh=False, label=".venv"):
    if fresh and os.path.isdir(path):
        if running_inside(path):
            fail(f"当前正在用 {label} 里的 Python 运行，没法删除它。请双击 setup_env.bat 后选择重建，"
                 f"或运行 setup_env.bat --fresh")
        info(f"删除旧环境 {label} …")
        rmtree(path)
    if os.path.isdir(path) and not venv_works(path):
        if running_inside(path):
            fail(f"{label} 已损坏，请运行 setup_env.bat --fresh")
        warn(f"{label} 已损坏，或者是从别的电脑拷来的（里面记着原来那台电脑的 Python 位置），重新创建")
        rmtree(path)
    if not os.path.exists(venv_python(path)):
        probs = python_problems()
        if probs:
            fail("；".join(probs))
        info(f"创建虚拟环境 {label}（Python {platform.python_version()}：{sys.executable}）…")
        try:
            venv.create(path, with_pip=True)
        except (Exception, SystemExit) as e:     # 有的发行版缺 ensurepip 时直接 sys.exit()
            if not venv_works(path):
                if os.path.isdir(path):
                    shutil.rmtree(path, ignore_errors=True)
                fail(f"创建虚拟环境失败：{e}\n  这个 Python 可能缺少 venv 组件。"
                     f"请从 python.org 安装完整版 Python 3.12（64 位）后再试")
            warn("这个 Python 没带 ensurepip，改用它自己的 pip 给虚拟环境装库")
        if not venv_works(path):
            fail(f"虚拟环境 {label} 创建后无法运行，请把上面的信息发给我")
    return venv_python(path)


def read_stamp(path=VENV):
    try:
        with open(os.path.join(path, STAMP_NAME), encoding="utf-8") as f:
            return json.load(f)
    except Exception:
        return {}


def write_stamp(data, path=VENV):
    try:
        with open(os.path.join(path, STAMP_NAME), "w", encoding="utf-8") as f:
            json.dump(data, f, ensure_ascii=False, indent=1)
    except Exception as e:
        warn(f"写入环境标记失败：{e}")


# ============================================================================ pip
PATTERNS = [
    ("ssl", r"CERTIFICATE_VERIFY_FAILED|certificate verify failed|SSLError|SSL: |self.signed certificate"),
    ("space", r"No space left|Errno 28|磁盘空间不足"),
    ("longpath", r"WinError 206|filename or extension is too long|Long Path|path too long"),
    ("perm", r"Access is denied|拒绝访问|WinError 5\b|WinError 32|being used by another process|另一个程序正在使用"),
    ("net", r"ConnectTimeout|ReadTimeout|timed out|NewConnectionError|Failed to establish|getaddrinfo failed|"
            r"ProxyError|Tunnel connection failed|Max retries exceeded|Name or service not known|"
            r"Temporary failure in name resolution|Connection refused|Connection reset|RemoteDisconnected|"
            r"HTTP error 40[37]|407 Proxy"),
    ("nodist", r"No matching distribution found|Could not find a version that satisfies"),
]


def classify(log):
    for kind, pat in PATTERNS:
        if re.search(pat, log or "", re.I):
            return kind
    return "other"


def explain(kind, s=None):
    s = s or {}
    ver = f"{sys.version_info[0]}.{sys.version_info[1]}"
    tips = {
        "ssl": ["HTTPS 证书校验失败——公司网络常见（网关会替换证书）。可以：",
                "  ① 有公司代理的话：setup_env.bat --proxy http://代理地址:端口",
                "  ② 请 IT 放行 pypi.org 和 files.pythonhosted.org（或清华镜像）",
                "  ③ 离线安装：在能上网的电脑上 setup_env.bat --download wheels，"
                "把整个文件夹拷过来后 setup_env.bat --offline wheels"],
        "net": ["连不上下载源。可以：",
                "  ① 检查网络；公司网络需要代理时：setup_env.bat --proxy http://代理地址:端口",
                "  ② 换个镜像：setup_env.bat --mirror aliyun（或 --mirror tuna）",
                "  ③ 离线安装：在能上网的电脑上 setup_env.bat --download wheels，拷过来后 setup_env.bat --offline wheels"],
        "nodist": ([f"离线包文件夹里缺少某些安装包，或者和这台电脑的 Python {ver} 不匹配。",
                    f"  请在能上网的电脑上重新下载：setup_env.bat --download wheels --target-py {ver}"]
                   if s.get("offline") else
                   [f"没找到适合 Python {ver}（64 位）的安装包，多半是 Python 太新或太旧。",
                    "  请安装 Python 3.12（64 位，python.org），然后重新运行 setup_env.bat --fresh"]),
        "space": ["磁盘空间不足，清理出至少 1.5 GB 后重试"],
        "longpath": ["路径太长。请把整个文件夹挪到例如 D:\\HTML2EPUB 这样的浅位置，再运行 setup_env.bat --fresh"],
        "perm": ["文件被占用或没有权限。请关闭正在运行的 HTML2EPUB，稍等杀毒软件扫描结束后重试；",
                 "  还不行就把文件夹挪到自己有写权限的位置（例如 D:\\HTML2EPUB）"],
        "other": ["请看上面的报错。也可以运行 setup_env.bat --check，把生成的 env_report.txt 发给我"],
    }
    for line in tips.get(kind, tips["other"]):
        info(line)


def pip_args(s):
    a = []
    if s.get("offline"):
        return ["--no-index", "--find-links", s["offline"]]
    m = s.get("mirror") or ""
    if m:
        a += ["-i", MIRRORS.get(m, (m, m))[1]]
    if s.get("proxy"):
        a += ["--proxy", s["proxy"]]
    return a


def run_pip(cmd):
    """pip 直接输出到窗口（能看到进度条），同时把详细日志写进临时文件，失败时用来判断原因。"""
    fd, logp = tempfile.mkstemp(prefix="h2e_pip_", suffix=".log")
    os.close(fd)
    shown = [mask(c) for c in cmd]
    info("> " + " ".join(q(c) for c in shown))
    env = dict(os.environ, PYTHONIOENCODING="utf-8", PIP_DISABLE_PIP_VERSION_CHECK="1")
    try:
        rc = subprocess.run(cmd + ["--log", logp], cwd=HERE, env=env).returncode
    except KeyboardInterrupt:
        raise
    except Exception as e:
        return 1, str(e)
    try:
        with open(logp, encoding="utf-8", errors="replace") as f:
            log = f.read()[-60000:]
    except Exception:
        log = ""
    try:
        os.remove(logp)
    except Exception:
        pass
    return rc, log


def pip_install(py, pkgs, s, extra=(), interactive=False):
    """安装；连不上 / 证书错误时自动换办法重试。成功返回 True。s 里的下载源可能被改成实际可用的那个。"""
    base = pip_cmd(py) + ["install", "--prefer-binary"] + list(extra)
    tried = set()
    flags = []
    while True:
        rc, log = run_pip(base + pip_args(s) + flags + list(pkgs))
        if rc == 0:
            return True
        if "--use-feature=truststore" in flags and re.search(r"no such option|invalid choice|unrecognized", log, re.I):
            flags.remove("--use-feature=truststore")
            warn("这个版本的 pip 不支持系统证书，跳过这个办法")
            kind = "ssl"
        else:
            kind = classify(log)
        if s.get("offline"):
            info()
            explain(kind, s)
            return False
        if kind == "ssl" and "truststore" not in tried:
            tried.add("truststore")
            warn("证书校验失败（公司网络常见），改用 Windows 系统证书重试 …")
            flags = ["--use-feature=truststore"]
            continue
        if kind == "ssl" and interactive and "trusted" not in tried:
            tried.add("trusted")
            hosts = ["pypi.org", "files.pythonhosted.org"]
            if s.get("mirror"):
                hosts = [urlparse(MIRRORS.get(s["mirror"], (s["mirror"], s["mirror"]))[1]).hostname or ""]
            if ask(f"仍然失败。是否对 {', '.join(hosts)} 跳过证书校验？（只在公司内网这样做）(y/n)",
                   ["y", "n", "Y", "N"], "n").lower() == "y":
                flags = [x for h in hosts if h for x in ("--trusted-host", h)]
                continue
        if kind in ("net", "ssl") and not s.get("mirror") and "mirror" not in tried:
            tried.add("mirror")
            warn("连不上 pypi.org，改用清华镜像重试 …")
            s["mirror"] = "tuna"
            flags = [f for f in flags if f == "--use-feature=truststore"]
            continue
        info()
        explain(kind, s)
        return False


VERIFY_CODE = r'''
import importlib, importlib.util, json, struct, sys
r = {"python": sys.version.split()[0], "bits": struct.calcsize("P") * 8, "mods": {}, "errors": {}}
for m in ("bs4", "lxml", "PIL", "PySide6", "PySide6.QtWidgets"):
    try:
        mod = importlib.import_module(m)
        r["mods"][m] = str(getattr(mod, "__version__", "") or "ok")
    except Exception as e:
        r["errors"][m] = type(e).__name__ + ": " + str(e)
try:
    r["webengine"] = importlib.util.find_spec("PySide6.QtWebEngineWidgets") is not None
except Exception:
    r["webengine"] = False
r["optional"] = {}
try:   # 可选：繁简转换（只报告，不算错误）
    from opencc import OpenCC
    r["optional"]["opencc"] = "ok" if OpenCC("t2s").convert("\u6e2c\u8a66") == "\u6d4b\u8bd5" else "converted wrong"
except Exception as e:
    r["optional"]["opencc"] = "missing: " + type(e).__name__
if len(sys.argv) > 1:
    sys.path.insert(0, sys.argv[1])
    try:
        import epub_core
        r["mods"]["epub_core"] = "ok"
    except Exception as e:
        r["errors"]["epub_core"] = type(e).__name__ + ": " + str(e)
print("H2E_JSON=" + json.dumps(r, ensure_ascii=True))
'''


def verify(py, check_app=True):
    try:
        r = subprocess.run([py, "-c", VERIFY_CODE] + ([HERE] if check_app else []),
                           capture_output=True, text=True, encoding="utf-8", errors="replace", timeout=180)
        m = re.search(r"H2E_JSON=(.*)", r.stdout or "")
        if m:
            return json.loads(m.group(1))
        return {"errors": {"python": (r.stderr or r.stdout or "无输出").strip()[-800:]}, "mods": {}}
    except Exception as e:
        return {"errors": {"python": str(e)}, "mods": {}}


def explain_verify(res):
    errs = res.get("errors", {})
    for m, e in errs.items():
        warn(f"{m} 导入失败：{e}")
    txt = " ".join(errs.values())
    if "DLL load failed" in txt or "找不到指定的模块" in txt:
        info(f"  界面库需要微软 VC++ 运行库：下载安装 {VCREDIST}，装完后重新运行 run_app.bat")
    if "epub_core" in errs and "No module named" in errs["epub_core"]:
        info("  缺少 epub_core.py：请把发布包里的所有文件放在同一个文件夹里")


def has_webengine(py):
    r = subprocess.run([py, "-c", "import importlib.util as u;print(u.find_spec('PySide6.QtWebEngineWidgets') is not None)"],
                       capture_output=True, text=True)
    return (r.stdout or "").strip() == "True"


# ============================================================================ 准备环境
def setup(s, fresh=False, interactive=False):
    for w in path_warnings():
        warn(w)
    for n in python_notes():
        warn(n)
    missing = [f for f in APP_FILES if not os.path.exists(os.path.join(HERE, f))]
    if missing:
        warn(f"文件夹里缺少 {', '.join(missing)}：环境照样准备，但程序没法运行，请把发布包里的文件放全")
    t0 = time.time()
    py = make_venv(VENV, fresh)
    if os.path.exists(EXE_ONLY):
        try:
            os.remove(EXE_ONLY)                # 重新用回 Python 环境
        except OSError:
            pass
    mode = s.get("mode", "lite")
    pkgs = read_requirements(mode)
    if mode == "lite" and has_webengine(py):
        info("切换到精简版：卸载网页引擎 …")
        subprocess.run(pip_cmd(py) + ["uninstall", "-y", "PySide6", "PySide6-Addons"], cwd=HERE)
    info(f"安装依赖（{'完整版：带网页引擎预览' if mode == 'full' else '精简版：简易预览'}；下载源：{describe(s)}）…")
    if not pip_install(py, pkgs, s, interactive=interactive):
        return 1
    install_optional(py, s, pkgs, interactive=interactive)
    info("检查安装结果 …")
    res = verify(py)
    if res.get("errors"):
        explain_verify(res)
        return 1
    write_stamp({"key": stamp_key(mode, pkgs + optional_requirements(pkgs)), "mode": mode, "python": res.get("python"),
                 "pyside6": res["mods"].get("PySide6"), "webengine": res.get("webengine"),
                 "time": time.strftime("%Y-%m-%d %H:%M:%S")})
    save_settings(s)
    mods = res["mods"]
    info()
    info(f"√ 环境就绪（用时 {time.time() - t0:.0f} 秒）")
    info(f"  Python {res.get('python')}，PySide6 {mods.get('PySide6')}，lxml {mods.get('lxml')}，"
         f"BeautifulSoup {mods.get('bs4')}，Pillow {mods.get('PIL')}")
    info(f"  预览：{'网页引擎（完整）' if res.get('webengine') else '简易预览（精简版）'}")
    cc = res.get("optional", {}).get("opencc", "")
    info(f"  繁简转换：{'可用' if cc == 'ok' else '不可用（' + cc + '），其他功能不受影响'}")
    info("  以后双击 run_app.bat 启动程序")
    return 0


def quick_ok(mode):
    """不启动界面库，只看各模块在不在（run_app.bat 每次启动都调用，要快）。"""
    mods = ["bs4", "lxml", "PIL", "PySide6"]
    if running_inside(VENV):
        import importlib.util as u
        ok = all(u.find_spec(m) is not None for m in mods)
    else:
        code = "import importlib.util as u,sys;sys.exit(0 if all(u.find_spec(m) for m in %r) else 1)" % mods
        try:
            ok = subprocess.run([venv_python(), "-c", code], capture_output=True, timeout=60).returncode == 0
        except Exception:
            ok = False
    return ok


def ensure(s):
    pkgs = read_requirements(s["mode"])
    st = read_stamp()
    # 可选组件也算进 key：新加了繁简转换后第一次启动会自动补装一次；装不上也不会每次启动都重试
    if st.get("key") == stamp_key(s["mode"], pkgs + optional_requirements(pkgs)) and quick_ok(s["mode"]):
        missing = [f for f in APP_FILES if not os.path.exists(os.path.join(HERE, f))]
        if missing:
            fail(f"缺少 {', '.join(missing)}：请把发布包里的所有文件放在同一个文件夹里")
        return 0
    info("运行环境需要补装或更新，自动处理 …")
    return setup(s)


# ============================================================================ 交互
def ask(prompt, choices, default):
    while True:
        try:
            v = input(f"{prompt} [回车 = {default}]：").strip()
        except EOFError:
            info()
            return default
        if not v:
            return default
        if v in choices:
            return v
        info(f"  请输入 {' / '.join(dict.fromkeys(c.lower() for c in choices))}")


def ask_text(prompt, default=""):
    try:
        v = input(f"{prompt}：").strip().strip('"')
    except EOFError:
        info()
        return default
    if v == "-":
        return ""
    return v or default


def ask_network(s):
    if s.get("offline"):
        cur = "4"
    elif not s.get("mirror"):
        cur = "1"
    else:
        cur = {"tuna": "2", "aliyun": "3"}.get(s["mirror"], "5")
    info("\n下载源：")
    info("  1  官方 pypi.org（连不上时会自动改用清华镜像）")
    info("  2  清华镜像（国内推荐）")
    info("  3  阿里云镜像")
    info("  4  本地离线包文件夹（不联网；离线包用 --download 准备）")
    info("  5  其他镜像地址")
    c = ask("请选择", list("12345"), cur)
    if c == "4":
        while True:
            raw = ask_text(f"离线包文件夹 [回车 = {s.get('offline') or 'wheels'}，输入 - 取消]", s.get("offline") or "wheels")
            if not raw:                       # 输入了 -
                c = "1" if not s.get("mirror") else {"tuna": "2", "aliyun": "3"}.get(s["mirror"], "5")
                break
            p = os.path.abspath(os.path.join(HERE, raw))
            if os.path.isdir(p) and any(n.endswith(".whl") for n in os.listdir(p)):
                s["offline"] = p
                return s
            warn(f"{p} 不存在或里面没有 .whl 安装包，请重新输入")
    s["offline"] = ""
    if c == "1":
        s["mirror"] = ""
    elif c == "2":
        s["mirror"] = "tuna"
    elif c == "3":
        s["mirror"] = "aliyun"
    elif c == "5":
        curm = s["mirror"] if s.get("mirror", "").startswith("http") else ""
        url = ask_text("镜像地址（例如 https://mirrors.example.com/pypi/simple）" + (f" [回车 = {curm}]" if curm else ""), curm)
        s["mirror"] = url if url.startswith("http") else ""
    cur = s.get("proxy", "")
    info("\n代理：公司网络需要时填写，例如 http://proxy.example.com:8080；不知道的话直接回车")
    hint = f"回车 = 沿用 {mask(cur)}，输入 - 清除" if cur else "回车 = 不用代理"
    p = ask_text(f"代理地址 [{hint}]", cur)
    if p and not re.match(r"https?://", p, re.I):
        p = "http://" + p
    s["proxy"] = p
    return s


def interactive_setup(s, fresh=False):
    info("=" * 52)
    info("  HTML2EPUB 运行环境准备")
    info("=" * 52)
    info(f"Python：{platform.python_version()}（{struct.calcsize('P') * 8} 位）{sys.executable}")
    probs = python_problems()
    if probs:
        fail("；".join(probs))
    st = read_stamp()
    if st:
        info(f"现有环境：{'完整版' if st.get('mode') == 'full' else '精简版'}，PySide6 {st.get('pyside6')}，"
             f"准备于 {st.get('time')}")
    info("\n预览方式：")
    info("  1  精简版（推荐）：简易预览，下载少、装得快，打包的 exe 也是这个")
    info("  2  完整版：带网页引擎，预览和阅读器更接近，多下载一百多 MB")
    c = ask("请选择", ["1", "2"], "2" if s.get("mode") == "full" else "1")
    s["mode"] = "full" if c == "2" else "lite"
    ask_network(s)
    if not fresh and os.path.isdir(VENV) and st:
        fresh = ask("\n删掉现有环境重新建？（一般不用，环境出问题时再选）(y/n)", ["y", "n", "Y", "N"], "n").lower() == "y"
    info()
    return setup(s, fresh=fresh, interactive=True)


# ============================================================================ 其他功能
def download(dest, s, target_py="", with_full=False):
    dest = os.path.abspath(os.path.join(HERE, dest))
    os.makedirs(dest, exist_ok=True)
    pkgs = read_requirements("full" if with_full else "lite")
    pkgs = pkgs + optional_requirements(pkgs) + BUILD_REQ
    cmd = [sys.executable, "-m", "pip", "download", "-d", dest, "--prefer-binary"]
    tv = target_py or (f"{sys.version_info[0]}.{sys.version_info[1]}" if not WIN else "")
    if tv:   # 给别的 Python 版本 / 在非 Windows 电脑上下载 Windows 用的包
        cmd += ["--only-binary=:all:", "--platform", "win_amd64", "--python-version", tv, "--implementation", "cp"]
    info(f"下载离线安装包到 {dest}（{'完整版' if with_full else '精简版'} + 打包工具 PyInstaller；"
         f"目标 Python {tv or platform.python_version()}，Windows 64 位）…")
    s2 = dict(s, offline="")
    rc, log = run_pip(cmd + pip_args(s2) + pkgs)
    if rc != 0:
        explain(classify(log), s2)
        return 1
    n = len([f for f in os.listdir(dest) if f.endswith((".whl", ".tar.gz", ".zip"))])
    info(f"\n√ 已下载 {n} 个安装包。把整个程序文件夹（含 {os.path.basename(dest)}）拷到目标电脑后运行：")
    info(f"    setup_env.bat --offline {os.path.basename(dest)}")
    info(f"    build_exe.bat --offline {os.path.basename(dest)}"
         + (f"     （需要打包时；完整版：build_exe.bat --full --offline {os.path.basename(dest)}）" if with_full
            else "     （需要打包时；这些是精简版的包，打完整版 exe 要加 --full 重新下载）"))
    info(f"  注意：目标电脑要装 Python {tv or f'{sys.version_info[0]}.{sys.version_info[1]}'}（64 位）")
    return 0


def check_report():
    lines = [f"HTML2EPUB 环境检查  {time.strftime('%Y-%m-%d %H:%M:%S')}", ""]
    add = lines.append
    add(f"系统：{platform.platform()}  {platform.machine()}")
    add(f"运行本脚本的 Python：{platform.python_version()}（{struct.calcsize('P') * 8} 位）{sys.executable}")
    for p in python_problems() + python_notes():
        add(f"  ！ {p}")
    add(f"程序文件夹：{HERE}")
    for w in path_warnings():
        add(f"  ！ {w}")
    files = ["html2epub.py", "epub_core.py", "build_exe.py", "html2epub.spec", "requirements.txt"]
    add("文件：" + "，".join(f"{f}{'' if os.path.exists(os.path.join(HERE, f)) else '（缺）'}" for f in files))
    s = load_settings()
    add(f"设置：{'完整版' if s['mode'] == 'full' else '精简版'}；下载源 {describe(s)}")
    try:
        import urllib.request
        px = {k: mask(v) for k, v in urllib.request.getproxies().items()}
    except Exception:
        px = {}
    add(f"系统代理：{px or '无'}")
    add("")
    for label, path in ((".venv（运行）", VENV), (".venv-build（精简版打包）", BUILD_VENVS[0]),
                        (".venv-build-full（完整版打包）", BUILD_VENVS[1])):
        if not os.path.isdir(path):
            add(f"{label}：未创建")
            continue
        if not venv_works(path):
            add(f"{label}：已损坏（需要重建：setup_env.bat --fresh）")
            continue
        res = verify(venv_python(path), check_app=(path == VENV))
        st = read_stamp(path)
        cc = res.get("optional", {}).get("opencc", "")
        add(f"{label}：Python {res.get('python')}；" + "，".join(f"{k} {v}" for k, v in res.get("mods", {}).items()) +
            f"；网页引擎 {'有' if res.get('webengine') else '无'}；繁简转换 {'可用' if cc == 'ok' else '不可用（' + cc + '）'}"
            + (f"；准备于 {st.get('time')}" if st.get("time") else ""))
        for m, e in res.get("errors", {}).items():
            add(f"  × {m}：{e}")
    for p in (os.path.join(HERE, "dist", "HTML2EPUB.exe"), os.path.join(HERE, "dist", "HTML2EPUB")):
        if os.path.isfile(p):
            add(f"已打包：{p}（{os.path.getsize(p) / 1048576:.1f} MB）")
        elif os.path.isdir(p):
            tot = sum(os.path.getsize(os.path.join(r, f)) for r, _d, fs in os.walk(p) for f in fs)
            add(f"已打包：{p}\\（{tot / 1048576:.1f} MB）")
    st_path = os.path.join(HERE, "build", "selftest.txt")
    if os.path.exists(st_path):
        with open(st_path, encoding="utf-8", errors="replace") as f:
            add("上次打包自检：" + f.read().strip().replace("\n", " | ")[:300])
    txt = "\n".join(lines)
    info(txt)
    try:
        with open(REPORT, "w", encoding="utf-8") as f:
            f.write(txt + "\n")
        info(f"\n已保存到 {REPORT}，有问题时把它发给我")
    except Exception as e:
        warn(f"保存报告失败：{e}")
    return 0


def shortcut():
    if not WIN:
        fail("创建桌面快捷方式只支持 Windows")
    pyw = venv_python(windowed=True)
    if not os.path.exists(pyw):
        fail("还没有准备运行环境，请先运行 setup_env.bat")

    def psq(x):
        return "'" + x.replace("'", "''") + "'"
    script = os.path.join(HERE, "html2epub.py")
    ps = ("$d=[Environment]::GetFolderPath('Desktop');"
          "$s=(New-Object -ComObject WScript.Shell).CreateShortcut((Join-Path $d 'HTML2EPUB.lnk'));"
          f"$s.TargetPath={psq(pyw)};$s.Arguments={psq(chr(34) + script + chr(34))};"
          f"$s.WorkingDirectory={psq(HERE)};$s.Description='HTML2EPUB';$s.Save()")
    enc = base64.b64encode(ps.encode("utf-16-le")).decode("ascii")
    try:
        r = subprocess.run(["powershell", "-NoProfile", "-ExecutionPolicy", "Bypass", "-EncodedCommand", enc],
                           capture_output=True, timeout=60)
        ok = r.returncode == 0
    except Exception:
        ok = False
    if ok:
        info("√ 桌面上已创建「HTML2EPUB」快捷方式")
        return 0
    warn("没能自动创建（公司电脑可能限制了 PowerShell）。可以手动：右键 run_app.bat → 发送到 → 桌面快捷方式")
    return 1


# ============================================================================ 清理 / 卸载
def dir_size(p):
    if os.path.isfile(p):
        return os.path.getsize(p)
    n = 0
    for r, _d, fs in os.walk(p):
        for f in fs:
            try:
                n += os.path.getsize(os.path.join(r, f))
            except OSError:
                pass
    return n


def human(n):
    return f"{n / 1073741824:.2f} GB" if n >= 1073741824 else f"{n / 1048576:.0f} MB" if n >= 1048576 else f"{n / 1024:.0f} KB"


def find_exes():
    """打包好的 exe：单个 exe 和 / 或 文件夹版"""
    out = []
    one = os.path.join(HERE, "dist", "HTML2EPUB.exe")
    d = os.path.join(HERE, "dist", "HTML2EPUB", "HTML2EPUB.exe")
    for p in (d, one):          # 和 run_app.bat / start.bat 一样，先找文件夹版（打包菜单默认就是文件夹版）
        if os.path.isfile(p):
            out.append(p)
    return out


def pip_cache_dir():
    """pip 的下载缓存（PySide6 等安装包会留在这里，几百 MB）。只删缓存，不影响已经装好的任何 Python 程序"""
    for py in (base_python(), sys.executable):
        try:
            r = subprocess.run([py, "-m", "pip", "cache", "dir"], capture_output=True, text=True, timeout=60)
            p = (r.stdout or "").strip().splitlines()[-1:] if r.returncode == 0 else []
            if p and os.path.isdir(p[0]):
                return p[0]
        except Exception:
            pass
    p = os.path.join(os.environ.get("LOCALAPPDATA", ""), "pip", "Cache") if WIN else os.path.expanduser("~/.cache/pip")
    return p if os.path.isdir(p) else ""


def _remove(targets, freed=0):
    for p in targets:
        if running_inside(p):
            warn(f"正在用 {p} 运行，跳过（关掉这个窗口后，可以直接在资源管理器里删掉这个文件夹）")
            continue
        n = dir_size(p)
        name = os.path.relpath(p, HERE) if p.startswith(HERE) else p
        if os.path.isdir(p):
            # 先改名再删：文件正被占用（如 HTML2EPUB 还开着）时改名会直接失败，
            # 不会删到一半留下一个坏掉的环境
            tmp = p.rstrip("\\/") + ".deleting"
            try:
                if os.path.exists(tmp):
                    shutil.rmtree(tmp, ignore_errors=True)
                os.rename(p, tmp)
            except OSError as e:
                warn(f"删不掉 {name}：{e}\n  多半是文件正被占用：请先关闭 HTML2EPUB 和用这个环境的命令行窗口，再试一次")
                continue
            try:
                rmtree(tmp)
            except SystemExit:
                continue
        else:
            try:
                os.remove(p)
            except OSError as e:
                warn(f"删不掉 {name}：{e}")
                continue
        freed += n
        info(f"  已删除 {name}（{human(n)}）")
    return freed


def _yes(prompt, default="n", yes=False):
    return yes or ask(prompt + "(y/n)", ["y", "n", "Y", "N"], default).lower() == "y"


def exe_shortcut(exe):
    """桌面快捷方式指向 exe（卸载 Python 环境后用）"""
    if not WIN:
        return 1

    def psq(x):
        return "'" + x.replace("'", "''") + "'"
    ps = ("$d=[Environment]::GetFolderPath('Desktop');"
          "$s=(New-Object -ComObject WScript.Shell).CreateShortcut((Join-Path $d 'HTML2EPUB.lnk'));"
          f"$s.TargetPath={psq(exe)};$s.WorkingDirectory={psq(os.path.dirname(exe))};"
          "$s.Description='HTML2EPUB';$s.Save()")
    enc = base64.b64encode(ps.encode("utf-16-le")).decode("ascii")
    try:
        r = subprocess.run(["powershell", "-NoProfile", "-ExecutionPolicy", "Bypass", "-EncodedCommand", enc],
                           capture_output=True, timeout=60)
        if r.returncode == 0:
            info("  √ 桌面快捷方式「HTML2EPUB」已指向 exe")
            return 0
    except Exception:
        pass
    warn("没能自动创建快捷方式。可以手动：右键 exe → 发送到 → 桌面快捷方式")
    return 1


def uninstall(yes=False, cache=None):
    """版本稳定、只用 exe 以后：删掉 Python 运行环境和打包环境，释放空间。打包好的 exe 不动"""
    exes = find_exes()
    info("卸载 Python 环境（只保留打包好的 exe）")
    info("-" * 52)
    if exes:
        info("会保留这些 exe（它们自带运行所需的一切，不需要 Python）：")
        for e in exes:
            where = os.path.dirname(e) if e.endswith(os.path.join("HTML2EPUB", "HTML2EPUB.exe")) else e
            info(f"  {where}（{human(dir_size(where))}）")
    else:
        warn("还没有打包好的 exe（dist 文件夹里没有）。卸载后程序就用不了了，要用时得重新准备环境（几分钟、需联网）")
        if not _yes("仍然卸载？", "n", yes):
            info("已取消。建议先在菜单里选 3 打包 exe，确认 exe 好用后再卸载")
            return 0

    targets = [p for p in (VENV, *BUILD_VENVS, os.path.join(HERE, "build"),
                           os.path.join(HERE, "__pycache__"), REPORT) if os.path.exists(p)]
    sizes = {p: dir_size(p) for p in targets}
    if targets:
        info("\n将删除：")
        for p in targets:
            info(f"  {os.path.relpath(p, HERE)}（{human(sizes[p])}）")
    cdir = pip_cache_dir()
    csize = dir_size(cdir) if cdir else 0
    s = load_settings()
    wheels = s.get("offline") or os.path.join(HERE, "wheels")
    wsize = dir_size(wheels) if os.path.isdir(wheels) else 0
    if not targets and csize < 1048576 and not wsize:
        info("没有需要删除的东西，Python 环境已经卸载过了")
        _mark_exe_only(exes)
        return 0
    info(f"  合计 {human(sum(sizes.values()))}")
    info("（程序文件、你的设置、生成的 EPUB 都不会删）")
    if not _yes("确定删除？", "n", yes):
        info("已取消")
        return 0
    info()
    freed = _remove(targets)

    if csize >= 1048576:
        info(f"\npip 下载缓存：{cdir}（{human(csize)}）")
        info("  这是安装时下载的安装包副本。删掉不影响电脑上任何已装好的程序，只是以后重装时要重新下载")
        do = cache if cache is not None else (yes or _yes("一起清掉？", "y"))
        if do:
            freed = _remove([cdir], freed)
    if wsize:
        info(f"\n离线安装包文件夹：{wheels}（{human(wsize)}）")
        if not yes and _yes("一起删掉？（以后要在不能上网的电脑上装环境时还要用）", "n"):
            freed = _remove([wheels], freed)
            if s.get("offline"):
                s["offline"] = ""
                save_settings(s)

    _mark_exe_only(exes)
    info()
    info(f"√ 已卸载，共释放 {human(freed)}")
    if exes:
        info("  以后双击 run_app.bat 或 start.bat 会直接打开 exe，不会再自动安装 Python 环境")
        info(f"  也可以直接双击：{exes[0]}")
        info("  只想留 exe 的话，可以把它（文件夹版要拷整个 HTML2EPUB 文件夹）拷到任何地方单独用，")
        info("  程序文件夹里的 .py / .bat 都可以不要")
        if WIN and not yes and _yes("\n在桌面创建指向 exe 的快捷方式？", "y"):
            exe_shortcut(exes[0])
    info("\n要恢复 Python 环境（改代码、重新打包）：双击 setup_env.bat 即可")
    info("\n如果电脑上的 Python 本身也不再需要（这一步要你自己做，确认没有别的程序在用 Python）：")
    info("  Windows 设置 → 应用 → 已安装的应用 → 搜「Python」→ 卸载 Python 3.x")
    info("  （从 Microsoft Store 装的 Python 也在这里卸载；python.org 装的还会有一个「Python Launcher」，一并卸载）")
    return 0


def _mark_exe_only(exes):
    if not exes:
        return
    try:
        with open(EXE_ONLY, "w", encoding="utf-8") as f:
            f.write("exe only: run_app.bat / start.bat start the exe directly. Run setup_env.bat to use Python again.\n")
    except OSError:
        pass


def clean_build(yes=False):
    """只删打包时用的临时文件：.venv-build / .venv-build-full（打包环境，各几百 MB）和 build。运行环境 .venv 和 exe 都保留"""
    targets = [p for p in (*BUILD_VENVS, os.path.join(HERE, "build")) if os.path.exists(p)]
    if not targets:
        info("没有打包临时文件")
        return 0
    info("将删除：")
    for p in targets:
        info(f"  {os.path.relpath(p, HERE)}（{human(dir_size(p))}）")
    info("（运行环境 .venv 和打包好的 exe 都保留；下次打包会重新建打包环境）")
    if not _yes("确定删除？", "y", yes):
        info("已取消")
        return 0
    info(f"√ 已释放 {human(_remove(targets))}")
    return 0


def clean(yes=False):
    """全部删除，包括打包好的 exe"""
    targets = [p for p in (VENV, *BUILD_VENVS, os.path.join(HERE, "build"),
                           os.path.join(HERE, "dist"), os.path.join(HERE, "__pycache__")) if os.path.exists(p)]
    if not targets:
        info("没有需要清理的东西")
        return 0
    info("将删除：")
    for p in targets:
        info(f"  {os.path.relpath(p, HERE)}（{human(dir_size(p))}）")
    if os.path.isdir(os.path.join(HERE, "dist")):
        warn("dist 里是打包好的 exe，也会删掉。只想留 exe 的话请改选「卸载 Python 环境，只保留 exe」")
    info("（程序文件、离线包文件夹和你的设置都不会删）")
    if not _yes("确定删除？", "n", yes):
        info("已取消")
        return 0
    freed = _remove(targets)
    if os.path.exists(EXE_ONLY):
        os.remove(EXE_ONLY)
    info(f"√ 已清理，释放 {human(freed)}。需要时重新运行 setup_env.bat 即可")
    return 0


def clean_menu():
    info("  1  卸载 Python 环境，只保留打包好的 exe（版本稳定、只用 exe 时选这个）")
    info("  2  只删打包临时文件（.venv-build、.venv-build-full、build），保留运行环境和 exe")
    info("  3  全部删除：运行环境、打包环境和 exe")
    info("  0  返回")
    c = ask("请选择", list("0123"), "1" if find_exes() else "2")
    info()
    if c == "1":
        return uninstall()
    if c == "2":
        return clean_build()
    if c == "3":
        return clean()
    return 0


def launch_app(files=()):
    pyw = venv_python(windowed=True)
    cmd = [pyw if os.path.exists(pyw) else venv_python(), os.path.join(HERE, "html2epub.py")] + list(files)
    kw = {"cwd": HERE}
    if WIN:
        kw["creationflags"] = 0x00000008 | 0x00000200   # DETACHED_PROCESS | CREATE_NEW_PROCESS_GROUP
    else:
        kw["start_new_session"] = True
    subprocess.Popen(cmd, **kw)
    info("√ 已启动 HTML2EPUB（窗口没出现的话：运行 run_app.bat debug 查看报错）")


def env_status():
    st = read_stamp()
    if not os.path.isdir(VENV):
        if os.path.exists(EXE_ONLY) and find_exes():
            return "已卸载，只用 exe（选 1 打开 exe；要恢复选 2）"
        return "未准备（选 2）"
    if not st:
        return "未完成（选 2 修复）"
    return f"已就绪：{'完整版' if st.get('mode') == 'full' else '精简版'}，Python {st.get('python')}，PySide6 {st.get('pyside6')}"


def menu():
    while True:
        info()
        info("=" * 52)
        info("  HTML2EPUB")
        info(f"  运行环境：{env_status()}")
        info("=" * 52)
        info("  1  启动 HTML2EPUB")
        info("  2  准备 / 修复运行环境")
        info("  3  打包 exe（精简版：体积小，推荐；完整版：排版与阅读器一致。两种都支持双击预览段落跳到编辑区）")
        info("  4  环境检查（生成 env_report.txt）")
        info("  5  创建桌面快捷方式")
        info("  6  下载离线安装包（给不能上网的电脑用）")
        info("  7  清理 / 卸载 Python 环境（只用 exe 时选这里）")
        info("  0  退出")
        exe_only = not os.path.isdir(VENV) and os.path.exists(EXE_ONLY) and bool(find_exes())
        c = ask("请选择", list("01234567"), "1" if (read_stamp() or exe_only) else "2")
        s = load_settings()
        info()
        if c == "0":
            return 0
        try:
            if c == "1":
                if exe_only:
                    subprocess.Popen([find_exes()[0]], cwd=os.path.dirname(find_exes()[0]))
                    info("√ 已打开 exe")
                    return 0
                if ensure(s) == 0:
                    launch_app()
                    return 0
            elif c == "2":
                interactive_setup(s)
            elif c == "3":
                subprocess.run([sys.executable, os.path.join(HERE, "build_exe.py"), "--menu"], cwd=HERE)
            elif c == "4":
                check_report()
            elif c == "5":
                if ensure(s) == 0:
                    shortcut()
            elif c == "6":
                d = ask_text("保存到哪个文件夹 [回车 = wheels]", "wheels")
                tv = ask_text("目标电脑的 Python 版本，例如 3.12 [回车 = 和本机相同]", "")
                wf = ask("包含完整版（网页引擎，多约 200 MB；离线打包完整版 exe 时需要）？(y/n)",
                         ["y", "n", "Y", "N"], "y").lower() == "y"
                download(d, s, tv, with_full=wf)
            elif c == "7":
                clean_menu()
        except SystemExit as e:      # 子功能里的 fail() 不要直接关掉菜单
            if e.code not in (0, None):
                warn("上面这一步没有完成")
        try:
            input("\n按回车返回菜单 …")
        except EOFError:
            return 0


# ============================================================================ 入口
def main(argv=None):
    setup_console()
    ap = argparse.ArgumentParser(description="HTML2EPUB 运行环境准备")
    ap.add_argument("--auto", action="store_true", help="不提问")
    ap.add_argument("--ensure", action="store_true", help="快速检查，缺什么补什么")
    ap.add_argument("--lite", action="store_true", help="精简版（简易预览）")
    ap.add_argument("--full", action="store_true", help="完整版（带网页引擎预览）")
    ap.add_argument("--mirror", default=None, help="tuna / aliyun / 镜像地址 / off")
    ap.add_argument("--proxy", default=None, help="http://代理:端口 / off")
    ap.add_argument("--offline", default=None, help="离线包文件夹 / off")
    ap.add_argument("--download", default=None, metavar="DIR", help="下载离线安装包到 DIR")
    ap.add_argument("--target-py", default="", help="下载离线包时目标电脑的 Python 版本，例如 3.12")
    ap.add_argument("--fresh", action="store_true", help="删掉 .venv 重新建")
    ap.add_argument("--check", action="store_true", help="环境检查报告")
    ap.add_argument("--shortcut", action="store_true", help="创建桌面快捷方式")
    ap.add_argument("--uninstall", action="store_true", help="卸载 Python 环境，只保留打包好的 exe")
    ap.add_argument("--keep-cache", action="store_true", help="--uninstall 时保留 pip 下载缓存")
    ap.add_argument("--clean-build", action="store_true", help="只删打包临时文件（.venv-build / .venv-build-full / build）")
    ap.add_argument("--clean", action="store_true", help="全部删除：运行环境、打包环境和 exe")
    ap.add_argument("--yes", action="store_true", help="清理 / 卸载时不再确认")
    ap.add_argument("--menu", action="store_true", help="菜单")
    a = ap.parse_args(argv)

    s = load_settings()
    explicit = False
    if a.lite or a.full:
        s["mode"] = "full" if a.full else "lite"
        explicit = True
    if a.mirror is not None:
        s["mirror"] = "" if a.mirror.lower() in ("off", "none", "no", "") else a.mirror.lower() if a.mirror.lower() in MIRRORS else a.mirror
        explicit = True
    if a.proxy is not None:
        p = "" if a.proxy.lower() in ("off", "none", "no", "") else a.proxy
        s["proxy"] = p if (not p or re.match(r"https?://", p, re.I)) else "http://" + p
        explicit = True
    if a.offline is not None:
        if a.offline.lower() in ("off", "none", "no", ""):
            s["offline"] = ""
        else:
            p = os.path.abspath(os.path.join(HERE, a.offline))
            if not os.path.isdir(p):
                fail(f"离线包文件夹不存在：{p}")
            s["offline"] = p
        explicit = True

    try:
        if a.menu:
            return menu()
        if a.check:
            return check_report()
        if a.uninstall:
            return uninstall(a.yes, cache=False if a.keep_cache else None)
        if a.clean_build:
            return clean_build(a.yes)
        if a.clean:
            return clean(a.yes)
        if a.download:
            return download(a.download, s, a.target_py, with_full=a.full)
        if a.shortcut:
            return shortcut()
        if a.ensure:
            return ensure(s)
        if a.auto or explicit or a.fresh or not sys.stdin or not sys.stdin.isatty():
            return setup(s, fresh=a.fresh)
        return interactive_setup(s)
    except KeyboardInterrupt:
        info("\n已取消")
        return 130


if __name__ == "__main__":
    sys.exit(main())
