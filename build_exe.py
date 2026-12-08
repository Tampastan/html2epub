# -*- coding: utf-8 -*-
"""一键打包 exe（Windows）：精简版或完整版

最简单：双击 build_exe.bat（或 start.bat 里选 3），按菜单选。命令行（在 html2epub.py 所在文件夹里）：
    python build_exe.py --menu           菜单
    python build_exe.py                  精简版单个 exe：dist\\HTML2EPUB.exe
    python build_exe.py --onedir         精简版文件夹版：dist\\HTML2EPUB\\（启动更快）
    python build_exe.py --full           完整版文件夹版（带 Chromium 网页引擎，排版与阅读器一致）
    python build_exe.py --full --onefile 完整版单个 exe（每次启动都要先解压，慢）
    python build_exe.py --zip            打包后再压缩成 zip
    python build_exe.py --mirror         用清华镜像装依赖（--mirror aliyun = 阿里云）
    python build_exe.py --proxy http://代理:端口
    python build_exe.py --offline wheels 用离线安装包（setup_env.bat --download wheels 准备；完整版要加 --full）
    python build_exe.py --upx D:\\upx     指定 UPX 所在文件夹，再压缩 10%~25%（可选）
    python build_exe.py --fresh          删除旧的打包环境重新建
    python build_exe.py --keep-all       不裁剪 Qt 文件（打包后打不开时对比排查）
    python build_exe.py --keep-d3d       保留 d3dcompiler_47.dll（完整版总是保留）
    python build_exe.py --no-selftest    打包后不自动自检

精简版：只装 PySide6-Essentials（不含网页引擎），预览用简易引擎，打包环境 .venv-build。
完整版：装完整版 PySide6（含 Qt WebEngine），预览用 Chromium，打包环境 .venv-build-full（与精简版分开，
        来回切换时不用反复下载、卸载网页引擎）。
两种都只装 beautifulsoup4 + lxml + Pillow + PyInstaller（外加可选的 opencc-python-reimplemented 繁简转换），
避免把电脑上其他库顺带打进去。
下载源 / 代理默认沿用 setup_env 里的设置。打包完成后自动打开 exe 跑一次转换（完整版还检查网页引擎能不能
显示页面、能不能收到点击），确认能用。

打包好以后不想留 Python 环境：python setup_env.py --uninstall（只保留 exe）
"""
import argparse
import os
import shutil
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import setup_env as se  # noqa: E402

VENV_LITE = os.path.join(HERE, ".venv-build")
VENV_FULL = os.path.join(HERE, ".venv-build-full")
DIST = os.path.join(HERE, "dist")
WIN = os.name == "nt"


def run(cmd, **kw):
    print(">", " ".join(se.q(str(c)) for c in cmd), flush=True)
    r = subprocess.run(cmd, cwd=HERE, **kw)
    if r.returncode != 0:
        se.fail(f"命令失败（返回码 {r.returncode}）：{' '.join(map(str, cmd))}")
    return r


def mb(n):
    return f"{n / 1048576:.1f} MB"


def edition(a):
    return "完整版（Chromium 网页引擎）" if a.full else "精简版（简易预览）"


def menu(a, s):
    se.info("=" * 60)
    se.info("  HTML2EPUB 打包 exe")
    se.info("=" * 60)
    se.info("  精简版：简易预览，体积小（约 40–60 MB）；单击 / 双击段落同样联动编辑区")
    se.info("  1  精简版 · 文件夹版（推荐，启动快）")
    se.info("  2  精简版 · 文件夹版，并压缩成 zip（方便拷到别的电脑）")
    se.info("  3  精简版 · 单个 exe（只有一个文件，启动稍慢）")
    se.info()
    se.info("  完整版：Chromium 网页引擎预览，排版与阅读器一致；体积大（文件夹约 250–400 MB）")
    se.info("  4  完整版 · 文件夹版")
    se.info("  5  完整版 · 文件夹版，并压缩成 zip")
    se.info("  6  完整版 · 单个 exe（每次启动先解压两三百 MB，要等 10 秒以上，不推荐）")
    se.info()
    se.info("  7  排查版：不裁剪 Qt 文件（打包后打不开、或自检失败时用）")
    se.info("  8  重建打包环境后再打包（打包环境出问题时用）")
    se.info("  0  退出")
    c = se.ask("请选择", list("012345678"), "1")
    if c == "0":
        sys.exit(0)
    if c in ("7", "8"):
        se.info()
        se.info("  1  精简版（文件夹版）")
        se.info("  2  完整版（文件夹版）")
        a.full = se.ask("打哪个版本", ["1", "2"], "1") == "2"
        a.onedir = True
        a.keep_all = c == "7"
        a.fresh = c == "8"
    else:
        a.full = c in ("4", "5", "6")
        a.onedir = c in ("1", "2", "4", "5")
        a.zip = c in ("2", "5")
    se.info(f"\n下载源：{se.describe(s)}")
    if se.ask("沿用这个设置？(y/n)", ["y", "n", "Y", "N"], "y").lower() == "n":
        se.ask_network(s)
        se.save_settings(s)
    se.info()


def selftest(out, onedir, full):
    """打开 exe，让它自己跑一遍转换后退出（html2epub.py 里的 H2E_SELFTEST）。
    完整版还要确认：exe 里真的带上了网页引擎、页面能显示、页面里的点击能传回程序（双击跳转靠它）；
    精简版还要确认：在简易预览里模拟鼠标单击 / 双击几个段落，能认出点的是哪一段（双击跳转靠它）。
    返回 True 通过 / False 失败 / "partial" 能用但双击跳转不正常"""
    exe = os.path.join(out, "HTML2EPUB.exe") if onedir else out
    if not WIN or not os.path.isfile(exe):
        return None
    rep = os.path.join(HERE, "build", "selftest.txt")
    os.makedirs(os.path.dirname(rep), exist_ok=True)
    if os.path.exists(rep):
        os.remove(rep)
    se.info("④ 自检：自动打开 exe 跑一次转换" + ("，并检查网页引擎" if full else "，并检查单击 / 双击段落")
            + "（窗口会闪一下，大约 5–60 秒）…")
    p = subprocess.Popen([exe], cwd=os.path.dirname(exe), env=dict(os.environ, H2E_SELFTEST=rep))
    try:
        p.wait(timeout=240)
    except subprocess.TimeoutExpired:
        p.kill()
        se.warn("自检超时（4 分钟没结束），请手动双击 exe 试一下")
        return False
    txt = ""
    if os.path.exists(rep):
        with open(rep, encoding="utf-8", errors="replace") as f:
            txt = f.read().strip()
    if not txt:
        se.warn(f"exe 启动后没有生成自检报告（返回码 {p.returncode}），多半是界面没能打开")
        return False
    kv = dict(x.split("=", 1) for x in txt.splitlines() if "=" in x and not x.startswith(" "))
    if txt.splitlines()[-1:] != ["OK"]:
        se.warn("自检失败，exe 能打开但转换出错：\n" + txt[-1500:])
        return False
    web = kv.get("webengine") == "True"
    se.info(f"  √ 转换正常：生成 {kv.get('chapters', '?')} 章、{kv.get('epub_bytes', '?')} 字节的 EPUB")
    cc = kv.get("chinese", "")
    if cc == "ok":
        se.info("  √ 繁简转换正常")
    elif cc:   # 可选功能：只提示，不算自检失败
        se.warn(f"exe 里的繁简转换用不了：{cc}\n"
                "  请看 build\\bundle_sizes.txt 第二行「繁简转换词典」：显示「没有」说明打包环境里没装上\n"
                "  opencc-python-reimplemented（看上面的安装提示，或选 8 重建打包环境）；\n"
                "  显示已打包还是不行，请把 build\\selftest.txt 和 build\\bundle_sizes.txt 发给我。（其他功能不受影响）")
    if not full:
        if web:
            se.info("  √ 自检通过（这个 exe 里带了网页引擎，预览用 Chromium）")
            return True
        idx, click = kv.get("tb_index", ""), kv.get("tb_click", "未运行")
        if idx:
            se.info(f"  · 段落定位：{idx}")
        se.info(f"  {'√' if click == 'ok' else '×'} 单击 / 双击段落（双击跳到编辑区靠它）："
                f"{'正常' if click == 'ok' else click}")
        if click == "ok":
            se.info("  √ 精简版自检通过")
            return True
        se.warn("exe 能正常转换，但简易预览里单击 / 双击段落认不准是哪一段，双击跳转可能跳错或没反应")
        return "partial"
    if not web:
        se.warn("完整版自检失败：exe 里没有网页引擎（打开后会退回简易预览）。"
                + (f"\n  原因：{kv['webengine_error']}" if kv.get("webengine_error") else ""))
        return False
    render, click = kv.get("web_render", "未运行"), kv.get("web_click", "未运行")
    se.info(f"  {'√' if render == 'ok' else '×'} 网页引擎显示页面：{'正常' if render == 'ok' else render}")
    se.info(f"  {'√' if click == 'ok' else '×'} 页面点击传回程序（单击选中 / 双击跳到编辑区靠它）："
            f"{'正常' if click == 'ok' else click}")
    if render == "ok" and click == "ok":
        se.info("  √ 完整版自检通过")
        return True
    se.warn("网页引擎没能正常工作，打开后预览可能是空白")
    return False


def drop_other_form(onedir):
    """dist 里只留这次打出来的形式：run_app.bat / start.bat 优先打开文件夹版，
    留着旧的文件夹版会打开旧版本"""
    other = os.path.join(DIST, "HTML2EPUB.exe") if onedir else os.path.join(DIST, "HTML2EPUB")
    if not os.path.exists(other):
        return
    try:
        if os.path.isdir(other):
            shutil.rmtree(other)
        else:
            os.remove(other)
        se.info(f"  已删除上次打包的{'单个 exe' if onedir else '文件夹版'}：{other}"
                f"（避免启动时打开旧版本）")
    except OSError as e:
        se.warn(f"删不掉上次打包的 {other}：{e}\n  请先关掉正在运行的 HTML2EPUB，再手动删掉它，"
                f"否则 run_app.bat 可能打开旧版本")


def main():
    se.setup_console()
    ap = argparse.ArgumentParser()
    ap.add_argument("--menu", action="store_true", help="菜单")
    ap.add_argument("--full", action="store_true", help="完整版：带 Chromium 网页引擎")
    ap.add_argument("--lite", action="store_true", help="精简版（默认）")
    ap.add_argument("--onedir", action="store_true", help="文件夹版（完整版默认就是文件夹版）")
    ap.add_argument("--onefile", action="store_true", help="单个 exe（精简版默认就是单个 exe）")
    ap.add_argument("--mirror", nargs="?", const="tuna", default=None, help="tuna（默认）/ aliyun / 镜像地址 / off")
    ap.add_argument("--proxy", default=None)
    ap.add_argument("--offline", default=None, help="离线包文件夹")
    ap.add_argument("--upx", default="")
    ap.add_argument("--keep-d3d", action="store_true", help="保留 d3dcompiler_47.dll")
    ap.add_argument("--fresh", action="store_true", help="删除旧的打包环境重新建")
    ap.add_argument("mode", nargs="?", default="", help="兼容旧版 build_exe.bat：lite / full / onefile / onedir")
    ap.add_argument("--keep-all", action="store_true", help="不裁剪 Qt 文件（排查打包后打不开的问题）")
    ap.add_argument("--zip", action="store_true", help="打包完成后再压缩成 zip，方便拷贝")
    ap.add_argument("--no-selftest", action="store_true", help="打包后不自动自检")
    a, unknown = ap.parse_known_args()
    if unknown:
        se.warn(f"忽略不认识的参数：{' '.join(unknown)}")
    m = (a.mode or "").lower()
    if m in ("lite", "onedir", "dir", "folder"):
        a.onedir = True
    elif m == "full":
        a.full = True
    elif m and m not in ("onefile", "exe"):
        se.warn(f"不认识的模式「{a.mode}」，按默认方式打包")
    if a.lite:
        a.full = False
    if a.full and not a.onefile:
        a.onedir = True                 # 完整版默认文件夹版：单个 exe 每次启动都要解压两三百 MB
    if a.onefile:
        a.onedir = False

    s = se.load_settings()
    if a.mirror is not None:
        s["mirror"] = "" if a.mirror.lower() == "off" else a.mirror
    if a.proxy is not None:
        s["proxy"] = "" if a.proxy.lower() == "off" else a.proxy
    if a.offline is not None:
        s["offline"] = "" if a.offline.lower() == "off" else os.path.abspath(os.path.join(HERE, a.offline))
        if s["offline"] and not os.path.isdir(s["offline"]):
            se.fail(f"离线包文件夹不存在：{s['offline']}")
    if a.menu:
        menu(a, s)

    for f in ("html2epub.py", "epub_core.py", "html2epub.spec"):
        if not os.path.exists(os.path.join(HERE, f)):
            se.fail(f"缺少 {f}，请把它和 build_exe.py 放在同一个文件夹")
    probs = se.python_problems()
    if probs:
        se.fail("；".join(probs))
    if not WIN:
        se.warn("当前不是 Windows：可以走完流程，但生成的不是 exe")
    for w in se.path_warnings():
        se.warn(w)
    if a.full and WIN and any(ord(ch) > 127 for ch in HERE):
        se.warn("文件夹路径里有中文或其他非英文字符：网页引擎在这种路径下可能启动不了，"
                "建议把整个文件夹放到纯英文路径（例如 C:\\Soft\\html2epub）再打包")

    se.info(f"打包：{edition(a)}，{'文件夹版' if a.onedir else '单个 exe'}"
            + ("，压缩成 zip" if a.zip else "") + ("，不裁剪 Qt 文件" if a.keep_all else ""))
    venv_dir = VENV_FULL if a.full else VENV_LITE
    label = os.path.basename(venv_dir)
    print(f"① 准备干净的打包环境 {label} …", flush=True)
    py = se.make_venv(venv_dir, a.fresh, label)
    mode = "full" if a.full else "lite"
    print(f"② 安装依赖（{edition(a)}"
          + ("，第一次要多下载约 200 MB 网页引擎" if a.full else "，不装网页引擎")
          + f"；下载源：{se.describe(s)}）…", flush=True)
    if not se.pip_install(py, se.read_requirements(mode) + se.BUILD_REQ, s, interactive=bool(a.menu)):
        if a.full and s.get("offline"):
            se.warn("用离线包打完整版时，离线包里要有完整版 PySide6：在能上网的电脑上运行 "
                    "setup_env.bat --download wheels --full 重新下载")
        sys.exit(1)
    if se.install_optional(py, s, se.read_requirements(mode), interactive=bool(a.menu)):
        se.warn("打出来的 exe 将不带繁简转换功能（其他功能正常）")

    if a.full:
        if not se.has_webengine(py):
            se.fail("打包环境里装好了 PySide6，但找不到网页引擎（PySide6-Addons）。"
                    "请选 8 重建打包环境，或运行 build_exe.bat --full --fresh")
    elif se.has_webengine(py):
        # 精简版环境里不能有完整版 PySide6 / 网页引擎，否则会被打进去
        se.warn("打包环境里有网页引擎（完整版 PySide6 / PySide6-Addons），正在卸载 …")
        subprocess.run(se.pip_cmd(py) + ["uninstall", "-y", "PySide6", "PySide6-Addons"], cwd=HERE)
    res = se.verify(py)
    if res.get("errors"):
        se.explain_verify(res)
        sys.exit(1)
    if a.full and not res.get("webengine"):
        se.fail("打包环境里的网页引擎导入失败，请选 8 重建打包环境")

    print("③ 打包 …（完整版文件多，要几分钟）" if a.full else "③ 打包 …", flush=True)
    env = dict(os.environ)
    env["H2E_FULL"] = "1" if a.full else "0"
    env["H2E_ONEDIR"] = "1" if a.onedir else "0"
    env["H2E_KEEP_D3D"] = "1" if a.keep_d3d else "0"
    env["H2E_KEEP_ALL"] = "1" if a.keep_all else "0"
    # 用 .spec 打包时 PyInstaller 不接受 --noupx 之类的参数（会报 makespec options not valid），
    # 是否用 UPX 由环境变量 H2E_UPX 告诉 .spec；--upx-dir 是允许的
    cmd = [py, "-m", "PyInstaller", "html2epub.spec", "--noconfirm", "--clean"]
    upx = a.upx or (os.path.dirname(shutil.which("upx")) if shutil.which("upx") else "")
    if upx and os.path.isfile(os.path.join(upx, "upx.exe" if WIN else "upx")):
        env["H2E_UPX"] = "1"
        cmd += ["--upx-dir", upx]
        print(f"  使用 UPX：{upx}")
    else:
        if a.upx:
            se.warn(f"{a.upx} 里没有 upx.exe，不用 UPX 压缩")
        env["H2E_UPX"] = "0"
    run(cmd, env=env)

    out = os.path.join(DIST, "HTML2EPUB" + ("" if (a.onedir or not WIN) else ".exe"))
    if os.path.isdir(out):
        total = sum(os.path.getsize(os.path.join(r, f)) for r, _d, fs in os.walk(out) for f in fs)
        print(f"\n√ 完成（{edition(a)}）：{out}\n  文件夹总大小 {mb(total)}")
    else:
        print(f"\n√ 完成（{edition(a)}）：{out}\n  exe 大小 {mb(os.path.getsize(out))}")
    if WIN:
        drop_other_form(a.onedir)
    if a.zip:
        import zipfile
        zp = out.rstrip("\\/").removesuffix(".exe") + ".zip"
        with zipfile.ZipFile(zp, "w", zipfile.ZIP_DEFLATED, compresslevel=9) as zf:
            if os.path.isdir(out):
                for r, _d, fs in os.walk(out):
                    for f in fs:
                        full = os.path.join(r, f)
                        zf.write(full, os.path.join(os.path.basename(out), os.path.relpath(full, out)))
            else:
                zf.write(out, os.path.basename(out))
        print(f"  zip：{zp}（{mb(os.path.getsize(zp))}）")
    lst = os.path.join(HERE, "build", "bundle_sizes.txt")
    if os.path.exists(lst):
        print("\n占体积最多的文件（压缩前，完整清单见 build\\bundle_sizes.txt）：")
        with open(lst, encoding="utf-8") as fh:
            for line in fh.read().splitlines()[:18]:
                print("  " + line)
    print()

    ok = None if a.no_selftest else selftest(out, os.path.isdir(out), a.full)
    if ok == "partial":
        print("  exe 可以照常使用。请把 build\\selftest.txt 发给我，我来调整定位方法；"
              "急用双击跳转的话，可以先打完整版（菜单 4）")
        ok = True
    if ok is False:
        if a.full:
            tips = []
            if not a.keep_all:
                tips.append("build_exe.bat 选 7 → 2（完整版、不裁剪 Qt 文件）")
            tips.append("build_exe.bat 选 8 → 2（重建打包环境）")
            print("  依次试：" + "；然后 ".join(tips) + "。")
            print("  还不行的话，把这个窗口里的内容和 build\\selftest.txt、build\\bundle_sizes.txt 发给我")
        else:
            tips = []
            if not a.keep_d3d:
                tips.append("build_exe.bat --onedir --keep-d3d")
            if not a.keep_all:
                tips.append("build_exe.bat 选 7 → 1（精简版、不裁剪 Qt 文件）")
            print("  依次试：" + "；然后 ".join(tips) + "。哪个版本能用了，把结果告诉我，我来调整裁剪范围")
        sys.exit(2)
    if ok is None:
        print("请双击运行一次，确认界面能打开、能生成 EPUB。")
    if ok:
        if a.full:
            print("打开 exe 后，预览下方应显示「预览引擎：Chromium（Qt WebEngine）」；"
                  "在合并预览里双击一段文字，编辑区会跳到这一段。")
        else:
            print("打开 exe 后，预览下方显示「预览引擎：简易引擎（QTextBrowser）」；"
                  "在合并预览里双击一段文字，编辑区同样会跳到这一段。")
        n = se.dir_size(venv_dir) + se.dir_size(os.path.join(HERE, "build")) if os.path.isdir(venv_dir) else 0
        print(f"\n打包环境 {label} 和临时文件 build 共占 {se.human(n)}，exe 不依赖它们：")
        print("  · 暂时不再打包：start.bat → 7 → 2，只删打包临时文件")
        print("  · 版本稳定、以后只用 exe：start.bat → 7 → 1，卸载全部 Python 环境，只保留 exe")


if __name__ == "__main__":
    try:
        main()
    except KeyboardInterrupt:
        print("\n已取消")
        sys.exit(130)
