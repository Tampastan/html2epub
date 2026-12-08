@echo off
rem ---------------------------------------------------------------------------
rem  setup_env.bat - prepare or repair the runtime environment (.venv).
rem  Double-click for an interactive setup. Options are passed to setup_env.py:
rem    setup_env.bat --auto              no questions, use last / default choices
rem    setup_env.bat --mirror tuna       Tsinghua mirror  (aliyun / off / URL)
rem    setup_env.bat --proxy http://host:port
rem    setup_env.bat --full              with the web-engine preview
rem    setup_env.bat --fresh             delete .venv and rebuild
rem    setup_env.bat --check             write env_report.txt
rem    setup_env.bat --download wheels   / --offline wheels   (offline install)
rem    setup_env.bat --uninstall         remove the Python environments, keep the exe
rem    setup_env.bat --clean-build       remove only the build environment and temp files
rem ---------------------------------------------------------------------------
setlocal
cd /d "%~dp0"
set "PYTHONUTF8=1"
call "%~dp0find_python.bat" install
if errorlevel 1 goto :end
%PY% "%~dp0setup_env.py" %*
:end
set "H2E_RC=%errorlevel%"
if not "%H2E_NOPAUSE%"=="1" pause
exit /b %H2E_RC%
