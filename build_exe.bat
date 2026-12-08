@echo off
rem ---------------------------------------------------------------------------
rem  build_exe.bat - build HTML2EPUB.exe (slim or full edition).
rem    Slim edition (default): simple preview, much smaller.
rem    Full edition: Chromium preview, same layout as e-readers.
rem    Both: double-click a preview paragraph to jump to the editor.
rem    Double-click for a menu, or pass options to build_exe.py, e.g.
rem    build_exe.bat --onedir            slim edition, folder version
rem    build_exe.bat --full              full edition, folder version
rem    build_exe.bat --full --zip        full edition, then zip it
rem    build_exe.bat --onedir --zip      build_exe.bat --offline wheels
rem ---------------------------------------------------------------------------
setlocal
cd /d "%~dp0"
set "PYTHONUTF8=1"
call "%~dp0find_python.bat" install
if errorlevel 1 goto :end
set "H2E_ARGS=%*"
if not defined H2E_ARGS set "H2E_ARGS=--menu"
%PY% "%~dp0build_exe.py" %H2E_ARGS%
:end
set "H2E_RC=%errorlevel%"
echo.
pause
exit /b %H2E_RC%
