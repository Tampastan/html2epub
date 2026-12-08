@echo off
rem ---------------------------------------------------------------------------
rem  run_app.bat - start HTML2EPUB.
rem    The first run prepares the environment automatically.
rem    Drag files or folders onto this .bat to open them directly.
rem    run_app.bat debug   = run with a console window to see error messages.
rem    After "uninstall Python environment" (start.bat - 7 - 1) it starts the exe.
rem ---------------------------------------------------------------------------
setlocal
cd /d "%~dp0"
set "PYTHONUTF8=1"
set "VPY=%~dp0.venv\Scripts\python.exe"
set "VPYW=%~dp0.venv\Scripts\pythonw.exe"
if exist "%VPY%" goto :check
if not exist "%~dp0.h2e_exe_only" goto :setup
set "H2E_EXE=%~dp0dist\HTML2EPUB\HTML2EPUB.exe"
if not exist "%H2E_EXE%" set "H2E_EXE=%~dp0dist\HTML2EPUB.exe"
if not exist "%H2E_EXE%" goto :setup
start "" "%H2E_EXE%" %*
exit /b 0
:check
"%VPY%" "%~dp0setup_env.py" --ensure
if not errorlevel 1 goto :launch
:setup
echo Preparing the environment - the first time takes a few minutes ...
set "H2E_NOPAUSE=1"
call "%~dp0setup_env.bat" --auto
if errorlevel 1 goto :fail
:launch
if /i "%~1"=="debug" goto :debug
start "" "%VPYW%" "%~dp0html2epub.py" %*
exit /b 0

:debug
echo Running with a console window. Error messages will appear below.
"%VPY%" "%~dp0html2epub.py"
echo.
echo Program exited with code %errorlevel%.
pause
exit /b 0

:fail
echo.
echo  [!] The environment is not ready. Read the messages above,
echo      or run "setup_env.bat --check" and send env_report.txt.
pause
exit /b 1
