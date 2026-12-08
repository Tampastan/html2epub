@echo off
rem ---------------------------------------------------------------------------
rem  start.bat - main menu: run / setup / build exe / check / shortcut /
rem              clean or uninstall the Python environment.
rem  Start here if you are not sure which .bat to use.
rem ---------------------------------------------------------------------------
setlocal
cd /d "%~dp0"
set "PYTHONUTF8=1"
title HTML2EPUB
if exist "%~dp0.venv\Scripts\python.exe" goto :menu
if not exist "%~dp0.h2e_exe_only" goto :menu
rem Python environment was uninstalled: start the exe, no Python needed
set "H2E_EXE=%~dp0dist\HTML2EPUB\HTML2EPUB.exe"
if not exist "%H2E_EXE%" set "H2E_EXE=%~dp0dist\HTML2EPUB.exe"
if not exist "%H2E_EXE%" goto :menu
echo Exe-only mode: starting HTML2EPUB.exe from the dist folder ...
echo To use Python again, double-click setup_env.bat.
start "" "%H2E_EXE%"
exit /b 0
:menu
call "%~dp0find_python.bat" install
if errorlevel 1 goto :fail
%PY% "%~dp0setup_env.py" --menu
if errorlevel 1 goto :fail
exit /b 0
:fail
pause
exit /b 1
