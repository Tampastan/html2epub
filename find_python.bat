@echo off
rem ---------------------------------------------------------------------------
rem  find_python.bat - find a 64-bit Python 3.9+ and store the command in PY.
rem  Used by the other .bat files:   call find_python.bat [install]
rem  With "install": if none is found, offer to install Python 3.12 via winget.
rem  To force a specific Python:     set H2E_PYTHON=C:\path\to\python.exe
rem  (ASCII only on purpose: Chinese messages are printed by the Python scripts.)
rem ---------------------------------------------------------------------------
set "PY="
set "H2E_PYCHK=import sys,struct;sys.exit(0 if sys.version_info[:2]>=(3,9) and struct.calcsize('P')==8 else 1)"

if defined H2E_PYTHON call :try "%H2E_PYTHON%"
rem py launcher first, preferring versions PySide6 supports well
for %%v in (3.12 3.13 3.11 3.10 3.14 3.9) do call :try py -%%v
call :try py -3
rem python on PATH (the Microsoft Store placeholder fails the check and is skipped)
call :try python
call :try python3
rem default install folders
for /d %%d in ("%LOCALAPPDATA%\Programs\Python\Python3*") do call :try "%%d\python.exe"
for /d %%d in ("%ProgramFiles%\Python3*") do call :try "%%d\python.exe"
for /d %%d in ("%SystemDrive%\Python3*") do call :try "%%d\python.exe"
if defined PY goto :found
if /i "%~1"=="install" goto :offer
echo  [!] No 64-bit Python 3.9+ found. Run setup_env.bat for help installing it.
exit /b 1

:found
%PY% -c "import sys,platform;print('Python', platform.python_version(), '-', sys.executable)"
exit /b 0

:offer
echo.
echo  [!] No 64-bit Python 3.9+ was found on this PC.
echo.
where winget >nul 2>nul
if errorlevel 1 goto :manual
set "H2E_ANS="
set /p "H2E_ANS=Install Python 3.12 now via winget? Current user only, no admin rights needed. [Y/n] "
if /i "%H2E_ANS%"=="n" goto :manual
winget install -e --id Python.Python.3.12 --scope user --accept-package-agreements --accept-source-agreements
rem PATH of this window is not refreshed after installing, so probe the folders directly
for /d %%d in ("%LOCALAPPDATA%\Programs\Python\Python3*") do call :try "%%d\python.exe"
call :try py -3.12
if defined PY goto :found
echo.
echo  [!] Python seems installed but cannot be found yet.
echo      Close this window and double-click the .bat again.
exit /b 1

:manual
echo  Please install Python 3.12 - 64-bit - from https://www.python.org/downloads/windows/
echo  On the first page of the installer, tick "Add python.exe to PATH".
echo  On a company PC you can also ask IT / the software center for Python 3.12.
echo  Then double-click the .bat again.
start "" "https://www.python.org/downloads/windows/"
exit /b 1

:try
if defined PY goto :eof
%* -c "%H2E_PYCHK%" >nul 2>nul
if errorlevel 1 goto :eof
set "PY=%*"
goto :eof
