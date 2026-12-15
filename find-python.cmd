@echo off
rem Finds Python 3 and puts the command in %PY%. Used by start.bat and reset-pin.bat.
set "PY="
py -3 --version >nul 2>nul
if not errorlevel 1 set "PY=py -3"
if defined PY goto :eof
python --version >nul 2>nul
if not errorlevel 1 set "PY=python"
if defined PY goto :eof
python3 --version >nul 2>nul
if not errorlevel 1 set "PY=python3"
if defined PY goto :eof
for /d %%D in ("%LocalAppData%\Programs\Python\Python3*") do if exist "%%~D\python.exe" set PY="%%~D\python.exe"
if defined PY goto :eof
for /d %%D in ("%ProgramFiles%\Python3*" "%ProgramFiles(x86)%\Python3*" "C:\Python3*") do if exist "%%~D\python.exe" set PY="%%~D\python.exe"
if defined PY goto :eof
echo.
echo ============================================================
echo  ไม่พบ Python 3 บนเครื่องนี้
echo.
echo  วิธีติดตั้ง:
echo   1. เปิด https://www.python.org/downloads/ แล้วกด Download Python
echo   2. ตอนติดตั้ง ติ๊กช่อง "Add python.exe to PATH" ด้านล่างก่อน
echo   3. กด Install Now รอจนเสร็จ
echo   4. ปิดหน้าต่างนี้ แล้วดับเบิลคลิก start.bat ใหม่
echo ============================================================
echo.
