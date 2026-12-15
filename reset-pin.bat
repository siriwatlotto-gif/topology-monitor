@echo off
chcp 65001 >nul
cd /d "%~dp0"
call "%~dp0find-python.cmd"
if not defined PY (
  pause
  exit /b 1
)
echo ลบ PIN เดิม (ข้อมูลอื่นไม่หาย) ...
%PY% server.py --reset-pin %*
echo จากนั้นเปิด start.bat แล้วเข้า http://localhost:8080 บนเครื่องนี้เพื่อตั้ง PIN ใหม่
pause
