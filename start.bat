@echo off
chcp 65001 >nul
cd /d "%~dp0"
call "%~dp0find-python.cmd"
if not defined PY (
  pause
  exit /b 1
)
%PY% server.py %*
pause
