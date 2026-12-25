@echo off
gcc serveur.c -o serveur.exe -lws2_32
gcc client.c -o client.exe -lws2_32 -lgdi32 -lmsimg32 -lcomdlg32 -lshell32 -mwindows
echo Termine.
pause
