/* Client de chat graphique en C pur : Win32 + GDI (aucune bibliotheque externe).
   Design : Pastel Glassmorphism (verre depoli, spheres 3D, degrades pastel).

   Compilation :
   gcc client.c -o client.exe -lws2_32 -lgdi32 -lmsimg32 -lcomdlg32 -lshell32 -mwindows

   Fonctions : connexion avec avatar, tableau de bord anime, discussions de groupe et privees,
   emojis, reactions, envoi / telechargement de fichiers (glisser-deposer possible),
   galerie des fichiers partages, calendrier, favoris, statut, 3 themes pastel. */
#define _WIN32_WINNT 0x0501
#define WIN32_LEAN_AND_MEAN
#include <winsock2.h>
#include <windows.h>
#include <commdlg.h>
#include <shellapi.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <stdarg.h>
#include <time.h>
#include <ctype.h>

#define PORT 5000
#define MAXMSG 800
#define MAXU 64
#define NOM 24
#define APP 32
#define TEXTE 400
#define MAXF 300
#define NTHEMES 2
#define NEMO 14
#define NB_ACT 18
#define MAXTAILLE (12L * 1024 * 1024)
#define PI 3.14159265f
#define WM_LIGNE   (WM_APP + 1)
#define WM_FIN     (WM_APP + 2)
#define WM_FICHIER (WM_APP + 3)   /* telechargement termine : wParam = id, lParam = 1 si ok */
#define WM_UPFIN   (WM_APP + 4)   /* envoi termine : lParam = 1 si ok */

/* ================= Donnees ================= */
typedef struct { int id, type, f, rea[5]; char heure[8], de[NOM], a[NOM], texte[TEXTE]; float t0; } Msg; /* type : 0 groupe, 1 prive, 2 info, 3 fichier */
typedef struct { char nom[NOM], appareil[APP], ip[16]; int avatar, statut, en, nonlu, fav; } Pers;
typedef struct { int id, etat; char nom[64], de[NOM], a[NOM], local[MAX_PATH]; long taille; HBITMAP mini; int mw, mh, essaye; } Fich; /* etat : 0 distant, 1 en cours, 2 local */

typedef struct {
    const char *nom;
    COLORREF fond[4];          /* haut-gauche, haut-droite, bas-gauche, bas-droite */
    COLORREF orbe[6][2];       /* spheres decoratives */
    COLORREF a1, a2;           /* degrade des boutons et des bulles envoyees */
    COLORREF texte, gris, recu, prive;
    int sombre;                /* theme sombre (Noir) */
} Theme;

static const Theme themes[NTHEMES] = {
    { "Rose",
      { RGB(255,243,247), RGB(253,226,238), RGB(255,248,250), RGB(248,214,232) },
      { { RGB(255,180,205), RGB(245,120,165) }, { RGB(255,205,195), RGB(255,150,150) }, { RGB(255,215,230), RGB(235,150,195) },
        { RGB(255,190,215), RGB(225,120,175) }, { RGB(250,205,228), RGB(215,140,200) }, { RGB(255,228,215), RGB(255,170,170) } },
      RGB(240,98,146), RGB(214,90,170), RGB(92,42,68), RGB(152,112,132), RGB(255,255,255), RGB(255,234,244), 0 },
    { "Noir",
      { RGB(8,8,10), RGB(20,17,9), RGB(6,6,8), RGB(24,19,8) },
      { { RGB(255,214,10), RGB(255,160,0) }, { RGB(255,196,0), RGB(205,140,0) }, { RGB(120,104,50), RGB(60,52,24) },
        { RGB(255,222,89), RGB(230,150,0) }, { RGB(90,80,45), RGB(40,35,18) }, { RGB(255,180,0), RGB(190,120,0) } },
      RGB(255,196,0), RGB(255,153,28), RGB(244,240,226), RGB(150,144,124), RGB(30,29,26), RGB(48,41,20), 1 }
};
#define SURACC (themes[theme].sombre ? RGB(24,18,0) : BLANC)
/* une couleur par icone de la barre laterale : rose, violet, bleu, orange, or, turquoise */
static const COLORREF icCol[6][2] = {
    { RGB(255,156,196), RGB(250,110,165) }, { RGB(178,148,252), RGB(132,100,238) }, { RGB(128,186,255), RGB(88,140,245) },
    { RGB(255,186,116), RGB(255,140,88) },  { RGB(255,220,108), RGB(248,178,58) },  { RGB(118,220,204), RGB(78,184,190) } };
static const char *icNom[6] = { "Accueil", "Discussions", "Contacts", "Groupes", "Favoris", "Reglages" };
/* degrades des avatars */
static const COLORREF avCol[8][2] = {
    { RGB(255,160,200), RGB(255,196,140) }, { RGB(184,156,250), RGB(140,190,255) }, { RGB(140,196,255), RGB(150,232,240) },
    { RGB(255,190,130), RGB(255,224,140) }, { RGB(248,160,214), RGB(190,160,250) }, { RGB(130,222,190), RGB(130,200,240) },
    { RGB(214,180,255), RGB(255,190,220) }, { RGB(255,170,150), RGB(255,210,170) } };
#define VERT_ON   RGB(70,206,130)
#define ROUGE_OFF RGB(238,98,112)
#define AMBRE     RGB(248,184,68)
#define GRIS_OFF  RGB(176,170,192)
#define BLANC     RGB(255,255,255)

enum { LOGIN, APPLI };
enum { V_ACCUEIL, V_DISC, V_CONTACTS, V_GROUPES, V_FAVORIS, V_REGLAGES };
static HWND hwnd;
static int ecran = LOGIN, vue = 0, theme = 0, attente = 0, champ = 0, W = 1280, H = 800, mx = -1, my = -1;
static char moi[NOM], ipSaisie[40] = "127.0.0.1", nomSaisi[NOM], erreur[100], appareil[APP] = "Appareil";
static int monAvatar = -1, monStatut = 0, optSon = 1, optEco = 0, optInfo = 1, ecoAuto = 0;
static char saisie[TEXTE]; static int nsaisie = 0;
static char recherche[24]; static int focusRech = 0, filtre = 0;
static SOCKET sock = INVALID_SOCKET;
static Msg msgs[MAXMSG]; static int nmsg = 0;
static Pers ppl[MAXU]; static int nppl = 0, nusers = 0;
static Fich fich[MAXF]; static int nfich = 0;
static int nonLuGroupe = 0;
static char cible[NOM] = "";            /* "" = groupe */
static int defil = 0, defilLst = 0, defilGrille = 0, defilGal = 0, selMsg = 0, pickerOuvert = 0;
static float t = 0, tSession = 0, tVue = 0, tConv = 0, tOuv = 0, dernierTape = -9;
static HFONT fSous, fMini, fPetit, fNormal, fGras, fTitre, fGrand, fHero;
static char favNoms[MAXU][NOM]; static int nfav = 0;
static char fichierIni[MAX_PATH];
static int moisAff = -1, anAff = 0;      /* mois affiche dans le calendrier */
static float sw[3];                      /* position des interrupteurs */

/* statistiques */
static int totG = 0, totP = 0, totF = 0, act[NB_ACT], lastBucket = 0;
static char cmpNom[MAXU][NOM]; static int cmpN[MAXU], ncmp = 0;
static float sd[4];
/* animations */
typedef struct { char nom[NOM]; float t0; } Pulse; static Pulse pulses[8]; static int ipulse = 0;
typedef struct { char titre[40], texte[90]; COLORREF c; float t0; int on; } Toast; static Toast toasts[5];
typedef struct { char nom[NOM], dest[NOM]; float t; } Frappe; static Frappe frappes[8]; static int ifrappe = 0;
typedef struct { float x, y, vx, vy; int vie; COLORREF c; int r; } Eclat; static Eclat eclats[64];
typedef struct { float x, y, t0; } Onde; static Onde ondes[6]; static int ionde = 0;

/* transferts de fichiers */
static CRITICAL_SECTION csEnvoi;
static volatile long dlRecu = 0, dlTotal = 0, upEnvoye = 0, upTotal = 0;
static volatile int dlId = 0, dlActif = 0, upActif = 0;
static char dlChemin[MAX_PATH], upLocal[MAX_PATH], upNom[64];
static FILE *dlf = NULL;
typedef struct { char chemin[MAX_PATH], nom[64], dest[NOM]; long taille; } UpArgs;

/* zones cliquables : remplies pendant le dessin, lues au clic */
enum { Z_NAV = 1, Z_THEME, Z_THEMESET, Z_LOGOUT, Z_CONV, Z_ENVOI, Z_ATTACH, Z_EMOBTN, Z_EMOJI, Z_MSG, Z_REACT, Z_FICH,
       Z_RECH, Z_SAISIE, Z_INFO, Z_FAV, Z_CALPREV, Z_CALNEXT, Z_AVATAR, Z_STATUT, Z_OPT, Z_LOGIN, Z_CHAMP, Z_PROFIL,
       Z_FILTRE, Z_OUVRIR, Z_ECRIRE, Z_RIEN, Z_GALOPEN, Z_GALAV, Z_GALOK, Z_GALNON };
typedef struct { RECT r; int act, arg; char s[NOM]; } Zone;
static Zone zones[500]; static int nz = 0;
static RECT rCarte, rChamp1, rChamp2, rBouton, rBarre, rContenu, rLst, rChat, rInfo, rEntete, rMsg, rSaisie, rEnvoi, rAttach, rEmoBtn, rPicker;
static RECT rStat[4], rGraph, rReseau, rCal, rApp, rDonut, rBars;
static int infoVisible = 0;

/* ================= Petits outils ================= */
static int dans(RECT r, int x, int y) { return x >= r.left && x < r.right && y >= r.top && y < r.bottom; }
static float borne(float x) { return x < 0 ? 0 : x > 1 ? 1 : x; }
static float douce(float x) { x = borne(x); return 1 - (1 - x) * (1 - x) * (1 - x); }
static float rebond(float x) { x = borne(x); float u = x - 1, c = 1.70158f; return 1 + (c + 1) * u * u * u + c * u * u; }
static COLORREF mix(COLORREF a, COLORREF b, float f) {
    return RGB((int)(GetRValue(a) + (GetRValue(b) - GetRValue(a)) * f), (int)(GetGValue(a) + (GetGValue(b) - GetGValue(a)) * f), (int)(GetBValue(a) + (GetBValue(b) - GetBValue(a)) * f));
}
static int hashNom(const char *s) { int h = 0; for (; *s; s++) h = h * 31 + (unsigned char)*s; return h < 0 ? -h : h; }
static int egal(const char *a, const char *b) { return strcmp(a, b) == 0; }
static RECT rc(int l, int t_, int r, int b) { RECT x = { l, t_, r, b }; return x; }
static RECT decale(RECT r, int dx, int dy) { OffsetRect(&r, dx, dy); return r; }
static RECT gonfle(RECT r, int d) { InflateRect(&r, d, d); return r; }
static int contient(const char *s, const char *sub) {
    if (!sub[0]) return 1;
    for (; *s; s++) { const char *a = s, *b = sub; while (*a && *b && tolower((unsigned char)*a) == tolower((unsigned char)*b)) { a++; b++; } if (!*b) return 1; }
    return 0;
}
static void zone(RECT r, int act_, int arg, const char *s) {
    if (nz >= 500) return;
    zones[nz].r = r; zones[nz].act = act_; zones[nz].arg = arg; zones[nz].s[0] = '\0';
    if (s) snprintf(zones[nz].s, NOM, "%s", s);
    nz++;
}
static Zone *zoneEn(int x, int y) {
    for (int i = nz - 1; i >= 0; i--) if (dans(zones[i].r, x, y)) return &zones[i];
    return NULL;
}
static int survol(RECT r) { return dans(r, mx, my); }

static Pers *chercher(const char *nom) {
    for (int i = 0; i < nppl; i++) if (egal(ppl[i].nom, nom)) return &ppl[i];
    return NULL;
}
static int enLigne(const char *nom) { Pers *p = chercher(nom); return p && p->en; }
static int estFav(const char *nom) { for (int i = 0; i < nfav; i++) if (egal(favNoms[i], nom)) return 1; return 0; }
static int avatarDe(const char *nom) { if (egal(nom, moi)) return monAvatar; Pers *p = chercher(nom); return p ? p->avatar : -1; }
static int statutDe(const char *nom) { if (egal(nom, moi)) return monStatut; Pers *p = chercher(nom); return p ? p->statut : 0; }
static COLORREF couleurStatut(int st, int en) { return !en ? GRIS_OFF : st == 1 ? ROUGE_OFF : st == 2 ? AMBRE : VERT_ON; }
static const char *texteStatut(int st, int en) { return !en ? "Hors ligne" : st == 1 ? "Occupe" : st == 2 ? "Absent" : "En ligne"; }

static const char *extension(const char *nom) { const char *p = strrchr(nom, '.'); return p ? p + 1 : ""; }
static int typeFichier(const char *nom) {   /* 0 doc, 1 image, 2 archive, 3 audio, 4 video, 5 pdf, 6 autre */
    const char *e = extension(nom);
    static const char *img[] = { "png", "jpg", "jpeg", "bmp", "gif", "tif", "tiff", NULL };
    static const char *arc[] = { "zip", "rar", "7z", "tar", "gz", NULL };
    static const char *aud[] = { "mp3", "wav", "ogg", "flac", "m4a", NULL };
    static const char *vid[] = { "mp4", "avi", "mkv", "mov", "wmv", NULL };
    static const char *doc[] = { "doc", "docx", "txt", "rtf", "odt", "xls", "xlsx", "ppt", "pptx", "csv", NULL };
    const char **g[5] = { img, arc, aud, vid, doc }; const int num[5] = { 1, 2, 3, 4, 0 };
    if (!_stricmp(e, "pdf")) return 5;
    for (int k = 0; k < 5; k++) for (int i = 0; g[k][i]; i++) if (!_stricmp(e, g[k][i])) return num[k];
    return 6;
}
static COLORREF couleurType(int ty) {
    static const COLORREF c[7] = { RGB(120,170,255), RGB(255,160,190), RGB(255,186,116), RGB(178,148,252), RGB(250,140,170), RGB(244,120,130), RGB(140,210,200) };
    return c[ty];
}
static void formatTaille(long n, char *out, int sz) {
    if (n < 1024) snprintf(out, sz, "%ld o", n);
    else if (n < 1024 * 1024) snprintf(out, sz, "%.0f Ko", n / 1024.0);
    else snprintf(out, sz, "%.1f Mo", n / 1048576.0);
}
static int chercherFich(int id) { for (int i = 0; i < nfich; i++) if (fich[i].id == id) return i; return -1; }
static Msg *chercherMsg(int id) { for (int i = nmsg - 1; i >= 0; i--) if (msgs[i].id == id) return &msgs[i]; return NULL; }

/* ================= Notifications ================= */
static void pousserToast(const char *titre, const char *texte_, COLORREF c) {
    int k = 0;
    for (int i = 0; i < 5; i++) { if (!toasts[i].on) { k = i; break; } if (toasts[i].t0 < toasts[k].t0) k = i; }
    snprintf(toasts[k].titre, 40, "%s", titre); snprintf(toasts[k].texte, 90, "%s", texte_);
    toasts[k].c = c; toasts[k].t0 = t; toasts[k].on = 1;
}

/* ================= Preferences (chat.ini a cote du programme) ================= */
static void cheminIni(void) {
    GetModuleFileNameA(NULL, fichierIni, MAX_PATH);
    char *p = strrchr(fichierIni, '\\'); if (p) p[1] = '\0'; else fichierIni[0] = '\0';
    strcat(fichierIni, "chat.ini");
}
static void sauverPrefs(void) {
    char b[32];
    snprintf(b, sizeof(b), "%d", theme); WritePrivateProfileStringA("chat", "theme", b, fichierIni);
    snprintf(b, sizeof(b), "%d", monAvatar); WritePrivateProfileStringA("chat", "avatar", b, fichierIni);
    snprintf(b, sizeof(b), "%d", monStatut); WritePrivateProfileStringA("chat", "statut", b, fichierIni);
    snprintf(b, sizeof(b), "%d", optSon); WritePrivateProfileStringA("chat", "son", b, fichierIni);
    snprintf(b, sizeof(b), "%d", optEco); WritePrivateProfileStringA("chat", "eco", b, fichierIni);
    snprintf(b, sizeof(b), "%d", optInfo); WritePrivateProfileStringA("chat", "info", b, fichierIni);
    WritePrivateProfileStringA("chat", "nom", nomSaisi, fichierIni);
    WritePrivateProfileStringA("chat", "ip", ipSaisie, fichierIni);
    char liste[MAXU * NOM] = ""; for (int i = 0; i < nfav; i++) { if (i) strcat(liste, ","); strcat(liste, favNoms[i]); }
    WritePrivateProfileStringA("chat", "favoris", liste, fichierIni);
}
static void chargerPrefs(void) {
    theme = GetPrivateProfileIntA("chat", "theme", 0, fichierIni) % NTHEMES;
    monAvatar = (int)GetPrivateProfileIntA("chat", "avatar", (UINT)-1, fichierIni); if (monAvatar < -1 || monAvatar > 14) monAvatar = -1;
    monStatut = GetPrivateProfileIntA("chat", "statut", 0, fichierIni); if (monStatut < 0 || monStatut > 2) monStatut = 0;
    optSon = GetPrivateProfileIntA("chat", "son", 1, fichierIni) != 0;
    optEco = GetPrivateProfileIntA("chat", "eco", 0, fichierIni) != 0;
    optInfo = GetPrivateProfileIntA("chat", "info", 1, fichierIni) != 0;
    GetPrivateProfileStringA("chat", "nom", "", nomSaisi, NOM, fichierIni);
    char ip[40]; GetPrivateProfileStringA("chat", "ip", "", ip, sizeof(ip), fichierIni);
    if (ip[0] && ipSaisie[0] == '1' && !strcmp(ipSaisie, "127.0.0.1")) snprintf(ipSaisie, sizeof(ipSaisie), "%s", ip);
    char liste[MAXU * NOM]; GetPrivateProfileStringA("chat", "favoris", "", liste, sizeof(liste), fichierIni);
    for (char *p = strtok(liste, ","); p && nfav < MAXU; p = strtok(NULL, ",")) snprintf(favNoms[nfav++], NOM, "%s", p);
    sw[0] = (float)optSon; sw[1] = (float)optEco; sw[2] = (float)optInfo;
}
static void basculerFav(const char *nom) {
    for (int i = 0; i < nfav; i++) if (egal(favNoms[i], nom)) {
        memmove(favNoms[i], favNoms[i + 1], (nfav - i - 1) * NOM); nfav--;
        Pers *p = chercher(nom); if (p) p->fav = 0; sauverPrefs(); return;
    }
    if (nfav < MAXU) { snprintf(favNoms[nfav++], NOM, "%s", nom); Pers *p = chercher(nom); if (p) p->fav = 1; pousserToast("Favori ajoute", nom, RGB(248,178,58)); }
    sauverPrefs();
}

/* ================= Reseau ================= */
static void envoyerBrut(const char *d, int n) {
    if (sock == INVALID_SOCKET) return;
    EnterCriticalSection(&csEnvoi);
    int fait = 0; while (fait < n) { int r = send(sock, d + fait, n - fait, 0); if (r <= 0) break; fait += r; }
    LeaveCriticalSection(&csEnvoi);
}
static void envoyer(const char *fmt, ...) {
    char buf[TEXTE + 120];
    va_list ap; va_start(ap, fmt); vsnprintf(buf, sizeof(buf) - 2, fmt, ap); va_end(ap);
    strcat(buf, "\n");
    envoyerBrut(buf, (int)strlen(buf));
}

/* Recoit les lignes du serveur ; les octets d'un fichier (K|longueur) sont ecrits directement sur le disque. */
static DWORD WINAPI threadReception(LPVOID p) {
    SOCKET s = (SOCKET)p;
    char buf[8192], ligne[1024]; int n = 0, len; long restant = 0;
    while ((len = recv(s, buf, sizeof(buf), 0)) > 0) {
        int i = 0;
        while (i < len) {
            if (restant > 0) {
                int k = (len - i < restant) ? len - i : (int)restant;
                if (dlf) fwrite(buf + i, 1, k, dlf);
                restant -= k; i += k; dlRecu += k;
                if (restant == 0 && dlTotal > 0 && dlRecu >= dlTotal) {
                    if (dlf) { fclose(dlf); dlf = NULL; }
                    PostMessage(hwnd, WM_FICHIER, (WPARAM)dlId, 1);
                }
                continue;
            }
            char c = buf[i++];
            if (c == '\n') {
                ligne[n] = '\0'; n = 0;
                if (ligne[0] == 'K' && ligne[1] == '|') restant = atol(ligne + 2);
                else if (ligne[0] == 'B' && ligne[1] == '|') {
                    int id = atoi(ligne + 2); char *q = strchr(ligne + 2, '|');
                    dlId = id; dlTotal = q ? atol(q + 1) : 0; dlRecu = 0;
                    dlf = fopen(dlChemin, "wb");
                    if (!dlf) { dlTotal = 0; PostMessage(hwnd, WM_FICHIER, (WPARAM)id, 0); }
                } else PostMessage(hwnd, WM_LIGNE, (WPARAM)s, (LPARAM)_strdup(ligne));
            } else if (c != '\r' && n < (int)sizeof(ligne) - 1) ligne[n++] = c;
        }
    }
    if (dlf) { fclose(dlf); dlf = NULL; }
    PostMessage(hwnd, WM_FIN, (WPARAM)s, 0);
    return 0;
}

static DWORD WINAPI threadEnvoiFichier(LPVOID p) {
    UpArgs *a = (UpArgs *)p; int ok = 0;
    FILE *f = fopen(a->chemin, "rb");
    if (f) {
        char entete[200], *buf = malloc(16384);
        snprintf(entete, sizeof(entete), "F|%s|%s|%ld\n", a->dest, a->nom, a->taille);
        envoyerBrut(entete, (int)strlen(entete));
        long reste = a->taille; ok = 1;
        while (buf && reste > 0 && sock != INVALID_SOCKET) {
            size_t lu = fread(buf, 1, reste < 16384 ? (size_t)reste : 16384, f);
            if (lu == 0) { ok = 0; break; }
            int e = snprintf(entete, sizeof(entete), "K|%d\n", (int)lu);
            EnterCriticalSection(&csEnvoi);
            if (sock != INVALID_SOCKET) { send(sock, entete, e, 0); send(sock, buf, (int)lu, 0); }
            LeaveCriticalSection(&csEnvoi);
            reste -= (long)lu; upEnvoye += (long)lu;
        }
        if (reste > 0) ok = 0;
        free(buf); fclose(f);
    }
    free(a);
    PostMessage(hwnd, WM_UPFIN, 0, ok);
    return 0;
}

static int connecter(void) {
    static int init = 0;
    WSADATA w;
    if (!init) { WSAStartup(MAKEWORD(2, 2), &w); init = 1; }
    struct sockaddr_in a; memset(&a, 0, sizeof(a));
    a.sin_family = AF_INET; a.sin_port = htons(PORT); a.sin_addr.s_addr = inet_addr(ipSaisie);
    if (a.sin_addr.s_addr == INADDR_NONE) { strcpy(erreur, "Adresse IP invalide"); return 0; }
    SOCKET s = socket(AF_INET, SOCK_STREAM, 0);
    u_long nb = 1; ioctlsocket(s, FIONBIO, &nb);
    connect(s, (struct sockaddr *)&a, sizeof(a));
    fd_set ecr, exc; FD_ZERO(&ecr); FD_ZERO(&exc); FD_SET(s, &ecr); FD_SET(s, &exc);
    struct timeval tv = { 4, 0 };
    if (select(0, NULL, &ecr, &exc, &tv) <= 0 || FD_ISSET(s, &exc) || !FD_ISSET(s, &ecr)) {
        closesocket(s); strcpy(erreur, "Serveur introuvable (verifiez l'adresse)"); return 0;
    }
    nb = 0; ioctlsocket(s, FIONBIO, &nb);
    sock = s;
    CloseHandle(CreateThread(NULL, 0, threadReception, (LPVOID)s, 0, NULL));
    envoyer("N|%s|%s|%d|%d", nomSaisi, appareil, monAvatar, monStatut);
    return 1;
}

static void deconnecter(const char *raison) {
    if (sock != INVALID_SOCKET) { closesocket(sock); sock = INVALID_SOCKET; }
    ecran = LOGIN; attente = 0; nmsg = 0; nppl = 0; nusers = 0; nonLuGroupe = 0; cible[0] = '\0'; defil = 0; selMsg = 0; pickerOuvert = 0;
    totG = totP = totF = ncmp = 0; memset(act, 0, sizeof(act)); memset(toasts, 0, sizeof(toasts)); memset(frappes, 0, sizeof(frappes));
    memset(pulses, 0, sizeof(pulses)); memset(sd, 0, sizeof(sd)); nsaisie = 0; dlActif = 0;
    for (int i = 0; i < nfich; i++) if (fich[i].mini) DeleteObject(fich[i].mini);
    nfich = 0; memset(fich, 0, sizeof(fich));
    snprintf(erreur, sizeof(erreur), "%s", raison);
}

/* ================= Messages recus ================= */
static int decouper(char *s, char **champs, int max) {
    int n = 0; champs[n++] = s;
    for (; *s && n < max; s++) if (*s == '|') { *s = '\0'; champs[n++] = s + 1; }
    return n;
}
static void ajouterMsg(Msg *m) {
    m->t0 = t;
    if (nmsg == MAXMSG) { memmove(msgs, msgs + 1, sizeof(Msg) * (MAXMSG - 1)); nmsg--; for (int i = 0; i < nmsg; i++) if (msgs[i].f >= 0) { /* indices de fichiers inchanges */ } }
    msgs[nmsg++] = *m;
}
static void compter(const char *nom) {
    int i;
    for (i = 0; i < ncmp; i++) if (egal(cmpNom[i], nom)) break;
    if (i == ncmp) { if (ncmp == MAXU) return; snprintf(cmpNom[ncmp], NOM, "%s", nom); cmpN[ncmp++] = 0; }
    cmpN[i]++;
}
static void lancerPulse(const char *nom) { snprintf(pulses[ipulse].nom, NOM, "%s", nom); pulses[ipulse].t0 = t; ipulse = (ipulse + 1) % 8; }
static int conversationOuverte(const char *nom) { return ecran == APPLI && vue == V_DISC && egal(cible, nom); }

static void traiterLigne(char *ligne) {
    char type = ligne[0], *f[8];
    Msg m; memset(&m, 0, sizeof(m)); m.f = -1;
    if (strlen(ligne) < 3 || ligne[1] != '|') return;
    if (type == 'E') { deconnecter(ligne + 2); return; }
    if (type == 'X') {
        pousserToast("Attention", ligne + 2, ROUGE_OFF);
        if (dlActif && dlRecu == 0 && !dlf) { dlActif = 0; for (int i = 0; i < nfich; i++) if (fich[i].etat == 1) fich[i].etat = 0; }
        return;
    }
    if (ecran == LOGIN && attente) {
        ecran = APPLI; attente = 0; vue = V_ACCUEIL; tVue = t; tSession = t; lastBucket = (int)(t / 10);
        snprintf(moi, NOM, "%s", nomSaisi); sauverPrefs();
        time_t now = time(NULL); struct tm *tm = localtime(&now); moisAff = tm->tm_mon; anAff = tm->tm_year + 1900;
    }
    if (type == 'U') {
        for (int i = 0; i < nppl; i++) ppl[i].en = 0;
        nusers = 0;
        for (char *p = strtok(ligne + 2, ","); p; p = strtok(NULL, ",")) {
            char *c[5] = { p, "", "", "0", "0" }; int n = 1;
            for (char *q = p; *q && n < 5; q++) if (*q == ';') { *q = '\0'; c[n++] = q + 1; }
            Pers *u = chercher(c[0]);
            if (!u) { if (nppl == MAXU) continue; u = &ppl[nppl++]; memset(u, 0, sizeof(*u)); snprintf(u->nom, NOM, "%s", c[0]); u->fav = estFav(c[0]); }
            snprintf(u->appareil, APP, "%s", c[1]); snprintf(u->ip, 16, "%s", c[2]); u->avatar = atoi(c[3]); u->statut = atoi(c[4]); u->en = 1; nusers++;
        }
    } else if (type == 'I' && decouper(ligne + 2, f, 4) == 4) {
        int j = f[1][0] == 'J';
        snprintf(m.heure, 8, "%s", f[0]); m.type = 2;
        snprintf(m.texte, TEXTE, "%s %s", f[2], j ? "a rejoint le chat" : "a quitte le chat");
        ajouterMsg(&m);
        if (!egal(f[2], moi)) pousserToast(j ? "Nouvelle connexion" : "Deconnexion", m.texte, j ? VERT_ON : ROUGE_OFF);
    } else if (type == 'M' && decouper(ligne + 2, f, 4) == 4) {
        m.id = atoi(f[0]); snprintf(m.heure, 8, "%s", f[1]); snprintf(m.de, NOM, "%s", f[2]); snprintf(m.texte, TEXTE, "%s", f[3]);
        ajouterMsg(&m); totG++; act[NB_ACT - 1]++; compter(m.de); lancerPulse(m.de);
        if (!egal(m.de, moi)) {
            if (optSon) MessageBeep(MB_OK);
            if (!(vue == V_DISC && !cible[0] && ecran == APPLI)) { nonLuGroupe++; if (nonLuGroupe == 1 || nonLuGroupe % 5 == 0) pousserToast("Chat", m.de, RGB(160,130,240)); }
        }
    } else if (type == 'P' && decouper(ligne + 2, f, 5) == 5) {
        m.id = atoi(f[0]); snprintf(m.heure, 8, "%s", f[1]); snprintf(m.de, NOM, "%s", f[2]);
        snprintf(m.a, NOM, "%s", f[3]); snprintf(m.texte, TEXTE, "%s", f[4]); m.type = 1;
        ajouterMsg(&m); totP++; act[NB_ACT - 1]++; lancerPulse(m.de);
        if (!egal(m.de, moi)) {
            if (optSon) MessageBeep(MB_OK);
            Pers *p = chercher(m.de);
            if (p && !conversationOuverte(m.de)) { p->nonlu++; pousserToast("Message prive", m.de, RGB(250,120,170)); }
        }
    } else if (type == 'F' && decouper(ligne + 2, f, 6) == 6) {
        m.id = atoi(f[0]); snprintf(m.heure, 8, "%s", f[1]); snprintf(m.de, NOM, "%s", f[2]); snprintf(m.a, NOM, "%s", f[3]);
        snprintf(m.texte, TEXTE, "%s", f[4]); m.type = 3;
        int k = nfich < MAXF ? nfich++ : -1;
        if (k < 0) return;
        Fich *fi = &fich[k]; memset(fi, 0, sizeof(*fi));
        fi->id = m.id; snprintf(fi->nom, sizeof(fi->nom), "%s", f[4]); fi->taille = atol(f[5]);
        snprintf(fi->de, NOM, "%s", m.de); snprintf(fi->a, NOM, "%s", m.a);
        if (egal(m.de, moi) && upLocal[0]) { snprintf(fi->local, MAX_PATH, "%s", upLocal); fi->etat = 2; upLocal[0] = '\0'; }
        m.f = k;
        ajouterMsg(&m); totF++; act[NB_ACT - 1]++; lancerPulse(m.de);
        if (!egal(m.de, moi)) {
            if (optSon) MessageBeep(MB_OK);
            if (m.a[0]) { Pers *p = chercher(m.de); if (p && !conversationOuverte(m.de)) p->nonlu++; }
            else if (!(vue == V_DISC && !cible[0])) nonLuGroupe++;
            char b[90]; snprintf(b, sizeof(b), "%s : %s", m.de, m.texte); pousserToast("Fichier recu", b, RGB(255,170,100));
        }
    } else if (type == 'R' && decouper(ligne + 2, f, 3) == 3) {
        Msg *x = chercherMsg(atoi(f[0])); int k = atoi(f[1]);
        if (x && k >= 0 && k < 5) { x->rea[k]++; lancerPulse(f[2]); }
    } else if (type == 'T' && decouper(ligne + 2, f, 2) == 2) {
        snprintf(frappes[ifrappe].nom, NOM, "%s", f[0]); snprintf(frappes[ifrappe].dest, NOM, "%s", f[1]);
        frappes[ifrappe].t = t; ifrappe = (ifrappe + 1) % 8;
    }
}

static int visible(const Msg *m) {
    if (cible[0] == '\0') return m->type == 0 || m->type == 2 || (m->type == 3 && !m->a[0]);
    if (m->type == 2) return 0;
    if (m->type == 0) return 0;
    return egal(m->de, cible) ? (egal(m->a, moi)) : (egal(m->a, cible) && egal(m->de, moi));
}

/* ================= Dessin : outils ================= */
static HDC aDC = NULL; static HBITMAP aBmp = NULL;
/* theme sombre : le verre blanc devient un verre fonce translucide */
static void adapte(COLORREF *c, int *a) {
    if (themes[theme].sombre && *c == BLANC) {
        if (*a >= 230) { *c = RGB(30,36,62); *a = 246; }
        else if (*a >= 190) { *c = RGB(30,36,62); *a = 205; }
        else *a = *a * 22 / 100;
    }
}
static COLORREF voile(void) { return themes[theme].sombre ? themes[theme].fond[0] : mix(themes[theme].fond[0], BLANC, 0.6f); }
static COLORREF ligneCol(void) { return themes[theme].sombre ? RGB(48,56,90) : mix(themes[theme].fond[1], BLANC, 0.6f); }
static void remplirAlpha(HDC dc, int x, int y, int w, int h, COLORREF c, int a) {
    if (w <= 0 || h <= 0 || a <= 0) return;
    adapte(&c, &a); if (a <= 0) return;
    if (a > 255) a = 255;
    if (!aDC) { aDC = CreateCompatibleDC(dc); aBmp = CreateCompatibleBitmap(dc, 1, 1); SelectObject(aDC, aBmp); }
    SetPixelV(aDC, 0, 0, c);
    BLENDFUNCTION bf = { AC_SRC_OVER, 0, (BYTE)a, 0 };
    AlphaBlend(dc, x, y, w, h, aDC, 0, 0, 1, 1, bf);
}
static void degrade(HDC dc, int x1, int y1, int x2, int y2, COLORREF a, COLORREF b, int vertical) {
    if (x2 <= x1 || y2 <= y1) return;
    TRIVERTEX v[2]; GRADIENT_RECT g = { 0, 1 };
    v[0].x = x1; v[0].y = y1; v[0].Red = GetRValue(a) << 8; v[0].Green = GetGValue(a) << 8; v[0].Blue = GetBValue(a) << 8; v[0].Alpha = 0;
    v[1].x = x2; v[1].y = y2; v[1].Red = GetRValue(b) << 8; v[1].Green = GetGValue(b) << 8; v[1].Blue = GetBValue(b) << 8; v[1].Alpha = 0;
    GradientFill(dc, v, 2, &g, 1, vertical ? GRADIENT_FILL_RECT_V : GRADIENT_FILL_RECT_H);
}
/* degrade en diagonale (deux triangles) */
static void degradeDiag(HDC dc, int x1, int y1, int x2, int y2, COLORREF a, COLORREF b) {
    COLORREF m = mix(a, b, 0.5f); TRIVERTEX v[4]; GRADIENT_TRIANGLE g[2] = { { 0, 1, 2 }, { 1, 2, 3 } };
    int xs[4] = { x1, x2, x1, x2 }, ys[4] = { y1, y1, y2, y2 }; COLORREF cs[4] = { a, m, m, b };
    for (int i = 0; i < 4; i++) { v[i].x = xs[i]; v[i].y = ys[i]; v[i].Red = GetRValue(cs[i]) << 8; v[i].Green = GetGValue(cs[i]) << 8; v[i].Blue = GetBValue(cs[i]) << 8; v[i].Alpha = 0; }
    GradientFill(dc, v, 4, g, 2, GRADIENT_FILL_TRIANGLE);
}
static void cercleAlpha(HDC dc, float cx, float cy, float r, COLORREF c, int a) {
    if (r < 1 || a <= 0) return;
    int s = SaveDC(dc);
    HRGN rg = CreateEllipticRgn((int)(cx - r), (int)(cy - r), (int)(cx + r) + 1, (int)(cy + r) + 1);
    ExtSelectClipRgn(dc, rg, RGN_AND);
    remplirAlpha(dc, (int)(cx - r), (int)(cy - r), (int)(2 * r) + 1, (int)(2 * r) + 1, c, a);
    RestoreDC(dc, s); DeleteObject(rg);
}
static void rectAlpha(HDC dc, RECT r, int rayon, COLORREF c, int a) {
    int s = SaveDC(dc);
    HRGN rg = CreateRoundRectRgn(r.left, r.top, r.right + 1, r.bottom + 1, rayon * 2, rayon * 2);
    ExtSelectClipRgn(dc, rg, RGN_AND);
    remplirAlpha(dc, r.left, r.top, r.right - r.left, r.bottom - r.top, c, a);
    RestoreDC(dc, s); DeleteObject(rg);
}
static void ombre(HDC dc, RECT r, int rayon, int force) {
    for (int k = 4; k >= 1; k--) rectAlpha(dc, rc(r.left - k * 2, r.top + 4 - k, r.right + k * 2, r.bottom + 5 + k * 2), rayon + k * 2, themes[theme].sombre ? RGB(0,0,8) : RGB(110,80,160), force * (5 - k) / 4);
}
/* bordure translucide d'un rectangle arrondi */
static void bordure(HDC dc, RECT r, int rayon, COLORREF c, int a) {
    if (themes[theme].sombre && c == BLANC) { c = RGB(150,162,215); a = a * 30 / 100; }
    int s = SaveDC(dc);
    HRGN o = CreateRoundRectRgn(r.left, r.top, r.right + 1, r.bottom + 1, rayon * 2, rayon * 2);
    HRGN i = CreateRoundRectRgn(r.left + 2, r.top + 2, r.right - 1, r.bottom - 1, rayon * 2 - 4, rayon * 2 - 4);
    CombineRgn(o, o, i, RGN_DIFF); ExtSelectClipRgn(dc, o, RGN_AND);
    remplirAlpha(dc, r.left, r.top, r.right - r.left, r.bottom - r.top, c, a);
    RestoreDC(dc, s); DeleteObject(o); DeleteObject(i);
}
enum { V_OMBRE = 1, V_BORD = 2, V_BRILLE = 4 };
static void verre(HDC dc, RECT r, int rayon, int a, int flags) {
    if (r.right <= r.left || r.bottom <= r.top) return;
    if (flags & V_OMBRE) ombre(dc, r, rayon, 26);
    rectAlpha(dc, r, rayon, BLANC, a);
    if (flags & V_BRILLE) {          /* reflet en haut du verre */
        RECT h = r; h.bottom = r.top + (r.bottom - r.top) * 2 / 5; if (h.bottom - h.top > 4) rectAlpha(dc, h, rayon, BLANC, a / 4 + 6);
    }
    if (flags & V_BORD) bordure(dc, r, rayon, BLANC, 175);
}
static void carte(HDC dc, RECT r, int rayon) { verre(dc, r, rayon, 120, V_BORD | V_BRILLE); }
static void pilule(HDC dc, RECT r, COLORREF a, COLORREF b) {
    int s = SaveDC(dc), h = r.bottom - r.top;
    HRGN rg = CreateRoundRectRgn(r.left, r.top, r.right + 1, r.bottom + 1, h, h);
    ExtSelectClipRgn(dc, rg, RGN_AND);
    degrade(dc, r.left, r.top, r.right, r.bottom, a, b, 0);
    remplirAlpha(dc, r.left, r.top, r.right - r.left, h / 2, BLANC, 46);
    RestoreDC(dc, s); DeleteObject(rg);
}
static void rondRect(HDC dc, RECT r, int rayon, COLORREF a, COLORREF b) {   /* bulle a coins moyens, degrade diagonal */
    int s = SaveDC(dc);
    HRGN rg = CreateRoundRectRgn(r.left, r.top, r.right + 1, r.bottom + 1, rayon * 2, rayon * 2);
    ExtSelectClipRgn(dc, rg, RGN_AND);
    degradeDiag(dc, r.left, r.top, r.right, r.bottom, a, b);
    remplirAlpha(dc, r.left, r.top, r.right - r.left, (r.bottom - r.top) / 2, BLANC, 34);
    RestoreDC(dc, s); DeleteObject(rg);
}
static void disque(HDC dc, float cx, float cy, float r, COLORREF fill, COLORREF line) {
    HBRUSH b = CreateSolidBrush(fill); HPEN p = CreatePen(PS_SOLID, 1, line);
    HGDIOBJ ob = SelectObject(dc, b), op = SelectObject(dc, p);
    Ellipse(dc, (int)(cx - r), (int)(cy - r), (int)(cx + r), (int)(cy + r));
    SelectObject(dc, ob); SelectObject(dc, op); DeleteObject(b); DeleteObject(p);
}
static void disqueDegrade(HDC dc, float cx, float cy, float r, COLORREF a, COLORREF b) {
    int s = SaveDC(dc);
    HRGN rg = CreateEllipticRgn((int)(cx - r), (int)(cy - r), (int)(cx + r) + 1, (int)(cy + r) + 1);
    ExtSelectClipRgn(dc, rg, RGN_AND);
    degradeDiag(dc, (int)(cx - r), (int)(cy - r), (int)(cx + r) + 1, (int)(cy + r) + 1, a, b);
    cercleAlpha(dc, cx - r * 0.25f, cy - r * 0.45f, r * 0.62f, BLANC, 40);   /* reflet */
    RestoreDC(dc, s); DeleteObject(rg);
}
static void ligneDroite(HDC dc, int x1, int y1, int x2, int y2, COLORREF c, int w) {
    HPEN p = CreatePen(PS_SOLID, w, c); HGDIOBJ op = SelectObject(dc, p);
    MoveToEx(dc, x1, y1, NULL); LineTo(dc, x2, y2); SelectObject(dc, op); DeleteObject(p);
}
static void texte(HDC dc, HFONT f, COLORREF c, RECT r, UINT fl, const char *s) {
    SelectObject(dc, f); SetTextColor(dc, c); DrawTextA(dc, s, -1, &r, fl | DT_NOPREFIX);
}
#define LIGNE (DT_SINGLELINE | DT_VCENTER | DT_END_ELLIPSIS)
#define CENTRE (DT_CENTER | DT_VCENTER | DT_SINGLELINE)
static void polygone(HDC dc, POINT *p, int n, COLORREF fill, COLORREF line) {
    HBRUSH b = CreateSolidBrush(fill); HPEN pe = CreatePen(PS_SOLID, 1, line);
    HGDIOBJ ob = SelectObject(dc, b), op = SelectObject(dc, pe); Polygon(dc, p, n);
    SelectObject(dc, ob); SelectObject(dc, op); DeleteObject(b); DeleteObject(pe);
}
/* point lumineux qui pulse */
static void lueur(HDC dc, float x, float y, float r, COLORREF c, float phase) {
    float p = 0.5f + 0.5f * sinf(t * 3.2f + phase);
    cercleAlpha(dc, x, y, r * (2.0f + 0.9f * p), c, 40);
    cercleAlpha(dc, x, y, r * 1.45f, c, 90);
    disque(dc, x, y, r, c, mix(c, BLANC, 0.55f));
}
/* halo lumineux autour d'un bouton (survol) */
static void halo(HDC dc, RECT r, int rayon, COLORREF c) {
    for (int k = 3; k >= 1; k--) rectAlpha(dc, gonfle(r, k * 3), rayon + k * 3, c, 22 + (4 - k) * 4);
}
static void secteur(HDC dc, float cx, float cy, float R, float a0, float a1, COLORREF c) {
    if (a1 - a0 < 0.002f) return;
    POINT p[100]; int n = 0, steps = (int)((a1 - a0) / (PI / 36)) + 1;
    if (steps > 76) steps = 76;
    p[n].x = (LONG)cx; p[n].y = (LONG)cy; n++;
    for (int i = 0; i <= steps; i++) { float a = a0 + (a1 - a0) * i / steps; p[n].x = (LONG)(cx + cosf(a) * R); p[n].y = (LONG)(cy + sinf(a) * R); n++; }
    polygone(dc, p, n, c, c);
}

/* ================= Emojis dessines (pas de police necessaire) ================= */
static void ell(HDC dc, float cx, float cy, float rx, float ry, COLORREF fill, COLORREF line) {
    HBRUSH b = CreateSolidBrush(fill); HPEN p = CreatePen(PS_SOLID, 1, line);
    HGDIOBJ ob = SelectObject(dc, b), op = SelectObject(dc, p);
    Ellipse(dc, (int)(cx - rx), (int)(cy - ry), (int)(cx + rx + 1), (int)(cy + ry + 1));
    SelectObject(dc, ob); SelectObject(dc, op); DeleteObject(b); DeleteObject(p);
}
static void arcBouche(HDC dc, float cx, float cy, float rx, float ry, int sourire, COLORREF c, int w) {
    HPEN p = CreatePen(PS_SOLID, w < 1 ? 1 : w, c); HGDIOBJ op = SelectObject(dc, p);
    int l = (int)(cx - rx), r = (int)(cx + rx), tp = (int)(cy - ry), b = (int)(cy + ry);
    if (sourire) Arc(dc, l, tp, r, b, l, (int)cy, r, (int)cy); else Arc(dc, l, tp, r, b, r, (int)cy, l, (int)cy);
    SelectObject(dc, op); DeleteObject(p);
}
static void coeur(HDC dc, float cx, float cy, float s, COLORREF fill) {
    POINT p[40];
    for (int i = 0; i < 40; i++) {
        float a = i * 2 * PI / 40, x = 16 * powf(sinf(a), 3), y = -(13 * cosf(a) - 5 * cosf(2 * a) - 2 * cosf(3 * a) - cosf(4 * a));
        p[i].x = (LONG)(cx + x * s / 17.0f); p[i].y = (LONG)(cy + y * s / 17.0f + s * 0.08f);
    }
    polygone(dc, p, 40, fill, mix(fill, RGB(120,30,70), 0.35f));
}
static void etoile(HDC dc, float cx, float cy, float r, COLORREF fill, COLORREF line) {
    POINT p[10];
    for (int i = 0; i < 10; i++) { float a = -PI / 2 + i * PI / 5, rr = (i & 1) ? r * 0.45f : r; p[i].x = (LONG)(cx + cosf(a) * rr); p[i].y = (LONG)(cy + sinf(a) * rr); }
    polygone(dc, p, 10, fill, line);
}
static void emoji(HDC dc, int k, float cx, float cy, float r) {
    COLORREF peau = RGB(255,214,104), bord = RGB(236,166,64), noir = RGB(86,60,72);
    int w = (int)(r * 0.13f); if (w < 1) w = 1;
    if (k >= 0 && k <= 7) {
        ell(dc, cx, cy, r, r, k == 7 ? RGB(255,150,120) : peau, k == 7 ? RGB(224,100,80) : bord);
        float ex = r * 0.34f, ey = cy - r * 0.16f, er = r * 0.09f;
        if (k == 0) { ell(dc, cx - ex, ey, er, er * 1.4f, noir, noir); ell(dc, cx + ex, ey, er, er * 1.4f, noir, noir); arcBouche(dc, cx, cy + r * 0.1f, r * 0.46f, r * 0.4f, 1, noir, w); }
        else if (k == 1) {
            arcBouche(dc, cx - ex, cy - r * 0.08f, r * 0.15f, r * 0.13f, 0, noir, w); arcBouche(dc, cx + ex, cy - r * 0.08f, r * 0.15f, r * 0.13f, 0, noir, w);
            HBRUSH b = CreateSolidBrush(RGB(120,50,66)); HPEN p = CreatePen(PS_SOLID, 1, noir); HGDIOBJ ob = SelectObject(dc, b), op = SelectObject(dc, p);
            Chord(dc, (int)(cx - r * 0.5f), (int)(cy - r * 0.3f), (int)(cx + r * 0.5f), (int)(cy + r * 0.52f), (int)(cx - r * 0.5f), (int)(cy + r * 0.1f), (int)(cx + r * 0.5f), (int)(cy + r * 0.1f));
            SelectObject(dc, ob); SelectObject(dc, op); DeleteObject(b); DeleteObject(p);
            ell(dc, cx - r * 0.74f, cy + r * 0.12f, r * 0.08f, r * 0.14f, RGB(130,200,255), RGB(90,160,230)); ell(dc, cx + r * 0.74f, cy + r * 0.12f, r * 0.08f, r * 0.14f, RGB(130,200,255), RGB(90,160,230));
        } else if (k == 2) { coeur(dc, cx - ex, ey, r * 0.34f, RGB(244,70,120)); coeur(dc, cx + ex, ey, r * 0.34f, RGB(244,70,120)); arcBouche(dc, cx, cy + r * 0.1f, r * 0.46f, r * 0.4f, 1, noir, w); }
        else if (k == 3) {
            HBRUSH b = CreateSolidBrush(RGB(54,44,64)); HPEN p = CreatePen(PS_SOLID, 1, RGB(54,44,64)); HGDIOBJ ob = SelectObject(dc, b), op = SelectObject(dc, p);
            RoundRect(dc, (int)(cx - r * 0.7f), (int)(cy - r * 0.34f), (int)(cx - r * 0.04f), (int)(cy + r * 0.06f), (int)(r * 0.3f), (int)(r * 0.3f));
            RoundRect(dc, (int)(cx + r * 0.04f), (int)(cy - r * 0.34f), (int)(cx + r * 0.7f), (int)(cy + r * 0.06f), (int)(r * 0.3f), (int)(r * 0.3f));
            SelectObject(dc, ob); SelectObject(dc, op); DeleteObject(b); DeleteObject(p);
            ligneDroite(dc, (int)(cx - r * 0.06f), (int)(cy - r * 0.22f), (int)(cx + r * 0.06f), (int)(cy - r * 0.22f), RGB(54,44,64), w);
            arcBouche(dc, cx, cy + r * 0.14f, r * 0.42f, r * 0.34f, 1, noir, w);
        } else if (k == 4) { ell(dc, cx - ex, ey, er, er * 1.4f, noir, noir); arcBouche(dc, cx + ex, ey + r * 0.04f, r * 0.14f, r * 0.12f, 0, noir, w); arcBouche(dc, cx, cy + r * 0.1f, r * 0.46f, r * 0.4f, 1, noir, w); }
        else if (k == 5) {
            ell(dc, cx - ex, ey, er, er * 1.4f, noir, noir); ell(dc, cx + ex, ey, er, er * 1.4f, noir, noir);
            arcBouche(dc, cx, cy + r * 0.5f, r * 0.3f, r * 0.2f, 0, noir, w);
            ell(dc, cx - ex - r * 0.04f, cy + r * 0.12f, r * 0.08f, r * 0.15f, RGB(130,200,255), RGB(90,160,230));
        } else if (k == 6) { ell(dc, cx - ex, ey, er * 1.3f, er * 1.7f, noir, noir); ell(dc, cx + ex, ey, er * 1.3f, er * 1.7f, noir, noir); ell(dc, cx, cy + r * 0.38f, r * 0.14f, r * 0.2f, RGB(120,50,66), noir); }
        else {
            ligneDroite(dc, (int)(cx - r * 0.55f), (int)(cy - r * 0.46f), (int)(cx - r * 0.14f), (int)(cy - r * 0.26f), noir, w + 1);
            ligneDroite(dc, (int)(cx + r * 0.55f), (int)(cy - r * 0.46f), (int)(cx + r * 0.14f), (int)(cy - r * 0.26f), noir, w + 1);
            ell(dc, cx - ex, cy - r * 0.08f, er, er * 1.2f, noir, noir); ell(dc, cx + ex, cy - r * 0.08f, er, er * 1.2f, noir, noir);
            arcBouche(dc, cx, cy + r * 0.55f, r * 0.34f, r * 0.2f, 0, noir, w);
        }
    } else if (k == 8) coeur(dc, cx, cy, r * 1.05f, RGB(255,100,150));
    else if (k == 9) etoile(dc, cx, cy + r * 0.05f, r, RGB(255,208,70), RGB(240,160,40));
    else if (k == 10) {
        for (int i = 0; i < 8; i++) { float a = i * PI / 4; ligneDroite(dc, (int)(cx + cosf(a) * r * 0.68f), (int)(cy + sinf(a) * r * 0.68f), (int)(cx + cosf(a) * r), (int)(cy + sinf(a) * r), RGB(255,170,50), w + 1); }
        ell(dc, cx, cy, r * 0.54f, r * 0.54f, RGB(255,196,70), RGB(255,160,40));
    } else if (k == 11) {
        int s = SaveDC(dc);
        HRGN a = CreateEllipticRgn((int)(cx - r * 0.85f), (int)(cy - r * 0.85f), (int)(cx + r * 0.85f), (int)(cy + r * 0.85f));
        HRGN b = CreateEllipticRgn((int)(cx - r * 0.35f), (int)(cy - r * 1.0f), (int)(cx + r * 1.15f), (int)(cy + r * 0.55f));
        CombineRgn(a, a, b, RGN_DIFF); HBRUSH br = CreateSolidBrush(RGB(255,226,120)); FillRgn(dc, a, br);
        DeleteObject(br); DeleteObject(a); DeleteObject(b); RestoreDC(dc, s);
    } else if (k == 12) {
        for (int i = 0; i < 5; i++) { float a = -PI / 2 + i * 2 * PI / 5; ell(dc, cx + cosf(a) * r * 0.5f, cy + sinf(a) * r * 0.5f, r * 0.38f, r * 0.38f, RGB(255,160,196), RGB(240,120,170)); }
        ell(dc, cx, cy, r * 0.3f, r * 0.3f, RGB(255,214,76), RGB(240,170,40));
    } else if (k == 13) {
        ell(dc, cx, cy, r, r, RGB(92,214,148), RGB(60,180,120));
        HPEN p = CreatePen(PS_SOLID, w + 1, BLANC); HGDIOBJ op = SelectObject(dc, p);
        MoveToEx(dc, (int)(cx - r * 0.45f), (int)cy, NULL); LineTo(dc, (int)(cx - r * 0.1f), (int)(cy + r * 0.35f)); LineTo(dc, (int)(cx + r * 0.5f), (int)(cy - r * 0.35f));
        SelectObject(dc, op); DeleteObject(p);
    }
}
static const int reactions[5] = { 13, 8, 1, 6, 5 };    /* emojis proposes comme reactions */

/* ================= Icones blanches ================= */
static void glyphe(HDC dc, int k, float cx, float cy, float s, COLORREF c) {
    HBRUSH b = CreateSolidBrush(c); HPEN p = CreatePen(PS_SOLID, 2, c);
    HGDIOBJ ob = SelectObject(dc, b), op = SelectObject(dc, p), nb = GetStockObject(NULL_BRUSH);
    int x = (int)cx, y = (int)cy, u = (int)s;
    if (k == 0) {            /* maison */
        POINT toit[3] = { { x - u * 6 / 10, y }, { x, y - u * 55 / 100 }, { x + u * 6 / 10, y } }; Polygon(dc, toit, 3);
        Rectangle(dc, x - u * 38 / 100, y, x + u * 38 / 100, y + u * 5 / 10);
    } else if (k == 1) {     /* bulle */
        RoundRect(dc, x - u * 6 / 10, y - u / 2, x + u * 6 / 10, y + u / 4, 10, 10);
        POINT tr[3] = { { x - u / 4, y + u / 5 }, { x - u / 3, y + u * 6 / 10 }, { x + u / 10, y + u / 5 } }; Polygon(dc, tr, 3);
    } else if (k == 2) {     /* contact */
        Ellipse(dc, x - u * 22 / 100, y - u * 55 / 100, x + u * 22 / 100, y - u * 8 / 100);
        Chord(dc, x - u * 5 / 10, y + u / 20, x + u * 5 / 10, y + u * 11 / 10, x + u * 5 / 10, y + u * 6 / 10, x - u * 5 / 10, y + u * 6 / 10);
    } else if (k == 3) {     /* groupe */
        for (int i = -1; i <= 1; i++) {
            int dx = i * u * 4 / 10, dy = i ? u / 12 : 0;
            Ellipse(dc, x + dx - u / 8 - 1, y - u / 2 + dy, x + dx + u / 8 + 1, y - u / 8 + dy);
            Chord(dc, x + dx - u * 2 / 10, y - u / 12 + dy, x + dx + u * 2 / 10, y + u * 6 / 10 + dy, x + dx + u * 2 / 10, y + u * 22 / 100 + dy, x + dx - u * 2 / 10, y + u * 22 / 100 + dy);
        }
    } else if (k == 4) {     /* etoile */
        etoile(dc, cx, cy + 1, s * 0.62f, c, c);
    } else if (k == 5) {     /* reglages : engrenage */
        for (int i = 0; i < 8; i++) { float a = i * PI / 4; ligneDroite(dc, (int)(cx + cosf(a) * u * 0.38f), (int)(cy + sinf(a) * u * 0.38f), (int)(cx + cosf(a) * u * 0.58f), (int)(cy + sinf(a) * u * 0.58f), c, 3); }
        SelectObject(dc, nb); Ellipse(dc, x - u * 4 / 10, y - u * 4 / 10, x + u * 4 / 10, y + u * 4 / 10); Ellipse(dc, x - u / 8, y - u / 8, x + u / 8, y + u / 8);
    } else if (k == 6) {     /* theme */
        SelectObject(dc, nb); Ellipse(dc, x - u / 2, y - u / 2, x + u / 2, y + u / 2);
        SelectObject(dc, b); Pie(dc, x - u / 2, y - u / 2, x + u / 2, y + u / 2, x, y - u / 2, x, y + u / 2);
    } else if (k == 7) {     /* sortie */
        SelectObject(dc, nb);
        MoveToEx(dc, x - u / 40, y - u / 2, NULL); LineTo(dc, x - u / 2, y - u / 2); LineTo(dc, x - u / 2, y + u / 2); LineTo(dc, x - u / 40, y + u / 2);
        MoveToEx(dc, x - u / 8, y, NULL); LineTo(dc, x + u / 2, y); MoveToEx(dc, x + u / 5, y - u / 5, NULL); LineTo(dc, x + u / 2, y); LineTo(dc, x + u / 5, y + u / 5);
    } else if (k == 8) {     /* envoyer : avion en papier */
        POINT a[4] = { { x - u / 2, y - u * 45 / 100 }, { x + u * 55 / 100, y }, { x - u / 2, y + u * 45 / 100 }, { x - u / 4, y } }; Polygon(dc, a, 4);
    } else if (k == 9) {     /* trombone / fichier */
        SelectObject(dc, nb);
        MoveToEx(dc, x + u / 5, y - u / 3, NULL); LineTo(dc, x + u / 5, y + u * 22 / 100);
        Arc(dc, x - u / 5, y + u * 22 / 100 - u * 4 / 10, x + u / 5, y + u * 22 / 100 + u * 4 / 10, x + u / 5, y + u * 22 / 100, x - u / 5, y + u * 22 / 100);
        MoveToEx(dc, x - u / 5, y + u * 22 / 100, NULL); LineTo(dc, x - u / 5, y - u * 4 / 10);
        Arc(dc, x - u / 5, y - u * 4 / 10 - u / 5, x + u / 5 + 1, y - u * 4 / 10 + u / 5, x + u / 5, y - u * 4 / 10, x - u / 5, y - u * 4 / 10);
        MoveToEx(dc, x + u / 5, y - u * 4 / 10, NULL); LineTo(dc, x + u / 5, y - u / 3);
    } else if (k == 10) {    /* loupe */
        SelectObject(dc, nb); Ellipse(dc, x - u * 45 / 100, y - u * 45 / 100, x + u * 15 / 100, y + u * 15 / 100);
        MoveToEx(dc, x + u / 10, y + u / 10, NULL); LineTo(dc, x + u / 2, y + u / 2);
    } else if (k == 11) {    /* info */
        SelectObject(dc, nb); Ellipse(dc, x - u / 2, y - u / 2, x + u / 2, y + u / 2);
        MoveToEx(dc, x, y - u / 20, NULL); LineTo(dc, x, y + u / 4); Ellipse(dc, x - 1, y - u / 4 - 1, x + 2, y - u / 4 + 2);
    } else if (k == 12) {    /* telecharger */
        MoveToEx(dc, x, y - u / 2, NULL); LineTo(dc, x, y + u / 5); MoveToEx(dc, x - u / 4, y - u / 20, NULL); LineTo(dc, x, y + u / 5); LineTo(dc, x + u / 4, y - u / 20);
        MoveToEx(dc, x - u / 2, y + u * 4 / 10, NULL); LineTo(dc, x + u / 2, y + u * 4 / 10);
    } else if (k == 13) {    /* serveur */
        for (int i = -1; i <= 1; i++) RoundRect(dc, x - u / 2, y + i * u * 4 / 10 - u / 8, x + u / 2, y + i * u * 4 / 10 + u / 8, 6, 6);
    } else if (k == 14) {    /* horloge */
        SelectObject(dc, nb); Ellipse(dc, x - u / 2, y - u / 2, x + u / 2, y + u / 2);
        MoveToEx(dc, x, y, NULL); LineTo(dc, x, y - u / 3); MoveToEx(dc, x, y, NULL); LineTo(dc, x + u / 4, y + u / 8);
    } else if (k == 15) {    /* dossier / fichier */
        SelectObject(dc, nb); POINT d[5] = { { x - u * 38 / 100, y - u / 2 }, { x + u / 8, y - u / 2 }, { x + u * 38 / 100, y - u / 5 }, { x + u * 38 / 100, y + u / 2 }, { x - u * 38 / 100, y + u / 2 } };
        Polygon(dc, d, 5);
    }
    SelectObject(dc, ob); SelectObject(dc, op); DeleteObject(b); DeleteObject(p);
}


/* ================= Avatars portraits (personnages dessines en GDI) ================= */
typedef struct { COLORREF skin, hair, shirt, shirt2, lun; int coupe, rayures, barbe, femme; } Portrait;
/* coupes : 0 courte, 1 longue + frange, 2 ebouriffee, 3 bouclee, 4 chauve, 5 longue ondulee, 6 afro, 7 chignon, 8 courte bouclee
   rayures : 0 aucune, 1 rayures, 2 carreaux, 3 sweat a capuche, 4 veste en jean */
static const Portrait portraits[14] = {
    { RGB(244,198,166), RGB(116,72,46),  RGB(250,122,40),  0, 0, 0, 0, 0, 0 },
    { RGB(236,184,150), RGB(30,24,28),   RGB(46,122,190),  0, 0, 1, 0, 0, 1 },
    { RGB(244,196,160), RGB(70,46,34),   RGB(250,206,70),  RGB(226,160,36), 0, 2, 2, 0, 0 },
    { RGB(250,206,176), RGB(204,98,40),  RGB(250,250,250), RGB(76,132,190), RGB(210,110,50), 3, 1, 0, 0 },
    { RGB(222,170,130), RGB(30,22,24),   RGB(250,228,214), RGB(238,128,160), 0, 3, 3, 0, 0 },
    { RGB(240,190,150), RGB(96,74,62),   RGB(124,148,78),  0, 0, 4, 0, 0, 0 },
    { RGB(250,206,180), RGB(196,92,38),  RGB(240,170,40),  0, 0, 5, 0, 0, 1 },
    { RGB(226,172,132), RGB(40,26,22),   RGB(240,176,40),  0, 0, 8, 0, 0, 0 },
    { RGB(232,180,140), RGB(48,32,28),   RGB(34,140,150),  0, RGB(70,50,50), 0, 0, 0, 0 },
    { RGB(244,196,160), RGB(66,44,34),   RGB(176,212,234), 0, 0, 2, 0, 0, 0 },
    { RGB(236,188,150), RGB(36,28,30),   RGB(84,132,176),  RGB(255,255,255), 0, 0, 4, 0, 0 },
    { RGB(150,98,70),   RGB(34,24,22),   RGB(220,110,120), 0, 0, 6, 0, 0, 1 },
    { RGB(250,210,184), RGB(236,200,110),RGB(150,120,220), 0, 0, 7, 0, 0, 1 },
    { RGB(226,176,136), RGB(60,44,36),   RGB(150,154,166), 0, 0, 0, 3, 1, 0 } };
static void ellF(HDC dc, float cx, float cy, float rx, float ry, COLORREF c) { ell(dc, cx, cy, rx, ry, c, c); }
static void portrait(HDC dc, int k, float cx, float cy, float r) {
    const Portrait *p = &portraits[((k % 14) + 14) % 14];
    int sv = SaveDC(dc);
    HRGN cl = CreateEllipticRgn((int)(cx - r), (int)(cy - r), (int)(cx + r) + 1, (int)(cy + r) + 1); ExtSelectClipRgn(dc, cl, RGN_AND); DeleteObject(cl);
    COLORREF hc = p->hair, sk = p->skin, skO = mix(sk, RGB(120,60,40), 0.22f), noir = RGB(58,40,44);
    int w = (int)(r * 0.05f); if (w < 1) w = 1;
    float hy = cy - 0.08f * r;
    /* cheveux derriere la tete */
    if (p->coupe == 1) ellF(dc, cx, cy + 0.14f * r, 0.54f * r, 0.70f * r, hc);
    else if (p->coupe == 5) ellF(dc, cx, cy + 0.2f * r, 0.60f * r, 0.78f * r, hc);
    else if (p->coupe == 6) ellF(dc, cx, cy - 0.12f * r, 0.68f * r, 0.66f * r, hc);
    else if (p->coupe == 7) ellF(dc, cx, cy - 0.66f * r, 0.18f * r, 0.17f * r, hc);
    /* corps */
    ellF(dc, cx, cy + 1.02f * r, 0.94f * r, 0.58f * r, p->shirt);
    if (p->rayures) {
        int s2 = SaveDC(dc); HRGN b = CreateEllipticRgn((int)(cx - 0.94f * r), (int)(cy + 0.44f * r), (int)(cx + 0.94f * r), (int)(cy + 1.6f * r)); ExtSelectClipRgn(dc, b, RGN_AND); DeleteObject(b);
        if (p->rayures == 1 || p->rayures == 2) {
            for (float y = cy + 0.5f * r; y < cy + 1.6f * r; y += 0.17f * r) ligneDroite(dc, (int)(cx - r), (int)y, (int)(cx + r), (int)y, p->shirt2, w * 2);
            if (p->rayures == 2) for (float x = cx - 0.9f * r; x < cx + 0.95f * r; x += 0.2f * r) ligneDroite(dc, (int)x, (int)(cy + 0.4f * r), (int)x, (int)(cy + 1.6f * r), p->shirt2, w * 2);
        } else if (p->rayures == 3) {
            ellF(dc, cx, cy + 0.56f * r, 0.34f * r, 0.15f * r, mix(p->shirt, RGB(90,70,90), 0.25f));
            ligneDroite(dc, (int)(cx - 0.08f * r), (int)(cy + 0.58f * r), (int)(cx - 0.1f * r), (int)(cy + 0.9f * r), BLANC, w);
            ligneDroite(dc, (int)(cx + 0.08f * r), (int)(cy + 0.58f * r), (int)(cx + 0.1f * r), (int)(cy + 0.9f * r), BLANC, w);
        } else {
            POINT v[3] = { { (LONG)(cx - 0.2f * r), (LONG)(cy + 0.5f * r) }, { (LONG)(cx + 0.2f * r), (LONG)(cy + 0.5f * r) }, { (LONG)cx, (LONG)(cy + 0.95f * r) } }; polygone(dc, v, 3, p->shirt2, p->shirt2);
            ligneDroite(dc, (int)(cx - 0.2f * r), (int)(cy + 0.5f * r), (int)(cx - 0.06f * r), (int)(cy + 1.1f * r), mix(p->shirt, RGB(40,60,90), 0.4f), w);
            ligneDroite(dc, (int)(cx + 0.2f * r), (int)(cy + 0.5f * r), (int)(cx + 0.06f * r), (int)(cy + 1.1f * r), mix(p->shirt, RGB(40,60,90), 0.4f), w);
        }
        RestoreDC(dc, s2);
    }
    /* cou, oreilles, tete */
    { HBRUSH nb = CreateSolidBrush(skO); RECT nr = { (int)(cx - 0.13f * r), (int)(cy + 0.28f * r), (int)(cx + 0.13f * r), (int)(cy + 0.58f * r) }; FillRect(dc, &nr, nb); DeleteObject(nb); }
    ellF(dc, cx - 0.4f * r, hy + 0.06f * r, 0.07f * r, 0.1f * r, sk); ellF(dc, cx + 0.4f * r, hy + 0.06f * r, 0.07f * r, 0.1f * r, sk);
    ellF(dc, cx, hy, 0.40f * r, 0.47f * r, sk);
    ellF(dc, cx, hy + 0.5f * r, 0.0f, 0.0f, sk);
    /* cheveux devant */
    if (p->coupe != 4) {
        float rx = p->coupe == 6 ? 0.46f : 0.44f;
        if (p->coupe == 3 || p->coupe == 8) for (int a = 195; a <= 345; a += 25) { float an = a * PI / 180; ellF(dc, cx + cosf(an) * 0.34f * r, hy + sinf(an) * 0.40f * r, 0.15f * r, 0.15f * r, hc); }
        if (p->coupe == 2) { POINT sp[7] = { { (LONG)(cx - 0.42f * r), (LONG)(hy - 0.15f * r) }, { (LONG)(cx - 0.36f * r), (LONG)(hy - 0.62f * r) }, { (LONG)(cx - 0.14f * r), (LONG)(hy - 0.36f * r) }, { (LONG)(cx + 0.04f * r), (LONG)(hy - 0.68f * r) }, { (LONG)(cx + 0.2f * r), (LONG)(hy - 0.36f * r) }, { (LONG)(cx + 0.4f * r), (LONG)(hy - 0.58f * r) }, { (LONG)(cx + 0.42f * r), (LONG)(hy - 0.15f * r) } }; polygone(dc, sp, 7, hc, hc); }
        ellF(dc, cx, hy - 0.22f * r, rx * r, 0.34f * r, hc);
        float carveY = (p->coupe == 1 || p->coupe == 5) ? 0.16f : 0.08f, carveRy = (p->coupe == 1 || p->coupe == 5) ? 0.30f : 0.36f;
        ellF(dc, cx, hy + carveY * r, 0.345f * r, carveRy * r, sk);
        if (p->coupe == 1 || p->coupe == 5) {            /* frange : deux meches */
            ellF(dc, cx - 0.2f * r, hy - 0.12f * r, 0.26f * r, 0.17f * r, hc); ellF(dc, cx + 0.2f * r, hy - 0.12f * r, 0.26f * r, 0.17f * r, hc);
            ellF(dc, cx, hy + 0.08f * r, 0.20f * r, 0.18f * r, sk);
        }
    } else {
        ellF(dc, cx - 0.4f * r, hy + 0.0f, 0.07f * r, 0.17f * r, hc); ellF(dc, cx + 0.4f * r, hy + 0.0f, 0.07f * r, 0.17f * r, hc);
        cercleAlpha(dc, cx - 0.12f * r, hy - 0.34f * r, 0.12f * r, BLANC, 55);
    }
    /* visage */
    float ex = 0.16f * r, ey = hy + 0.02f * r;
    ligneDroite(dc, (int)(cx - ex - 0.1f * r), (int)(ey - 0.13f * r), (int)(cx - ex + 0.09f * r), (int)(ey - 0.15f * r), p->coupe == 4 ? RGB(110,84,70) : hc, w);
    ligneDroite(dc, (int)(cx + ex - 0.09f * r), (int)(ey - 0.15f * r), (int)(cx + ex + 0.1f * r), (int)(ey - 0.13f * r), p->coupe == 4 ? RGB(110,84,70) : hc, w);
    ell(dc, cx - ex, ey, 0.045f * r, 0.06f * r, noir, noir); ell(dc, cx + ex, ey, 0.045f * r, 0.06f * r, noir, noir);
    if (r > 14) { ellF(dc, cx - ex + 0.02f * r, ey - 0.02f * r, 0.016f * r, 0.016f * r, BLANC); ellF(dc, cx + ex + 0.02f * r, ey - 0.02f * r, 0.016f * r, 0.016f * r, BLANC); }
    ellF(dc, cx, hy + 0.12f * r, 0.035f * r, 0.028f * r, skO);
    cercleAlpha(dc, cx - 0.26f * r, hy + 0.14f * r, 0.08f * r, RGB(255,130,140), 60); cercleAlpha(dc, cx + 0.26f * r, hy + 0.14f * r, 0.08f * r, RGB(255,130,140), 60);
    if (p->barbe) {
        HBRUSH b = CreateSolidBrush(hc); HPEN pe = CreatePen(PS_SOLID, 1, hc); HGDIOBJ ob = SelectObject(dc, b), op = SelectObject(dc, pe);
        Chord(dc, (int)(cx - 0.41f * r), (int)(hy - 0.48f * r), (int)(cx + 0.41f * r), (int)(hy + 0.49f * r), (int)(cx - 0.41f * r), (int)(hy + 0.06f * r), (int)(cx + 0.41f * r), (int)(hy + 0.06f * r));
        SelectObject(dc, ob); SelectObject(dc, op); DeleteObject(b); DeleteObject(pe);
        ellF(dc, cx, hy + 0.22f * r, 0.15f * r, 0.07f * r, mix(sk, RGB(255,150,150), 0.35f));
    }
    arcBouche(dc, cx, hy + (p->barbe ? 0.19f : 0.2f) * r, 0.12f * r, 0.08f * r, 1, p->femme ? RGB(206,84,104) : RGB(156,70,70), w);
    if (p->lun) {
        HPEN pe = CreatePen(PS_SOLID, w, p->lun); HGDIOBJ op = SelectObject(dc, pe), ob = SelectObject(dc, GetStockObject(NULL_BRUSH));
        Ellipse(dc, (int)(cx - ex - 0.13f * r), (int)(ey - 0.11f * r), (int)(cx - ex + 0.13f * r), (int)(ey + 0.12f * r));
        Ellipse(dc, (int)(cx + ex - 0.13f * r), (int)(ey - 0.11f * r), (int)(cx + ex + 0.13f * r), (int)(ey + 0.12f * r));
        MoveToEx(dc, (int)(cx - ex + 0.13f * r), (int)ey, NULL); LineTo(dc, (int)(cx + ex - 0.13f * r), (int)ey);
        SelectObject(dc, op); SelectObject(dc, ob); DeleteObject(pe);
    }
    RestoreDC(dc, sv);
}

/* ================= Avatars ================= */
static void avatar(HDC dc, float cx, float cy, float r, const char *nom, int style, int statut, int enl, int pastille) {
    int h = hashNom(nom) % 8; style = -1;
    cercleAlpha(dc, cx, cy + r * 0.18f, r * 1.12f, RGB(110,80,160), 22);
    disqueDegrade(dc, cx, cy, r, avCol[h][0], avCol[h][1]);
    HPEN pe = CreatePen(PS_SOLID, r > 20 ? 2 : 1, BLANC); HGDIOBJ op = SelectObject(dc, pe), ob = SelectObject(dc, GetStockObject(NULL_BRUSH));
    Ellipse(dc, (int)(cx - r), (int)(cy - r), (int)(cx + r), (int)(cy + r)); SelectObject(dc, op); SelectObject(dc, ob); DeleteObject(pe);
    if (style < 0) {
        char l[2] = { nom[0] ? nom[0] : '#', 0 }; if (l[0] >= 'a' && l[0] <= 'z') l[0] -= 32;
        RECT q = { (int)(cx - r), (int)(cy - r), (int)(cx + r), (int)(cy + r) };
        texte(dc, r > 30 ? fGrand : (r > 17 ? fGras : fPetit), BLANC, q, CENTRE, l);
    }
    if (pastille) {
        float px = cx + r * 0.72f, py = cy + r * 0.72f, pr = r * 0.22f; if (pr < 3.5f) pr = 3.5f;
        COLORREF c = couleurStatut(statut, enl);
        cercleAlpha(dc, px, py, pr + 3, BLANC, 255);
        if (enl) lueur(dc, px, py, pr, c, cx); else disque(dc, px, py, pr, c, c);
    }
}
static void avatarDe_(HDC dc, float cx, float cy, float r, const char *nom, int pastille) {
    if (!nom[0]) { avatar(dc, cx, cy, r, "#", -1, 0, 0, 0); return; }
    int en = egal(nom, moi) ? 1 : enLigne(nom);
    avatar(dc, cx, cy, r, nom, avatarDe(nom), statutDe(nom), en, pastille);
}
/* avatar du groupe : trois avatars empiles */
static void avatarGroupe(HDC dc, float cx, float cy, float r) {
    static const char *n[3] = { "Chat", "Amis", "Equipe" };
    for (int i = 0; i < 3; i++) avatar(dc, cx + (i - 1) * r * 0.7f, cy + (i == 1 ? -r * 0.1f : r * 0.1f), r * 0.62f, n[i], i == 0 ? 3 : (i == 1 ? 8 : 12), 0, 0, 0);
}

/* ================= Texte riche : mots + emojis {eNN} ================= */
static int rich(HDC dc, HFONT f, COLORREF c, int x0, int y0, int maxW, int lh, const char *s, int draw, int *largeur) {
    int cx = 0, cy = 0, utilise = 0;
    SelectObject(dc, f); SetTextColor(dc, c);
    while (*s) {
        int k = -1, len = 0;
        if (s[0] == '{' && s[1] == 'e' && isdigit((unsigned char)s[2])) { const char *q = s + 2; k = 0; while (isdigit((unsigned char)*q)) { k = k * 10 + (*q - '0'); q++; } if (*q == '}') len = (int)(q - s) + 1; else k = -1; }
        if (k >= 0 && len) {
            int w = lh - 2;
            if (cx + w > maxW && cx > 0) { cx = 0; cy += lh; }
            if (draw && k < NEMO) emoji(dc, k, (float)(x0 + cx + w / 2), (float)(y0 + cy + lh / 2), w * 0.46f);
            cx += w + 2; s += len;
        } else if (*s == ' ') {
            SIZE z; GetTextExtentPoint32A(dc, " ", 1, &z);
            if (cx > 0) cx += z.cx; s++;
        } else {
            const char *e = s; while (*e && *e != ' ' && !(e[0] == '{' && e[1] == 'e' && isdigit((unsigned char)e[2]))) e++;
            if (e == s) e = s + 1;
            int n = (int)(e - s); SIZE z; GetTextExtentPoint32A(dc, s, n, &z);
            if (cx + z.cx > maxW && cx > 0) { cx = 0; cy += lh; }
            while (z.cx > maxW && n > 1) {                   /* mot plus long que la ligne : on coupe */
                int m = n; while (m > 1) { GetTextExtentPoint32A(dc, s, m, &z); if (z.cx <= maxW - cx) break; m--; }
                if (draw) TextOutA(dc, x0 + cx, y0 + cy + (lh - 20) / 2, s, m);
                s += m; n -= m; cx = 0; cy += lh; GetTextExtentPoint32A(dc, s, n, &z);
            }
            if (draw) TextOutA(dc, x0 + cx, y0 + cy + (lh - 20) / 2, s, n);
            cx += z.cx; s += n;
        }
        if (cx > utilise) utilise = cx;
    }
    if (largeur) *largeur = utilise;
    return cy + lh;
}
/* texte sans emoji pour les apercus : {e0} devient :) */
static void sansEmoji(const char *s, char *out, int sz) {
    int n = 0;
    while (*s && n < sz - 4) {
        if (s[0] == '{' && s[1] == 'e') { const char *q = strchr(s, '}'); if (q) { out[n++] = ':'; out[n++] = ')'; s = q + 1; continue; } }
        out[n++] = *s++;
    }
    out[n] = '\0';
}

/* ================= Spheres 3D (sprites avec transparence par pixel) ================= */
typedef struct { HBITMAP bmp; int d; } Sphere;
static Sphere spheres[9]; static int sphThm = -1;
static const int sphD[9] = { 400, 300, 230, 170, 130, 100, 260, 80, 160 };
static HBITMAP creerSphere(HDC ref, int d, COLORREF c1, COLORREF c2) {
    BITMAPINFO bi; memset(&bi, 0, sizeof(bi));
    bi.bmiHeader.biSize = sizeof(BITMAPINFOHEADER); bi.bmiHeader.biWidth = d; bi.bmiHeader.biHeight = -d; bi.bmiHeader.biPlanes = 1; bi.bmiHeader.biBitCount = 32;
    void *bits = NULL; HBITMAP bmp = CreateDIBSection(ref, &bi, DIB_RGB_COLORS, &bits, NULL, 0);
    if (!bmp || !bits) return NULL;
    unsigned int *px = (unsigned int *)bits; float R = d / 2.0f;
    float lx = -0.45f, ly = -0.55f, lz = 0.70f, ll = sqrtf(lx * lx + ly * ly + lz * lz); lx /= ll; ly /= ll; lz /= ll;
    float hx = lx, hy = ly, hz = lz + 1, hl = sqrtf(hx * hx + hy * hy + hz * hz); hx /= hl; hy /= hl; hz /= hl;
    for (int y = 0; y < d; y++) for (int x = 0; x < d; x++) {
        float u = (x + 0.5f - R) / R, v = (y + 0.5f - R) / R, dd = sqrtf(u * u + v * v);
        if (dd >= 1.0f + 1.0f / R) { px[y * d + x] = 0; continue; }
        float aa = borne((1.0f - dd) * R + 0.5f), z = dd < 1 ? sqrtf(1 - dd * dd) : 0;
        float diff = u * lx + v * ly + z * lz; if (diff < 0) diff = 0;
        float sp = powf(fmaxf(0, u * hx + v * hy + z * hz), 36.0f) * 0.85f;
        float rim = powf(1 - z, 3.0f) * 0.45f, tt = borne(0.5f + 0.5f * (u + v) * 0.7f);
        float bnc = powf(fmaxf(0, -(u * 0.5f + v * 0.6f) * 0.8f + z * 0.1f), 3.0f) * 0.25f;
        COLORREF base = mix(c1, c2, tt);
        float rr = GetRValue(base) * (0.78f + 0.32f * diff), gg = GetGValue(base) * (0.78f + 0.32f * diff), bb = GetBValue(base) * (0.78f + 0.32f * diff);
        float lum = fminf(1.0f, rim + sp + bnc);
        rr += (255 - rr) * lum; gg += (255 - gg) * lum; bb += (255 - bb) * lum;
        rr = fminf(255, rr); gg = fminf(255, gg); bb = fminf(255, bb);
        float al = (0.50f + 0.32f * (1 - z) + sp * 0.4f) * aa; if (al > 1) al = 1;
        int R8 = (int)fminf(255, rr * al), G8 = (int)fminf(255, gg * al), B8 = (int)fminf(255, bb * al), A8 = (int)(al * 255);
        px[y * d + x] = ((unsigned)A8 << 24) | ((unsigned)R8 << 16) | ((unsigned)G8 << 8) | (unsigned)B8;
    }
    return bmp;
}
static void fabriquerSpheres(HDC ref) {
    for (int i = 0; i < 9; i++) { if (spheres[i].bmp) DeleteObject(spheres[i].bmp); const COLORREF *c = themes[theme].orbe[i % 6]; spheres[i].d = sphD[i]; spheres[i].bmp = creerSphere(ref, sphD[i], c[0], c[1]); }
    sphThm = theme;
}
static void dessinerSphere(HDC dc, int i, float cx, float cy, float echelle, int alpha) {
    if (!spheres[i].bmp) return;
    static HDC sd_ = NULL; if (!sd_) sd_ = CreateCompatibleDC(dc);
    HGDIOBJ old = SelectObject(sd_, spheres[i].bmp);
    int d = spheres[i].d, w = (int)(d * echelle);
    BLENDFUNCTION bf = { AC_SRC_OVER, 0, (BYTE)alpha, AC_SRC_ALPHA };
    AlphaBlend(dc, (int)(cx - w / 2), (int)(cy - w / 2), w, w, sd_, 0, 0, d, d, bf);
    SelectObject(sd_, old);
}
/* position de chaque sphere : lente derive */
static void posSphere(int i, float *x, float *y, float *e) {
    static const float bx[9] = { .10f, .88f, .55f, .30f, .75f, .18f, .96f, .62f, .42f }, by[9] = { .15f, .22f, .92f, .88f, .55f, .62f, .85f, .08f, .30f };
    float k = optEco ? 0 : 1;
    *x = W * bx[i] + k * sinf(t * (0.10f + i * 0.013f) + i * 1.7f) * 40; *y = H * by[i] + k * cosf(t * (0.08f + i * 0.011f) + i * 2.3f) * 34;
    *e = (0.9f + 0.1f * sinf(t * 0.3f + i)) * (float)min(W, H) / 800.0f * 1.15f; if (*e < 0.55f) *e = 0.55f;
}

/* ================= Fond ================= */
static HBITMAP fondBmp = NULL; static int fondTheme = -1, fondW = 0, fondH = 0, fondEco = -1;
static void fabriquerFond(HDC ref) {
    if (fondBmp) DeleteObject(fondBmp);
    const Theme *th = &themes[theme];
    int w = W / 2 + 1, h = H / 2 + 1;
    BITMAPINFO bi; memset(&bi, 0, sizeof(bi));
    bi.bmiHeader.biSize = sizeof(BITMAPINFOHEADER); bi.bmiHeader.biWidth = w; bi.bmiHeader.biHeight = -h; bi.bmiHeader.biPlanes = 1; bi.bmiHeader.biBitCount = 32;
    void *bits = NULL; HBITMAP petit = CreateDIBSection(ref, &bi, DIB_RGB_COLORS, &bits, NULL, 0);
    if (petit && bits) {
        unsigned int *px = (unsigned int *)bits;
        for (int y = 0; y < h; y++) for (int x = 0; x < w; x++) {
            float u = (float)x / w, v = (float)y / h;
            float r = 0, g = 0, b = 0, wt[4] = { (1 - u) * (1 - v), u * (1 - v), (1 - u) * v, u * v };
            for (int k = 0; k < 4; k++) { r += GetRValue(th->fond[k]) * wt[k]; g += GetGValue(th->fond[k]) * wt[k]; b += GetBValue(th->fond[k]) * wt[k]; }
            float gl = expf(-(((u - 0.5f) * (u - 0.5f)) * 5 + ((v - 0.42f) * (v - 0.42f)) * 7)) * 0.30f;
            if (th->sombre) { r += (70 - r) * gl * 0.8f; g += (56 - g) * gl * 0.8f; b += (10 - b) * gl * 0.8f; }
            else { r += (255 - r) * gl; g += (255 - g) * gl; b += (255 - b) * gl; }
            px[y * w + x] = ((unsigned)r << 16) | ((unsigned)g << 8) | (unsigned)b;
        }
    }
    fondBmp = CreateCompatibleBitmap(ref, W, H);
    HDC dc = CreateCompatibleDC(ref), sdc = CreateCompatibleDC(ref);
    HGDIOBJ old = SelectObject(dc, fondBmp), os = SelectObject(sdc, petit);
    SetStretchBltMode(dc, HALFTONE); SetBrushOrgEx(dc, 0, 0, NULL);
    StretchBlt(dc, 0, 0, W, H, sdc, 0, 0, w, h, SRCCOPY);
    SelectObject(sdc, os); DeleteDC(sdc); if (petit) DeleteObject(petit);
    if (sphThm != theme) fabriquerSpheres(dc);
    if (optEco) for (int i = 0; i < 9; i++) { float x, y, e; posSphere(i, &x, &y, &e); dessinerSphere(dc, i, x, y, e, th->sombre ? 170 : 210); }
    SelectObject(dc, old); DeleteDC(dc);
    fondTheme = theme; fondW = W; fondH = H; fondEco = optEco;
}
static void decor(HDC dc) {
    if (!optEco) for (int i = 0; i < 9; i++) { float x, y, e; posSphere(i, &x, &y, &e); dessinerSphere(dc, i, x, y, e, themes[theme].sombre ? 175 : 215); }
    if (optEco) return;
    {                                                   /* faisceau de lumiere */
        float p = fmodf(t * 0.04f, 1.0f) * 1.6f - 0.3f, x = p * W;
        POINT q[4] = { { (LONG)(x), 0 }, { (LONG)(x + W * 0.08f), 0 }, { (LONG)(x - W * 0.12f), H }, { (LONG)(x - W * 0.20f), H } };
        int s = SaveDC(dc); HRGN rg = CreatePolygonRgn(q, 4, ALTERNATE); ExtSelectClipRgn(dc, rg, RGN_AND);
        remplirAlpha(dc, 0, 0, W, H, BLANC, 26); RestoreDC(dc, s); DeleteObject(rg);
    }
    HBRUSH bl = CreateSolidBrush(BLANC); HGDIOBJ ob = SelectObject(dc, bl), op = SelectObject(dc, GetStockObject(NULL_PEN));
    for (int i = 0; i < 36; i++) {                      /* poussiere lumineuse */
        float v = 0.006f + (i % 7) * 0.003f;
        float y = fmodf(fmodf(i * 0.6180339f - t * v, 1.0f) + 1.0f, 1.0f) * H;
        float x = fmodf(i * 0.3819660f + 0.11f, 1.0f) * W + sinf(t * 0.5f + i) * 10;
        int sz = 2 + (i % 3) - (sinf(t * 1.5f + i) > 0.6f ? 1 : 0);
        Ellipse(dc, (int)x, (int)y, (int)x + sz + 1, (int)y + sz + 1);
    }
    SelectObject(dc, ob); SelectObject(dc, op); DeleteObject(bl);
}

/* ================= Apercus d'images (GDI+ charge dynamiquement) ================= */
typedef struct { UINT32 v; void *cb; BOOL a, b; } GdipIn;
static HMODULE hGdip = NULL; static ULONG_PTR gdipTok = 0; static int gdipEtat = 0;
static int (WINAPI *pStart)(ULONG_PTR *, const GdipIn *, void *);
static int (WINAPI *pFromFile)(const WCHAR *, void **);
static int (WINAPI *pLarg)(void *, UINT *), (WINAPI *pHaut)(void *, UINT *);
static int (WINAPI *pThumb)(void *, UINT, UINT, void **, void *, void *);
static int (WINAPI *pHbmp)(void *, HBITMAP *, DWORD);
static int (WINAPI *pDispose)(void *);
static int gdipPret(void) {
    if (gdipEtat) return gdipEtat == 1;
    gdipEtat = 2; hGdip = LoadLibraryA("gdiplus.dll"); if (!hGdip) return 0;
    pStart = (void *)GetProcAddress(hGdip, "GdiplusStartup"); pFromFile = (void *)GetProcAddress(hGdip, "GdipCreateBitmapFromFile");
    pLarg = (void *)GetProcAddress(hGdip, "GdipGetImageWidth"); pHaut = (void *)GetProcAddress(hGdip, "GdipGetImageHeight");
    pThumb = (void *)GetProcAddress(hGdip, "GdipGetImageThumbnail"); pHbmp = (void *)GetProcAddress(hGdip, "GdipCreateHBITMAPFromBitmap");
    pDispose = (void *)GetProcAddress(hGdip, "GdipDisposeImage");
    if (!pStart || !pFromFile || !pLarg || !pHaut || !pThumb || !pHbmp || !pDispose) return 0;
    GdipIn in = { 1, NULL, FALSE, FALSE };
    if (pStart(&gdipTok, &in, NULL) != 0) return 0;
    gdipEtat = 1; return 1;
}
static void chargerMini(Fich *f) {
    if (f->essaye || f->etat != 2 || typeFichier(f->nom) != 1) return;
    f->essaye = 1;
    if (!gdipPret()) return;
    WCHAR w[MAX_PATH]; MultiByteToWideChar(CP_ACP, 0, f->local, -1, w, MAX_PATH);
    void *img = NULL; if (pFromFile(w, &img) != 0 || !img) return;
    UINT iw = 0, ih = 0; pLarg(img, &iw); pHaut(img, &ih);
    if (iw && ih) {
        int tw = 220, th2 = (int)(220.0f * ih / iw); if (th2 > 220) { th2 = 220; tw = (int)(220.0f * iw / ih); } if (th2 < 20) th2 = 20; if (tw < 20) tw = 20;
        void *mini = NULL;
        if (pThumb(img, tw, th2, &mini, NULL, NULL) == 0 && mini) { HBITMAP hb = NULL; if (pHbmp(mini, &hb, 0xFFFFFFFF) == 0 && hb) { f->mini = hb; f->mw = tw; f->mh = th2; } pDispose(mini); }
    }
    pDispose(img);
}
/* dessine la miniature (ou une icone) d'un fichier dans r */
static void tuileFichier(HDC dc, RECT r, Fich *f) {
    int ty = typeFichier(f->nom); COLORREF c = couleurType(ty);
    int rayon = 14;
    if (f->etat == 2 && !f->mini && !f->essaye && ty == 1) chargerMini(f);
    if (f->mini) {
        int s = SaveDC(dc); HRGN rg = CreateRoundRectRgn(r.left, r.top, r.right + 1, r.bottom + 1, rayon * 2, rayon * 2); ExtSelectClipRgn(dc, rg, RGN_AND);
        HDC m = CreateCompatibleDC(dc); HGDIOBJ old = SelectObject(m, f->mini); SetStretchBltMode(dc, HALFTONE);
        int rw = r.right - r.left, rh = r.bottom - r.top; float k = fmaxf((float)rw / f->mw, (float)rh / f->mh);
        int sw_ = (int)(rw / k), sh = (int)(rh / k);
        StretchBlt(dc, r.left, r.top, rw, rh, m, (f->mw - sw_) / 2, (f->mh - sh) / 2, sw_, sh, SRCCOPY);
        SelectObject(m, old); DeleteDC(m); RestoreDC(dc, s); DeleteObject(rg);
        bordure(dc, r, rayon, BLANC, 200);
    } else {
        rondRect(dc, r, rayon, mix(c, BLANC, 0.45f), c);
        glyphe(dc, 15, (r.left + r.right) / 2.0f, (r.top + r.bottom) / 2.0f - 6, (float)min(r.right - r.left, r.bottom - r.top) * 0.36f, BLANC);
        char e[8]; snprintf(e, sizeof(e), "%.4s", extension(f->nom)); for (char *p = e; *p; p++) *p = (char)toupper((unsigned char)*p);
        RECT er = { r.left, r.bottom - 24, r.right, r.bottom - 4 }; texte(dc, fMini, BLANC, er, CENTRE, e[0] ? e : "FILE");
    }
}

/* ================= Elements d'interface ================= */
static void bouton(HDC dc, RECT r, const char *label, int act_, int arg, const char *nom) {
    const Theme *th = &themes[theme];
    if (survol(r)) { halo(dc, r, (r.bottom - r.top) / 2, th->a1); r = gonfle(r, 1); }
    pilule(dc, r, th->a1, th->a2);
    texte(dc, fGras, SURACC, r, CENTRE, label);
    zone(r, act_, arg, nom);
}
static void boutonRond(HDC dc, float cx, float cy, float r, int gl, COLORREF c1, COLORREF c2, int act_, int arg, const char *nom) {
    RECT z = rc((int)(cx - r), (int)(cy - r), (int)(cx + r), (int)(cy + r));
    if (survol(z)) { cercleAlpha(dc, cx, cy, r + 9, c1, 40); cercleAlpha(dc, cx, cy, r + 5, c1, 60); r += 2; }
    disqueDegrade(dc, cx, cy, r, c1, c2);
    glyphe(dc, gl, cx + (gl == 8 ? 1.0f : 0), cy, r * 0.95f, BLANC);
    zone(z, act_, arg, nom);
}
static void barreRecherche(HDC dc, RECT r) {
    const Theme *th = &themes[theme];
    int h = r.bottom - r.top;
    if (focusRech) halo(dc, r, h / 2, th->a1);
    rectAlpha(dc, r, h / 2, BLANC, 175); bordure(dc, r, h / 2, focusRech ? th->a1 : BLANC, 220);
    glyphe(dc, 10, r.left + 22.0f, (r.top + r.bottom) / 2.0f, 15, th->gris);
    RECT tr = { r.left + 42, r.top, r.right - 14, r.bottom };
    if (!recherche[0] && !focusRech) texte(dc, fPetit, th->gris, tr, LIGNE, "Rechercher...");
    else { char b[40]; snprintf(b, sizeof(b), "%s%s", recherche, (focusRech && ((int)(t * 2) & 1)) ? "|" : ""); texte(dc, fNormal, th->texte, tr, LIGNE, b); }
    zone(r, Z_RECH, 0, NULL);
}
static void titreCarte(HDC dc, RECT r, const char *s) {
    RECT tr = { r.left + 18, r.top + 12, r.right - 12, r.top + 36 };
    texte(dc, fGras, themes[theme].texte, tr, LIGNE, s);
}
static void pastilleStatut(HDC dc, RECT r, int st, int en) {
    const Theme *th = &themes[theme]; COLORREF c = couleurStatut(st, en);
    rectAlpha(dc, r, (r.bottom - r.top) / 2, c, 50);
    lueur(dc, r.left + 13.0f, (r.top + r.bottom) / 2.0f, 3.5f, c, (float)r.left);
    RECT tr = { r.left + 24, r.top, r.right - 6, r.bottom }; texte(dc, fMini, th->texte, tr, LIGNE, texteStatut(st, en));
}
static void ondesDessin(HDC dc) {
    for (int i = 0; i < 6; i++) {
        float age = t - ondes[i].t0; if (ondes[i].t0 <= 0 || age > 0.7f || age < 0) continue;
        float f = age / 0.7f;
        cercleAlpha(dc, ondes[i].x, ondes[i].y, 8 + f * 70, BLANC, (int)(90 * (1 - f)));
        cercleAlpha(dc, ondes[i].x, ondes[i].y, 6 + f * 40, themes[theme].a1, (int)(70 * (1 - f)));
    }
}
static void particules(HDC dc) {
    for (int i = 0; i < 64; i++) {
        Eclat *e = &eclats[i]; if (e->vie <= 0) continue;
        e->x += e->vx; e->y += e->vy; e->vy += 0.12f; e->vie--;
        cercleAlpha(dc, e->x, e->y, (float)e->r, e->c, 40 + e->vie * 8);
    }
}
static void lancerEclats(float x, float y) {
    for (int i = 0, n = 0; i < 64 && n < 16; i++) if (eclats[i].vie <= 0) {
        Eclat *e = &eclats[i];
        e->x = x; e->y = y; e->vx = (rand() % 100) / 25.0f - 2.0f; e->vy = -(rand() % 100) / 25.0f - 0.5f;
        e->vie = 24; e->c = (n & 1) ? themes[theme].a2 : RGB(255,170,200); e->r = 2 + rand() % 4; n++;
    }
}

/* ================= Disposition ================= */
static void calcLayout(void) {
    int M = 16;
    rBarre = rc(M, M, M + 96, H - M);
    int xc = rBarre.right + M;
    rContenu = rc(xc, M, W - M, H - M);
    infoVisible = optInfo && W >= 1180;
    rLst = rc(xc, M, xc + 290, H - M);
    rInfo = infoVisible ? rc(W - M - 300, M, W - M, H - M) : rc(0, 0, 0, 0);
    rChat = rc(rLst.right + M, M, infoVisible ? rInfo.left - M : W - M, H - M);
    rEntete = rc(rChat.left, rChat.top, rChat.right, rChat.top + 80);
    rSaisie = rc(rChat.left + 16, rChat.bottom - 72, rChat.right - 16, rChat.bottom - 16);
    rAttach = rc(rSaisie.left + 8, rSaisie.top + 8, rSaisie.left + 48, rSaisie.top + 48);
    rEmoBtn = rc(rAttach.right + 4, rSaisie.top + 8, rAttach.right + 44, rSaisie.top + 48);
    rEnvoi = rc(rSaisie.right - 52, rSaisie.top + 6, rSaisie.right - 8, rSaisie.top + 50);
    rMsg = rc(rChat.left + 8, rEntete.bottom + 4, rChat.right - 8, rSaisie.top - 10);
    rPicker = rc(rSaisie.left, rSaisie.top - 124, rSaisie.left + 7 * 44 + 24, rSaisie.top - 10);
    int L = rContenu.left + 22, R = rContenu.right - 22, top = rContenu.top + 18, g = 14;
    int sw_ = (R - L - 3 * g) / 4, y1 = top + 78;
    for (int i = 0; i < 4; i++) rStat[i] = rc(L + i * (sw_ + g), y1, L + i * (sw_ + g) + sw_, y1 + 92);
    int y2 = y1 + 92 + g, avail = rContenu.bottom - 22 - y2;
    int hB = max(228, avail * 52 / 100); if (hB > avail - 170) hB = avail - 170; int hC = avail - hB - g;
    int calW = 270, netW = (R - L) < 960 ? 270 : 320, chartW = (R - L) - calW - netW - 2 * g;
    rGraph = rc(L, y2, L + chartW, y2 + hB); rReseau = rc(rGraph.right + g, y2, rGraph.right + g + netW, y2 + hB); rCal = rc(rReseau.right + g, y2, R, y2 + hB);
    int y3 = y2 + hB + g, aw = (R - L - 2 * g) * 40 / 100, dw = (R - L - 2 * g) * 24 / 100;
    rApp = rc(L, y3, L + aw, y3 + hC); rDonut = rc(L + aw + g, y3, L + aw + g + dw, y3 + hC); rBars = rc(L + aw + dw + 2 * g, y3, R, y3 + hC);
    rCarte = rc(max(30, W - 440 - max(50, W / 14)), max(10, (H - 430) / 2), 0, 0); rCarte.right = rCarte.left + 440; rCarte.bottom = rCarte.top + 430;
    rChamp1 = rc(rCarte.left + 28, rCarte.top + 164, rCarte.right - 28, rCarte.top + 208);
    rChamp2 = rc(rCarte.left + 28, rCarte.top + 242, rCarte.right - 28, rCarte.top + 286);
    rBouton = rc(rCarte.left + 28, rCarte.top + 304, rCarte.right - 28, rCarte.top + 352);
}

/* ================= Page de connexion ================= */
static void reseauLogin(HDC dc, int xmax) {
    const Theme *th = &themes[theme];
    enum { N = 9 }; float px[N], py[N];
    int x0 = 70, x1 = max(x0 + 200, xmax);
    for (int i = 0; i < N; i++) {
        px[i] = x0 + (x1 - x0) * (0.5f + 0.46f * sinf(t * 0.16f + i * 1.37f));
        py[i] = H * (0.5f + 0.40f * cosf(t * 0.13f + i * 2.11f));
    }
    float dmax = (float)(x1 - x0) * 0.55f;
    for (int i = 0; i < N; i++) for (int j = i + 1; j < N; j++) {
        float dx = px[j] - px[i], dy = py[j] - py[i], d = sqrtf(dx * dx + dy * dy);
        if (d >= dmax) continue;
        float f = 1 - d / dmax;
        ligneDroite(dc, (int)px[i], (int)py[i], (int)px[j], (int)py[j], mix(th->fond[0], th->a1, 0.18f + 0.3f * f), 1 + (f > 0.5f));
        if ((i + j) % 2 == 0) { float u = fmodf(t * 0.4f + (i * 5 + j) * 0.17f, 1.0f); disque(dc, px[i] + dx * u, py[i] + dy * u, 3.5f, BLANC, th->a2); }
    }
    for (int i = 0; i < N; i++) {
        float r = 4 + (i % 3) * 1.5f;
        cercleAlpha(dc, px[i], py[i], r + 9, th->a1, 28);
        disque(dc, px[i], py[i], r, th->a1, th->a2);
    }
}
static void dessinLogin(HDC dc) {
    const Theme *th = &themes[theme];
    reseauLogin(dc, rCarte.left - 40);
    int x0 = 70;
    disqueDegrade(dc, x0 + 30.0f, H / 2 - 190.0f, 30, th->a1, th->a2); glyphe(dc, 1, x0 + 30.0f, H / 2 - 190.0f, 30, SURACC);
    RECT rt = { x0 - 4, H / 2 - 160, rCarte.left - 20, H / 2 - 40 };
    texte(dc, fHero, th->texte, rt, DT_SINGLELINE | DT_VCENTER, "Chat");
    RECT sr = { x0, H / 2 - 44, rCarte.left - 20, H / 2 + 20 };
    texte(dc, fSous, th->a2, sr, DT_SINGLELINE | DT_VCENTER, "client/serveur");
    RECT bar = { x0 + 4, H / 2 + 38, x0 + 124, H / 2 + 44 }; pilule(dc, bar, th->a1, th->a2);
    static const char *puces[4] = { "Messages prives", "Fichiers", "Groupes", "Temps reel" };
    int px_ = x0, py_ = H / 2 + 70;
    for (int i = 0; i < 4; i++) {
        SelectObject(dc, fPetit); SIZE sz; GetTextExtentPoint32A(dc, puces[i], (int)strlen(puces[i]), &sz);
        RECT pr = { px_, py_, px_ + sz.cx + 40, py_ + 32 };
        if (pr.right > rCarte.left - 30 && px_ > x0) { px_ = x0; py_ += 40; pr = rc(px_, py_, px_ + sz.cx + 40, py_ + 32); }
        carte(dc, pr, 16); disque(dc, pr.left + 15.0f, (pr.top + pr.bottom) / 2.0f, 4, icCol[i][0], icCol[i][1]);
        RECT tr = { pr.left + 28, pr.top, pr.right - 6, pr.bottom }; texte(dc, fPetit, th->texte, tr, LIGNE, puces[i]);
        px_ = pr.right + 10;
    }
    /* carte de connexion */
    verre(dc, rCarte, 36, 150, V_OMBRE | V_BORD | V_BRILLE);
    int L = rCarte.left + 28;
    float ay = rCarte.top + 56.0f;
    cercleAlpha(dc, L + 30.0f, ay, 40 + 4 * sinf(t * 2), th->a1, 40);
    avatar(dc, L + 30.0f, ay, 30, nomSaisi[0] ? nomSaisi : "Chat", monAvatar, 0, 1, 0);
    RECT t1 = { L + 76, rCarte.top + 28, rCarte.right - 20, rCarte.top + 62 }, t2 = { L + 76, rCarte.top + 62, rCarte.right - 20, rCarte.top + 86 };
    texte(dc, fTitre, th->texte, t1, LIGNE, "Connexion"); texte(dc, fPetit, th->gris, t2, LIGNE, "Entrez votre nom et le serveur");
    RECT l1 = { L + 6, rCarte.top + 142, rCarte.right - 28, rCarte.top + 162 }, l2 = { L + 6, rCarte.top + 220, rCarte.right - 28, rCarte.top + 240 };
    texte(dc, fPetit, th->gris, l1, LIGNE, "Votre nom"); texte(dc, fPetit, th->gris, l2, LIGNE, "Adresse du serveur");
    RECT *ch[2] = { &rChamp1, &rChamp2 }; const char *val[2] = { nomSaisi, ipSaisie };
    for (int i = 0; i < 2; i++) {
        if (champ == i) halo(dc, *ch[i], 22, th->a1);
        rectAlpha(dc, *ch[i], 22, BLANC, 200); bordure(dc, *ch[i], 22, champ == i ? th->a1 : BLANC, 230);
        RECT tr = { ch[i]->left + 18, ch[i]->top, ch[i]->right - 12, ch[i]->bottom };
        char b[64]; snprintf(b, sizeof(b), "%s%s", val[i], (champ == i && ((int)(t * 2) & 1)) ? "|" : "");
        texte(dc, fNormal, th->texte, tr, LIGNE, b); zone(*ch[i], Z_CHAMP, i, NULL);
    }
    RECT bt = rBouton; if (survol(bt)) { halo(dc, bt, 24, th->a1); bt = gonfle(bt, 1); }
    float glow = 0.5f + 0.5f * sinf(t * 2.4f); cercleAlpha(dc, (bt.left + bt.right) / 2.0f, (float)bt.bottom, 20 + 8 * glow, th->a1, 18);
    pilule(dc, bt, th->a1, th->a2);
    texte(dc, fGras, SURACC, bt, CENTRE, attente ? "Connexion..." : "Se connecter");
    zone(rBouton, Z_LOGIN, 0, NULL);
    RECT re = { rCarte.left + 20, rCarte.top + 362, rCarte.right - 20, rCarte.top + 386 };
    if (erreur[0]) texte(dc, fPetit, ROUGE_OFF, re, CENTRE | DT_END_ELLIPSIS, erreur);
    RECT ra = { rCarte.left + 20, rCarte.top + 390, rCarte.right - 20, rCarte.top + 414 };
    char ap[64]; snprintf(ap, sizeof(ap), "Appareil : %s", appareil); texte(dc, fMini, th->gris, ra, CENTRE | DT_END_ELLIPSIS, ap);
    for (int i = 0; i < NTHEMES; i++) {
        float cx = W - 40.0f - (NTHEMES - 1 - i) * 34, cy = 34;
        RECT z = rc((int)cx - 14, (int)cy - 14, (int)cx + 14, (int)cy + 14);
        if (i == theme) cercleAlpha(dc, cx, cy, 17, themes[i].sombre ? themes[i].a1 : BLANC, 255); else if (survol(z)) cercleAlpha(dc, cx, cy, 17, themes[i].a1, 120);
        disqueDegrade(dc, cx, cy, 12, themes[i].a1, themes[i].a2); zone(z, Z_THEMESET, i, NULL);
    }
}

/* ================= Barre laterale ================= */
static void dessinBarre(HDC dc) {
    const Theme *th = &themes[theme];
    verre(dc, rBarre, 34, 130, V_OMBRE | V_BORD | V_BRILLE);
    float cx = (rBarre.left + rBarre.right) / 2.0f;
    float ly = rBarre.top + 42.0f;
    cercleAlpha(dc, cx, ly, 30 + 2 * sinf(t * 1.5f), th->a1, 40);
    disqueDegrade(dc, cx, ly, 23, th->a1, th->a2); glyphe(dc, 1, cx, ly, 22, SURACC);
    RECT ln = { rBarre.left, rBarre.top + 70, rBarre.right, rBarre.top + 92 }; texte(dc, fGras, th->texte, ln, CENTRE, "Chat");
    float py = rBarre.top + 130.0f;
    RECT pz = rc((int)cx - 28, (int)py - 28, (int)cx + 28, (int)py + 28);
    if (survol(pz)) cercleAlpha(dc, cx, py, 32, th->a1, 50);
    avatar(dc, cx, py, 24, moi, monAvatar, monStatut, 1, 1); zone(pz, Z_PROFIL, 0, NULL);
    RECT pn = { rBarre.left + 4, (int)py + 32, rBarre.right - 4, (int)py + 48 }; texte(dc, fMini, th->gris, pn, CENTRE | DT_END_ELLIPSIS, moi);
    int y0 = rBarre.top + 196, fin = rBarre.bottom - 112, pitch = (fin - y0) / 6; if (pitch > 72) pitch = 72;
    int nl = nonLuGroupe; for (int i = 0; i < nppl; i++) nl += ppl[i].nonlu;
    for (int i = 0; i < 6; i++) {
        RECT row = rc(rBarre.left + 8, y0 + i * pitch, rBarre.right - 8, y0 + (i + 1) * pitch - 4);
        int actif = vue == i, surv = survol(row);
        float icx = cx, icy = row.top + 24.0f, ir = 19.0f;
        if (actif) { rectAlpha(dc, row, 22, BLANC, 150); bordure(dc, row, 22, BLANC, 230); cercleAlpha(dc, icx, icy, 30, icCol[i][0], 55); ir = 21; }
        else if (surv) { rectAlpha(dc, row, 22, BLANC, 80); ir = 21; }
        disqueDegrade(dc, icx, icy, ir, icCol[i][0], icCol[i][1]);
        if (actif) { HPEN pe = CreatePen(PS_SOLID, 2, BLANC); HGDIOBJ op = SelectObject(dc, pe), ob = SelectObject(dc, GetStockObject(NULL_BRUSH)); Ellipse(dc, (int)(icx - ir), (int)(icy - ir), (int)(icx + ir), (int)(icy + ir)); SelectObject(dc, op); SelectObject(dc, ob); DeleteObject(pe); }
        glyphe(dc, i, icx, icy, 20, BLANC);
        RECT lb = { row.left, row.top + 44, row.right, row.bottom }; texte(dc, actif ? fGras : fMini, actif ? th->texte : th->gris, lb, DT_CENTER | DT_TOP | DT_SINGLELINE, icNom[i]);
        if (i == V_DISC && nl > 0) {
            float bx = row.right - 14.0f, by = row.top + 8.0f; lueur(dc, bx, by, 8, RGB(250,110,160), 1);
            char c[8]; snprintf(c, sizeof(c), "%d", nl > 99 ? 99 : nl); RECT cr = { (int)bx - 12, (int)by - 10, (int)bx + 12, (int)by + 10 }; texte(dc, fMini, BLANC, cr, CENTRE, c);
        }
        zone(row, Z_NAV, i, NULL);
    }
    boutonRond(dc, cx, rBarre.bottom - 82.0f, 18, 6, th->a1, th->a2, Z_THEME, 0, NULL);
    boutonRond(dc, cx, rBarre.bottom - 36.0f, 18, 7, RGB(250,150,170), RGB(236,100,130), Z_LOGOUT, 0, NULL);
}

/* ================= Accueil ================= */
static void dessinGraph(HDC dc) {
    const Theme *th = &themes[theme];
    carte(dc, rGraph, 24); titreCarte(dc, rGraph, "Activite des messages");
    RECT p = { rGraph.left + 22, rGraph.top + 54, rGraph.right - 22, rGraph.bottom - 30 };
    int pw = p.right - p.left, ph = p.bottom - p.top; if (pw < 40 || ph < 20) return;
    int mv = 4; for (int i = 0; i < NB_ACT; i++) if (act[i] > mv) mv = act[i];
    for (int i = 0; i <= 2; i++) ligneDroite(dc, p.left, p.top + ph * i / 2, p.right, p.top + ph * i / 2, ligneCol(), 1);
    POINT pts[NB_ACT];
    for (int i = 0; i < NB_ACT; i++) { float e = douce((t - tVue) / 1.0f); pts[i].x = p.left + pw * i / (NB_ACT - 1); pts[i].y = (LONG)(p.bottom - (float)act[i] / (mv * 1.1f) * ph * e); }
    POINT cv[NB_ACT * 6 + 4]; int nc = 0;
    for (int i = 0; i < NB_ACT - 1; i++) {
        POINT a = pts[i > 0 ? i - 1 : 0], b = pts[i], c = pts[i + 1], d = pts[i + 2 < NB_ACT ? i + 2 : NB_ACT - 1];
        for (int s = 0; s < 6; s++) {
            float u = s / 6.0f, u2 = u * u, u3 = u2 * u;
            float x = 0.5f * ((2 * b.x) + (-a.x + c.x) * u + (2 * a.x - 5 * b.x + 4 * c.x - d.x) * u2 + (-a.x + 3 * b.x - 3 * c.x + d.x) * u3);
            float y = 0.5f * ((2 * b.y) + (-a.y + c.y) * u + (2 * a.y - 5 * b.y + 4 * c.y - d.y) * u2 + (-a.y + 3 * b.y - 3 * c.y + d.y) * u3);
            if (y < p.top) y = (float)p.top; if (y > p.bottom) y = (float)p.bottom;
            cv[nc].x = (LONG)x; cv[nc].y = (LONG)y; nc++;
        }
    }
    cv[nc++] = pts[NB_ACT - 1];
    POINT poly[NB_ACT * 6 + 8]; memcpy(poly, cv, sizeof(POINT) * nc);
    poly[nc].x = cv[nc - 1].x; poly[nc].y = p.bottom; poly[nc + 1].x = cv[0].x; poly[nc + 1].y = p.bottom;
    int s = SaveDC(dc); HRGN rg = CreatePolygonRgn(poly, nc + 2, ALTERNATE); ExtSelectClipRgn(dc, rg, RGN_AND);
    degrade(dc, p.left, p.top, p.right, p.bottom + 1, mix(th->a1, BLANC, 0.2f), th->sombre ? th->fond[1] : BLANC, 1);
    remplirAlpha(dc, p.left, p.top, pw, ph + 1, BLANC, 40); RestoreDC(dc, s); DeleteObject(rg);
    HPEN pen = CreatePen(PS_SOLID, 3, th->a2); HGDIOBJ op = SelectObject(dc, pen); Polyline(dc, cv, nc); SelectObject(dc, op); DeleteObject(pen);
    lueur(dc, (float)cv[nc - 1].x, (float)cv[nc - 1].y, 5, th->a2, 0);
    RECT a1 = { p.left, rGraph.bottom - 26, p.left + 160, rGraph.bottom - 6 }, a2 = { p.right - 160, rGraph.bottom - 26, p.right, rGraph.bottom - 6 };
    texte(dc, fMini, th->gris, a1, LIGNE, "il y a 3 min"); texte(dc, fMini, th->gris, a2, LIGNE | DT_RIGHT, "maintenant");
}
static void dessinReseau(HDC dc) {
    const Theme *th = &themes[theme];
    carte(dc, rReseau, 24); titreCarte(dc, rReseau, "Reseau en direct");
    int sv = SaveDC(dc); IntersectClipRect(dc, rReseau.left + 1, rReseau.top + 1, rReseau.right - 1, rReseau.bottom - 1);
    float cx = (rReseau.left + rReseau.right) / 2.0f, cy = rReseau.top + 44 + (rReseau.bottom - rReseau.top - 44) / 2.0f;
    float rx = (rReseau.right - rReseau.left) / 2.0f - 46, ry = (rReseau.bottom - rReseau.top - 44) / 2.0f - 36;
    if (rx < 30) rx = 30; if (ry < 20) ry = 20;
    int idx[MAXU], n = 0; for (int i = 0; i < nppl; i++) if (ppl[i].en) idx[n++] = i;
    float px[MAXU], py[MAXU];
    for (int i = 0; i < n; i++) {
        float a = -PI / 2 + i * 2 * PI / n + t * 0.06f;
        px[i] = cx + cosf(a) * rx; py[i] = cy + sinf(a) * ry;
        ligneDroite(dc, (int)cx, (int)cy, (int)px[i], (int)py[i], mix(th->fond[0], th->a1, 0.5f), 1);
        float u = fmodf(t * 0.35f + i * 0.23f, 1.0f); if (i & 1) u = 1 - u;
        disque(dc, cx + (px[i] - cx) * u, cy + (py[i] - cy) * u, 2.5f, th->a2, th->a2);
    }
    for (int k = 0; k < 8; k++) {
        float ph = (t - pulses[k].t0) / 0.7f; if (pulses[k].nom[0] == '\0' || ph < 0 || ph >= 2) continue;
        for (int i = 0; i < n; i++) {
            if (ph < 1) { if (!egal(ppl[idx[i]].nom, pulses[k].nom)) continue; disque(dc, px[i] + (cx - px[i]) * ph, py[i] + (cy - py[i]) * ph, 5, BLANC, th->a2); }
            else disque(dc, cx + (px[i] - cx) * (ph - 1), cy + (py[i] - cy) * (ph - 1), 4, BLANC, th->a2);
        }
    }
    float ps = 0.5f + 0.5f * sinf(t * 2);
    cercleAlpha(dc, cx, cy, 34 + 6 * ps, th->a1, 50);
    disqueDegrade(dc, cx, cy, 24, th->a1, th->a2); glyphe(dc, 13, cx, cy, 24, SURACC);
    for (int i = 0; i < n; i++) {
        Pers *u = &ppl[idx[i]];
        avatar(dc, px[i], py[i], 15, u->nom, u->avatar, u->statut, 1, 1);
        RECT lr = { (int)px[i] - 44, (int)py[i] + 18, (int)px[i] + 44, (int)py[i] + 34 };
        texte(dc, fMini, th->texte, lr, CENTRE | DT_END_ELLIPSIS, u->nom);
    }
    RECT sr = { (int)cx - 40, (int)cy + 26, (int)cx + 40, (int)cy + 44 }; texte(dc, fMini, th->gris, sr, CENTRE, "Serveur");
    RestoreDC(dc, sv);
}
static void dessinCal(HDC dc) {
    const Theme *th = &themes[theme];
    carte(dc, rCal, 24);
    static const char *mois[12] = { "Janvier", "Fevrier", "Mars", "Avril", "Mai", "Juin", "Juillet", "Aout", "Septembre", "Octobre", "Novembre", "Decembre" };
    static const char *jours[7] = { "Lu", "Ma", "Me", "Je", "Ve", "Sa", "Di" };
    char b[40]; snprintf(b, sizeof(b), "%s %d", mois[moisAff < 0 ? 0 : moisAff % 12], anAff);
    RECT tr = { rCal.left + 44, rCal.top + 10, rCal.right - 44, rCal.top + 38 }; texte(dc, fGras, th->texte, tr, CENTRE | DT_END_ELLIPSIS, b);
    RECT pr = rc(rCal.left + 10, rCal.top + 10, rCal.left + 38, rCal.top + 38), nx = rc(rCal.right - 38, rCal.top + 10, rCal.right - 10, rCal.top + 38);
    if (survol(pr)) cercleAlpha(dc, (pr.left + pr.right) / 2.0f, (pr.top + pr.bottom) / 2.0f, 14, th->a1, 70);
    if (survol(nx)) cercleAlpha(dc, (nx.left + nx.right) / 2.0f, (nx.top + nx.bottom) / 2.0f, 14, th->a1, 70);
    texte(dc, fGras, th->gris, pr, CENTRE, "<"); texte(dc, fGras, th->gris, nx, CENTRE, ">");
    zone(pr, Z_CALPREV, 0, NULL); zone(nx, Z_CALNEXT, 0, NULL);
    int gx = rCal.left + 12, gw = rCal.right - rCal.left - 24, cw = gw / 7, gy = rCal.top + 44;
    for (int i = 0; i < 7; i++) { RECT r = rc(gx + i * cw, gy, gx + (i + 1) * cw, gy + 20); texte(dc, fMini, i >= 5 ? th->a2 : th->gris, r, CENTRE, jours[i]); }
    time_t now = time(NULL); struct tm *tn = localtime(&now); int auj = tn->tm_mday, moisAuj = tn->tm_mon, anAuj = tn->tm_year + 1900;
    struct tm d1; memset(&d1, 0, sizeof(d1)); d1.tm_year = anAff - 1900; d1.tm_mon = moisAff < 0 ? 0 : moisAff; d1.tm_mday = 1; d1.tm_hour = 12; mktime(&d1);
    int deb = (d1.tm_wday + 6) % 7, nj; { static const int dm[12] = { 31,28,31,30,31,30,31,31,30,31,30,31 }; nj = dm[d1.tm_mon]; if (d1.tm_mon == 1 && ((anAff % 4 == 0 && anAff % 100) || anAff % 400 == 0)) nj = 29; }
    int rh = (rCal.bottom - (gy + 22) - 8) / 6; if (rh > 34) rh = 34;
    for (int d = 1; d <= nj; d++) {
        int pos = deb + d - 1, col = pos % 7, lig = pos / 7;
        float cx = gx + col * cw + cw / 2.0f, cy = gy + 22 + lig * rh + rh / 2.0f;
        RECT r = rc(gx + col * cw, gy + 22 + lig * rh, gx + (col + 1) * cw, gy + 22 + (lig + 1) * rh);
        int aujourdhui = d == auj && d1.tm_mon == moisAuj && anAff == anAuj;
        if (aujourdhui) { float pu = 0.5f + 0.5f * sinf(t * 3); cercleAlpha(dc, cx, cy, 15 + 2 * pu, th->a1, 60); disqueDegrade(dc, cx, cy, 13, th->a1, th->a2); }
        else if (survol(r)) cercleAlpha(dc, cx, cy, 13, BLANC, 130);
        char s[4]; snprintf(s, sizeof(s), "%d", d); texte(dc, fPetit, aujourdhui ? BLANC : (col >= 5 ? th->a2 : th->texte), r, CENTRE, s);
    }
}
static void dessinAppareils(HDC dc) {
    const Theme *th = &themes[theme];
    carte(dc, rApp, 24); titreCarte(dc, rApp, "Appareils connectes");
    int maxl = (rApp.bottom - rApp.top - 52) / 40; if (maxl < 1) maxl = 1; int k = 0;
    for (int i = 0; i < nppl && k < maxl; i++) {
        if (!ppl[i].en) continue;
        Pers *u = &ppl[i]; int me = egal(u->nom, moi);
        RECT r = rc(rApp.left + 12, rApp.top + 44 + k * 40, rApp.right - 12, rApp.top + 44 + k * 40 + 38);
        float e = douce((t - tVue - k * 0.08f) / 0.5f); if (e <= 0) { k++; continue; }
        if (survol(r) && !me) rectAlpha(dc, r, 16, BLANC, 110);
        int dx = (int)((1 - e) * 40);
        avatar(dc, r.left + 20.0f + dx, (r.top + r.bottom) / 2.0f, 15, u->nom, u->avatar, u->statut, 1, 1);
        RECT a = { r.left + 44 + dx, r.top + 2, r.right - 110, r.top + 20 }, b = { a.left, r.top + 19, a.right, r.bottom - 1 }, c = { r.right - 110, r.top, r.right - 8, r.bottom };
        char nom[64]; snprintf(nom, sizeof(nom), "%s%s", u->nom, me ? "  (vous)" : "");
        texte(dc, fGras, th->texte, a, LIGNE, nom); texte(dc, fMini, th->gris, b, LIGNE, u->appareil); texte(dc, fMini, th->gris, c, LIGNE | DT_RIGHT, u->ip);
        if (!me) zone(r, Z_ECRIRE, 0, u->nom);
        k++;
    }
}
static void dessinDonut(HDC dc) {
    const Theme *th = &themes[theme];
    carte(dc, rDonut, 24); titreCarte(dc, rDonut, "Repartition");
    float cx = (rDonut.left + rDonut.right) / 2.0f, cy = rDonut.top + 44 + (rDonut.bottom - rDonut.top - 84) / 2.0f;
    float R = fminf((rDonut.right - rDonut.left) / 2.0f - 22, (rDonut.bottom - rDonut.top - 84) / 2.0f); if (R < 14) return;
    int tot = totG + totP + totF, s = SaveDC(dc);
    COLORREF c3[3] = { th->a1, RGB(250,140,180), RGB(255,186,116) }; int v[3] = { totG, totP, totF };
    HRGN o = CreateEllipticRgn((int)(cx - R), (int)(cy - R), (int)(cx + R), (int)(cy + R)), in = CreateEllipticRgn((int)(cx - R * 0.64f), (int)(cy - R * 0.64f), (int)(cx + R * 0.64f), (int)(cy + R * 0.64f));
    CombineRgn(o, o, in, RGN_DIFF); ExtSelectClipRgn(dc, o, RGN_AND);
    float sw_ = douce((t - tVue) / 1.2f), a0 = -PI / 2;
    if (!tot) secteur(dc, cx, cy, R, a0, a0 + 2 * PI, ligneCol());
    else for (int i = 0; i < 3; i++) { float f = (float)v[i] / tot * 2 * PI * sw_; secteur(dc, cx, cy, R, a0, a0 + f, c3[i]); a0 += f; }
    RestoreDC(dc, s); DeleteObject(o); DeleteObject(in);
    char b[16]; snprintf(b, sizeof(b), "%d", tot);
    RECT cr = { (int)cx - 40, (int)cy - 14, (int)cx + 40, (int)cy + 6 }, cs = { (int)cx - 40, (int)cy + 4, (int)cx + 40, (int)cy + 20 };
    texte(dc, fGras, th->texte, cr, CENTRE, b); texte(dc, fMini, th->gris, cs, CENTRE, "total");
    const char *nm[3] = { "Groupe", "Prive", "Fichiers" };
    int lx = rDonut.left + 14, step = (rDonut.right - rDonut.left - 20) / 3;
    for (int i = 0; i < 3; i++) {
        float ly = (float)rDonut.bottom - 20; disque(dc, lx + i * step + 4.0f, ly, 3.5f, c3[i], c3[i]);
        RECT r = { lx + i * step + 11, (int)ly - 9, lx + (i + 1) * step, (int)ly + 9 }; texte(dc, fMini, th->gris, r, LIGNE, nm[i]);
    }
}
static void dessinBars(HDC dc) {
    const Theme *th = &themes[theme];
    carte(dc, rBars, 24); titreCarte(dc, rBars, "Messages par personne");
    int ord[MAXU], n = ncmp; for (int i = 0; i < n; i++) ord[i] = i;
    for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) if (cmpN[ord[j]] > cmpN[ord[i]]) { int x = ord[i]; ord[i] = ord[j]; ord[j] = x; }
    if (!n) { RECT r = { rBars.left, rBars.top + 40, rBars.right, rBars.bottom }; texte(dc, fPetit, th->gris, r, CENTRE, "Pas encore de messages"); return; }
    int rows = min(5, (rBars.bottom - rBars.top - 52) / 26); if (rows < 1) rows = 1;
    int mv = cmpN[ord[0]];
    for (int i = 0; i < n && i < rows; i++) {
        int y = rBars.top + 50 + i * 26, x0 = rBars.left + 96, x1 = rBars.right - 44;
        RECT nr = { rBars.left + 18, y, x0 - 6, y + 20 }, cr = { x1 + 6, y, rBars.right - 10, y + 20 };
        char c[8]; snprintf(c, sizeof(c), "%d", cmpN[ord[i]]);
        texte(dc, fPetit, th->texte, nr, LIGNE, cmpNom[ord[i]]); texte(dc, fPetit, th->gris, cr, LIGNE | DT_RIGHT, c);
        RECT tr = { x0, y + 5, x1, y + 15 }; rectAlpha(dc, tr, 5, BLANC, 150);
        int w = (int)((x1 - x0) * (float)cmpN[ord[i]] / mv * douce((t - tVue - i * 0.1f) / 0.8f)); if (w < 10) w = 10;
        RECT br = { x0, y + 5, x0 + w, y + 15 }; pilule(dc, br, avCol[hashNom(cmpNom[ord[i]]) % 8][0], avCol[hashNom(cmpNom[ord[i]]) % 8][1]);
    }
}
static void dessinAccueil(HDC dc) {
    const Theme *th = &themes[theme];
    verre(dc, rContenu, 32, 105, V_OMBRE | V_BORD | V_BRILLE);
    int L = rContenu.left + 22, R = rContenu.right - 22, top = rContenu.top + 18;
    char b[96]; snprintf(b, sizeof(b), "Bienvenue, %s", moi);
    RECT h1 = { L, top, R - 330, top + 40 }, h2 = { L, top + 42, R - 330, top + 62 };
    texte(dc, fGrand, th->texte, h1, LIGNE, b); texte(dc, fPetit, th->gris, h2, LIGNE, "Voici l'activite de votre reseau en temps reel");
    RECT live = { R - 130, top + 8, R, top + 42 }; carte(dc, live, 17);
    lueur(dc, (float)live.left + 20, (live.top + live.bottom) / 2.0f, 4, VERT_ON, 0);
    RECT lt = { live.left + 36, live.top, live.right - 8, live.bottom }; texte(dc, fGras, th->texte, lt, LIGNE, "En direct");
    int k = 0; for (int i = 0; i < nppl && k < 5; i++) if (ppl[i].en) { avatar(dc, R - 160.0f - k * 26, top + 25.0f, 17, ppl[i].nom, ppl[i].avatar, ppl[i].statut, 1, 0); k++; }
    static const char *noms[4] = { "Appareils en ligne", "Messages", "Fichiers partages", "Duree de session" };
    static const int gl[4] = { 3, 1, 15, 14 }; static const int ci[4] = { 0, 1, 3, 2 };
    float cible_[3] = { (float)nusers, (float)(totG + totP), (float)totF };
    for (int i = 0; i < 4; i++) {
        float e = douce((t - tVue - i * 0.07f) / 0.5f);
        RECT r = decale(rStat[i], 0, (int)((1 - e) * 24));
        carte(dc, r, 22);
        float icx = r.left + 38.0f, icy = r.top + 46.0f; cercleAlpha(dc, icx, icy, 28, icCol[ci[i]][0], 50);
        disqueDegrade(dc, icx, icy, 22, icCol[ci[i]][0], icCol[ci[i]][1]); glyphe(dc, gl[i], icx, icy, 20, BLANC);
        char v[24];
        if (i < 3) { sd[i] += (cible_[i] - sd[i]) * 0.18f; snprintf(v, sizeof(v), "%d", (int)(sd[i] + 0.5f)); }
        else { int s = (int)(t - tSession); snprintf(v, sizeof(v), "%02d:%02d", s / 60, s % 60); }
        RECT vr = { r.left + 72, r.top + 12, r.right - 8, r.top + 54 }, nr = { r.left + 72, r.top + 54, r.right - 8, r.top + 78 };
        texte(dc, fGrand, th->texte, vr, LIGNE, v); texte(dc, fPetit, th->gris, nr, LIGNE, noms[i]);
    }
    dessinGraph(dc); dessinReseau(dc); dessinCal(dc); dessinAppareils(dc); dessinDonut(dc); dessinBars(dc);
}

/* ================= Discussions ================= */
typedef struct { char nom[NOM]; int last, nonlu, fav; } Conv;
static int construireConv(Conv *cv) {
    int n = 0, lastG = -1, lastP[MAXU]; for (int i = 0; i < MAXU; i++) lastP[i] = -1;
    for (int i = 0; i < nmsg; i++) {
        const Msg *m = &msgs[i];
        if (m->type == 0 || (m->type == 3 && !m->a[0])) lastG = i;
        else if (m->type == 1 || m->type == 3) { Pers *p = chercher(egal(m->de, moi) ? m->a : m->de); if (p) lastP[p - ppl] = i; }
    }
    if (contient("Chat", recherche) && filtre != 2 && (filtre == 0 || nonLuGroupe > 0)) { cv[n].nom[0] = '\0'; cv[n].last = lastG; cv[n].nonlu = nonLuGroupe; cv[n].fav = 0; n++; }
    int debut = n;
    for (int i = 0; i < nppl; i++) {
        Pers *p = &ppl[i]; if (egal(p->nom, moi)) continue;
        if (!p->en && lastP[i] < 0) continue;
        if (!contient(p->nom, recherche)) continue;
        if (filtre == 1 && !p->nonlu) continue;
        if (filtre == 2 && !estFav(p->nom)) continue;
        snprintf(cv[n].nom, NOM, "%s", p->nom); cv[n].last = lastP[i]; cv[n].nonlu = p->nonlu; cv[n].fav = estFav(p->nom); n++;
    }
    for (int i = debut; i < n; i++) for (int j = i + 1; j < n; j++) if (cv[j].last > cv[i].last) { Conv x = cv[i]; cv[i] = cv[j]; cv[j] = x; }
    return n;
}
static void marquerLu(const char *nom) { if (nom[0]) { Pers *p = chercher(nom); if (p) p->nonlu = 0; } else nonLuGroupe = 0; }

static void dessinListe(HDC dc) {
    const Theme *th = &themes[theme];
    verre(dc, rLst, 32, 120, V_OMBRE | V_BORD | V_BRILLE);
    RECT r1 = { rLst.left + 22, rLst.top + 18, rLst.right - 14, rLst.top + 50 }; texte(dc, fTitre, th->texte, r1, LIGNE, "Discussions");
    RECT r2 = { r1.left, r1.bottom - 2, r1.right, r1.bottom + 18 }; char sub[64]; snprintf(sub, sizeof(sub), "%d appareil(s) en ligne", nusers); texte(dc, fMini, th->gris, r2, LIGNE, sub);
    barreRecherche(dc, rc(rLst.left + 16, rLst.top + 76, rLst.right - 16, rLst.top + 116));
    static const char *tabs[3] = { "Tous", "Non lus", "Favoris" };
    int tw = (rLst.right - rLst.left - 32 - 12) / 3;
    for (int i = 0; i < 3; i++) {
        RECT r = rc(rLst.left + 16 + i * (tw + 6), rLst.top + 126, rLst.left + 16 + i * (tw + 6) + tw, rLst.top + 152);
        if (filtre == i) pilule(dc, r, th->a1, th->a2); else { rectAlpha(dc, r, 13, BLANC, survol(r) ? 150 : 90); }
        texte(dc, fMini, filtre == i ? BLANC : th->texte, r, CENTRE, tabs[i]); zone(r, Z_FILTRE, i, NULL);
    }
    Conv cv[MAXU + 1]; int n = construireConv(cv);
    RECT zl = rc(rLst.left + 8, rLst.top + 162, rLst.right - 8, rLst.bottom - 12);
    int total = n * 68, maxDef = max(0, total - (zl.bottom - zl.top)); if (defilLst > maxDef) defilLst = maxDef; if (defilLst < 0) defilLst = 0;
    int sv = SaveDC(dc); IntersectClipRect(dc, zl.left, zl.top, zl.right, zl.bottom);
    for (int i = 0; i < n; i++) {
        RECT row = rc(zl.left + 2, zl.top + i * 68 - defilLst, zl.right - 2, zl.top + i * 68 - defilLst + 64);
        if (row.bottom < zl.top || row.top > zl.bottom) continue;
        float e = douce((t - tVue - i * 0.05f) / 0.4f); OffsetRect(&row, (int)((1 - e) * -40), 0);
        const char *nom = cv[i].nom; int sel = egal(nom, cible), en = nom[0] ? enLigne(nom) : 1;
        if (sel) { rectAlpha(dc, row, 20, BLANC, 190); bordure(dc, row, 20, th->a1, 255); }
        else if (survol(row)) { rectAlpha(dc, row, 20, BLANC, 110); bordure(dc, row, 20, BLANC, 200); }
        if (nom[0]) avatarDe_(dc, row.left + 32.0f, (row.top + row.bottom) / 2.0f, 23, nom, 1); else avatarGroupe(dc, row.left + 32.0f, (row.top + row.bottom) / 2.0f, 27);
        RECT a = { row.left + 64, row.top + 8, row.right - 54, row.top + 30 }, b = { a.left, a.bottom, row.right - 44, row.bottom - 8 }, tm = { row.right - 56, row.top + 8, row.right - 10, row.top + 28 };
        texte(dc, fGras, th->texte, a, LIGNE, nom[0] ? nom : "Chat");
        char ap[TEXTE + 40] = "";
        if (cv[i].last >= 0) {
            const Msg *m = &msgs[cv[i].last]; char tmp[TEXTE];
            if (m->type == 3) snprintf(ap, sizeof(ap), "Fichier : %s", m->texte); else { sansEmoji(m->texte, tmp, sizeof(tmp)); snprintf(ap, sizeof(ap), "%s%s", (egal(m->de, moi)) ? "Vous : " : (nom[0] ? "" : "~ "), tmp); }
            texte(dc, fMini, th->gris, tm, LIGNE | DT_RIGHT, m->heure);
        } else snprintf(ap, sizeof(ap), "%s", nom[0] ? (en ? texteStatut(statutDe(nom), 1) : "Hors ligne") : "Discussion de groupe");
        texte(dc, fPetit, cv[i].nonlu ? th->texte : th->gris, b, LIGNE, ap);
        if (cv[i].nonlu > 0) {
            float bx = row.right - 24.0f, by = row.bottom - 20.0f; disqueDegrade(dc, bx, by, 11, RGB(255,150,190), RGB(236,100,150));
            char c[8]; snprintf(c, sizeof(c), "%d", cv[i].nonlu > 99 ? 99 : cv[i].nonlu); RECT q = { (int)bx - 12, (int)by - 10, (int)bx + 12, (int)by + 10 }; texte(dc, fMini, BLANC, q, CENTRE, c);
        } else if (cv[i].fav) etoile(dc, row.right - 24.0f, row.bottom - 20.0f, 8, RGB(255,208,70), RGB(240,160,40));
        zone(row, Z_CONV, 0, nom);
    }
    RestoreDC(dc, sv);
    if (!n) texte(dc, fPetit, th->gris, zl, CENTRE, "Aucune discussion");
}

static int hauteurMsg(HDC dc, const Msg *m, int maxW, int *bw, int *bh) {
    if (m->type == 2) { *bw = *bh = 0; return 40; }
    int mine = egal(m->de, moi), nom = (!mine && !cible[0]) ? 20 : 0, rea = 0;
    for (int k = 0; k < 5; k++) if (m->rea[k]) rea = 28;
    if (m->type == 3) { Fich *f = &fich[m->f]; *bw = 310; *bh = 78 + ((f->etat == 2 && typeFichier(f->nom) == 1) ? 160 : 0) + (f->etat == 1 ? 14 : 0); }
    else { int lw = 0, h = rich(dc, fNormal, 0, 0, 0, maxW - 30, 26, m->texte, 0, &lw); *bw = max(lw + 30, 70); *bh = h + 16; }
    return nom + *bh + rea + 24;
}
static void dessinFichierCarte(HDC dc, RECT b, const Msg *m, int mine) {
    const Theme *th = &themes[theme]; Fich *f = &fich[m->f];
    COLORREF tc = mine ? SURACC : th->texte, gc = mine ? (th->sombre ? RGB(90,70,10) : RGB(244,238,255)) : th->gris;
    int y = b.top + 10, ty = typeFichier(f->nom);
    if (f->etat == 2 && ty == 1) { tuileFichier(dc, rc(b.left + 10, y, b.right - 10, y + 150), f); zone(rc(b.left + 10, y, b.right - 10, y + 150), Z_OUVRIR, (int)(f - fich), NULL); y += 158; }
    RECT tile = rc(b.left + 10, y, b.left + 62, y + 52);
    if (!(f->etat == 2 && ty == 1)) tuileFichier(dc, tile, f); else { rondRect(dc, tile, 12, mix(couleurType(1), BLANC, 0.4f), couleurType(1)); glyphe(dc, 15, (tile.left + tile.right) / 2.0f, (tile.top + tile.bottom) / 2.0f, 20, BLANC); }
    RECT nr = { b.left + 72, y, b.right - 12, y + 24 }, sr = { b.left + 72, y + 26, b.right - 12, y + 46 };
    texte(dc, fGras, tc, nr, LIGNE, f->nom);
    char tl[24], st[64]; formatTaille(f->taille, tl, sizeof(tl));
    if (f->etat == 1) snprintf(st, sizeof(st), "%s - %d%%", tl, dlTotal > 0 ? (int)(dlRecu * 100 / dlTotal) : 0); else snprintf(st, sizeof(st), "%s%s", tl, f->etat == 2 ? " - disponible" : "");
    texte(dc, fPetit, gc, sr, LIGNE, st);
    if (f->etat == 1) { RECT pb = rc(b.left + 72, y + 50, b.right - 14, y + 58); rectAlpha(dc, pb, 4, BLANC, 120); int w = (int)((pb.right - pb.left) * borne(dlTotal > 0 ? (float)dlRecu / dlTotal : 0)); if (w > 8) pilule(dc, rc(pb.left, pb.top, pb.left + w, pb.bottom), th->a1, RGB(255,160,200)); }
    else {
        RECT bt = rc(b.right - 118, y + 20, b.right - 12, y + 46);
        if (!mine || f->etat != 2) {
            const char *lab = f->etat == 2 ? "Ouvrir" : "Telecharger"; bt = rc(b.right - (f->etat == 2 ? 84 : 118), y + 20, b.right - 12, y + 46);
            if (survol(bt)) halo(dc, bt, 13, th->a1);
            if (mine) { rectAlpha(dc, bt, 13, BLANC, 70); bordure(dc, bt, 13, BLANC, 220); } else pilule(dc, bt, th->a1, th->a2);
            texte(dc, fMini, SURACC, bt, CENTRE, lab); zone(bt, Z_FICH, (int)(f - fich), NULL);
        } else { bt = rc(b.right - 84, y + 20, b.right - 12, y + 46); rectAlpha(dc, bt, 13, BLANC, 70); bordure(dc, bt, 13, BLANC, 220); texte(dc, fMini, BLANC, bt, CENTRE, "Ouvrir"); zone(bt, Z_FICH, (int)(f - fich), NULL); }
    }
}
static void dessinMessages(HDC dc) {
    const Theme *th = &themes[theme];
    int idx[160], hs[160], n = 0, total = 0, areaH = rMsg.bottom - rMsg.top, maxW = (int)((rMsg.right - rMsg.left - 50) * 0.7f);
    for (int i = max(0, nmsg - 500); i < nmsg; i++) if (visible(&msgs[i])) { if (n == 160) { memmove(idx, idx + 1, sizeof(int) * 159); n--; } idx[n++] = i; }
    for (int i = 0; i < n; i++) { int bw, bh; hs[i] = hauteurMsg(dc, &msgs[idx[i]], maxW, &bw, &bh); total += hs[i]; }
    int maxDef = max(0, total - areaH); if (defil > maxDef) defil = maxDef; if (defil < 0) defil = 0;
    float ac = douce((t - tConv) / 0.45f);
    int s = SaveDC(dc); IntersectClipRect(dc, rMsg.left, rMsg.top, rMsg.right, rMsg.bottom);
    int y = rMsg.bottom - 36 + defil + (int)((1 - ac) * 26); 
    for (int i = n - 1; i >= 0; i--) {
        y -= hs[i]; if (y + hs[i] < rMsg.top - 10) break; if (y > rMsg.bottom) continue;
        const Msg *m = &msgs[idx[i]]; int bw, bh; hauteurMsg(dc, m, maxW, &bw, &bh);
        float age = t - m->t0; int mine = egal(m->de, moi);
        int dx = (int)((1.0f - rebond(age / 0.5f)) * (m->type == 2 ? 0 : (mine ? 90 : -90))), dy = (int)((1.0f - douce(age / 0.4f)) * 18);
        if (m->type == 2) {
            SelectObject(dc, fPetit); SIZE sz; GetTextExtentPoint32A(dc, m->texte, (int)strlen(m->texte), &sz);
            int w = min(sz.cx + 30, rMsg.right - rMsg.left - 20), cx = (rMsg.left + rMsg.right) / 2;
            RECT p = { cx - w / 2, y + 6 + dy, cx + w / 2, y + 32 + dy };
            carte(dc, p, 13); texte(dc, fPetit, th->gris, p, CENTRE | DT_END_ELLIPSIS, m->texte);
            continue;
        }
        int yy = y + dy, x = (mine ? rMsg.right - 52 - bw : rMsg.left + 52) + dx;
        if (!mine && !cible[0]) { RECT rn = { x + 8, yy, x + 220, yy + 20 }; texte(dc, fMini, th->a2, rn, LIGNE, m->de); yy += 20; }
        RECT b = { x, yy, x + bw, yy + bh };
        if (!mine) avatarDe_(dc, rMsg.left + 26.0f + dx, yy + 18.0f, 16, m->de, 0);
        else avatarDe_(dc, rMsg.right - 26.0f + dx, yy + 18.0f, 16, moi, 0);
        if (mine) { ombre(dc, b, 20, 16); rondRect(dc, b, 20, th->a1, th->a2); }
        else { ombre(dc, b, 20, 12); rectAlpha(dc, b, 20, m->type == 1 ? th->prive : th->recu, 232); bordure(dc, b, 20, BLANC, 230); }
        zone(b, Z_MSG, idx[i], NULL);
        if (m->type == 3) dessinFichierCarte(dc, b, m, mine);
        else rich(dc, fNormal, mine ? SURACC : th->texte, b.left + 15, b.top + 8, bw - 30, 26, m->texte, 1, NULL);
        if (m->id == selMsg) { bordure(dc, gonfle(b, 2), 22, th->a1, 255); }
        int ry = b.bottom + 3, rx = mine ? b.right : b.left;
        (void)rx;
        RECT hr = { b.left + 6, ry + 1, b.right - 6, ry + 17 };
        texte(dc, fMini, th->gris, hr, (mine ? DT_RIGHT : DT_LEFT) | DT_SINGLELINE, m->heure);
    }
    RestoreDC(dc, s);
    if (!n) { RECT q = rMsg; texte(dc, fNormal, th->gris, q, CENTRE, cible[0] ? "Aucun message prive. Ecrivez le premier !" : "Aucun message pour le moment."); }
}
static int quiEcrit(char *out) {
    int n = 0; out[0] = '\0';
    for (int i = 0; i < 8; i++) {
        Frappe *f = &frappes[i]; if (!f->nom[0] || t - f->t > 2.5f) continue;
        if ((!cible[0] && !f->dest[0]) || (cible[0] && egal(f->nom, cible) && egal(f->dest, moi))) { if (n) strcat(out, ", "); strncat(out, f->nom, 20); n++; }
    }
    return n;
}
static void dessinChat(HDC dc) {
    const Theme *th = &themes[theme];
    verre(dc, rChat, 32, 118, V_OMBRE | V_BORD | V_BRILLE);
    /* entete */
    float ay = rEntete.top + 40.0f;
    if (cible[0]) avatarDe_(dc, rEntete.left + 46.0f, ay, 26, cible, 1); else avatarGroupe(dc, rEntete.left + 48.0f, ay, 30);
    RECT h1 = { rEntete.left + 90, rEntete.top + 16, rEntete.right - 130, rEntete.top + 44 }, h2 = { h1.left, h1.bottom, h1.right, h1.bottom + 20 };
    char qui[96], etat[128];
    if (quiEcrit(qui)) snprintf(etat, sizeof(etat), "%s ecrit%.*s", qui, (int)(t * 3) % 4, "...");
    else if (cible[0]) snprintf(etat, sizeof(etat), "%s - %s", texteStatut(statutDe(cible), enLigne(cible)), chercher(cible) ? chercher(cible)->appareil : "");
    else snprintf(etat, sizeof(etat), "%d membres en ligne", nusers);
    texte(dc, fTitre, th->texte, h1, LIGNE, cible[0] ? cible : "Chat"); texte(dc, fPetit, quiEcrit(qui) ? th->a2 : th->gris, h2, LIGNE, etat);
    float bx = rEntete.right - 36.0f;
    if (W >= 1180) { boutonRond(dc, bx, ay, 17, 11, optInfo ? th->a1 : mix(th->a1, BLANC, 0.4f), optInfo ? th->a2 : th->a1, Z_INFO, 0, NULL); bx -= 44; }
    if (cible[0]) boutonRond(dc, bx, ay, 17, 4, estFav(cible) ? RGB(255,214,90) : RGB(214,208,226), estFav(cible) ? RGB(248,178,58) : RGB(190,184,206), Z_FAV, 0, cible);
    ligneDroite(dc, rChat.left + 18, rEntete.bottom, rChat.right - 18, rEntete.bottom, ligneCol(), 1);
    dessinMessages(dc);
    if (quiEcrit(qui)) {                                    /* bulle "en train d'ecrire" */
        RECT p = rc(rMsg.left + 52, rMsg.bottom - 34, rMsg.left + 118, rMsg.bottom - 6); rectAlpha(dc, p, 14, BLANC, 220); bordure(dc, p, 14, BLANC, 230);
        for (int i = 0; i < 3; i++) disque(dc, p.left + 18.0f + i * 15, (p.top + p.bottom) / 2.0f - 3 * sinf(t * 7 - i), 3.5f, th->a2, th->a2);
    }
    if (upActif) {                                          /* progression d'un envoi */
        RECT p = rc(rChat.left + 20, rSaisie.top - 46, rChat.right - 20, rSaisie.top - 12); rectAlpha(dc, p, 16, BLANC, 235); bordure(dc, p, 16, th->a1, 255);
        char q[120]; snprintf(q, sizeof(q), "Envoi de %s : %d%%", upNom, upTotal > 0 ? (int)(upEnvoye * 100 / upTotal) : 0);
        RECT tr = { p.left + 16, p.top, p.right - 16, p.top + 22 }; texte(dc, fMini, th->texte, tr, LIGNE, q);
        RECT pb = rc(p.left + 16, p.bottom - 10, p.right - 16, p.bottom - 5); rectAlpha(dc, pb, 3, th->fond[1], 160);
        int w = (int)((pb.right - pb.left) * borne(upTotal > 0 ? (float)upEnvoye / upTotal : 0)); if (w > 6) pilule(dc, rc(pb.left, pb.top, pb.left + w, pb.bottom), th->a1, th->a2);
    }
    /* barre de saisie */
    if (!focusRech) halo(dc, rSaisie, 28, th->a1);
    rectAlpha(dc, rSaisie, 28, BLANC, 215); bordure(dc, rSaisie, 28, BLANC, 240);
    zone(rSaisie, Z_SAISIE, 0, NULL);
    boutonRond(dc, (rAttach.left + rAttach.right) / 2.0f, (rAttach.top + rAttach.bottom) / 2.0f, 18, 9, icCol[3][0], icCol[3][1], Z_ATTACH, 0, NULL);
    RECT sr = { rAttach.right + 12, rSaisie.top, rEnvoi.left - 10, rSaisie.bottom };
    if (!nsaisie) texte(dc, fNormal, th->gris, sr, LIGNE, cible[0] ? "Ecrire un message prive..." : "Ecrire un message...");
    else {
        int lw = 0; rich(dc, fNormal, th->texte, 0, 0, 100000, 26, saisie, 0, &lw);
        int off = lw + 8 > sr.right - sr.left ? (sr.right - sr.left) - lw - 8 : 0;
        int sv = SaveDC(dc); IntersectClipRect(dc, sr.left, sr.top, sr.right, sr.bottom);
        rich(dc, fNormal, th->texte, sr.left + off, (sr.top + sr.bottom) / 2 - 13, 100000, 26, saisie, 1, NULL);
        if (!focusRech && ((int)(t * 2) & 1)) ligneDroite(dc, sr.left + off + lw + 3, (sr.top + sr.bottom) / 2 - 11, sr.left + off + lw + 3, (sr.top + sr.bottom) / 2 + 11, th->texte, 2);
        RestoreDC(dc, sv);
    }
    { float ex = (rEnvoi.left + rEnvoi.right) / 2.0f, ey = (rEnvoi.top + rEnvoi.bottom) / 2.0f, r = 21;
      if (nsaisie) cercleAlpha(dc, ex, ey, r + 6 + 3 * sinf(t * 4), th->a1, 60);
      if (survol(rEnvoi)) { cercleAlpha(dc, ex, ey, r + 8, th->a1, 70); r += 2; }
      disqueDegrade(dc, ex, ey, r, th->a1, th->a2); glyphe(dc, 8, ex, ey, 18, SURACC); zone(rEnvoi, Z_ENVOI, 0, NULL); }
}

/* ---- panneau d'informations a droite ---- */
static int listeFichiers(int *out, int max) {
    int n = 0;
    for (int i = nmsg - 1; i >= 0 && n < max; i--) if (msgs[i].type == 3 && visible(&msgs[i]) && msgs[i].f >= 0) out[n++] = msgs[i].f;
    return n;
}
static void galerie(HDC dc, RECT z, int *fl, int nf) {
    const Theme *th = &themes[theme];
    int cols = 3, tw = (z.right - z.left - 20) / cols, rows = (nf + cols - 1) / cols, rh = tw + 22;
    int maxDef = max(0, rows * rh - (z.bottom - z.top)); if (defilGal > maxDef) defilGal = maxDef; if (defilGal < 0) defilGal = 0;
    int sv = SaveDC(dc); IntersectClipRect(dc, z.left, z.top, z.right, z.bottom);
    for (int i = 0; i < nf; i++) {
        int cx = i % cols, cy = i / cols; Fich *f = &fich[fl[i]];
        RECT r = rc(z.left + cx * (tw + 10), z.top + cy * rh - defilGal, z.left + cx * (tw + 10) + tw, z.top + cy * rh - defilGal + tw);
        if (r.bottom < z.top || r.top > z.bottom) continue;
        if (survol(r)) halo(dc, r, 14, th->a1);
        tuileFichier(dc, r, f);
        RECT nr = { r.left, r.bottom + 2, r.right, r.bottom + 20 }; texte(dc, fMini, th->gris, nr, CENTRE | DT_END_ELLIPSIS, f->nom);
        zone(r, f->etat == 2 ? Z_OUVRIR : Z_FICH, fl[i], NULL);
    }
    RestoreDC(dc, sv);
    if (!nf) texte(dc, fPetit, th->gris, z, CENTRE, "Aucun fichier partage");
}
static void dessinInfo(HDC dc) {
    if (!infoVisible) return;
    const Theme *th = &themes[theme];
    verre(dc, rInfo, 32, 118, V_OMBRE | V_BORD | V_BRILLE);
    float cx = (rInfo.left + rInfo.right) / 2.0f; float ay = rInfo.top + 78.0f;
    cercleAlpha(dc, cx, ay, 62 + 4 * sinf(t * 1.6f), th->a1, 34); cercleAlpha(dc, cx, ay, 52, th->orbe[1][0], 60);
    if (cible[0]) avatarDe_(dc, cx, ay, 42, cible, 1); else avatarGroupe(dc, cx, ay, 50);
    RECT n1 = { rInfo.left + 14, (int)ay + 56, rInfo.right - 14, (int)ay + 86 }; texte(dc, fTitre, th->texte, n1, CENTRE | DT_END_ELLIPSIS, cible[0] ? cible : "Chat");
    int y = (int)ay + 92;
    if (cible[0]) {
        Pers *p = chercher(cible);
        pastilleStatut(dc, rc((int)cx - 52, y, (int)cx + 52, y + 24), statutDe(cible), enLigne(cible)); y += 32;
        if (p) { char b[80]; snprintf(b, sizeof(b), "%s", p->appareil); RECT r = { rInfo.left + 14, y, rInfo.right - 14, y + 18 }; texte(dc, fPetit, th->gris, r, CENTRE | DT_END_ELLIPSIS, b); y += 18; snprintf(b, sizeof(b), "%s", p->ip); r = rc(rInfo.left + 14, y, rInfo.right - 14, y + 18); texte(dc, fMini, th->gris, r, CENTRE, b); y += 22; }
        boutonRond(dc, cx - 34, y + 20.0f, 19, 4, estFav(cible) ? RGB(255,214,90) : RGB(214,208,226), estFav(cible) ? RGB(248,178,58) : RGB(190,184,206), Z_FAV, 0, cible);
        boutonRond(dc, cx + 34, y + 20.0f, 19, 9, icCol[3][0], icCol[3][1], Z_ATTACH, 0, NULL); y += 52;
    } else {
        char b[48]; snprintf(b, sizeof(b), "%d membre(s) en ligne", nusers); RECT r = { rInfo.left + 14, y, rInfo.right - 14, y + 20 }; texte(dc, fPetit, th->gris, r, CENTRE, b); y += 28;
        RECT mt = { rInfo.left + 20, y, rInfo.right - 20, y + 22 }; texte(dc, fGras, th->texte, mt, LIGNE, "Membres"); y += 26;
        int k = 0, maxm = max(1, (rInfo.bottom - y - 190) / 40);
        for (int i = 0; i < nppl && k < maxm; i++) if (ppl[i].en) {
            RECT r2 = rc(rInfo.left + 14, y + k * 40, rInfo.right - 14, y + k * 40 + 38); Pers *p = &ppl[i];
            if (survol(r2) && !egal(p->nom, moi)) rectAlpha(dc, r2, 16, BLANC, 110);
            avatar(dc, r2.left + 20.0f, (r2.top + r2.bottom) / 2.0f, 15, p->nom, p->avatar, p->statut, 1, 1);
            RECT a = { r2.left + 44, r2.top, r2.right - 4, r2.bottom }; char q[64]; snprintf(q, sizeof(q), "%s%s", p->nom, egal(p->nom, moi) ? " (vous)" : ""); texte(dc, fPetit, th->texte, a, LIGNE, q);
            if (!egal(p->nom, moi)) zone(r2, Z_ECRIRE, 0, p->nom);
            k++;
        }
        y += k * 40 + 6;
    }
    int fl[MAXF], nf = listeFichiers(fl, MAXF);
    char b[48]; snprintf(b, sizeof(b), "Fichiers partages (%d)", nf);
    RECT ft = { rInfo.left + 20, y, rInfo.right - 20, y + 22 }; texte(dc, fGras, th->texte, ft, LIGNE, b);
    galerie(dc, rc(rInfo.left + 14, y + 30, rInfo.right - 14, rInfo.bottom - 16), fl, nf);
}

/* ================= Contacts / Favoris ================= */
static void dessinGrille(HDC dc, const char *titre, int seulementFav) {
    const Theme *th = &themes[theme];
    verre(dc, rContenu, 32, 105, V_OMBRE | V_BORD | V_BRILLE);
    int L = rContenu.left + 22, R = rContenu.right - 22, top = rContenu.top + 18;
    RECT h1 = { L, top, R - 330, top + 40 }; texte(dc, fGrand, th->texte, h1, LIGNE, titre);
    barreRecherche(dc, rc(R - 300, top + 2, R, top + 44));
    int idx[MAXU], n = 0;
    for (int pass = 0; pass < 2; pass++) for (int i = 0; i < nppl; i++) {
        Pers *p = &ppl[i]; if (egal(p->nom, moi) || p->en != (pass == 0)) continue;
        if (!contient(p->nom, recherche) || (seulementFav && !estFav(p->nom))) continue;
        idx[n++] = i;
    }
    RECT zg = rc(L, top + 62, R, rContenu.bottom - 16);
    if (!n) {
        RECT m = zg; float cx = (zg.left + zg.right) / 2.0f, cy = (zg.top + zg.bottom) / 2.0f - 30;
        etoile(dc, cx, cy, 34 + 3 * sinf(t * 2), RGB(255,214,100), RGB(248,178,58));
        m.top = (int)cy + 50; texte(dc, fNormal, th->gris, m, DT_CENTER | DT_TOP | DT_SINGLELINE, seulementFav ? "Aucun favori. Cliquez sur l'etoile d'un contact pour l'ajouter." : "Aucun contact pour le moment.");
        return;
    }
    int gw = zg.right - zg.left, cols = max(1, (gw + 14) / (232 + 14)), cw = (gw - (cols - 1) * 14) / cols, ch = 184;
    int rows = (n + cols - 1) / cols, maxDef = max(0, rows * (ch + 14) - (zg.bottom - zg.top)); if (defilGrille > maxDef) defilGrille = maxDef; if (defilGrille < 0) defilGrille = 0;
    int sv = SaveDC(dc); IntersectClipRect(dc, zg.left, zg.top - 6, zg.right, zg.bottom);
    for (int k = 0; k < n; k++) {
        Pers *p = &ppl[idx[k]]; int cx = k % cols, cy = k / cols;
        RECT c = rc(zg.left + cx * (cw + 14), zg.top + cy * (ch + 14) - defilGrille, zg.left + cx * (cw + 14) + cw, zg.top + cy * (ch + 14) - defilGrille + ch);
        if (c.bottom < zg.top - 6 || c.top > zg.bottom) continue;
        float e = douce((t - tVue - k * 0.05f) / 0.45f); OffsetRect(&c, 0, (int)((1 - e) * 30));
        int surv = survol(c); if (surv) c = decale(c, 0, -3);
        verre(dc, c, 24, surv ? 150 : 120, (surv ? V_OMBRE : 0) | V_BORD | V_BRILLE);
        float ax = (c.left + c.right) / 2.0f, ay = c.top + 52.0f;
        if (p->en) cercleAlpha(dc, ax, ay, 44 + 3 * sinf(t * 2 + k), avCol[hashNom(p->nom) % 8][0], 50);
        avatar(dc, ax, ay, 33, p->nom, p->avatar, p->statut, p->en, 1);
        RECT a = { c.left + 10, c.top + 92, c.right - 10, c.top + 114 }, b = { c.left + 10, c.top + 114, c.right - 10, c.top + 130 };
        texte(dc, fGras, th->texte, a, CENTRE | DT_END_ELLIPSIS, p->nom); texte(dc, fMini, th->gris, b, CENTRE | DT_END_ELLIPSIS, p->appareil[0] ? p->appareil : "Hors ligne");
        pastilleStatut(dc, rc((int)ax - 48, c.top + 134, (int)ax + 48, c.top + 156), p->statut, p->en);
        RECT bt = rc(c.left + 16, c.bottom - 40 + 12, c.right - 60, c.bottom - 12); bt.top = c.bottom - 38; bt.bottom = c.bottom - 12;
        if (survol(bt)) halo(dc, bt, 13, th->a1);
        pilule(dc, bt, th->a1, th->a2); texte(dc, fMini, SURACC, bt, CENTRE, "Message"); zone(bt, Z_ECRIRE, 0, p->nom);
        int fv = estFav(p->nom); float sx = c.right - 32.0f, sy = (bt.top + bt.bottom) / 2.0f;
        RECT sz = rc((int)sx - 16, (int)sy - 16, (int)sx + 16, (int)sy + 16); if (survol(sz)) cercleAlpha(dc, sx, sy, 17, RGB(255,214,90), 80);
        etoile(dc, sx, sy + 1, 11, fv ? RGB(255,208,70) : RGB(230,226,238), fv ? RGB(240,160,40) : RGB(200,194,214)); zone(sz, Z_FAV, 0, p->nom);
    }
    RestoreDC(dc, sv);
}

/* ================= Groupes ================= */
static void dessinGroupes(HDC dc) {
    const Theme *th = &themes[theme];
    verre(dc, rContenu, 32, 105, V_OMBRE | V_BORD | V_BRILLE);
    int L = rContenu.left + 22, R = rContenu.right - 22, top = rContenu.top + 18, g = 14;
    RECT h1 = { L, top, R, top + 40 }; texte(dc, fGrand, th->texte, h1, LIGNE, "Groupes");
    int cw = (R - L - g) * 44 / 100;
    RECT cg = rc(L, top + 62, L + cw, rContenu.bottom - 22), cm = rc(L + cw + g, top + 62, R, top + 62 + (rContenu.bottom - 22 - top - 62) * 48 / 100);
    RECT cf = rc(cm.left, cm.bottom + g, R, rContenu.bottom - 22);
    carte(dc, cg, 28);
    float cx = (cg.left + cg.right) / 2.0f, cy = cg.top + 110.0f;
    cercleAlpha(dc, cx, cy, 92 + 5 * sinf(t * 1.5f), th->a1, 34); cercleAlpha(dc, cx, cy, 74, th->orbe[0][0], 60);
    avatarGroupe(dc, cx, cy, 64);
    RECT n1 = { cg.left + 10, (int)cy + 80, cg.right - 10, (int)cy + 116 }; texte(dc, fGrand, th->texte, n1, CENTRE, "Chat");
    RECT n2 = { cg.left + 20, (int)cy + 116, cg.right - 20, (int)cy + 160 }; texte(dc, fPetit, th->gris, n2, DT_CENTER | DT_WORDBREAK, "Salon de discussion ouvert a tous les appareils du reseau.");
    int sy = (int)cy + 170; const char *lab[3] = { "Membres", "Messages", "Fichiers" }; int val[3] = { nusers, totG, 0 };
    for (int i = 0; i < nmsg; i++) if (msgs[i].type == 3 && !msgs[i].a[0]) val[2]++;
    for (int i = 0; i < 3; i++) {
        RECT c = rc(cg.left + 16 + i * ((cg.right - cg.left - 32) / 3), sy, cg.left + 16 + (i + 1) * ((cg.right - cg.left - 32) / 3), sy + 62);
        char q[16]; snprintf(q, sizeof(q), "%d", val[i]); RECT a = { c.left, c.top, c.right, c.top + 34 }, b = { c.left, c.top + 34, c.right, c.bottom };
        texte(dc, fTitre, th->texte, a, CENTRE, q); texte(dc, fMini, th->gris, b, CENTRE, lab[i]);
    }
    RECT bt = rc(cg.left + 40, cg.bottom - 70, cg.right - 40, cg.bottom - 22); if (bt.top < sy + 80) bt.top = sy + 80;
    bouton(dc, bt, "Ouvrir la discussion", Z_CONV, 0, "");
    if (nonLuGroupe > 0) { char q[32]; snprintf(q, sizeof(q), "%d non lu(s)", nonLuGroupe); RECT r = { bt.left, bt.top - 22, bt.right, bt.top - 2 }; texte(dc, fMini, th->a2, r, CENTRE, q); }
    carte(dc, cm, 28); titreCarte(dc, cm, "Membres");
    int k = 0, maxm = (cm.bottom - cm.top - 54) / 42;
    for (int i = 0; i < nppl && k < maxm; i++) if (ppl[i].en) {
        Pers *p = &ppl[i]; RECT r = rc(cm.left + 12, cm.top + 46 + k * 42, cm.right - 12, cm.top + 46 + k * 42 + 40);
        if (survol(r) && !egal(p->nom, moi)) rectAlpha(dc, r, 16, BLANC, 110);
        avatar(dc, r.left + 22.0f, (r.top + r.bottom) / 2.0f, 16, p->nom, p->avatar, p->statut, 1, 1);
        RECT a = { r.left + 48, r.top, r.right - 130, r.bottom }, b = { r.right - 120, r.top, r.right - 8, r.bottom };
        char q[64]; snprintf(q, sizeof(q), "%s%s", p->nom, egal(p->nom, moi) ? " (vous)" : ""); texte(dc, fPetit, th->texte, a, LIGNE, q); texte(dc, fMini, th->gris, b, LIGNE | DT_RIGHT, texteStatut(p->statut, 1));
        if (!egal(p->nom, moi)) zone(r, Z_ECRIRE, 0, p->nom);
        k++;
    }
    carte(dc, cf, 28); titreCarte(dc, cf, "Fichiers du groupe");
    int fl[MAXF], nf = 0; for (int i = nmsg - 1; i >= 0 && nf < MAXF; i--) if (msgs[i].type == 3 && !msgs[i].a[0] && msgs[i].f >= 0) fl[nf++] = msgs[i].f;
    galerie(dc, rc(cf.left + 14, cf.top + 44, cf.right - 14, cf.bottom - 12), fl, nf);
}

/* ================= Reglages ================= */
static void interrupteur(HDC dc, RECT r, int i, int val, const char *label, const char *sous) {
    const Theme *th = &themes[theme];
    sw[i] += ((float)val - sw[i]) * 0.3f;
    RECT a = { r.left + 4, r.top + 4, r.right - 70, r.top + 26 }, b = { r.left + 4, r.top + 26, r.right - 70, r.bottom - 2 };
    texte(dc, fGras, th->texte, a, LIGNE, label); texte(dc, fMini, th->gris, b, LIGNE, sous);
    RECT tr = rc(r.right - 62, (r.top + r.bottom) / 2 - 14, r.right - 8, (r.top + r.bottom) / 2 + 14);
    rectAlpha(dc, tr, 14, mix(RGB(206,200,222), th->a1, sw[i]), 255);
    disque(dc, tr.left + 14 + sw[i] * 26.0f, (tr.top + tr.bottom) / 2.0f, 11, BLANC, mix(RGB(200,194,214), th->a2, sw[i]));
    zone(rc(r.left, r.top, r.right, r.bottom), Z_OPT, i, NULL);
}
static void dessinReglages(HDC dc) {
    const Theme *th = &themes[theme];
    verre(dc, rContenu, 32, 105, V_OMBRE | V_BORD | V_BRILLE);
    int L = rContenu.left + 22, R = rContenu.right - 22, top = rContenu.top + 18, g = 14;
    RECT h1 = { L, top, R, top + 40 }; texte(dc, fGrand, th->texte, h1, LIGNE, "Reglages");
    int lw = 420; if (R - L - lw - g < 380) lw = (R - L - g) / 2;
    RECT cp = rc(L, top + 62, L + lw, top + 62 + 150);
    carte(dc, cp, 28);
    float ax = cp.left + 60.0f, ay = cp.top + 64.0f;
    cercleAlpha(dc, ax, ay, 52 + 3 * sinf(t * 2), th->a1, 40); avatar(dc, ax, ay, 40, moi, monAvatar, monStatut, 1, 1);
    RECT n1 = { cp.left + 116, cp.top + 30, cp.right - 16, cp.top + 64 }, n2 = { n1.left, n1.bottom, n1.right, n1.bottom + 20 };
    texte(dc, fTitre, th->texte, n1, LIGNE, moi); texte(dc, fPetit, th->gris, n2, LIGNE, appareil);
    const char *st[3] = { "En ligne", "Occupe", "Absent" };
    for (int i = 0; i < 3; i++) {
        RECT r = rc(cp.left + 116 + i * 94, cp.top + 92, cp.left + 116 + i * 94 + 88, cp.top + 118); COLORREF c = couleurStatut(i, 1);
        rectAlpha(dc, r, 13, i == monStatut ? c : BLANC, i == monStatut ? 70 : (survol(r) ? 170 : 110)); bordure(dc, r, 13, i == monStatut ? c : BLANC, 230);
        lueur(dc, r.left + 13.0f, (r.top + r.bottom) / 2.0f, 3.2f, c, (float)i); RECT tr = { r.left + 22, r.top, r.right - 4, r.bottom }; texte(dc, fMini, th->texte, tr, CENTRE, st[i]);
        zone(r, Z_STATUT, i, NULL);
    }
    RECT co = rc(L, cp.bottom + g, L + lw, rContenu.bottom - 22); carte(dc, co, 28); titreCarte(dc, co, "Options");
    interrupteur(dc, rc(co.left + 18, co.top + 46, co.right - 18, co.top + 96), 0, optSon, "Sons de notification", "Un bip a chaque message recu");
    interrupteur(dc, rc(co.left + 18, co.top + 100, co.right - 18, co.top + 150), 1, optEco, "Mode eco", "Moins d'effets si l'ordinateur est lent");
    interrupteur(dc, rc(co.left + 18, co.top + 154, co.right - 18, co.top + 204), 2, optInfo, "Panneau d'informations", "Fichiers et profil a droite du chat");
    RECT ct = rc(L + lw + g, top + 48, R, top + 48);
    RECT ca = rc(L + lw + g, ct.bottom + g, R, rContenu.bottom - 22); carte(dc, ca, 28); titreCarte(dc, ca, "A propos");
    char b1[96], b2[96];
    snprintf(b1, sizeof(b1), "Serveur : %s : %d", ipSaisie, PORT); snprintf(b2, sizeof(b2), "Appareil : %s", appareil);
    RECT t1 = { ca.left + 18, ca.top + 44, ca.right - 18, ca.top + 66 }, t2 = { ca.left + 18, ca.top + 68, ca.right - 18, ca.top + 90 }, t3 = { ca.left + 18, ca.top + 92, ca.right - 18, ca.top + 114 };
    texte(dc, fPetit, th->gris, t1, LIGNE, b1); texte(dc, fPetit, th->gris, t2, LIGNE, b2); texte(dc, fPetit, th->gris, t3, LIGNE, "Chat client/serveur en C (Win32, GDI, Winsock)");
}

/* ================= Notifications ================= */
static void dessinToasts(HDC dc) {
    const Theme *th = &themes[theme]; int idx = 0;
    for (int i = 0; i < 5; i++) {
        Toast *k = &toasts[i]; if (!k->on) continue;
        float age = t - k->t0, vie = 4.0f;
        if (age > vie) { k->on = 0; continue; }
        float in = rebond(age / 0.45f), out = douce((vie - age) / 0.4f), e = in < out ? in : out;
        int w = 330, x = W - 20 - w + (int)((1 - e) * (w + 40)), y = 18 + idx * 70; idx++;
        RECT r = { x, y, x + w, y + 60 };
        ombre(dc, r, 20, 34); rectAlpha(dc, r, 20, BLANC, 238); bordure(dc, r, 20, BLANC, 255);
        lueur(dc, r.left + 28.0f, (r.top + r.bottom) / 2.0f, 6, k->c, (float)i);
        RECT a = { r.left + 50, r.top + 8, r.right - 12, r.top + 30 }, b = { a.left, r.top + 30, a.right, r.bottom - 8 };
        texte(dc, fGras, th->texte, a, LIGNE, k->titre); texte(dc, fPetit, th->gris, b, LIGNE, k->texte);
        RECT bar = { r.left + 16, r.bottom - 5, r.left + 16 + (int)((w - 32) * borne((vie - age) / vie)), r.bottom - 3 };
        if (bar.right > bar.left) pilule(dc, bar, k->c, mix(k->c, BLANC, 0.4f));
    }
}

static void peindre(HDC dc) {
    nz = 0; calcLayout(); SetBkMode(dc, TRANSPARENT);
    decor(dc);
    if (ecran == LOGIN) dessinLogin(dc);
    else {
        dessinBarre(dc);
        switch (vue) {
        case V_ACCUEIL: dessinAccueil(dc); break;
        case V_DISC: dessinListe(dc); dessinChat(dc); dessinInfo(dc); break;
        case V_CONTACTS: dessinGrille(dc, "Contacts", 0); break;
        case V_GROUPES: dessinGroupes(dc); break;
        case V_FAVORIS: dessinGrille(dc, "Favoris", 1); break;
        default: dessinReglages(dc); break;
        }
        float e = douce((t - tVue) / 0.45f);
        if (e < 1) remplirAlpha(dc, rContenu.left - 4, 0, W - rContenu.left + 4, H, voile(), (int)((1 - e) * 150));
        dessinToasts(dc);
    }
    particules(dc); ondesDessin(dc);
    float o = douce((t - tOuv) / 1.0f);
    if (o < 1) remplirAlpha(dc, 0, 0, W, H, voile(), (int)((1 - o) * 255));
}

/* ================= Actions ================= */
static void choisir(const char *nom) { snprintf(cible, NOM, "%s", nom); defil = 0; tConv = t; selMsg = 0; defilGal = 0; marquerLu(nom); }
static void changerVue(int v) { vue = v; tVue = t; defil = 0; defilGrille = 0; selMsg = 0; pickerOuvert = 0; focusRech = 0; if (v == V_DISC) marquerLu(cible); }
static void changerTheme(int i) {
    theme = ((i % NTHEMES) + NTHEMES) % NTHEMES; sauverPrefs();
    if (ecran == APPLI) pousserToast("Theme change", themes[theme].nom, themes[theme].a1);
}
static void validerLogin(void) {
    if (attente) return;
    if (!nomSaisi[0]) { strcpy(erreur, "Entrez votre nom"); champ = 0; return; }
    monAvatar = 0;
    erreur[0] = '\0'; attente = 1;
    InvalidateRect(hwnd, NULL, FALSE); UpdateWindow(hwnd);
    if (!connecter()) attente = 0;
}
static void validerMessage(void) {
    if (!nsaisie) return;
    saisie[nsaisie] = '\0';
    if (!strcmp(saisie, "/quit")) { DestroyWindow(hwnd); return; }
    char tmp[TEXTE + 40]; snprintf(tmp, sizeof(tmp), "%s", saisie); tmp[TEXTE - 2] = '\0';
    if (!cible[0]) envoyer("M|%s", tmp);
    else if (enLigne(cible)) envoyer("P|%s|%s", cible, tmp);
    else { MessageBeep(MB_ICONEXCLAMATION); pousserToast("Hors ligne", cible, ROUGE_OFF); return; }
    nsaisie = 0; saisie[0] = '\0'; defil = 0; pickerOuvert = 0;
    lancerEclats((rEnvoi.left + rEnvoi.right) / 2.0f, (rEnvoi.top + rEnvoi.bottom) / 2.0f);
}
static void lancerEnvoi(const char *chemin) {
    if (upActif) { pousserToast("Envoi en cours", "Patientez avant un autre fichier", AMBRE); return; }
    if (cible[0] && !enLigne(cible)) { pousserToast("Hors ligne", cible, ROUGE_OFF); return; }
    FILE *f = fopen(chemin, "rb"); if (!f) { pousserToast("Erreur", "Impossible de lire le fichier", ROUGE_OFF); return; }
    fseek(f, 0, SEEK_END); long taille = ftell(f); fclose(f);
    if (taille <= 0) { pousserToast("Erreur", "Fichier vide ou illisible", ROUGE_OFF); return; }
    if (taille > MAXTAILLE) { pousserToast("Fichier trop gros", "12 Mo maximum", ROUGE_OFF); return; }
    UpArgs *a = (UpArgs *)calloc(1, sizeof(UpArgs));
    const char *base = strrchr(chemin, '\\'); if (!base) base = strrchr(chemin, '/'); base = base ? base + 1 : chemin;
    snprintf(a->chemin, MAX_PATH, "%s", chemin); snprintf(a->nom, sizeof(a->nom), "%s", base); snprintf(a->dest, NOM, "%s", cible); a->taille = taille;
    for (char *p = a->nom; *p; p++) if (*p == '|' || *p == ',' || *p == ';') *p = '_';
    snprintf(upNom, sizeof(upNom), "%s", a->nom); snprintf(upLocal, MAX_PATH, "%s", chemin);
    upActif = 1; upEnvoye = 0; upTotal = taille;
    CloseHandle(CreateThread(NULL, 0, threadEnvoiFichier, a, 0, NULL));
}
static void choisirFichier(void) {
    if (vue != V_DISC) return;
    char chemin[MAX_PATH] = ""; OPENFILENAMEA o; memset(&o, 0, sizeof(o));
    o.lStructSize = sizeof(o); o.hwndOwner = hwnd; o.lpstrFile = chemin; o.nMaxFile = MAX_PATH; o.lpstrTitle = "Envoyer un fichier (12 Mo maximum)";
    o.Flags = OFN_FILEMUSTEXIST | OFN_PATHMUSTEXIST | OFN_HIDEREADONLY | OFN_NOCHANGEDIR;
    if (GetOpenFileNameA(&o)) lancerEnvoi(chemin);
}
static void telecharger(Fich *f) {
    if (dlActif) { pousserToast("Telechargement", "Un fichier est deja en cours", AMBRE); return; }
    char chemin[MAX_PATH]; snprintf(chemin, MAX_PATH, "%s", f->nom);
    OPENFILENAMEA o; memset(&o, 0, sizeof(o));
    o.lStructSize = sizeof(o); o.hwndOwner = hwnd; o.lpstrFile = chemin; o.nMaxFile = MAX_PATH; o.lpstrTitle = "Enregistrer le fichier";
    o.Flags = OFN_OVERWRITEPROMPT | OFN_PATHMUSTEXIST | OFN_HIDEREADONLY | OFN_NOCHANGEDIR;
    if (!GetSaveFileNameA(&o)) return;
    snprintf(dlChemin, MAX_PATH, "%s", chemin); dlActif = 1; dlRecu = 0; dlTotal = f->taille; dlId = f->id; f->etat = 1;
    envoyer("D|%d", f->id);
}
static void ouvrirFichier(Fich *f) {
    static const char *danger[] = { "exe", "bat", "cmd", "com", "scr", "msi", "js", "vbs", "ps1", "lnk", "jar", "reg", NULL };
    const char *e = extension(f->nom); int dg = 0;
    for (int i = 0; danger[i]; i++) if (!_stricmp(e, danger[i])) dg = 1;
    if (dg) { char arg[MAX_PATH + 16]; snprintf(arg, sizeof(arg), "/select,\"%s\"", f->local); ShellExecuteA(hwnd, "open", "explorer.exe", arg, NULL, SW_SHOWNORMAL); }
    else ShellExecuteA(hwnd, "open", f->local, NULL, NULL, SW_SHOWNORMAL);
}
static void actionFichier(int i) {
    if (i < 0 || i >= nfich) return;
    if (fich[i].etat == 2) ouvrirFichier(&fich[i]); else if (fich[i].etat == 0) telecharger(&fich[i]);
}
static void coller(void);
static void saisirChar(char c) {
    if (ecran == LOGIN) {
        char *b = champ ? ipSaisie : nomSaisi; int mx_ = champ ? 39 : 20, n = (int)strlen(b);
        if (c == '\t') champ = !champ;
        else if (c == '\r') { if (champ == 0) champ = 1; else validerLogin(); }
        else if (c == '\b') { if (n) b[n - 1] = '\0'; }
        else if ((unsigned char)c >= 32 && c != '|' && c != ',' && c != ';' && n < mx_) { b[n] = c; b[n + 1] = '\0'; erreur[0] = '\0'; }
        return;
    }
    if (c == 27) { pickerOuvert = 0; selMsg = 0; focusRech = 0; return; }
    int cherche = focusRech;
    if (!cherche && (vue == V_CONTACTS || vue == V_FAVORIS) && (unsigned char)c >= 32) { focusRech = cherche = 1; }
    if (cherche) {
        int n = (int)strlen(recherche);
        if (c == '\r') focusRech = 0; else if (c == '\b') { if (n) recherche[n - 1] = '\0'; defilLst = 0; }
        else if ((unsigned char)c >= 32 && n < 20) { recherche[n] = c; recherche[n + 1] = '\0'; defilLst = 0; }
        return;
    }
    if (vue != V_DISC) return;
    if (c == '\r') validerMessage();
    else if (c == '\b') { if (nsaisie) { nsaisie--; if (nsaisie > 0 && saisie[nsaisie - 1] == '}') { int j = nsaisie - 1; while (j > 0 && saisie[j] != '{') j--; if (saisie[j] == '{' && saisie[j + 1] == 'e') nsaisie = j; } } }
    else if ((unsigned char)c >= 32 && nsaisie < 340) {
        saisie[nsaisie++] = c; saisie[nsaisie] = '\0';
        if (t - dernierTape > 1.5f) { dernierTape = t; envoyer("T|%s", cible); }
    }
}
static void coller(void) {
    if (!OpenClipboard(hwnd)) return;
    HANDLE h = GetClipboardData(CF_TEXT);
    if (h) { const char *s = (const char *)GlobalLock(h); if (s) { for (int i = 0; s[i] && i < 300; i++) if (s[i] != '\r' && s[i] != '\n' && s[i] != '\t') saisirChar(s[i]); GlobalUnlock(h); } }
    CloseClipboard();
}

static void clic(int x, int y) {
    ondes[ionde].x = (float)x; ondes[ionde].y = (float)y; ondes[ionde].t0 = t; ionde = (ionde + 1) % 6;
    Zone *z = zoneEn(x, y);
    if (pickerOuvert && (!z || (z->act != Z_EMOJI && z->act != Z_EMOBTN))) pickerOuvert = 0;
    if (selMsg && (!z || (z->act != Z_REACT && z->act != Z_MSG))) selMsg = 0;
    if (!z) { focusRech = 0; return; }
    if (z->act != Z_RECH) focusRech = 0;
    switch (z->act) {
    case Z_NAV: changerVue(z->arg); break;
    case Z_PROFIL: changerVue(V_REGLAGES); break;
    case Z_THEME: changerTheme(theme + 1); break;
    case Z_THEMESET: changerTheme(z->arg); break;
    case Z_LOGOUT: envoyer("Q"); deconnecter(""); break;
    case Z_CONV: choisir(z->s); changerVue(V_DISC); break;
    case Z_ECRIRE: choisir(z->s); changerVue(V_DISC); break;
    case Z_ENVOI: validerMessage(); break;
    case Z_ATTACH: choisirFichier(); break;
    case Z_EMOBTN: pickerOuvert = !pickerOuvert; break;
    case Z_EMOJI: if (nsaisie < 330) { nsaisie += snprintf(saisie + nsaisie, 12, "{e%d}", z->arg); } break;
    case Z_MSG: { Msg *m = &msgs[z->arg]; selMsg = (selMsg == m->id) ? 0 : m->id; break; }
    case Z_REACT: {
        Msg *m = chercherMsg(selMsg);
        if (m) { const char *dest = m->type == 0 || (m->type == 3 && !m->a[0]) ? "" : (egal(m->de, moi) ? m->a : m->de); envoyer("R|%d|%d|%s", m->id, reactions[0] ? z->arg : 0, dest); }
        selMsg = 0; break; }
    case Z_FICH: case Z_OUVRIR: actionFichier(z->arg); break;
    case Z_RECH: focusRech = 1; break;
    case Z_SAISIE: focusRech = 0; break;
    case Z_INFO: optInfo = !optInfo; sauverPrefs(); break;
    case Z_FAV: basculerFav(z->s); break;
    case Z_CALPREV: if (--moisAff < 0) { moisAff = 11; anAff--; } break;
    case Z_CALNEXT: if (++moisAff > 11) { moisAff = 0; anAff++; } break;
    case Z_AVATAR: monAvatar = z->arg; if (ecran == APPLI) envoyer("S|%d|%d", monStatut, monAvatar); sauverPrefs(); break;
    case Z_STATUT: monStatut = z->arg; envoyer("S|%d|%d", monStatut, monAvatar); sauverPrefs(); break;
    case Z_OPT:
        if (z->arg == 0) optSon = !optSon; else if (z->arg == 1) { optEco = !optEco; ecoAuto = 0; } else optInfo = !optInfo;
        sauverPrefs(); break;
    case Z_LOGIN: validerLogin(); break;
    case Z_CHAMP: champ = z->arg; break;
    case Z_FILTRE: filtre = z->arg; defilLst = 0; break;
    }
}

/* ================= Fenetre ================= */
static HBITMAP memBmp = NULL; static int memW = 0, memH = 0; static float lent = 0, moyenne = 0;
static LRESULT CALLBACK proc(HWND h, UINT m, WPARAM w, LPARAM l) {
    switch (m) {
    case WM_CREATE:
        fMini = CreateFontA(-12, 0, 0, 0, FW_NORMAL, 0, 0, 0, DEFAULT_CHARSET, 0, 0, CLEARTYPE_QUALITY, 0, "Segoe UI");
        fPetit = CreateFontA(-14, 0, 0, 0, FW_NORMAL, 0, 0, 0, DEFAULT_CHARSET, 0, 0, CLEARTYPE_QUALITY, 0, "Segoe UI");
        fNormal = CreateFontA(-17, 0, 0, 0, FW_NORMAL, 0, 0, 0, DEFAULT_CHARSET, 0, 0, CLEARTYPE_QUALITY, 0, "Segoe UI");
        fGras = CreateFontA(-16, 0, 0, 0, FW_SEMIBOLD, 0, 0, 0, DEFAULT_CHARSET, 0, 0, CLEARTYPE_QUALITY, 0, "Segoe UI");
        fTitre = CreateFontA(-23, 0, 0, 0, FW_BOLD, 0, 0, 0, DEFAULT_CHARSET, 0, 0, CLEARTYPE_QUALITY, 0, "Segoe UI");
        fGrand = CreateFontA(-32, 0, 0, 0, FW_BOLD, 0, 0, 0, DEFAULT_CHARSET, 0, 0, CLEARTYPE_QUALITY, 0, "Segoe UI");
        fSous = CreateFontA(-54, 0, 0, 0, FW_BOLD, 0, 0, 0, DEFAULT_CHARSET, 0, 0, CLEARTYPE_QUALITY, 0, "Segoe UI");
        fHero = CreateFontA(-96, 0, 0, 0, FW_BOLD, 0, 0, 0, DEFAULT_CHARSET, 0, 0, CLEARTYPE_QUALITY, 0, "Segoe UI");
        SetTimer(h, 1, 40, NULL); tOuv = 0;
        return 0;
    case WM_SIZE: if (l) { W = max(LOWORD(l), 1); H = max(HIWORD(l), 1); } return 0;
    case WM_GETMINMAXINFO: {
        RECT r = { 0, 0, 1100, 700 }; AdjustWindowRect(&r, WS_OVERLAPPEDWINDOW, FALSE);
        ((MINMAXINFO *)l)->ptMinTrackSize.x = r.right - r.left; ((MINMAXINFO *)l)->ptMinTrackSize.y = r.bottom - r.top; return 0; }
    case WM_TIMER:
        t += 0.04f;
        if (ecran == APPLI) { int b = (int)(t / 10); while (lastBucket < b) { memmove(act, act + 1, sizeof(int) * (NB_ACT - 1)); act[NB_ACT - 1] = 0; lastBucket++; } }
        InvalidateRect(h, NULL, FALSE); return 0;
    case WM_ERASEBKGND: return 1;
    case WM_PAINT: {
        DWORD t0 = GetTickCount();
        PAINTSTRUCT ps; HDC dc = BeginPaint(h, &ps);
        if (!memBmp || memW != W || memH != H) { if (memBmp) DeleteObject(memBmp); memBmp = CreateCompatibleBitmap(dc, W, H); memW = W; memH = H; }
        HDC mem = CreateCompatibleDC(dc); HGDIOBJ old = SelectObject(mem, memBmp);
        if (!fondBmp || fondTheme != theme || fondW != W || fondH != H || fondEco != optEco) fabriquerFond(dc);
        HDC fd = CreateCompatibleDC(dc); HGDIOBJ of = SelectObject(fd, fondBmp); BitBlt(mem, 0, 0, W, H, fd, 0, 0, SRCCOPY); SelectObject(fd, of); DeleteDC(fd);
        peindre(mem);
        BitBlt(dc, 0, 0, W, H, mem, 0, 0, SRCCOPY);
        SelectObject(mem, old); DeleteDC(mem); EndPaint(h, &ps);
        float dur = (float)(GetTickCount() - t0); moyenne = moyenne * 0.92f + dur * 0.08f;     /* si l'ordinateur est lent : mode eco automatique */
        if (!optEco && !ecoAuto && moyenne > 70) { lent += 0.04f; if (lent > 4) { optEco = 1; ecoAuto = 1; sauverPrefs(); if (ecran == APPLI) pousserToast("Mode eco active", "Pour fluidifier l'affichage", AMBRE); } } else lent = 0;
        return 0; }
    case WM_MOUSEMOVE: mx = (short)LOWORD(l); my = (short)HIWORD(l); return 0;
    case WM_SETCURSOR:
        if (LOWORD(l) == HTCLIENT) { Zone *z = zoneEn(mx, my); SetCursor(LoadCursor(NULL, (z && z->act != Z_RIEN) ? IDC_HAND : IDC_ARROW)); return TRUE; }
        break;
    case WM_LBUTTONDOWN: clic((short)LOWORD(l), (short)HIWORD(l)); return 0;
    case WM_MOUSEWHEEL: {
        int d = GET_WHEEL_DELTA_WPARAM(w) / 3;
        if (ecran != APPLI) return 0;
        if (vue == V_DISC) {
            if (dans(rLst, mx, my)) defilLst -= d; else if (infoVisible && dans(rInfo, mx, my)) defilGal -= d; else defil += d;
        } else defilGrille -= d;
        return 0; }
    case WM_CHAR:
        if ((char)w == 22) coller(); else saisirChar((char)w);
        return 0;
    case WM_KEYDOWN:
        if (w == VK_F2) changerTheme(theme + 1);
        if (w == VK_PRIOR) defil += 200; if (w == VK_NEXT) { defil -= 200; if (defil < 0) defil = 0; }
        return 0;
    case WM_DROPFILES: {
        char p[MAX_PATH]; if (DragQueryFileA((HDROP)w, 0, p, MAX_PATH) && ecran == APPLI && vue == V_DISC) lancerEnvoi(p);
        else if (ecran == APPLI) pousserToast("Fichier", "Ouvrez une discussion puis deposez le fichier", AMBRE);
        DragFinish((HDROP)w); return 0; }
    case WM_LIGNE:
        if ((SOCKET)w == sock) traiterLigne((char *)l);
        free((void *)l); return 0;
    case WM_FIN:
        if ((SOCKET)w == sock) deconnecter(ecran == APPLI ? "Connexion au serveur perdue" : "Connexion fermee");
        return 0;
    case WM_FICHIER: {
        int i = chercherFich((int)w); dlActif = 0;
        if (i >= 0) {
            if (l) { fich[i].etat = 2; snprintf(fich[i].local, MAX_PATH, "%s", dlChemin); fich[i].essaye = 0; pousserToast("Telecharge", fich[i].nom, VERT_ON); }
            else { fich[i].etat = 0; pousserToast("Echec", "Impossible d'ecrire le fichier", ROUGE_OFF); }
        }
        return 0; }
    case WM_UPFIN:
        upActif = 0; if (!l) { pousserToast("Echec de l'envoi", upNom, ROUGE_OFF); upLocal[0] = '\0'; }
        return 0;
    case WM_DESTROY:
        sauverPrefs();
        if (sock != INVALID_SOCKET) { envoyer("Q"); closesocket(sock); }
        PostQuitMessage(0); return 0;
    }
    return DefWindowProc(h, m, w, l);
}

int WINAPI WinMain(HINSTANCE hi, HINSTANCE hp, LPSTR cmd, int show) {
    (void)hp; (void)show;
    InitializeCriticalSection(&csEnvoi);
    cheminIni(); chargerPrefs();
    if (cmd && cmd[0]) snprintf(ipSaisie, sizeof(ipSaisie), "%s", cmd);   /* client.exe 192.168.0.10 */
    DWORD n = APP; GetComputerNameA(appareil, &n);
    for (char *p = appareil; *p; p++) if (*p == '|' || *p == ',' || *p == ';') *p = '-';
    srand((unsigned)GetTickCount());
    WNDCLASSA wc; memset(&wc, 0, sizeof(wc));
    wc.lpfnWndProc = proc; wc.hInstance = hi; wc.hCursor = LoadCursor(NULL, IDC_ARROW); wc.lpszClassName = "ChatC"; wc.hIcon = LoadIcon(NULL, IDI_APPLICATION);
    RegisterClassA(&wc);
    int sw_ = GetSystemMetrics(SM_CXSCREEN), sh = GetSystemMetrics(SM_CYSCREEN);
    int cw = min(1280, sw_ - 40), ch = min(800, sh - 90); if (cw < 1100) cw = 1100; if (ch < 700) ch = 700;
    RECT r = { 0, 0, cw, ch }; AdjustWindowRect(&r, WS_OVERLAPPEDWINDOW, FALSE);
    hwnd = CreateWindowA("ChatC", "Chat", WS_OVERLAPPEDWINDOW | WS_VISIBLE, max(0, (sw_ - (r.right - r.left)) / 2), max(0, (sh - (r.bottom - r.top)) / 2 - 20), r.right - r.left, r.bottom - r.top, NULL, NULL, hi, NULL);
    DragAcceptFiles(hwnd, TRUE);
    MSG msg;
    while (GetMessage(&msg, NULL, 0, 0)) { TranslateMessage(&msg); DispatchMessage(&msg); }
    return 0;
}
