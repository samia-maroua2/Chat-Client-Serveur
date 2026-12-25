/* Serveur de chat en C pur (Winsock + threads).
   Compilation : gcc serveur.c -o serveur.exe -lws2_32

   Protocole : une ligne de texte par message, champs separes par '|'.
   Client -> serveur :  N|nom|appareil|avatar|statut   (1er message : se presenter)
                        M|texte                        (message pour tout le monde)
                        P|nom|texte                    (message prive)
                        T|nom                          (je tape ; nom vide = groupe)
                        S|statut|avatar                (changer mon statut / avatar)
                        R|id|k|cible                   (reaction k au message id)
                        F|dest|nom|taille              (debut d'envoi d'un fichier)
                        K|longueur  + octets           (morceau de fichier)
                        D|id                           (telecharger un fichier)
                        Q                              (quitter)
   Serveur -> client :  M|id|heure|de|texte
                        P|id|heure|de|a|texte
                        F|id|heure|de|a|nom|taille     (un fichier a ete partage)
                        R|id|k|de
                        I|heure|J ou L|nom|nombre      (arrivee / depart)
                        U|nom;appareil;ip;avatar;statut,...
                        T|de|a
                        B|id|taille  puis  K|longueur + octets ...   (telechargement)
                        X|message                      (erreur non fatale)
                        E|raison                       (connexion refusee)       */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <winsock2.h>

#define PORT 5000
#define MAX_CLIENTS 50
#define NOM 24
#define APPAREIL 32
#define TEXTE 400
#define MAXF 500
#define MAXTAILLE (12L * 1024 * 1024)      /* 12 Mo par fichier */
#define MORCEAU 32768

#ifndef ENABLE_VIRTUAL_TERMINAL_PROCESSING
#define ENABLE_VIRTUAL_TERMINAL_PROCESSING 0x0004
#endif

#define GRIS  "\033[90m"
#define JAUNE "\033[93m"
#define VERT  "\033[92m"
#define CYAN  "\033[96m"
#define ROSE  "\033[95m"
#define RESET "\033[0m"

typedef struct {
    int utilise;
    SOCKET sock;
    char nom[NOM];
    char appareil[APPAREIL];
    char ip[16];
    int avatar, statut;
    CRITICAL_SECTION envoi;        /* un seul thread a la fois ecrit sur cette socket */
} Client;

typedef struct { SOCKET sock; char ip[16]; } Arrivee;

typedef struct {
    int id, fini;
    char nom[64];
    long taille;
    char de[NOM], a[NOM];
} Fichier;

static Client clients[MAX_CLIENTS];
static int nb_clients = 0;
static Fichier fichiers[MAXF];
static int nb_fichiers = 0, prochain_id = 1;
static CRITICAL_SECTION verrou;   /* protege clients[], fichiers[], prochain_id */

static void heure(char *h) {
    time_t t = time(NULL);
    strftime(h, 8, "%H:%M", localtime(&t));
}

/* ---------- envoi ---------- */
static void envoyer_brut(SOCKET s, const char *donnees, int n) {
    send(s, donnees, n, 0);
}

static void envoyer_client(int i, const char *donnees, int n) {
    EnterCriticalSection(&clients[i].envoi);
    send(clients[i].sock, donnees, n, 0);
    LeaveCriticalSection(&clients[i].envoi);
}

static void envoyer_ligne(int i, const char *ligne) {
    envoyer_client(i, ligne, (int)strlen(ligne));
}

/* a tous (appeler avec verrou) */
static void diffuser(const char *ligne) {
    for (int i = 0; i < MAX_CLIENTS; i++)
        if (clients[i].utilise) envoyer_ligne(i, ligne);
}

static int trouver(const char *nom) {
    for (int i = 0; i < MAX_CLIENTS; i++)
        if (clients[i].utilise && strcmp(clients[i].nom, nom) == 0) return i;
    return -1;
}

static void envoyer_liste(void) {
    static char ligne[MAX_CLIENTS * (NOM + APPAREIL + 40) + 8];
    int premier = 1;
    strcpy(ligne, "U|");
    for (int i = 0; i < MAX_CLIENTS; i++) {
        if (!clients[i].utilise) continue;
        char item[NOM + APPAREIL + 48];
        snprintf(item, sizeof(item), "%s%s;%s;%s;%d;%d", premier ? "" : ",",
                 clients[i].nom, clients[i].appareil, clients[i].ip, clients[i].avatar, clients[i].statut);
        strcat(ligne, item);
        premier = 0;
    }
    strcat(ligne, "\n");
    diffuser(ligne);
}

static void annoncer(const char *nom, int arrivee) {
    char h[8], ligne[128];
    heure(h);
    snprintf(ligne, sizeof(ligne), "I|%s|%c|%s|%d\n", h, arrivee ? 'J' : 'L', nom, nb_clients);
    diffuser(ligne);
    printf(GRIS "[%s] " JAUNE "[Serveur] Client \"%s\" %s (%d utilisateurs en ligne)" RESET "\n",
           h, nom, arrivee ? "connecte" : "deconnecte", nb_clients);
    fflush(stdout);
    envoyer_liste();
}

/* ---------- lecture ---------- */
static int lire_ligne(SOCKET s, char *ligne, int taille) {
    int n = 0;
    char c;
    while (recv(s, &c, 1, 0) == 1) {
        if (c == '\n') { ligne[n] = '\0'; return 1; }
        if ((unsigned char)c >= 32 && n < taille - 1) ligne[n++] = c;
    }
    return 0;
}

static int lire_exact(SOCKET s, char *buf, int n) {
    int fait = 0;
    while (fait < n) {
        int r = recv(s, buf + fait, n - fait, 0);
        if (r <= 0) return 0;
        fait += r;
    }
    return 1;
}

/* Retire les caracteres reserves du protocole et les espaces en trop */
static void nettoyer(char *nom) {
    char *d = nom;
    for (char *s = nom; *s; s++)
        if (*s != '|' && *s != ',' && *s != ';' && (unsigned char)*s >= 32) *d++ = *s;
    *d = '\0';
    while (d > nom && d[-1] == ' ') *--d = '\0';
    while (*nom == ' ') memmove(nom, nom + 1, strlen(nom));
}

static void nettoyer_fichier(char *nom) {
    char *d = nom;
    for (char *s = nom; *s; s++)
        if (!strchr("|,;\\/:*?\"<>", *s) && (unsigned char)*s >= 32) *d++ = *s;
    *d = '\0';
    if (strlen(nom) > 60) nom[60] = '\0';
    if (!nom[0]) strcpy(nom, "fichier");
}

static int decouper(char *s, char **champs, int max) {
    int n = 0;
    champs[n++] = s;
    for (; *s && n < max; s++) if (*s == '|') { *s = '\0'; champs[n++] = s + 1; }
    return n;
}

static void chemin_fichier(int id, char *out, int taille) {
    snprintf(out, taille, "partage/%d.dat", id);
}

/* ---------- le client ---------- */
static DWORD WINAPI gerer_client(LPVOID arg) {
    Arrivee *a = (Arrivee *)arg;
    SOCKET s = a->sock;
    char ip[16], ligne[TEXTE + NOM + 16], nom[NOM], appareil[APPAREIL], h[8], sortie[TEXTE + 2 * NOM + 48];
    int place = -1, avatar = 0, statut = 0;
    snprintf(ip, sizeof(ip), "%s", a->ip);
    free(a);

    if (!lire_ligne(s, ligne, sizeof(ligne)) || strncmp(ligne, "N|", 2) != 0) {
        closesocket(s);
        return 0;
    }
    {
        char *f[5]; int n = decouper(ligne + 2, f, 4);
        snprintf(nom, NOM, "%s", f[0]);
        snprintf(appareil, APPAREIL, "%s", n > 1 ? f[1] : "");
        avatar = n > 2 ? atoi(f[2]) : 0;
        statut = n > 3 ? atoi(f[3]) : 0;
        if (avatar < 0 || avatar > 14) avatar = 0;
        if (statut < 0 || statut > 2) statut = 0;
    }
    nettoyer(nom);
    nettoyer(appareil);
    if (!appareil[0]) strcpy(appareil, "Appareil");

    EnterCriticalSection(&verrou);
    if (nom[0] == '\0') {
        envoyer_brut(s, "E|Nom invalide\n", 14);
    } else if (trouver(nom) >= 0) {
        const char *m = "E|Ce nom est deja pris\n";
        envoyer_brut(s, m, (int)strlen(m));
    } else {
        for (int i = 0; i < MAX_CLIENTS; i++)
            if (!clients[i].utilise) { place = i; break; }
        if (place < 0) {
            const char *m = "E|Serveur plein\n";
            envoyer_brut(s, m, (int)strlen(m));
        } else {
            clients[place].utilise = 1;
            clients[place].sock = s;
            strcpy(clients[place].nom, nom);
            strcpy(clients[place].appareil, appareil);
            strcpy(clients[place].ip, ip);
            clients[place].avatar = avatar;
            clients[place].statut = statut;
            nb_clients++;
            annoncer(nom, 1);
        }
    }
    LeaveCriticalSection(&verrou);

    if (place < 0) { closesocket(s); return 0; }

    FILE *up = NULL;                 /* fichier en cours de reception */
    long up_restant = 0;
    int up_index = -1;
    static const char *msg_trop = "X|Fichier trop gros (12 Mo maximum)\n";
    char *tampon = malloc(MORCEAU * 2);

    while (lire_ligne(s, ligne, sizeof(ligne))) {
        heure(h);
        if (strncmp(ligne, "M|", 2) == 0 && ligne[2]) {
            EnterCriticalSection(&verrou);
            snprintf(sortie, sizeof(sortie), "M|%d|%s|%s|%s\n", prochain_id++, h, nom, ligne + 2);
            diffuser(sortie);
            LeaveCriticalSection(&verrou);
            printf(GRIS "[%s] " CYAN "%s" RESET " : %s\n", h, nom, ligne + 2);
            fflush(stdout);
        } else if (strncmp(ligne, "P|", 2) == 0) {
            char *dest = ligne + 2, *texte = strchr(dest, '|');
            if (!texte || !texte[1]) continue;
            *texte++ = '\0';
            EnterCriticalSection(&verrou);
            int i = trouver(dest);
            if (i >= 0) {
                snprintf(sortie, sizeof(sortie), "P|%d|%s|%s|%s|%s\n", prochain_id++, h, nom, dest, texte);
                envoyer_ligne(i, sortie);
                if (i != place) envoyer_ligne(place, sortie);
            }
            LeaveCriticalSection(&verrou);
        } else if (strncmp(ligne, "T|", 2) == 0) {
            snprintf(sortie, sizeof(sortie), "T|%s|%s\n", nom, ligne + 2);
            EnterCriticalSection(&verrou);
            if (ligne[2] == '\0') {
                for (int i = 0; i < MAX_CLIENTS; i++)
                    if (clients[i].utilise && i != place) envoyer_ligne(i, sortie);
            } else {
                int i = trouver(ligne + 2);
                if (i >= 0) envoyer_ligne(i, sortie);
            }
            LeaveCriticalSection(&verrou);
        } else if (strncmp(ligne, "S|", 2) == 0) {
            char *f[3]; int n = decouper(ligne + 2, f, 2);
            EnterCriticalSection(&verrou);
            if (n > 0) { int v = atoi(f[0]); if (v >= 0 && v <= 2) clients[place].statut = v; }
            if (n > 1) { int v = atoi(f[1]); if (v >= 0 && v <= 14) clients[place].avatar = v; }
            envoyer_liste();
            LeaveCriticalSection(&verrou);
        } else if (strncmp(ligne, "R|", 2) == 0) {
            char *f[4]; int n = decouper(ligne + 2, f, 3);
            if (n < 2) continue;
            int id = atoi(f[0]), k = atoi(f[1]);
            if (id <= 0 || k < 0 || k > 4) continue;
            snprintf(sortie, sizeof(sortie), "R|%d|%d|%s\n", id, k, nom);
            EnterCriticalSection(&verrou);
            if (n < 3 || !f[2][0]) diffuser(sortie);
            else {
                int i = trouver(f[2]);
                if (i >= 0) envoyer_ligne(i, sortie);
                if (i != place) envoyer_ligne(place, sortie);
            }
            LeaveCriticalSection(&verrou);
        } else if (strncmp(ligne, "F|", 2) == 0) {
            char *f[4]; int n = decouper(ligne + 2, f, 3);
            if (up) { fclose(up); up = NULL; }
            if (n < 3) continue;
            long taille = atol(f[2]);
            char dest[NOM], fnom[64];
            snprintf(dest, NOM, "%s", f[0]);
            snprintf(fnom, sizeof(fnom), "%s", f[1]);
            nettoyer(dest);
            nettoyer_fichier(fnom);
            if (taille <= 0 || taille > MAXTAILLE) { envoyer_ligne(place, msg_trop); continue; }
            EnterCriticalSection(&verrou);
            int ok = (dest[0] == '\0' || trouver(dest) >= 0) && nb_fichiers < MAXF;
            if (ok) {
                up_index = nb_fichiers++;
                Fichier *fi = &fichiers[up_index];
                memset(fi, 0, sizeof(*fi));
                fi->id = prochain_id++;
                snprintf(fi->nom, sizeof(fi->nom), "%s", fnom);
                fi->taille = taille;
                snprintf(fi->de, NOM, "%s", nom);
                snprintf(fi->a, NOM, "%s", dest);
            }
            LeaveCriticalSection(&verrou);
            if (!ok) { envoyer_ligne(place, "X|Destinataire hors ligne\n"); continue; }
            char chemin[64];
            chemin_fichier(fichiers[up_index].id, chemin, sizeof(chemin));
            up = fopen(chemin, "wb");
            if (!up) { envoyer_ligne(place, "X|Le serveur ne peut pas ecrire le fichier\n"); continue; }
            up_restant = taille;
        } else if (strncmp(ligne, "K|", 2) == 0) {
            long len = atol(ligne + 2);
            if (len <= 0 || len > MORCEAU * 2) break;     /* protocole viole : on coupe */
            if (!tampon || !lire_exact(s, tampon, (int)len)) break;
            if (!up) continue;                              /* morceau ignore */
            if (len > up_restant) len = up_restant;
            fwrite(tampon, 1, (size_t)len, up);
            up_restant -= len;
            if (up_restant == 0) {
                fclose(up); up = NULL;
                EnterCriticalSection(&verrou);
                Fichier *fi = &fichiers[up_index];
                fi->fini = 1;
                snprintf(sortie, sizeof(sortie), "F|%d|%s|%s|%s|%s|%ld\n", fi->id, h, nom, fi->a, fi->nom, fi->taille);
                if (!fi->a[0]) diffuser(sortie);
                else {
                    int i = trouver(fi->a);
                    if (i >= 0) envoyer_ligne(i, sortie);
                    if (i != place) envoyer_ligne(place, sortie);
                }
                printf(GRIS "[%s] " ROSE "%s" RESET " partage le fichier %s (%ld octets)%s%s\n", h, nom, fi->nom, fi->taille,
                       fi->a[0] ? " pour " : "", fi->a);
                fflush(stdout);
                LeaveCriticalSection(&verrou);
            }
        } else if (strncmp(ligne, "D|", 2) == 0) {
            int id = atoi(ligne + 2), ok = 0;
            Fichier copie; memset(&copie, 0, sizeof(copie));
            EnterCriticalSection(&verrou);
            for (int i = 0; i < nb_fichiers; i++)
                if (fichiers[i].id == id && fichiers[i].fini) {
                    Fichier *fi = &fichiers[i];
                    if (!fi->a[0] || !strcmp(fi->a, nom) || !strcmp(fi->de, nom)) { copie = *fi; ok = 1; }
                }
            LeaveCriticalSection(&verrou);
            char chemin[64];
            FILE *f = NULL;
            if (ok) { chemin_fichier(id, chemin, sizeof(chemin)); f = fopen(chemin, "rb"); }
            if (!f) { envoyer_ligne(place, "X|Fichier introuvable\n"); continue; }
            char entete[64];
            snprintf(entete, sizeof(entete), "B|%d|%ld\n", id, copie.taille);
            envoyer_ligne(place, entete);
            char *buf = malloc(MORCEAU);
            long reste = copie.taille;
            while (buf && reste > 0) {
                size_t lu = fread(buf, 1, reste < MORCEAU ? (size_t)reste : MORCEAU, f);
                if (lu == 0) break;
                int e = snprintf(entete, sizeof(entete), "K|%d\n", (int)lu);
                EnterCriticalSection(&clients[place].envoi);
                send(s, entete, e, 0);
                send(s, buf, (int)lu, 0);
                LeaveCriticalSection(&clients[place].envoi);
                reste -= (long)lu;
            }
            free(buf);
            fclose(f);
            printf(GRIS "[%s] " ROSE "%s" RESET " telecharge %s\n", h, nom, copie.nom);
            fflush(stdout);
        } else if (strcmp(ligne, "Q") == 0) {
            break;
        }
    }

    free(tampon);
    if (up) {                         /* envoi interrompu : on jette le fichier incomplet */
        fclose(up);
        EnterCriticalSection(&verrou);
        if (up_index >= 0) fichiers[up_index].fini = 0;
        LeaveCriticalSection(&verrou);
    }
    EnterCriticalSection(&verrou);
    clients[place].utilise = 0;
    nb_clients--;
    annoncer(nom, 0);
    LeaveCriticalSection(&verrou);
    closesocket(s);
    return 0;
}

int main(void) {
    WSADATA wsa;
    if (WSAStartup(MAKEWORD(2, 2), &wsa) != 0) {
        printf("Erreur WSAStartup\n");
        return 1;
    }
    InitializeCriticalSection(&verrou);
    for (int i = 0; i < MAX_CLIENTS; i++) InitializeCriticalSection(&clients[i].envoi);
    CreateDirectoryA("partage", NULL);

    HANDLE out = GetStdHandle(STD_OUTPUT_HANDLE);
    DWORD mode = 0;
    GetConsoleMode(out, &mode);
    SetConsoleMode(out, mode | ENABLE_VIRTUAL_TERMINAL_PROCESSING);

    SOCKET ecoute = socket(AF_INET, SOCK_STREAM, 0);
    struct sockaddr_in adr;
    memset(&adr, 0, sizeof(adr));
    adr.sin_family = AF_INET;
    adr.sin_addr.s_addr = htonl(INADDR_ANY);
    adr.sin_port = htons(PORT);

    if (bind(ecoute, (struct sockaddr *)&adr, sizeof(adr)) == SOCKET_ERROR) {
        printf("Erreur bind : le port %d est deja utilise (ancien serveur ouvert ?)\n", PORT);
        return 1;
    }
    if (listen(ecoute, 10) == SOCKET_ERROR) {
        printf("Erreur listen\n");
        return 1;
    }

    printf(VERT "[Serveur] En ecoute sur le port %d" RESET "\n", PORT);
    char nomhote[128];
    if (gethostname(nomhote, sizeof(nomhote)) == 0) {
        struct hostent *he = gethostbyname(nomhote);
        for (int i = 0; he && he->h_addr_list[i]; i++)
            printf("[Serveur] Adresse a donner aux clients : " JAUNE "%s" RESET "\n",
                   inet_ntoa(*(struct in_addr *)he->h_addr_list[i]));
    }
    printf("[Serveur] Les fichiers partages sont stockes dans le dossier \"partage\"\n");
    fflush(stdout);

    while (1) {
        struct sockaddr_in ca;
        int len = sizeof(ca);
        SOCKET s = accept(ecoute, (struct sockaddr *)&ca, &len);
        if (s == INVALID_SOCKET) continue;
        Arrivee *a = malloc(sizeof(Arrivee));
        if (!a) { closesocket(s); continue; }
        a->sock = s;
        snprintf(a->ip, sizeof(a->ip), "%s", inet_ntoa(ca.sin_addr));
        HANDLE h = CreateThread(NULL, 0, gerer_client, a, 0, NULL);
        if (h) CloseHandle(h);
        else { closesocket(s); free(a); }
    }
}
