#include "guest_manifest.h"
#include "native/json_direct_v1.h"
#include "native_sha256.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static const char *json_text(Atom *a) {
    return a && a->kind == ATOM_GROUNDED && a->ground.gkind == GV_STRING &&
           !memchr(a->ground.sval,0,atom_string_len(a)) ? a->ground.sval : NULL;
}

static bool form(Atom *a, const char *head, size_t count) {
    return a && a->kind == ATOM_EXPR && a->expr.len == count && atom_is_symbol(a->expr.elems[0],head);
}

/* Exact key sets exclude duplicate or unknown fields. Member order is free;
   the array of declarations below is consumed in its supplied order. */
static bool fields(Atom *object, const char *const *keys, Atom **values, size_t n) {
    if (!form(object,"JsonObject",2)) return false;
    Atom *list = object->expr.elems[1];
    if (list->kind != ATOM_EXPR || list->expr.len != n) return false;
    for (size_t i=0; i<n; ++i) {
        Atom *pair = list->expr.elems[i];
        if (!form(pair,"JsonPair",3)) return false;
        const char *key = json_text(pair->expr.elems[1]);
        size_t j = 0;
        while (key && j<n && strcmp(key,keys[j])) ++j;
        if (!key || j==n || values[j]) return false;
        values[j] = pair->expr.elems[2];
    }
    return true;
}

static TcGuestStatus snapshot(const char *path, const char *hash, unsigned char **bytes, size_t *length) {
    if (!hash || strlen(hash) != 64 || strspn(hash,"0123456789abcdef") != 64) return TCG_REFUSED;
    FILE *f = fopen(path,"rb");
    if (!f) return TCG_UNAVAILABLE;
    TcGuestStatus status = TCG_UNAVAILABLE;
    if (!fseek(f,0,SEEK_END)) {
        long end = ftell(f);
        if (end >= 0 && (uintmax_t)end < SIZE_MAX && !fseek(f,0,SEEK_SET)) {
            size_t n = (size_t)end;
            unsigned char *data = malloc(n+1);
            if (!data) status=TCG_INCOMPLETE;
            else if (fread(data,1,n,f) == n && fgetc(f) == EOF && !ferror(f)) {
                char digest[65];
                cetta_native_sha256_hex(data, n, digest);
                status = strcmp(hash, digest) == 0 ? TCG_OK : TCG_REFUSED;
                if (status==TCG_OK) {
                    data[n]=0;
                    *bytes=data;
                    *length=n;
                    data=NULL;
                }
            }
            free(data);
        }
    }
    fclose(f);
    return status;
}

static char *source_path(const char *manifest, const char *source) {
    size_t n = strlen(source);
    if (*source == '/') {
        char *p = malloc(n+1);
        if (p) memcpy(p,source,n+1);
        return p;
    }
    const char *slash = strrchr(manifest,'/');
    size_t dir = slash ? (size_t)(slash-manifest)+1 : 0;
    if (dir >= SIZE_MAX-n) return NULL;
    char *p = malloc(dir+n+1);
    if (p) { memcpy(p,manifest,dir); memcpy(p+dir,source,n+1); }
    return p;
}

static TcGuestStatus load_files(const TcGuestProvider *provider, const char *profile, const char *path,
                                Atom *imports, void **owner) {
    if (!form(imports,"JsonArray",2)) return TCG_REFUSED;
    Atom *list=imports->expr.elems[1];
    if (list->kind!=ATOM_EXPR) return TCG_REFUSED;
    size_t n=list->expr.len;
    if (n>SIZE_MAX/sizeof(TcGuestDocument)) return TCG_INCOMPLETE;
    TcGuestDocument *documents = n ? calloc(n,sizeof *documents) : NULL;
    if (n && !documents) return TCG_INCOMPLETE;
    TcGuestStatus status=TCG_OK;
    for (size_t i=0; i<n; ++i) {
        const char *const keys[]={"path","sha256"};
        Atom *items[2]={NULL,NULL};
        if (!fields(list->expr.elems[i],keys,items,2)) { status=TCG_REFUSED; break; }
        const char *file=json_text(items[0]);
        if (!file || !*file) { status=TCG_REFUSED; break; }
        char *src=source_path(path,file);
        if (!src) { status=TCG_INCOMPLETE; break; }
        unsigned char *bytes=NULL;
        size_t length=0;
        status=snapshot(src,json_text(items[1]),&bytes,&length);
        free(src);
        if (status!=TCG_OK) break;
        const char *name = file;
        if (strcmp(profile, "egal")) {
            const char *slash = strrchr(file, '/');
            if (slash) name = slash + 1;
        }
        documents[i]=(TcGuestDocument){name,bytes,length};
    }
    if (status==TCG_OK)
        status=provider->open(&(TcGuestOptions){profile,documents,n},owner);
    for (size_t i=0; i<n; ++i) free((void *)documents[i].data);
    free(documents);
    return status;
}

TcGuestStatus tcalc_guest_open_native(const TcGuestProvider *provider, const char *profile, void **owner) {
    if (!owner) return TCG_REFUSED;
    *owner = NULL;
    if (!provider || provider->version != TC_GUEST_ABI_VERSION || provider->size < sizeof *provider ||
        !provider->open || !provider->close || !provider->call) return TCG_UNAVAILABLE;
    bool hotg=!strcmp(profile,"egal");
    const char *path=getenv(hotg ? "TCALC_MG_MANIFEST" : "TCALC_DK_MANIFEST");
    const char *pin=getenv(hotg ? "TCALC_MG_MANIFEST_SHA256" : "TCALC_DK_MANIFEST_SHA256");
    if (!path && !pin) return provider->open(&(TcGuestOptions){profile,NULL,0},owner);
    if (!path || !*path || !pin) return TCG_REFUSED;
    unsigned char *bytes=NULL;
    size_t length=0;
    TcGuestStatus status=snapshot(path,pin,&bytes,&length);
    if (status!=TCG_OK) return status;
    Arena arena;
    if (!arena_try_init_detached(&arena)) { free(bytes); return TCG_INCOMPLETE; }
    Atom *parsed=NULL;
    CettaJsonRuntimeV1Status why;
    char error[128];
    if (!cetta_json_direct_v1_parse(&arena,bytes,length,true,false,0,&parsed,&why,error,sizeof error)) {
        status=why==CETTA_JSON_RUNTIME_V1_ALLOCATION_FAILURE || why==CETTA_JSON_RUNTIME_V1_RESOURCE_LIMIT ?
               TCG_INCOMPLETE : TCG_REFUSED;
    } else {
        const char *const keys[]={"version","profile","imports","theory_id"};
        Atom *items[4]={NULL,NULL,NULL,NULL};
        status=TCG_REFUSED;
        if (fields(parsed,keys,items,hotg ? 4 : 3) && items[0]->kind==ATOM_GROUNDED &&
            items[0]->ground.gkind==GV_INT && items[0]->ground.ival==1 &&
            json_text(items[1]) && !strcmp(json_text(items[1]),profile) &&
            (!hotg || (json_text(items[3]) && !strcmp(json_text(items[3]),
                    "29c988c5e6c620410ef4e61bcfcbe4213c77013974af40759d8b732c07d61967"))))
            status=load_files(provider,profile,path,items[2],owner);
    }
    arena_free(&arena);
    free(bytes);
    return status;
}
