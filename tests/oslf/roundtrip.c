/* Reopen each generated predicate module using only its bytes and
 * the public API. The catalogue is produced by tests/gslt/agreement.metta
 * or linked.metta. A theory that only the library compiles has no module here. */
#define _POSIX_C_SOURCE 200809L
#include "oslf.h"
#include <stdlib.h>
#include <string.h>

static bool reopen(const char *entry, CettaGsltLibrary library, size_t *constructors) {
    char *bytes=NULL;
    size_t n=0;
    CettaOslf *language=cetta_oslf_open_with(entry,(CettaOslfReading){.library=library},stderr);
    if (!language) return false;
    FILE *stream=open_memstream(&bytes,&n);
    bool ok=stream && cetta_oslf_predicates(language,stream);
    if (stream && fclose(stream)) ok=false;
    cetta_oslf_close(language);
    if (ok) {
        CettaGsltSource source={"NativeTypes.module",bytes,n};
        CettaGslt *generated=cetta_gslt_open_sources(&source,1,"Predicates",(CettaGsltReading){0},stderr);
        ok=generated && !strcmp(cetta_gslt_name(generated),"Predicates");
        if (ok) *constructors+=cetta_gslt_constructors(generated);
        cetta_gslt_close(generated);
    }
    free(bytes);
    return ok;
}

int main(int argc, char **argv) {
    CettaGsltLibrary library={.directories=(const char *const *)(argv+1),.count=(size_t)(argc-1)};
    char *line=NULL;
    size_t capacity=0, accepted=0, missing=0, general=0, declined=0, unresolved=0, constructors=0;
    while (getline(&line,&capacity,stdin)>=0) {
        char *path=strchr(line,' '), *name=path?strchr(path+1,' '):NULL;
        if (!path || !name) {
            fprintf(stderr,"unexpected catalogue entry %s",line);
            ++missing;
            continue;
        }
        *path++=0;
        *name='#';
        path[strcspn(path,"\r\n")]=0;
        if (!strcmp(line,"general")) { ++general; continue; }
        if (!strcmp(line,"declined")) { ++declined; continue; }
        if (!strcmp(line,"unresolved")) { ++unresolved; continue; }
        if (strcmp(line,"shared") || !reopen(path,library,&constructors)) {
            fprintf(stderr,"check predicate module %s\n",path);
            ++missing;
            continue;
        }
        ++accepted;
    }
    free(line);
    printf("Reopened %zu predicate modules with %zu constructors. %zu missing, %zu left to the library, %zu source refusals, %zu unresolved imports.\n",
            accepted,constructors,missing,general,declined,unresolved);
    return !accepted || missing || ferror(stdin) || fflush(stdout);
}
