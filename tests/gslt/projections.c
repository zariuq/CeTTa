/* Show which declarations require a different reading, and why. Input
 * comes from agreement.metta, so authored refusals stay distinguishable
 * from missing native formations. Each run uses the installed grammar. */
#define _POSIX_C_SOURCE 200809L
#include "presentation.h"
#include <stdlib.h>

static bool inspect(CeGrammar *grammar, GsltInput input, CeError *error, bool declared, FILE *out) {
    CeArena arena={0};
    GsltReader reader={.arena=&arena,.grammar=grammar,.error=error,.declared=declared};
    Theory t={0};
    bool ok=cetta_gslt_read(&reader,&t,input) && !error->message[0];
    if (ok && out) ok=t.program && fputs(t.program,out)>=0;
    ce_arena_free(&arena);
    return ok;
}

int main(int argc, char **argv) {
    CeArena arena={0};
    CeGrammar grammar={0};
    CeError error={0};
    if (!cetta_gslt_grammar(&grammar,&arena,&error)) {
        fprintf(stderr,"%s\n",error.message);
        return 1;
    }
    if (argc>1) {
        bool ok=argc==4 && same(argv[1],"--declared") &&
                inspect(&grammar,(GsltInput){.path=argv[2],.theory=argv[3]},&error,true,stdout);
        if (!ok) fprintf(stderr,"declaration refused at %zu: %s\n",error.offset,error.message);
        ce_grammar_free(&grammar);
        ce_arena_free(&arena);
        return ok?0:1;
    }
    char *line=NULL;
    size_t size=0, rows=0, disagreed=0;
    while (getline(&line,&size,stdin)>=0) {
        char *path=strchr(line,' '), *name=path?strchr(path+1,' '):NULL;
        if (!path || !name) { fprintf(stderr,"unexpected record %s",line); ++disagreed; continue; }
        *path++=0;
        *name++=0;
        name[strcspn(name,"\r\n")]=0;
        CeError declaration={0}, observer={0};
        GsltInput input={.path=path,.theory=name};
        bool native=inspect(&grammar,input,&declaration,true,NULL);
        bool read=inspect(&grammar,input,&observer,false,NULL);
        if (native!=same(line,"shared") ||
            !(same(line,"shared") || same(line,"general") || same(line,"declined"))) {
            ++disagreed;
            fprintf(stderr,"inconsistent selection %s %s %s\n",line,path,name);
        }
        printf("%s\t%s\t%s\t%s\t%s\n",line,path,name,
               native?"ok":declaration.message[0]?declaration.message:"outside projection",
               read?"ok":observer.message[0]?observer.message:"outside observation");
        ++rows;
    }
    free(line);
    ce_grammar_free(&grammar);
    ce_arena_free(&arena);
    return disagreed || !rows || ferror(stdin) || fflush(stdout);
}
