/* Build-time specialization of the shared regular-span machine.
 * Store the reduced rows, byte classes and their new rollback marks. */
#include "lexical.h"

#include <inttypes.h>
#include <stdlib.h>
#include <string.h>

static void shape(unsigned id, const CeLexicon *a) {
    printf("static const CeNfaState states%u[]={\n",id);
    for (size_t j=0;j<a->len;++j) {
        const CeNfaState *s=a->states+j;
        fputs("{{{",stdout);
        for (size_t k=0;k<4;++k)
            printf("%s0x%" PRIx64 "ULL",k ? "," : "",s->bytes.word[k]);
        printf("}},{%d,%d},%u},\n",s->out[0],s->out[1],(unsigned)s->epsilon);
    }
    printf("};\nstatic const uint32_t ends%u[][2]={\n",id);
    for (size_t j=0;j<a->count;++j)
        printf("{%d,%d},\n",a->rules[j].start,a->rules[j].end);
    puts("};");
}

static bool freeze(unsigned id, const char *grammar, const char *profile) {
    CeArena a={0};
    CeError e={{0},0};
    CeGrammar g={0};
    CeText source;
    CeLexPlan plan={0};
    CeLexicon lex;
    bool ok=ce_read_file(&a,grammar,&source,&e) && ce_grammar_read(&g,source,&e) &&
            ce_grammar_finish(&g,&e) && (!profile || ce_profile_load(&g,profile,&e)) &&
            gslt_ordered_lexicon(&a,&g,&lex,&e) && ce_lex_plan(&g,&plan,&e);
    if (!ok) {
        fprintf(stderr,"%s: byte %zu: %s\n",grammar,e.offset,e.message);
        goto done;
    }
    GsltByteMachine reduced;
    if (!plan.machine.kinds || !gslt_minimize_bytes(&a,&plan.machine,&reduced,&e)) {
        fprintf(stderr,"%s: %s\n",grammar,*e.message ? e.message : "missing lexical definitions");
        ok=false;
        goto done;
    }
    const GsltByteMachine *m=&reduced;
    uint32_t n=m->rows;
    fprintf(stderr,"%s%s%s: %u states, %u residual classes, %u -> %u byte classes, %u rollback bits/byte\n",
            grammar,profile ? " " : "",profile ? profile : "",plan.machine.rows-1,n-1,
            plan.machine.classes,m->classes,m->memo_columns);
    shape(id,&lex);
    printf("static const uint64_t columns%u[]={\n",id);
    for (size_t j=0;j<256;++j)
        printf("%" PRIu64 "ULL,%s",m->columns[j],j%16==15 ? "\n" : "");
    printf("};\nstatic const uint64_t edges%u[%zu]={\n",id,(size_t)n*m->classes);
    /* Include row zero for an automaton with no consuming transitions. */
    puts("0,");
    for (unsigned b=0;b<m->classes;++b) {
        bool gap=true;
        for (uint32_t j=1;j<n;++j) {
            uint64_t cell=m->edges[(size_t)b*n+j];
            if (cell) {
                if (gap) printf("[%zu]=",(size_t)b*n+j);
                printf("0x%" PRIx64 "ULL,",cell);
                if (j%8==7) putchar('\n');
            }
            gap=cell==0;
        }
        putchar('\n');
    }
    printf("};\nstatic const uint32_t offsets%u[]={\n",id);
    for (uint32_t j=0;j<n;++j) printf("%u,",m->offsets[j]);
    printf("%u};\nstatic const uint32_t tags%u[]={\n",m->tag_count,id);
    for (uint32_t j=0;j<m->tag_count;++j) printf("%u,",m->tags[j]);
    puts("0};");
    printf("#define CE_LEXICON_%u {%zu,states%u,ends%u,{edges%u,columns%u,offsets%u,tags%u,%u,%u,%u,%u,%u,%u}}\n",
           id,lex.len,id,id,id,id,id,id,m->start,n,m->classes,m->kinds,m->tag_count,m->memo_columns);
done:
    ce_lex_plan_free(&plan);
    ce_arena_free(&a);
    ce_grammar_free(&g);
    return ok;
}

int main(int argc, char **argv) {
    if (argc<3 || !(argc%2)) {
        fputs("usage: freeze-lexicons GRAMMAR PROFILE_OR_DASH ...\n",stderr);
        return 2;
    }
    for (int i=1;i<argc;i+=2)
        if (!freeze((unsigned)i/2,argv[i],strcmp(argv[i+1],"-") ? argv[i+1] : NULL)) return 1;
    puts("static const CeFrozenLexicon lexicons[]={");
    for (int i=0;i<argc/2;++i) printf("CE_LEXICON_%d,\n",i);
    puts("};");
    return ferror(stdout) || fflush(stdout) ? 1 : 0;
}
