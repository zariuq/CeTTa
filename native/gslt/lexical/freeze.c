/* Build-time specialization of the shared regular-span machine. Refine
 * classes by the observations of a row and then by its successor classes.
 * The verified projection below includes *all* accepting tags, the missing
 * transition, and every rollback mark, even for a single-winner client. */
#include "lexical.h"

#include <inttypes.h>
#include <stdlib.h>
#include <string.h>

static uint64_t project(uint64_t edge, const uint32_t *cls) {
    return (edge & UINT64_C(0xffffffff00000000)) | cls[(uint32_t)edge];
}

static bool same_row(const GsltByteMachine *m, uint32_t a, uint32_t b, const uint32_t *cls) {
    if (cls[a]!=cls[b]) return false;
    uint32_t x=m->offsets[a], y=m->offsets[b], n=m->offsets[a+1]-x;
    if (n!=m->offsets[b+1]-y || (n && memcmp(m->tags+x,m->tags+y,n*sizeof(*m->tags)))) return false;
    for (unsigned c=0;c<m->classes;++c)
        if (project(m->edges[(size_t)c*m->rows+a],cls)!=project(m->edges[(size_t)c*m->rows+b],cls))
            return false;
    return true;
}

/* Number classes by first encounter. A hash never establishes equality. */
static uint32_t quotient(CeArena *a, const GsltByteMachine *m, uint32_t **map, uint32_t **representative) {
    size_t slots=4;
    while (slots<2*(size_t)m->rows) slots*=2;
    uint32_t *table=ce_alloc(a,slots*sizeof(*table));
    uint32_t *cls=ce_alloc(a,m->rows*sizeof(*cls));
    uint32_t *next=ce_alloc(a,m->rows*sizeof(*next));
    uint32_t *rep=ce_alloc(a,m->rows*sizeof(*rep));
    for (uint32_t i=1;i<m->rows;++i) cls[i]=1;
    uint32_t count=2;
    for (;;) {
        memset(table,0,slots*sizeof(*table));
        uint32_t n=1;
        for (uint32_t i=1;i<m->rows;++i) {
            uint64_t h=cls[i];
            for (uint32_t j=m->offsets[i];j<m->offsets[i+1];++j)
                h=(h^m->tags[j])*UINT64_C(1099511628211);
            for (unsigned c=0;c<m->classes;++c)
                h=(h^project(m->edges[(size_t)c*m->rows+i],cls))*UINT64_C(1099511628211);
            size_t k=(size_t)(h^(h>>32)) & (slots-1);
            while (table[k] && !same_row(m,i,table[k],cls)) k=(k+1)&(slots-1);
            if (!table[k]) { table[k]=i; rep[n]=i; next[i]=n++; }
            else next[i]=next[table[k]];
        }
        uint32_t *tmp=cls; cls=next; next=tmp;
        if (n==count) break;
        count=n;
    }
    for (uint32_t i=0;i<m->rows;++i)
        if (!same_row(m,i,rep[cls[i]],cls)) return 0;
    *map=cls;
    *representative=rep;
    return count;
}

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
    GsltByteMachine *m=&plan.machine;
    uint32_t *cls, *rep;
    uint32_t n=quotient(&a,m,&cls,&rep);
    if (!n || !m->kinds) {
        fprintf(stderr,"%s: missing lexical definitions or invalid projection\n",grammar);
        ok=false;
        goto done;
    }
    fprintf(stderr,"%s%s%s: %u states, %u residual classes, %u byte classes\n",grammar,profile ? " " : "",
            profile ? profile : "",m->rows-1,n-1,m->classes);
    shape(id,&lex);
    printf("static const uint64_t columns%u[]={\n",id);
    for (size_t j=0;j<256;++j)
        printf("%" PRIu64 "ULL,%s",m->columns[j]/m->rows*n,j%16==15 ? "\n" : "");
    printf("};\nstatic const uint64_t edges%u[%zu]={\n",id,(size_t)n*m->classes);
    /* Include row zero for an automaton with no consuming transitions. */
    puts("0,");
    for (unsigned b=0;b<m->classes;++b) {
        bool gap=true;
        for (uint32_t j=1;j<n;++j) {
            uint64_t cell=m->edges[(size_t)b*m->rows+rep[j]];
            if (cell) {
                if (gap) printf("[%zu]=",(size_t)b*n+j);
                printf("0x%" PRIx64 "ULL,",project(cell,cls));
                if (j%8==7) putchar('\n');
            }
            gap=cell==0;
        }
        putchar('\n');
    }
    printf("};\nstatic const uint32_t offsets%u[]={\n",id);
    uint32_t total=0;
    for (uint32_t j=0;j<n;++j) {
        printf("%u,",total);
        total+=m->offsets[rep[j]+1]-m->offsets[rep[j]];
    }
    printf("%u};\nstatic const uint32_t tags%u[]={\n",total,id);
    for (uint32_t j=0;j<n;++j)
        for (uint32_t i=m->offsets[rep[j]];i<m->offsets[rep[j]+1];++i)
            printf("%u,",m->tags[i]);
    puts("0};");
    printf("#define CE_LEXICON_%u {%zu,states%u,ends%u,{edges%u,columns%u,offsets%u,tags%u,%u,%u,%u,%u,%u,%u}}\n",
           id,lex.len,id,id,id,id,id,id,cls[m->start],n,m->classes,m->kinds,total,m->memo_columns);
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
