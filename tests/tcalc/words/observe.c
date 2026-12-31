/* Native calls for the MeTTa comparison driver. This client never
 * interprets grammar rules. The four engines lend it ordinary tokens. */
#define _GNU_SOURCE
#include "lexical.h"
#include "tisa_load.h"

#include <inttypes.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#if defined(__linux__)
#include <linux/perf_event.h>
#include <sys/syscall.h>
#include <unistd.h>
#endif

static uint64_t allocations;
extern void *__real_malloc(size_t);
extern void *__real_calloc(size_t,size_t);
extern void *__real_realloc(void *,size_t);
void *__wrap_malloc(size_t n) { ++allocations; return __real_malloc(n); }
void *__wrap_calloc(size_t n, size_t k) { ++allocations; return __real_calloc(n,k); }
void *__wrap_realloc(void *ptr, size_t n) { ++allocations; return __real_realloc(ptr,n); }

static uint64_t now(void) {
    struct timespec t;
    if (clock_gettime(CLOCK_MONOTONIC,&t)) abort();
    return (uint64_t)t.tv_sec*1000000000+t.tv_nsec;
}

/* Return zero when no user-space instruction counter can be opened.
 * Report a missing measurement explicitly rather than dividing zero. */
static uint64_t instructions(void) {
#if defined(__linux__)
    static int fd=-2;
    if (fd==-2) {
        struct perf_event_attr attr={.size=sizeof attr,.type=PERF_TYPE_HARDWARE,
            .config=PERF_COUNT_HW_INSTRUCTIONS,.exclude_kernel=1,.exclude_hv=1};
        fd=(int)syscall(SYS_perf_event_open,&attr,0,-1,-1,PERF_FLAG_FD_CLOEXEC);
    }
    uint64_t n;
    if (fd>=0 && read(fd,&n,sizeof n)==sizeof n) return n;
#endif
    return 0;
}

typedef enum { DIRECT, PREPARED, REFERENCE, NATIVE, COMPILED } Mode;
typedef struct {
    CeArena storage;
    CeText source;
    CeGrammar g;
    CeDFA dfa;
    CeLexPlan plan;
    TisaProgram ref;
    Mode mode;
} Test;

static bool prepare(Test *t, CeText syntax, const char *path, CeError *error) {
    if (!ce_grammar_read(&t->g,syntax,error) || !ce_grammar_finish(&t->g,error)) return false;
    if (t->mode==DIRECT) return true;
    if (t->mode==PREPARED) return ce_dfa_prepare(&t->g,&t->dfa,error);
    if (t->mode==COMPILED) return ce_lex_compiled(&t->g,&t->plan,error);
    if (t->mode==REFERENCE) {
        TisaTextError e={0};
        TcIsaTextStyle style;
        if (!tisa_load_file(path,&t->ref,&style,&e)) return ce_error(error,e.offset,"%s",e.message);
        if (!tisa_admit(&t->ref.prog,NULL,error->message,sizeof error->message)) return false;
    }
    return ce_lex_plan(&t->g,&t->plan,error);
}

static bool scan(Test *t, CeTokens *out, CeError *error) {
    if (t->mode==DIRECT) return ce_lex(&t->g,t->source,out,error);
    if (t->mode==PREPARED) return ce_dfa_lex(&t->g,&t->dfa,t->source,out,error);
    CeLexRun run={0};
    if (!ce_lex_begin(&run,&t->plan,t->source,error)) return false;
    if (t->mode==REFERENCE) run.reference=&t->ref.prog;
    CeLexResult result=ce_lex_resume(&run,t->source.len,true,UINT64_MAX,out,error);
    ce_lex_end(&run);
    return result==CE_LEX_COMPLETE;
}

static void show(const CeGrammar *g, CeTokens out) {
    fputs("(Words (",stdout);
    for (size_t j=0;j<out.len;++j) {
        CeToken tok=out.data[j];
        CeSymbol s=g->symbols[tok.symbol];
        if (j) putchar(' ');
        fputs(s.kind==CE_LITERAL ? "(Word " : "(Token ",stdout);
        ce_quote(stdout,s.name);
        printf(" %zu %zu)",tok.offset,tok.offset+tok.text.len);
    }
    puts("))");
}

static bool measure(Test *t, const char *name, const char *grammar, const char *source,
                    const char *path, unsigned repeat, CeError *err) {
    CeText syntax={0};
    if (!ce_read_file(&t->storage,grammar,&syntax,err) ||
        !ce_read_file(&t->storage,source,&t->source,err)) return false;
    allocations=0;
    uint64_t begin=now();
    if (!prepare(t,syntax,path,err)) return false;
    uint64_t setup=now()-begin, init_allocs=allocations;
    CeTokens out={0};
    uint64_t start=now();
    bool ok=scan(t,&out,err);
    uint64_t cold=now()-start;
    if (!ok) {
        if (repeat || strncmp(err->message,"no lexical rule accepts byte",28)) return false;
        printf("(NoWord %zu)\n",err->offset);
        return true;
    }
    size_t tokens=out.len;
    if (!repeat) show(&t->g,out);
    ce_tokens_free(&out);
    if (!repeat) return true;
    uint64_t before=instructions();
    allocations=0;
    start=now();
    for (unsigned i=0;i<repeat;++i) {
        if (!scan(t,&out,err)) return false;
        if (out.len!=tokens) return ce_error(err,0,"unstable token count");
        ce_tokens_free(&out);
    }
    uint64_t elapsed=now()-start, after=instructions();
    printf("%s %zu %zu %" PRIu64 " %" PRIu64 " %" PRIu64 " %.1f %.2f ",
           t->plan.frozen ? "frozen" : name,t->source.len,tokens,setup,init_allocs,cold,
           (double)elapsed/repeat,(double)allocations/repeat);
    if (after>before && before && t->source.len)
        printf("%.2f\n",(double)(after-before)/repeat/t->source.len);
    else puts("unavailable");
    return true;
}

int main(int argc, char **argv) {
    if (argc!=6) {
        fputs("arguments: direct|dfa|reference|native|compiled GRAMMAR INPUT MACHINE REPEAT\n",stderr);
        return 2;
    }
    Test t={0};
    if (!strcmp(argv[1],"direct")) t.mode=DIRECT;
    else if (!strcmp(argv[1],"dfa")) t.mode=PREPARED;
    else if (!strcmp(argv[1],"reference")) t.mode=REFERENCE;
    else if (!strcmp(argv[1],"native")) t.mode=NATIVE;
    else if (!strcmp(argv[1],"compiled")) t.mode=COMPILED;
    else return 2;
    char *end;
    unsigned long n=strtoul(argv[5],&end,10);
    if (!argv[5][0] || *end || n>UINT32_MAX) return 2;
    CeError err={{0},0};
    bool ok=measure(&t,argv[1],argv[2],argv[3],argv[4],(unsigned)n,&err);
    if (!ok) fprintf(stderr,"%s: byte %zu: %s\n",argv[1],err.offset,err.message);
    ce_dfa_free(&t.dfa);
    ce_lex_plan_free(&t.plan);
    ce_grammar_free(&t.g);
    ce_arena_free(&t.storage);
    tisa_program_free(&t.ref);
    return ok ? 0 : 1;
}
