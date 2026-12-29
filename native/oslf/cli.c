#define _POSIX_C_SOURCE 200809L
#include "oslf.h"
#include "evidence.h"
#include "internal.h"
#include "../mam/cetta_mam_parallel_prefix.h"
#include "../../src/deep_call.h"
#include <stdlib.h>
#include <errno.h>
#include <pthread.h>
#include <unistd.h>

/* Parsing the generated .module is lazy. All readers of the same
 * installation share the resulting immutable declarations. No worker
 * holds the lock during type checking, search or output. */
struct PredicateCache {
    pthread_mutex_t lock;
    CeArena arena;
    Theory signature;
    bool ready;
};

struct CettaOslf { Oslf core; struct PredicateCache cache; CettaGslt *language; };

bool oslf_predicate_signature(Oslf *o, Theory *predicates) {
    struct PredicateCache *cache=o->predicates;
    if (!cache || pthread_mutex_lock(&cache->lock)) return oslf_read_predicate_module(o,predicates);
    if (!cache->ready) {
        Oslf compiler=*o;
        compiler.arena=(CeArena){0};
        Theory signature={0};
        if (oslf_read_predicate_module(&compiler,&signature)) {
            cache->arena=compiler.arena;
            cache->signature=signature;
            cache->ready=true;
        } else {
            ce_arena_free(&compiler.arena);
            o->error=compiler.error;
        }
    }
    bool ok=cache->ready;
    if (ok) *predicates=cache->signature;
    pthread_mutex_unlock(&cache->lock);
    return ok;
}

static bool diagnostic(Oslf *o, FILE *err) {
    fprintf(err,"oslf: refused at byte %zu: %s\n",o->error.offset,o->error.message);
    return false;
}

static bool published(FILE *out) {
    return fflush(out)==0 && !ferror(out);
}

CettaOslf *cetta_oslf_open(const char *file, FILE *err) {
    return cetta_oslf_open_with(file,(CettaOslfReading){0},err);
}

/* Consume one reference. An installation created from a file may
 * supply private relation tables. A shared presentation has only its
 * declared readings and all of its observers see the same language. */
static CettaOslf *installation(CettaGslt *language, const char *tables, const char *via, FILE *err) {
    if (!language) return NULL;
    CettaOslf *t=calloc(1,sizeof(*t));
    if (!t) {
        fputs("oslf: cannot allocate a presentation\n",err);
        cetta_gslt_close(language);
        return NULL;
    }
    t->language=language;
    if (tables) t->core.tables=ce_format(&t->core.arena,"%s",tables);
    if (via) t->core.via=ce_format(&t->core.arena,"%s",via);
    if (oslf_attach(&t->core,language)) {
        if (!pthread_mutex_init(&t->cache.lock,NULL)) t->core.predicates=&t->cache;
        return t;
    }
    diagnostic(&t->core,err);
    cetta_oslf_close(t);
    return NULL;
}

CettaOslf *cetta_oslf_from_gslt(CettaGslt *language, FILE *err) {
    if (!err || !cetta_gslt_retain(language)) return NULL;
    return installation(language,NULL,NULL,err);
}

CettaOslf *cetta_oslf_open_with(const char *file, CettaOslfReading reading, FILE *err) {
    if (!file || !err) return NULL;
    CettaGsltReading interpretation={reading.allocate,reading.reflect};
    return installation(oslf_read_language(file,interpretation,err),reading.tables,reading.via,err);
}

CettaOslf *cetta_oslf_open_sources(const CettaOslfSource *sources, size_t count, const char *theory,
                                   CettaOslfReading reading, FILE *err) {
    if (!err) return NULL;
    if (!sources || !count || count>SIZE_MAX/sizeof(char *) || reading.tables) {
        fputs("oslf: expected source texts without a file-backed table\n",err);
        return NULL;
    }
    CettaGsltReading interpretation={reading.allocate,reading.reflect};
    CettaGslt *language=cetta_gslt_open_sources(sources,count,theory,interpretation,err);
    return installation(language,NULL,reading.via,err);
}

void cetta_oslf_close(CettaOslf *t) {
    if (!t) return;
    if (t->core.predicates) pthread_mutex_destroy(&t->cache.lock);
    ce_arena_free(&t->cache.arena);
    ce_arena_free(&t->core.arena);
    cetta_gslt_close(t->language);
    free(t);
}

/* A reader borrows the grammar and the two installed theories. It keeps
 * its own diagnostics, provider snapshot and short-lived allocations. */
static Oslf reader(const CettaOslf *t) {
    Oslf local=t->core;
    local.arena=(CeArena){0};
    local.error=(CeError){0};
    return local;
}

static bool describe(const CettaOslf *t, FILE *out, void (*emit)(Oslf *,FILE *)) {
    if (!t || !out) return false;
    Oslf local=reader(t);
    emit(&local,out);
    ce_arena_free(&local.arena);
    return published(out);
}

bool cetta_oslf_image(const CettaOslf *t, FILE *out) {
    return describe(t,out,oslf_print_image);
}

bool cetta_oslf_predicates(const CettaOslf *t, FILE *out) {
    return describe(t,out,oslf_print_vocabulary);
}

static bool snapshot(Oslf *o, const char *defs) {
    if (!defs) return true;
    if (!ce_read_file(&o->arena,defs,&o->definitions,&o->error)) return false;
    if (memchr(o->definitions.data,0,o->definitions.len))
        return ce_error(&o->error,0,"embedded zero in definition table");
    return true;
}

bool cetta_oslf_program(const CettaOslf *t, const char *defs, size_t work, FILE *out, FILE *err) {
    if (!t || !work || !out || !err) return false;
    Oslf local=reader(t);
    bool ok=snapshot(&local,defs) && oslf_program(&local,work,out);
    ce_arena_free(&local.arena);
    return ok ? published(out) : diagnostic(&local,err);
}

bool cetta_oslf_query(const CettaOslf *t, const char *query, const char *term, const size_t *rounds,
                      size_t count, size_t work, const char *defs, FILE *out, FILE *err) {
    return out && cetta_oslf_decide(t,query,term,rounds,count,work,defs,out,err)!=CETTA_OSLF_ERROR;
}

CettaOslfVerdict cetta_oslf_decide(const CettaOslf *t, const char *query, const char *term,
                                   const size_t *rounds, size_t count, size_t work,
                                   const char *defs, FILE *out, FILE *err) {
    if (!t || !err || !query || !term || !rounds) return CETTA_OSLF_ERROR;
    if (!count || !work) { fputs("oslf: expected a budget and positive work cap\n",err); return CETTA_OSLF_ERROR; }
    for (size_t i=1;i<count;++i) if (rounds[i]<rounds[i-1]) {
        fputs("oslf: budgets must be nondecreasing\n",err);
        return CETTA_OSLF_ERROR;
    }
    Oslf local=reader(t);
    CettaOslfVerdict status=snapshot(&local,defs)?
        oslf_ask(&local,query,term,rounds,count,work,out):CETTA_OSLF_ERROR;
    ce_arena_free(&local.arena);
    if (status==CETTA_OSLF_ERROR) diagnostic(&local,err);
    else if (out && !published(out)) return CETTA_OSLF_ERROR;
    return status;
}

static int usage(FILE *out) {
    fputs("usage: oslf [--ntt | --ntt-module] FILE.module[#Theory]\n"
          "       oslf --transform FILE.module[#Theory] [definitions=FILE] [work=N]\n"
          "       oslf --ntt FILE.tcalc\n"
          "       oslf --run FILE.tcalc [EVIDENCE.json] [threads=N]\n"
          "       oslf --quorum FILE.module [faults=N]\n"
          "       oslf --quorum-relay FILE.module [EVIDENCE.json] [faults=N]\n"
          "       oslf --protocol PLAN [select=NAME] [limit=FIELD:N ...] [work=N]\n"
          "       oslf FILE.module[#Theory] FORMULA TERM [ROUNDS ...] [work=N] [definitions=FILE]\n"
          "          expect=established|refuted|suspended checks the last answer\n"
          "       oslf --batch FILE.module[#Theory] [threads=N] [work=N] [definitions=FILE]\n"
          "          standard input, one question per line: FORMULA | TERM | ROUNDS\n"
          "       module readings (optional): allocate=RELATION reflect=RULE\n"
          "          tables=FILE via=RELATION:REQUEST\n"
          "       oslf Levels.module '(mu X (or (is High) (dia X)))' Low 0 1 2\n",out);
    return out==stdout ? 0 : 2;
}

static bool number(const char *s, size_t *v) {
    if (!*s || strspn(s,"0123456789")!=strlen(s)) return false;
    errno=0;
    *v=strtoul(s,NULL,10);
    return !errno;
}

typedef struct {
    char *text, *json;
    size_t capacity, length, bytes;
    CettaOslfVerdict verdict;
    CeError error;
} BatchItem;

typedef struct {
    Oslf snapshot;
    BatchItem *items;
    const CettaOslfQuestion *questions;
    bool evidence;
    size_t work;
} Batch;

static char *field_end(char *s) {
    bool quoted=false;
    for (;*s;++s) {
        if (quoted && *s=='\\' && s[1]) { ++s; continue; }
        if (*s=='"') quoted=!quoted;
        if (!quoted && *s=='|') { *s=0; return s+1; }
    }
    return NULL;
}

static bool read_question(BatchItem *q, CettaOslfQuestion *question) {
    if (memchr(q->text,0,q->length)) return ce_error(&q->error,0,"embedded zero in question");
    char *term=field_end(q->text), *budget=term?field_end(term):NULL;
    if (!budget) return ce_error(&q->error,0,"expected FORMULA | TERM | ROUNDS");
    budget+=strspn(budget," \t");
    size_t end=strcspn(budget," \t\r\n");
    if (budget[end+strspn(budget+end," \t\r\n")]) return ce_error(&q->error,0,"invalid round count");
    budget[end]=0;
    if (!number(budget,&question->rounds)) return ce_error(&q->error,0,"invalid round count");
    question->formula=q->text;
    question->term=term;
    return true;
}

static bool batch_item(void *worker, void *context, size_t index) {
    (void)worker;
    Batch *batch=context;
    BatchItem *q=&batch->items[index];
    CettaOslfQuestion query;
    if (batch->questions) query=batch->questions[index];
    else if (!read_question(q,&query)) return false;
    if (!query.formula || !query.term) return ce_error(&q->error,0,"expected a formula and a term");
    FILE *result=batch->evidence?open_memstream(&q->json,&q->bytes):NULL;
    if (batch->evidence && !result) return ce_error(&q->error,0,"cannot open answer stream");
    Oslf local=batch->snapshot;
    local.arena=(CeArena){0};
    q->verdict=oslf_ask(&local,query.formula,query.term,&query.rounds,1,batch->work,result);
    ce_arena_free(&local.arena);
    q->error=local.error;
    if (result && fclose(result)) return ce_error(&q->error,0,"cannot finish answer stream");
    return q->verdict!=CETTA_OSLF_ERROR;
}

static bool run_batch(const CettaOslf *t, FILE *in, const CettaOslfQuestion *questions,
                      size_t remaining, CettaOslfVerdict *verdicts, size_t work,
                      const char *defs, uint32_t workers, FILE *out, FILE *err) {
    if (!t || !work || !workers || !err) return false;
    Batch batch={.snapshot=reader(t),.questions=questions,.work=work,.evidence=out!=NULL};
    if (!in) {
        if (!remaining) return true;
        if (!questions || !verdicts) return false;
        if (workers>remaining) workers=(uint32_t)remaining;
        for (size_t i=0;i<remaining;++i) verdicts[i]=CETTA_OSLF_ERROR;
    }
    if (in==stdin && same(defs,"-")) {
        fputs("oslf: standard input already supplies the questions\n",err);
        return false;
    }
    if (!snapshot(&batch.snapshot,defs)) {
        ce_arena_free(&batch.snapshot.arena);
        return diagnostic(&batch.snapshot,err);
    }
    long cpus=sysconf(_SC_NPROCESSORS_ONLN);
    if (cpus<=0) workers=1;
    else if ((unsigned long)cpus<workers) workers=(uint32_t)cpus;
    CettaMamParallelPool *pool=workers>1 ?
        cetta_mam_parallel_pool_create(workers,cetta_deep_call_stack(),NULL,NULL,NULL) : NULL;
    size_t capacity=pool?(size_t)cetta_mam_parallel_pool_size(pool)*2:1;
    BatchItem single={0};
    batch.items=pool?calloc(capacity,sizeof(*batch.items)):NULL;
    if (!batch.items) { batch.items=&single; capacity=1; }
    bool ok=true;
    while (ok && (in || remaining)) {
        size_t count=remaining<capacity?remaining:capacity;
        while (in && count<capacity) {
            BatchItem *q=&batch.items[count];
            ssize_t len=getline(&q->text,&q->capacity,in);
            if (len<0) break;
            q->length=(size_t)len;
            ++count;
        }
        if (!count) {
            ok=feof(in) && !ferror(in);
            if (!ok) fputs("oslf: cannot read questions\n",err);
            break;
        }
        size_t failure=pool ? cetta_mam_parallel_wave_run(pool,count,&batch,batch_item) :
            (batch_item(NULL,&batch,0)?SIZE_MAX:0);
        /* Publish only the ordered successful prefix. Speculative answers
         * after the first refusal are discarded even if already finished. */
        for (size_t i=0;i<count;++i) {
            BatchItem *q=&batch.items[i];
            if (ok && i<failure) {
                if (verdicts) verdicts[i]=q->verdict;
                if (out) ok=fwrite(q->json,1,q->bytes,out)==q->bytes;
            }
            if (ok && i==failure) {
                batch.snapshot.error=q->error;
                ok=diagnostic(&batch.snapshot,err);
            }
            free(q->json); q->json=NULL; q->bytes=0;
        }
        if (!in) {
            batch.questions+=count;
            verdicts+=count;
            remaining-=count;
        }
    }
    cetta_mam_parallel_pool_destroy(pool);
    for (size_t i=0;i<capacity;++i) free(batch.items[i].text);
    if (batch.items!=&single) free(batch.items);
    ce_arena_free(&batch.snapshot.arena);
    return (!out || published(out)) && ok;
}

bool cetta_oslf_decide_many(const CettaOslf *t, const CettaOslfQuestion *questions,
                            size_t count, CettaOslfVerdict *verdicts, size_t work,
                            const char *defs, uint32_t workers, FILE *out, FILE *err) {
    return run_batch(t,NULL,questions,count,verdicts,work,defs,workers,out,err);
}

bool cetta_oslf_batch(const CettaOslf *t, FILE *in, size_t work, const char *defs,
                      uint32_t workers, FILE *out, FILE *err) {
    return in && out && run_batch(t,in,NULL,0,NULL,work,defs,workers,out,err);
}

int cetta_oslf_main(int argc, char **argv) {
    if (argc==2 && same(argv[1],"--help")) return usage(stdout);
    if (argc>1) {
        int status=oslf_evidence_main(argc,argv);
        if (status>=0) return status;
    }
    if (argc>=3 && same(argv[1],"--protocol")) return oslf_protocol(argv[2],argc-3,argv+3,stdout);
    bool image=argc>1 && same(argv[1],"--ntt");
    bool vocabulary=argc>1 && same(argv[1],"--ntt-module");
    bool transform=argc>1 && same(argv[1],"--transform");
    bool many=argc>1 && same(argv[1],"--batch");
    bool emit=image || transform || vocabulary;
    if (argc<(emit || many ? 3 : 4)) return usage(stderr);
    size_t count=0, work=100000, workers=0;
    CettaOslfReading reading={0};
    const char *defs=NULL, *expect=NULL;
    size_t *rounds=calloc((size_t)argc,sizeof(size_t));
    if (!rounds) return 1;
    for (int i=many || emit ? 3 : 4;i<argc;++i) {
        if (!strncmp(argv[i],"allocate=",9) && !reading.allocate && argv[i][9]) {
            reading.allocate=argv[i]+9;
            continue;
        } else if (!strncmp(argv[i],"reflect=",8) && !reading.reflect && argv[i][8]) {
            reading.reflect=argv[i]+8;
            continue;
        } else if (!strncmp(argv[i],"tables=",7) && !reading.tables && argv[i][7]) {
            if (many && same(argv[i]+7,"-")) { free(rounds); return usage(stderr); }
            reading.tables=argv[i]+7;
            continue;
        } else if (!strncmp(argv[i],"via=",4) && !reading.via && argv[i][4]) {
            reading.via=argv[i]+4;
            continue;
        } else if ((!emit || transform) && !strncmp(argv[i],"definitions=",12) && !defs && argv[i][12]) {
            defs=argv[i]+12;
            continue;
        } else if (many && !workers && !strncmp(argv[i],"threads=",8)) {
            if (number(argv[i]+8,&workers) && workers && workers<=UINT32_MAX) continue;
        } else if ((!emit || transform) && !strncmp(argv[i],"work=",5)) {
            if (number(argv[i]+5,&work) && work) continue;
        } else if (!many && !emit && !expect && !strncmp(argv[i],"expect=",7)) {
            expect=argv[i]+7;
            if (same(expect,"established") || same(expect,"refuted") || same(expect,"suspended")) continue;
        } else if (!many && !emit && number(argv[i],&rounds[count])) {
            ++count;
            continue;
        }
        free(rounds);
        return usage(stderr);
    }
    if (!count) rounds[count++]=4;
    CettaOslf *t=cetta_oslf_open_with(argv[emit || many ? 2 : 1],reading,stderr);
    int status=0;
    if (!t) status=2;
    else if (image) status=cetta_oslf_image(t,stdout)?0:1;
    else if (vocabulary) status=cetta_oslf_predicates(t,stdout)?0:1;
    else if (transform) status=cetta_oslf_program(t,defs,work,stdout,stderr)?0:2;
    else if (many) status=cetta_oslf_batch(t,stdin,work,defs,workers?(uint32_t)workers:1,stdout,stderr)?0:2;
    else {
        CettaOslfVerdict result=cetta_oslf_decide(t,argv[2],argv[3],rounds,count,work,defs,stdout,stderr);
        if (result==CETTA_OSLF_ERROR) status=2;
        else if (expect && !same(expect,cetta_oslf_verdict(result))) {
            fprintf(stderr,"oslf: expected %s at %zu rounds, got %s\n",expect,rounds[count-1],cetta_oslf_verdict(result));
            status=1;
        }
    }
    cetta_oslf_close(t);
    free(rounds);
    return published(stdout)?status:1;
}
