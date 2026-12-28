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

struct CettaOslf { Oslf core; struct PredicateCache cache; };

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

CettaOslf *cetta_oslf_open_with(const char *file, CettaOslfReading reading, FILE *err) {
    if (!file || !err) return NULL;
    CettaOslf *t=calloc(1,sizeof(*t));
    if (!t) { fputs("oslf: cannot allocate a presentation\n",err); return NULL; }
    if (reading.allocate) t->core.allocate=ce_format(&t->core.arena,"%s",reading.allocate);
    if (reading.reflect) t->core.reflect=ce_format(&t->core.arena,"%s",reading.reflect);
    if (reading.tables) t->core.tables=ce_format(&t->core.arena,"%s",reading.tables);
    if (reading.via) t->core.via=ce_format(&t->core.arena,"%s",reading.via);
    if (oslf_load(&t->core,file)) {
        if (!pthread_mutex_init(&t->cache.lock,NULL)) t->core.predicates=&t->cache;
        return t;
    }
    diagnostic(&t->core,err);
    cetta_oslf_close(t);
    return NULL;
}

void cetta_oslf_close(CettaOslf *t) {
    if (!t) return;
    if (t->core.predicates) pthread_mutex_destroy(&t->cache.lock);
    ce_arena_free(&t->cache.arena);
    ce_grammar_free(&t->core.grammar);
    ce_arena_free(&t->core.arena);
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

bool cetta_oslf_image(const CettaOslf *t, FILE *out) {
    if (!t || !out) return false;
    Oslf local=reader(t);
    oslf_print_image(&local,out);
    ce_arena_free(&local.arena);
    return published(out);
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
    if (!t || !out || !err || !query || !term || !rounds) return false;
    if (!count || !work) { fputs("oslf: expected a budget and positive work cap\n",err); return false; }
    for (size_t i=1;i<count;++i) if (rounds[i]<rounds[i-1]) {
        fputs("oslf: budgets must be nondecreasing\n",err);
        return false;
    }
    Oslf local=reader(t);
    bool ok=snapshot(&local,defs) && oslf_ask(&local,query,term,rounds,count,work,out);
    ce_arena_free(&local.arena);
    return ok ? published(out) : diagnostic(&local,err);
}

static int usage(FILE *out) {
    fputs("usage: oslf [--ntt | --ntt-module] FILE.module[#Theory]\n"
          "       oslf --transform FILE.module[#Theory] [definitions=FILE] [work=N]\n"
          "       oslf --ntt FILE.tcalc\n"
          "       oslf --run FILE.tcalc [EVIDENCE.json] [threads=N]\n"
          "       oslf --quorum FILE.module [faults=N]\n"
          "       oslf --quorum-relay FILE.module [EVIDENCE.json] [faults=N]\n"
          "       oslf --protocol PLAN  (emit a .module for a Cesta v1 plan)\n"
          "       oslf FILE.module[#Theory] FORMULA TERM [ROUNDS ...] [work=N] [definitions=FILE]\n"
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
    CeError error;
} BatchItem;

typedef struct {
    Oslf snapshot;
    BatchItem *items;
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

static bool batch_item(void *worker, void *context, size_t index) {
    (void)worker;
    Batch *batch=context;
    BatchItem *q=&batch->items[index];
    if (memchr(q->text,0,q->length)) return ce_error(&q->error,0,"embedded zero in question");
    char *term=field_end(q->text), *budget=term?field_end(term):NULL;
    size_t rounds;
    if (!budget) return ce_error(&q->error,0,"expected FORMULA | TERM | ROUNDS");
    budget+=strspn(budget," \t");
    size_t end=strcspn(budget," \t\r\n");
    if (budget[end+strspn(budget+end," \t\r\n")]) return ce_error(&q->error,0,"invalid round count");
    budget[end]=0;
    if (!number(budget,&rounds)) return ce_error(&q->error,0,"invalid round count");
    FILE *result=open_memstream(&q->json,&q->bytes);
    if (!result) return ce_error(&q->error,0,"cannot open answer stream");
    Oslf local=batch->snapshot;
    local.arena=(CeArena){0};
    bool ok=oslf_ask(&local,q->text,term,&rounds,1,batch->work,result);
    ce_arena_free(&local.arena);
    q->error=local.error;
    if (fclose(result)) return ce_error(&q->error,0,"cannot finish answer stream");
    return ok;
}

bool cetta_oslf_batch(const CettaOslf *t, FILE *in, size_t work, const char *defs,
                      uint32_t workers, FILE *out, FILE *err) {
    if (!t || !in || !work || !workers || !out || !err) return false;
    Batch batch={.snapshot=reader(t),.work=work};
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
    while (ok) {
        size_t count=0;
        while (count<capacity) {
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
            if (ok && i<failure) ok=fwrite(q->json,1,q->bytes,out)==q->bytes;
            if (ok && i==failure) {
                batch.snapshot.error=q->error;
                ok=diagnostic(&batch.snapshot,err);
            }
            free(q->json); q->json=NULL; q->bytes=0;
        }
    }
    cetta_mam_parallel_pool_destroy(pool);
    for (size_t i=0;i<capacity;++i) free(batch.items[i].text);
    if (batch.items!=&single) free(batch.items);
    ce_arena_free(&batch.snapshot.arena);
    return published(out) && ok;
}

int cetta_oslf_main(int argc, char **argv) {
    if (argc==2 && same(argv[1],"--help")) return usage(stdout);
    if (argc>1) {
        int status=oslf_evidence_main(argc,argv);
        if (status>=0) return status;
    }
    if (argc==3 && same(argv[1],"--protocol")) return oslf_protocol(argv[2],stdout);
    bool image=argc>1 && same(argv[1],"--ntt");
    bool vocabulary=argc>1 && same(argv[1],"--ntt-module");
    bool transform=argc>1 && same(argv[1],"--transform");
    bool many=argc>1 && same(argv[1],"--batch");
    bool emit=image || transform || vocabulary;
    if (argc<(emit || many ? 3 : 4)) return usage(stderr);
    size_t count=0, work=100000, workers=0;
    CettaOslfReading reading={0};
    const char *defs=NULL;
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
    else if (vocabulary) oslf_print_vocabulary(&t->core,stdout);
    else if (transform) status=cetta_oslf_program(t,defs,work,stdout,stderr)?0:2;
    else if (many) status=cetta_oslf_batch(t,stdin,work,defs,workers?(uint32_t)workers:1,stdout,stderr)?0:2;
    else if (!cetta_oslf_query(t,argv[2],argv[3],rounds,count,work,defs,stdout,stderr)) status=2;
    cetta_oslf_close(t);
    free(rounds);
    return published(stdout)?status:1;
}
