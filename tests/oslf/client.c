/* A C client shares a frozen installation among callers. Inject failures
 * at pool creation to exercise the serial fallback and ordered refusal. */
#define _POSIX_C_SOURCE 200809L
#include "oslf.h"

#include <errno.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

#define CHECK(test) do { if (!(test)) { fprintf(stderr, "check failed at %d: %s\n", __LINE__, #test); exit(1); } } while (0)

static atomic_uint attempts;
static atomic_uint refuse;

int __real_pthread_create(pthread_t *, const pthread_attr_t *, void *(*)(void *), void *);
int __wrap_pthread_create(pthread_t *thread, const pthread_attr_t *attr, void *(*fn)(void *), void *arg) {
    if (atomic_fetch_add(&attempts,1)+1==atomic_load(&refuse)) return EAGAIN;
    return __real_pthread_create(thread,attr,fn,arg);
}

typedef struct {
    const CettaOslf *theory;
    const char *input;
    bool expect;
    uint32_t workers;
    char *result, *errors;
} Trial;

static void *batch(void *ptr) {
    Trial *t=ptr;
    char *source=strdup(t->input);
    CHECK(source);
    FILE *in=fmemopen(source,strlen(source),"r");
    size_t n,e;
    FILE *out=open_memstream(&t->result,&n);
    FILE *err=open_memstream(&t->errors,&e);
    CHECK(in && out && err);
    CHECK(cetta_oslf_batch(t->theory,in,100000,NULL,t->workers,out,err)==t->expect);
    CHECK(!fclose(out) && !fclose(err) && !fclose(in));
    free(source);
    return NULL;
}

static void compare(Trial *ref, Trial *actual) {
    CHECK(!strcmp(ref->result,actual->result));
    CHECK(!strcmp(ref->errors,actual->errors));
    free(actual->result);
    free(actual->errors);
}

static void run(const CettaOslf *theory, const char *input, bool good) {
    Trial ref={.theory=theory,.input=input,.expect=good,.workers=1};
    batch(&ref);
    CHECK(strstr(ref.result,"established") && (good ? !*ref.errors : strstr(ref.errors,"refused")!=NULL));
    for (unsigned i=1;i<=2;++i) {
        Trial t={.theory=theory,.input=input,.expect=good,.workers=4};
        atomic_store(&attempts,0);
        atomic_store(&refuse,i);
        batch(&t);
        if (sysconf(_SC_NPROCESSORS_ONLN)>(long)i) CHECK(atomic_load(&attempts)>=i);
        compare(&ref,&t);
    }
    atomic_store(&refuse,0);
    pthread_t workers[3];
    Trial jobs[3];
    for (unsigned i=0;i<3;++i) {
        jobs[i]=(Trial){.theory=theory,.input=input,.expect=good,.workers=i+1};
        CHECK(!pthread_create(&workers[i],NULL,batch,&jobs[i]));
    }
    for (unsigned i=0;i<3;++i) {
        CHECK(!pthread_join(workers[i],NULL));
        compare(&ref,&jobs[i]);
    }
    free(ref.result);
    free(ref.errors);
}

static void short_outputs(const CettaOslf *t) {
    char row[]="top | PZero | 0\n";
    size_t bound=2;
    for (unsigned buffered=0;buffered<2;++buffered) for (unsigned op=0;op<6;++op) {
        char buffer[23];
        FILE *sink=fmemopen(buffer,sizeof(buffer),"w");
        CHECK(sink);
        if (!buffered) CHECK(!setvbuf(sink,NULL,_IONBF,0));
        if (op==0) CHECK(!cetta_oslf_image(t,sink));
        if (op==5) CHECK(!cetta_oslf_predicates(t,sink));
        if (op==1) CHECK(!cetta_oslf_program(t,NULL,1000,sink,stderr));
        if (op==2) CHECK(!cetta_oslf_query(t,"top","PZero",&bound,1,1000,NULL,sink,stderr));
        if (op==3) {
            FILE *input=fmemopen(row,strlen(row),"r");
            CHECK(input);
            CHECK(!cetta_oslf_batch(t,input,1000,NULL,2,sink,stderr));
            CHECK(!fclose(input));
        }
        if (op==4) {
            CettaOslfQuestion q={"top","PZero",0};
            CettaOslfVerdict v;
            CHECK(!cetta_oslf_decide_many(t,&q,1,&v,1000,NULL,2,sink,stderr));
        }
        CHECK(ferror(sink));
        fclose(sink);
    }
}

static void typed_questions(const CettaOslf *t, const char *term) {
    enum { count=19, first_bad=11 };
    CettaOslfQuestion queries[count];
    CettaOslfVerdict answers[count], reference[count];
    char *serial=NULL;
    size_t bytes=0;
    FILE *one=open_memstream(&serial,&bytes);
    CHECK(one);
    for (size_t i=0;i<count;++i) {
        queries[i]=(CettaOslfQuestion){i%3==2?"(box bot)":"(dia top)",term,i%3};
        reference[i]=cetta_oslf_decide(t,queries[i].formula,term,&queries[i].rounds,1,10000,NULL,one,stderr);
        CHECK(reference[i]==(i%3==0?CETTA_OSLF_SUSPENDED:i%3==1?CETTA_OSLF_ESTABLISHED:CETTA_OSLF_REFUTED));
    }
    CHECK(!fclose(one));
    CHECK(cetta_oslf_decide_many(t,NULL,0,NULL,10000,NULL,4,NULL,stderr));
    CHECK(!cetta_oslf_decide_many(t,queries,count,answers,10000,NULL,0,NULL,stderr));
    for (uint32_t threads=1;threads<=4;threads*=2) {
        char *parallel=NULL;
        size_t written=0;
        FILE *many=open_memstream(&parallel,&written);
        CHECK(many);
        CHECK(cetta_oslf_decide_many(t,queries,count,answers,10000,NULL,threads,many,stderr));
        CHECK(!fclose(many) && written==bytes && !memcmp(serial,parallel,bytes));
        for (size_t i=0;i<count;++i) CHECK(reference[i]==answers[i]);
        free(parallel);
    }
    free(serial);
    atomic_store(&attempts,0);
    atomic_store(&refuse,1);
    CHECK(cetta_oslf_decide_many(t,queries,count,answers,10000,NULL,4,NULL,stderr));
    atomic_store(&refuse,0);
    for (size_t i=0;i<count;++i) CHECK(reference[i]==answers[i]);
    queries[first_bad].term="unknown";
    queries[first_bad+1].formula=NULL;
    FILE *errors=tmpfile();
    CHECK(errors);
    for (uint32_t threads=1;threads<=4;threads*=2) {
        CHECK(!cetta_oslf_decide_many(t,queries,count,answers,10000,NULL,threads,NULL,errors));
        for (size_t i=0;i<count;++i) CHECK(answers[i]==(i<first_bad?reference[i]:CETTA_OSLF_ERROR));
    }
    CHECK(!fclose(errors));
}

static void supplied_sources(void) {
    char library[]="Module Lib { Theory Base() { Types { State; } Terms { \"A\" . |- : State; } } }";
    char entry[]="import \"../Lib.module\" as lib Module Entry { Theory Both() { lib.Base() "
                 "Terms { \"B\" . |- : State; } Rewrites { Action : \"A\" ~> \"B\"; } } theory Both() }";
    CettaOslfSource docs[]={
        {"app/Entry.module",entry,sizeof(entry)-1},
        {"./Lib.module",library,sizeof(library)-1},
        {"Lib.module",library,sizeof(library)-1}
    };
    CettaOslfReading plain={0};
    FILE *errors=tmpfile();
    CHECK(errors);
    CHECK(!cetta_oslf_open_sources(docs,1,NULL,plain,errors));
    CHECK(!cetta_oslf_open_sources(docs,3,NULL,plain,errors));
    CHECK(!cetta_oslf_open_sources(docs,2,NULL,(CettaOslfReading){.tables="-"},errors));
    CHECK(!cetta_oslf_open_sources(docs,2,"Missing",plain,errors));
    CettaOslf *t=cetta_oslf_open_sources(docs,2,NULL,plain,stderr);
    CHECK(t);
    CettaGslt *language=cetta_gslt_open_sources(docs,2,NULL,(CettaGsltReading){0},stderr);
    CHECK(language && !strcmp(cetta_gslt_name(language),"Both"));
    memset(library,' ',sizeof(library));
    memset(entry,' ',sizeof(entry));
    CettaOslf *first=cetta_oslf_from_gslt(language,stderr);
    CettaOslf *second=cetta_oslf_from_gslt(language,stderr);
    CHECK(first && second);
    cetta_gslt_close(language);
    size_t depth=1;
    CHECK(cetta_oslf_decide(t,"(dia (is B))","A",&depth,1,1000,NULL,NULL,stderr)==CETTA_OSLF_ESTABLISHED);
    cetta_oslf_close(t);
    CHECK(cetta_oslf_decide(first,"(dia (rule Action) top)","A",&depth,1,1000,NULL,NULL,stderr)==CETTA_OSLF_ESTABLISHED);
    cetta_oslf_close(first);
    CHECK(cetta_oslf_decide(second,"(box bot)","A",&depth,1,1000,NULL,NULL,stderr)==CETTA_OSLF_REFUTED);
    cetta_oslf_close(second);
    CHECK(!fclose(errors));
}

int main(void) {
    supplied_sources();
    const char *base="tests/tcalc/modules/gslt/RhoWithNew.module";
    CettaOslfReading choice={.allocate="FreshAtom",.reflect="Comm"};
    CettaOslf *t=cetta_oslf_open_with(base,choice,stderr);
    CHECK(t);
    size_t rounds[]={0,1,2};
    const char *alloc="(Config World0 (PNew (lam (PDrop (bvar 0)))))";
    CHECK(cetta_oslf_decide(t,"(dia top)",alloc,rounds,1,10000,NULL,NULL,stderr)==CETTA_OSLF_SUSPENDED);
    CHECK(cetta_oslf_decide(t,"(dia top)",alloc,rounds,3,10000,NULL,NULL,stderr)==CETTA_OSLF_ESTABLISHED);
    CHECK(cetta_oslf_decide(t,"(box bot)",alloc,rounds,3,10000,NULL,NULL,stderr)==CETTA_OSLF_REFUTED);
    typed_questions(t,alloc);
    const char *good=
        "(split:PPar empty:PPar (single:PPar empty:PPar)) | PZero | 0\n"
        "(built:PInput top:Name (lam x (built:PDrop (bound:Name (bvar 0))))) | "
        "(PInput (NQuote PZero) (lam y (PDrop (bvar 0)))) | 0\n"
        "(dia top) | (Config World0 (PNew (lam (PDrop (bvar 0))))) | 2\n"
        "(dia (is PZero)) | (bag (PInput (NQuote PZero) (lam (PDrop (bvar 0)))) (POutput (NQuote PZero) PZero)) | 2\n"
        "(single bag (is PZero)) | PZero | 0\n"
        "(box bot) | (Config World0 (PNew (lam (PDrop (bvar 0))))) | 1\n";
    run(t,good,true);
    const char *bad="top | PZero | 0\n(dia Forbidden) | PZero | 2\ntop | Unknown | 3\nbad\n";
    run(t,bad,false);
    FILE *image=tmpfile();
    CHECK(image);
    CHECK(cetta_oslf_image(t,image));
    CHECK(cetta_oslf_query(t,"(box bot)","PZero",rounds,3,2000,NULL,image,stderr));
    CHECK(cetta_oslf_program(t,NULL,1000,image,stderr));
    CHECK(!fclose(image));
    short_outputs(t);
    cetta_oslf_close(t);
    puts("Concurrent C clients, worker setup refusals and ordered publication passed");
    return 0;
}
