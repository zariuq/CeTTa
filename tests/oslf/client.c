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

static void advancing_search(void) {
    const char *path="tests/tcalc/modules/oslf/Levels.module";
    CettaOslf *t=cetta_oslf_open(path,stderr);
    char query[]="(dia (dia top))", start[]="Low";
    CettaOslfSearch *s=cetta_oslf_search(query,start);
    CHECK(t && s);
    *query=*start=0;
    CettaOslfReuse reuse={0};
    FILE *errors=tmpfile();
    CHECK(errors);
    CHECK(cetta_oslf_advance(s,t,1,5,NULL,&reuse,NULL,stderr)==CETTA_OSLF_SUSPENDED);
    CHECK(reuse.computed==1 && !reuse.reused);
    CHECK(cetta_oslf_advance(s,t,1,1000,NULL,&reuse,NULL,stderr)==CETTA_OSLF_SUSPENDED);
    CHECK(reuse.dropped==1 && !reuse.reused && reuse.computed==1);
    /* A replacement installation can outlive the one supplying the first step. */
    cetta_oslf_close(t);
    t=cetta_oslf_open(path,stderr);
    char *proof=NULL;
    size_t bytes=0;
    FILE *out=open_memstream(&proof,&bytes);
    CHECK(t && out);
    CHECK(cetta_oslf_advance(s,t,2,2000,NULL,&reuse,out,stderr)==CETTA_OSLF_ESTABLISHED);
    CHECK(!fclose(out) && bytes && reuse.reused==1 && reuse.computed==1 && !reuse.forward_changed);
    const char *goal="(dia (dia top))";
    CHECK(cetta_oslf_replay(t,goal,"Low",proof,bytes,2000,NULL,stderr)==CETTA_OSLF_ESTABLISHED);
    CHECK(cetta_oslf_replay(t,goal,"Low",proof,bytes-4,2000,NULL,errors)==CETTA_OSLF_ERROR);
    CHECK(cetta_oslf_replay(t,goal,"Mid",proof,bytes,2000,NULL,errors)==CETTA_OSLF_ERROR);
    CHECK(cetta_oslf_replay(t,goal,"Low",proof,bytes,10,NULL,errors)==CETTA_OSLF_ERROR);
    CHECK(cetta_oslf_advance(s,t,1,2000,NULL,&reuse,NULL,errors)==CETTA_OSLF_ERROR);
    CHECK(cetta_oslf_advance(s,t,2,1000,NULL,&reuse,NULL,errors)==CETTA_OSLF_ERROR);
    CHECK(cetta_oslf_advance(s,t,2,2000,NULL,&reuse,NULL,stderr)==CETTA_OSLF_ESTABLISHED);
    CHECK(reuse.reused==2 && !reuse.computed && !reuse.dropped);
    const char *around="(and (before (is Low)) (dia (is High)))";
    CettaOslfSearch *both=cetta_oslf_search(around,"Mid");
    CHECK(both && cetta_oslf_advance(both,t,1,2000,NULL,&reuse,NULL,stderr)==CETTA_OSLF_ESTABLISHED);
    cetta_oslf_close(t);

    /* A new step from High changes full coverage but leaves both
     * witnesses of the two diamonds valid. */
    const char extra[]="Module Levels { Theory Levels() { Types { Phase; } "
        "Terms { Phase ::= \"Low\" | \"Mid\" | \"High\"; } "
        "Rewrites { LowMid : Low ~> Mid; MidHigh : Mid ~> High; Again: High ~> Low; } } theory Levels() }";
    CettaOslfSource extended={"Levels.module",extra,sizeof(extra)-1};
    t=cetta_oslf_open_sources(&extended,1,NULL,(CettaOslfReading){0},stderr);
    char *selected=NULL;
    size_t written=0;
    out=open_memstream(&selected,&written);
    CHECK(t && out && cetta_oslf_advance(s,t,2,2000,NULL,&reuse,out,stderr)==CETTA_OSLF_ESTABLISHED);
    CHECK(!fclose(out) && written && strstr(selected,"\"selected\":true") && !strstr(selected,"\"complete\":true"));
    CHECK(reuse.reused==2 && !reuse.computed && !reuse.dropped && reuse.forward_changed);
    CHECK(reuse.attempted_steps==2 && reuse.rechecked_steps==2 && !reuse.witness_declined);
    CHECK(cetta_oslf_replay(t,goal,"Low",selected,written,2000,NULL,stderr)==CETTA_OSLF_ESTABLISHED);
    CHECK(cetta_oslf_advance(s,t,3,2000,NULL,&reuse,NULL,stderr)==CETTA_OSLF_ESTABLISHED);
    CHECK(reuse.reused==2 && reuse.rechecked_steps==2 && !reuse.forward_changed);
    /* Two listings at the same subject have separate directions and
     * must check against their respective programs. */
    char *directions=NULL;
    size_t length=0;
    out=open_memstream(&directions,&length);
    CHECK(out && cetta_oslf_advance(both,t,2,2000,NULL,&reuse,out,stderr)==CETTA_OSLF_ESTABLISHED);
    CHECK(!fclose(out) && strstr(directions,"\"forward\"") && strstr(directions,"\"backward\""));
    CHECK(reuse.rechecked_steps==2 && reuse.forward_changed && reuse.inverse_changed && !reuse.computed);
    CHECK(cetta_oslf_replay(t,around,"Mid",directions,length,2000,NULL,stderr)==CETTA_OSLF_ESTABLISHED);
    free(directions);
    cetta_oslf_search_close(both);
    cetta_oslf_close(t);

    const char changed[]="Module Levels { Theory Levels() { Types { Phase; } "
        "Terms { Phase ::= \"Low\" | \"Mid\" | \"High\"; } "
        "Rewrites { LowMid : Low ~> Mid; } } theory Levels() }";
    CettaOslfSource doc={"Levels.module",changed,sizeof(changed)-1};
    t=cetta_oslf_open_sources(&doc,1,NULL,(CettaOslfReading){0},stderr);
    CHECK(t);
    CHECK(cetta_oslf_replay(t,goal,"Low",proof,bytes,2000,NULL,errors)==CETTA_OSLF_ERROR);
    CHECK(cetta_oslf_replay(t,goal,"Low",selected,written,2000,NULL,errors)==CETTA_OSLF_ERROR);
    CHECK(cetta_oslf_advance(s,t,3,2000,NULL,&reuse,NULL,stderr)==CETTA_OSLF_REFUTED);
    CHECK(reuse.dropped==2 && reuse.computed==2 && !reuse.reused && reuse.forward_changed);
    CHECK(reuse.attempted_steps==2 && reuse.rechecked_steps==1 && reuse.witness_declined);
    CHECK(!fclose(errors));
    free(selected);
    free(proof);
    cetta_oslf_close(t);
    cetta_oslf_search_close(s);
}

static CettaOslf *conditional_steps(const char *blocked, const char *extra) {
    char source[640];
    int bytes=snprintf(source,sizeof(source),
        "Module Guard { Theory Read { Types { Value; } Terms { Value ::= \"X\" | \"Y\" | \"Z\"; } "
        "Judgments { blocked(Value); ready(Value); } Inferences { "
        "Ready(x:Value): if not blocked(x) then ready(x); Ban: blocked(%s); } "
        "Rewrites { Send . x:Value | ready(x) |- x ~> \"Y\"; %s } } theory Read }",blocked,extra);
    CHECK(bytes>0 && (size_t)bytes<sizeof(source));
    CettaOslfSource doc={"Guard.module",source,(size_t)bytes};
    CettaOslf *t=cetta_oslf_open_sources(&doc,1,NULL,(CettaOslfReading){0},stderr);
    CHECK(t);
    return t;
}

static void advancing_steps(void) {
    CettaOslfReuse reuse={0};
    CettaOslf *first=conditional_steps("Y",""), *other=conditional_steps("Z","");
    CettaOslf *changed=conditional_steps("X",""), *more=conditional_steps("Y","Other: X ~> Z;");
    const char *goal="(dia (is Y))";
    CettaOslfSearch *s=cetta_oslf_search(goal,"X");
    CHECK(s && cetta_oslf_advance(s,first,1,1000,NULL,&reuse,NULL,stderr)==CETTA_OSLF_ESTABLISHED);
    char *proof=NULL;
    size_t size=0;
    FILE *out=open_memstream(&proof,&size), *errors=tmpfile();
    CHECK(out && errors && cetta_oslf_advance(s,other,1,1000,NULL,&reuse,out,stderr)==CETTA_OSLF_ESTABLISHED);
    CHECK(!fclose(out) && size && strstr(proof,"selected witnesses") && strstr(proof,"(derivation "));
    CHECK(reuse.reused==1 && !reuse.computed && reuse.rechecked_steps==1 && !reuse.witness_declined);
    CHECK(cetta_oslf_replay(other,goal,"X",proof,size,1000,NULL,stderr)==CETTA_OSLF_ESTABLISHED);
    /* A previously silent guard has gained a witness at X. */
    CHECK(cetta_oslf_replay(changed,goal,"X",proof,size,1000,NULL,errors)==CETTA_OSLF_ERROR);
    CHECK(cetta_oslf_advance(s,changed,1,1000,NULL,&reuse,NULL,stderr)==CETTA_OSLF_REFUTED);
    CHECK(!reuse.reused && reuse.computed==1 && reuse.witness_declined && !reuse.rechecked_steps);
    free(proof);
    CHECK(!fclose(errors));
    cetta_oslf_search_close(s);

    /* The step to Y suffices for the first conjunct alone. The extra
     * step to Z refutes the box, so the complete listing is essential. */
    s=cetta_oslf_search("(and (dia (is Y)) (box (is Y)))","X");
    CHECK(s && cetta_oslf_advance(s,first,1,1000,NULL,&reuse,NULL,stderr)==CETTA_OSLF_ESTABLISHED);
    CHECK(cetta_oslf_advance(s,more,1,1000,NULL,&reuse,NULL,stderr)==CETTA_OSLF_REFUTED);
    CHECK(reuse.rechecked_steps==1 && reuse.witness_declined && !reuse.reused && reuse.computed==1);
    cetta_oslf_search_close(s);
    s=cetta_oslf_search("(not (dia (is Z)))","X");
    CHECK(s && cetta_oslf_advance(s,first,1,1000,NULL,&reuse,NULL,stderr)==CETTA_OSLF_ESTABLISHED);
    CHECK(cetta_oslf_advance(s,more,1,1000,NULL,&reuse,NULL,stderr)==CETTA_OSLF_REFUTED);
    CHECK(!reuse.attempted_steps && !reuse.reused && reuse.computed==1 && reuse.dropped==1);
    cetta_oslf_search_close(s);
    cetta_oslf_close(first);
    cetta_oslf_close(other);
    cetta_oslf_close(changed);
    cetta_oslf_close(more);
}

static void advancing_definitions(void) {
    CettaOslf *t=cetta_oslf_open("tests/tcalc/modules/oslf/CCSRec.module",stderr);
    const char *source="(CNu (lam (CCall CZ (CArgCons (bvar 0) CArgNil))))";
    const char *query="(dia (is (CNu (lam (CSum (bag (CAct (bvar 0) CNil)))))))";
    CettaOslfSearch *s=cetta_oslf_search(query,source);
    CettaOslfReuse reuse={0};
    char path[]="runtime/oslf-definitions-XXXXXX";
    int fd=mkstemp(path);
    CHECK(t && s && fd>=0);
    FILE *defs=fdopen(fd,"w");
    CHECK(defs && fputs("1 | (CTau (CSum (bag (CAct (bvar 0) CNil))))\n",defs)>=0 && !fclose(defs));
    CHECK(cetta_oslf_advance(s,t,1,100000,path,&reuse,NULL,stderr)==CETTA_OSLF_ESTABLISHED);
    defs=fopen(path,"a");
    CHECK(defs && fputs("0 | (CTau CNil)\n",defs)>=0 && !fclose(defs));
    char *proof=NULL;
    size_t bytes=0;
    FILE *out=open_memstream(&proof,&bytes);
    CHECK(out && cetta_oslf_advance(s,t,2,100000,path,&reuse,out,stderr)==CETTA_OSLF_ESTABLISHED);
    CHECK(!fclose(out) && bytes && strstr(proof,"(scope (sorts") && strstr(proof,"selected witnesses"));
    CHECK(reuse.definitions_changed && !reuse.forward_changed && reuse.reused==1 && !reuse.computed);
    CHECK(cetta_oslf_replay(t,query,source,proof,bytes,100000,path,stderr)==CETTA_OSLF_ESTABLISHED);
    defs=fopen(path,"w");
    CHECK(defs && fputs("1 | (CTau CNil)\n",defs)>=0 && !fclose(defs));
    FILE *errors=tmpfile();
    CHECK(errors && cetta_oslf_replay(t,query,source,proof,bytes,100000,path,errors)==CETTA_OSLF_ERROR);
    CHECK(!fclose(errors));
    free(proof);
    CHECK(cetta_oslf_advance(s,t,3,100000,path,&reuse,NULL,stderr)==CETTA_OSLF_REFUTED);
    CHECK(reuse.definitions_changed && !reuse.reused && reuse.witness_declined && reuse.computed==1);
    char text[]="1 | (CTau (CSum (bag (CAct (bvar 0) CNil))))\n";
    CettaOslf *frozen=cetta_oslf_open_with("tests/tcalc/modules/oslf/CCSRec.module",
                                           (CettaOslfReading){.definition_text=text},stderr);
    memset(text,' ',sizeof(text)-1);
    size_t depth=1;
    CHECK(frozen && cetta_oslf_decide(frozen,query,source,&depth,1,100000,NULL,NULL,stderr)==CETTA_OSLF_ESTABLISHED);
    errors=tmpfile();
    CHECK(errors && cetta_oslf_decide(frozen,query,source,&depth,1,100000,path,NULL,errors)==CETTA_OSLF_ERROR);
    CHECK(!fclose(errors));
    cetta_oslf_close(frozen);
    CHECK(!unlink(path));
    cetta_oslf_search_close(s);
    cetta_oslf_close(t);
}

static CettaOslf *grants(const char *rows) {
    char path[]="runtime/oslf-grants-XXXXXX";
    int fd=mkstemp(path);
    CHECK(fd>=0);
    FILE *out=fdopen(fd,"w");
    CHECK(out && fputs(rows,out)>=0 && !fclose(out));
    CettaOslf *t=cetta_oslf_open_with("tests/oslf/Registers.module",(CettaOslfReading){.tables=path},stderr);
    CHECK(t && !unlink(path));
    return t;
}

static void advancing_tables(void) {
    const char *goal="(dia (is (Borrow Red Ada)))", *request="(Request Red Ada)";
    CettaOslfSearch *s=cetta_oslf_search(goal,request);
    CettaOslfReuse reuse={0};
    CettaOslf *t=grants("closed Grant\n(Grant Red Ada)\n");
    CHECK(s && cetta_oslf_advance(s,t,1,10000,NULL,&reuse,NULL,stderr)==CETTA_OSLF_ESTABLISHED);
    cetta_oslf_close(t);
    t=grants("closed Grant\n(Grant Red Ada)\n(Grant Blue Bea)\n");
    CHECK(cetta_oslf_advance(s,t,1,10000,NULL,&reuse,NULL,stderr)==CETTA_OSLF_ESTABLISHED);
    CHECK(reuse.forward_changed && reuse.rechecked_steps==1 && !reuse.witness_declined);
    cetta_oslf_close(t);
    /* Removing the known fact leaves the question open until the
     * provider says that it has listed every grant. */
    t=grants("(Grant Blue Bea)\n");
    CHECK(cetta_oslf_advance(s,t,1,10000,NULL,&reuse,NULL,stderr)==CETTA_OSLF_SUSPENDED);
    CHECK(reuse.witness_declined && !reuse.reused && reuse.computed==1);
    cetta_oslf_close(t);
    t=grants("closed Grant\n(Grant Blue Bea)\n");
    CHECK(cetta_oslf_advance(s,t,1,10000,NULL,&reuse,NULL,stderr)==CETTA_OSLF_REFUTED);
    CHECK(!reuse.attempted_steps && !reuse.reused && reuse.dropped==1);
    cetta_oslf_close(t);
    t=grants("(Grant Red Ada)\n");
    CHECK(cetta_oslf_advance(s,t,1,10000,NULL,&reuse,NULL,stderr)==CETTA_OSLF_ESTABLISHED);
    CHECK(!reuse.attempted_steps && !reuse.reused && reuse.dropped==1);
    cetta_oslf_close(t);
    cetta_oslf_search_close(s);
}

static void advancing_partial(void) {
    /* A positive result can come from an unfinished listing. A larger
     * allowance on a new installation must not reuse that listing. */
    CettaOslf *t=cetta_oslf_open("tests/tcalc/modules/oslf/Coins.module",stderr);
    CettaOslfSearch *s=cetta_oslf_search("(dia top)","Toss");
    CettaOslfReuse reuse={0};
    char *proof=NULL;
    size_t size=0;
    FILE *out=open_memstream(&proof,&size);
    CHECK(t && s && out && cetta_oslf_advance(s,t,1,24,NULL,&reuse,out,stderr)==CETTA_OSLF_ESTABLISHED);
    CHECK(!fclose(out) && size && strstr(proof,"\"complete\":false"));
    free(proof);
    cetta_oslf_close(t);
    const char text[]="Module Coins { Theory Coins { Types { Coin; Side; } "
        "Terms { Coin ::= \"Toss\"; Side ::= \"H\" | \"T\"; } "
        "Rewrites { TossH: Toss ~> H; TossT: Toss ~> T; } } theory Coins }";
    CettaOslfSource doc={"Coins.module",text,sizeof(text)-1};
    t=cetta_oslf_open_sources(&doc,1,NULL,(CettaOslfReading){0},stderr);
    CHECK(t && cetta_oslf_advance(s,t,2,1000,NULL,&reuse,NULL,stderr)==CETTA_OSLF_ESTABLISHED);
    CHECK(!reuse.attempted_steps && !reuse.reused && reuse.dropped==1 && reuse.computed==1);
    cetta_oslf_close(t);
    cetta_oslf_search_close(s);
}

static CettaOslf *installation(const char *last) {
    char source[512];
    int bytes=snprintf(source,sizeof(source),
        "Module C { Theory A { Types { K; } Terms { K ::= \"X\" | \"Y\"; } "
        "Judgments { banned(K); ready(K); } Inferences { "
        "Ready(x:K): if not banned(x) then ready(x); %s } } theory A }",last);
    CHECK(bytes>0 && (size_t)bytes<sizeof(source));
    CettaOslfSource doc={"Rules.module",source,(size_t)bytes};
    CettaOslf *language=cetta_oslf_open_sources(&doc,1,NULL,(CettaOslfReading){0},stderr);
    CHECK(language);
    return language;
}

static void advancing_judgment(void) {
    const char *q="(judges (ready ?))";
    CettaOslfSearch *s=cetta_oslf_search(q,"X");
    CettaOslf *t=installation("");
    CettaOslfReuse reuse={0};
    CHECK(s);
    CHECK(cetta_oslf_advance(s,t,1,2,NULL,&reuse,NULL,stderr)==CETTA_OSLF_SUSPENDED);
    CHECK(reuse.computed==1 && !reuse.reused);
    CHECK(cetta_oslf_advance(s,t,2,1000,NULL,&reuse,NULL,stderr)==CETTA_OSLF_ESTABLISHED);
    CHECK(reuse.computed==1 && reuse.dropped==1 && !reuse.reused);
    cetta_oslf_close(t);

    /* This edit adds a fact about a different subject. The proof for X
     * still checks, including the absence that was implicit in its rule. */
    t=installation("Ban: banned(Y);");
    char *proof=NULL;
    size_t bytes=0;
    FILE *out=open_memstream(&proof,&bytes);
    CHECK(out && cetta_oslf_advance(s,t,3,2000,NULL,&reuse,out,stderr)==CETTA_OSLF_ESTABLISHED);
    CHECK(!fclose(out) && bytes && strstr(proof,"absent 0 banned"));
    CHECK(reuse.forward_changed && reuse.reused==1 && !reuse.computed && !reuse.dropped);
    CHECK(cetta_oslf_replay(t,q,"X",proof,bytes,2000,NULL,stderr)==CETTA_OSLF_ESTABLISHED);
    cetta_oslf_close(t);

    /* A fact about X invalidates that exact absence. Omitting it again
     * has to invalidate the refusal as well. */
    t=installation("Ban: banned(X);");
    FILE *errors=tmpfile();
    CHECK(errors && cetta_oslf_replay(t,q,"X",proof,bytes,2000,NULL,errors)==CETTA_OSLF_ERROR);
    CHECK(!fclose(errors));
    free(proof);
    CHECK(cetta_oslf_advance(s,t,3,2000,NULL,&reuse,NULL,stderr)==CETTA_OSLF_REFUTED);
    CHECK(reuse.forward_changed && reuse.dropped==1 && !reuse.reused && reuse.computed==1);
    CHECK(cetta_oslf_advance(s,t,4,2000,NULL,&reuse,NULL,stderr)==CETTA_OSLF_REFUTED);
    CHECK(!reuse.forward_changed && reuse.reused==1 && !reuse.computed);
    cetta_oslf_close(t);
    t=installation("");
    CHECK(cetta_oslf_advance(s,t,5,2000,NULL,&reuse,NULL,stderr)==CETTA_OSLF_ESTABLISHED);
    CHECK(reuse.forward_changed && reuse.dropped==1 && !reuse.reused && reuse.computed==1);
    cetta_oslf_close(t);
    cetta_oslf_search_close(s);
}

static void equational_context(void) {
    CettaOslf *t=cetta_oslf_open("tests/oslf/Selectors.module#Conditional",stderr);
    CHECK(t);
    const CettaGsltLaw *a=NULL;
    CHECK(cetta_oslf_assumptions(t,&a)==7 && a);
    CHECK(!strcmp(a[0].theory,"Facts") && !strcmp(a[0].law,"LA"));
    CHECK(!strcmp(a[6].theory,"Stated") && !strcmp(a[6].law,"RightLaw"));
    CHECK(cetta_oslf_assumptions(t,NULL)==7);
    cetta_oslf_close(t);
    t=cetta_oslf_open("tests/oslf/Selectors.module#Table",stderr);
    CHECK(t && !cetta_oslf_assumptions(t,&a) && !a);
    cetta_oslf_close(t);
}

int main(void) {
    equational_context();
    supplied_sources();
    advancing_search();
    advancing_steps();
    advancing_definitions();
    advancing_tables();
    advancing_partial();
    advancing_judgment();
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
