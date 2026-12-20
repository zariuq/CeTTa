#include "native_predicate_query.h"
#include <assert.h>
#include <stdio.h>
#include <stdlib.h>

static size_t fail_at,allocation;
void *__real_malloc(size_t);
void *__real_calloc(size_t,size_t);
void *__real_realloc(void *,size_t);
static bool fail(void) { return fail_at && ++allocation==fail_at; }
void *__wrap_malloc(size_t n) { return fail() ? NULL : __real_malloc(n); }
void *__wrap_calloc(size_t n,size_t w) { return fail() ? NULL : __real_calloc(n,w); }
void *__wrap_realloc(void *p,size_t n) { return fail() ? NULL : __real_realloc(p,n); }
static NmViewStatus inspect(void *context,NmHostValue value,NmViewNode *node) {
    (void)context;
    *node=value.syntax<10 ? (NmViewNode){.kind=NM_NODE_VARIABLE,.variable={value.syntax,value.context}} :
        (NmViewNode){.kind=NM_NODE_CONSTANT,.constant=value.syntax};return NM_VIEW_READY;
}
int main(void) {
    char error[256];NmUnifyProgram *program=nm_unify_program_default(true,error,sizeof error);assert(program);
    NmQueryView view={.terms={NULL,inspect,NULL,NULL}};
    NmQueryLimits limits={.import={100,100,16,1000},.pairs=32,.scan=32,.memo=128};
    NmHostValue pattern={1,9};const NmQueryOccurrence occurrences[]={{0,{10,77}},{1,{11,90}},{2,{1,9}}};
    size_t failures=0;
    for (unsigned mode=0;mode<3;++mode) for (fail_at=1;;++fail_at) {
        allocation=0;NmPredicateQuery *c=NULL;
        NmPredicateQueryStatus status=nm_predicate_query_open(program,(NmExecution)mode,view,pattern,occurrences,3,limits,100000,0,
            &c,error,sizeof error);
        if (status==NM_PREDICATE_QUERY_YIELD) {
            assert(c);size_t steps=0;
            do { status=nm_predicate_query_next(c,1,error,sizeof error);assert(++steps<=5); }
            while (status==NM_PREDICATE_QUERY_YIELD);
        } else assert(!c);
        size_t calls=allocation;
        if (status==NM_PREDICATE_QUERY_DONE) {
            assert(calls<fail_at && nm_predicate_query_observation(c));nm_predicate_query_free(c);break;
        }
        if (status!=NM_PREDICATE_QUERY_RESOURCE)
            fprintf(stderr,"mode %u allocation %zu: status %u, calls %zu: %s\n",mode,fail_at,(unsigned)status,calls,error);
        assert(status==NM_PREDICATE_QUERY_RESOURCE && calls>=fail_at);
        if (c) {
            assert(!nm_predicate_query_observation(c) && nm_predicate_query_check(c,NM_REGION_ABSENT,0)==NM_REGION_UNAVAILABLE);
            assert(nm_predicate_query_receipt(c).fuel_used<=100000);
            assert(nm_predicate_query_next(c,1,error,sizeof error)==NM_PREDICATE_QUERY_RESOURCE);
        }
        nm_predicate_query_free(c);++failures;
    }
    fail_at=0;nm_unify_program_close(program);
    printf("region predicate query allocation: %zu injected failures preserve RESOURCE and cannot establish absence or a stable region\n",failures);
    return 0;
}
