#include "native_predicate_query.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

struct NmPredicateQuery {
    const NmUnifyProgram *program;
    NmExecution execution;
    NmQueryView view;
    NmHostValue pattern;
    NmQueryLimits limits;
    NmQueryOccurrence *occurrences;
    size_t count;
    uint64_t budget;
    NmQuery *query;
    uint64_t *certain,*possible;
    NmPredicateQueryObservation observation;
    NmPredicateQueryReceipt receipt;
    NmPredicateQueryTrace trace;
    void *trace_context;
};
static NmPredicateQueryStatus fail(char *error,size_t size,NmPredicateQueryStatus status,const char *message) {
    if (error && size) snprintf(error,size,"%s",message);
    return status;
}
static NmPredicateQueryStatus mapped(NmQueryStatus status) {
    switch (status) {
    case NM_QUERY_EXHAUSTED:return NM_PREDICATE_QUERY_EXHAUSTED;
    case NM_QUERY_RESOURCE:return NM_PREDICATE_QUERY_RESOURCE;
    case NM_QUERY_INTERRUPTED:return NM_PREDICATE_QUERY_INTERRUPTED;
    case NM_QUERY_INVALIDATED:return NM_PREDICATE_QUERY_INVALIDATED;
    case NM_QUERY_DEFER:return NM_PREDICATE_QUERY_DEFER;
    default:return NM_PREDICATE_QUERY_FAULT;
    }
}
static bool valid(const NmPredicateQuery *c) { return !c->view.valid || c->view.valid(c->view.pin); }
static void observe(void *context,const NmQueryEvent *event) {
    NmPredicateQuery *c=context;c->receipt.last_validation=!c->receipt.validated;
    if (event->kind==NM_QUERY_PROPOSED) {
        c->receipt.has_core=false;c->receipt.truth=NM_TRUTH_UNAVAILABLE;
        c->receipt.has_occurrence=c->receipt.validated && event->count==1;
        if (c->receipt.has_occurrence) c->receipt.last_occurrence=event->selected[0];
    }
    if (event->kind==NM_QUERY_CORE_RESULT) {
        c->receipt.has_core=true;c->receipt.core=event->result;c->receipt.truth=event->truth;
    }
    if (c->trace) {
        NmPredicateQueryEvent wrapped={!c->receipt.validated,*event};c->trace(c->trace_context,&wrapped);
    }
}
void nm_predicate_query_free(NmPredicateQuery *c) {
    if (!c) return;
    nm_query_free(c->query);free(c->occurrences);free(c->certain);free(c->possible);free(c);
}
NmPredicateQueryStatus nm_predicate_query_open(const NmUnifyProgram *program,NmExecution execution,
                                               NmQueryView view,NmHostValue pattern,
                                               const NmQueryOccurrence *occurrences,
                                               size_t count,NmQueryLimits limits,uint64_t budget,uint64_t used,
                                               NmPredicateQuery **out,char *error,size_t size) {
    if (out) *out=NULL;
    if (error && size) error[0]=0;
    if (!out || (count && !occurrences)) return fail(error,size,NM_PREDICATE_QUERY_FAULT,"invalid predicate query arguments");
    if (count>SIZE_MAX/sizeof *occurrences || count>SIZE_MAX/sizeof(uint64_t))
        return fail(error,size,NM_PREDICATE_QUERY_RESOURCE,"predicate query vector size overflow");
    NmQueryOccurrence self={0,pattern};NmQuery *validation=NULL;
    NmQueryStatus started=nm_query_open(program,execution,view,&pattern,1,0,&self,1,limits,budget,used,
        &validation,error,size);
    if (started!=NM_QUERY_YIELD) return mapped(started);
    NmPredicateQuery *c=calloc(1,sizeof *c);
    if (!c) { nm_query_free(validation);return NM_PREDICATE_QUERY_RESOURCE; }
    c->program=program;c->execution=execution;c->view=view;c->pattern=pattern;c->limits=limits;
    c->query=validation;c->count=count;c->budget=budget;c->receipt.fuel_used=used;
    nm_query_set_trace(c->query,observe,c);
    if (count) {
        c->occurrences=malloc(count*sizeof *occurrences);c->certain=malloc(count*sizeof *c->certain);
        c->possible=malloc(count*sizeof *c->possible);
        if (!c->occurrences || !c->certain || !c->possible) { nm_predicate_query_free(c);return NM_PREDICATE_QUERY_RESOURCE; }
        memcpy(c->occurrences,occurrences,count*sizeof *occurrences);
    }
    c->observation.certain=c->certain;c->observation.possible=c->possible;
    *out=c;return NM_PREDICATE_QUERY_YIELD;
}
static NmPredicateQueryStatus terminal(NmPredicateQuery *c,NmPredicateQueryStatus status) {
    c->receipt.status=status;return status;
}
NmPredicateQueryStatus nm_predicate_query_next(NmPredicateQuery *c,uint64_t quantum,char *error,size_t size) {
    if (error && size) error[0]=0;
    if (!c) return fail(error,size,NM_PREDICATE_QUERY_FAULT,"missing predicate query");
    if (c->receipt.status!=NM_PREDICATE_QUERY_YIELD) return c->receipt.status;
    if (!valid(c)) return terminal(c,NM_PREDICATE_QUERY_INVALIDATED);
    for (uint64_t step=0;step<quantum;++step) {
        NmQueryAnswer answer;
        NmQueryStatus status=nm_query_next(c->query,1,&answer,error,size);
        NmQueryStats work=nm_query_stats(c->query);
        c->receipt.fuel_used=work.fuel_used;
        if (!c->receipt.validated) c->receipt.validation=work;else c->receipt.scan=work;
        if (!c->receipt.validated) {
            if (status!=NM_QUERY_ANSWER) return terminal(c,mapped(status));
            if (nm_constraint_truth(NM_CALL_OK,&answer.result)!=NM_TRUTH_ENTAILED)
                return terminal(c,NM_PREDICATE_QUERY_FAULT);
            c->receipt.validated=true;nm_query_free(c->query);c->query=NULL;
            if (!c->count) return terminal(c,NM_PREDICATE_QUERY_DONE);
            status=nm_query_open(c->program,c->execution,c->view,&c->pattern,1,0,c->occurrences,c->count,c->limits,
                c->budget,c->receipt.fuel_used,&c->query,error,size);
            free(c->occurrences);c->occurrences=NULL;
            if (status!=NM_QUERY_YIELD) return terminal(c,mapped(status));
            nm_query_set_trace(c->query,observe,c);
            continue;
        }
        if (status==NM_QUERY_ANSWER) {
            NmConstraintTruth truth=nm_constraint_truth(NM_CALL_OK,&answer.result);
            if (answer.count!=1 || c->observation.possible_count>=c->count ||
                (truth!=NM_TRUTH_OPEN && truth!=NM_TRUTH_ENTAILED)) return terminal(c,NM_PREDICATE_QUERY_FAULT);
            c->possible[c->observation.possible_count++]=answer.selected[0];
            if (truth==NM_TRUTH_ENTAILED) c->certain[c->observation.certain_count++]=answer.selected[0];
        } else if (status==NM_QUERY_END) return terminal(c,NM_PREDICATE_QUERY_DONE);
        else if (status!=NM_QUERY_YIELD) return terminal(c,mapped(status));
    }
    return NM_PREDICATE_QUERY_YIELD;
}
NmPredicateQueryReceipt nm_predicate_query_receipt(const NmPredicateQuery *c) {
    if (!c) return (NmPredicateQueryReceipt){.status=NM_PREDICATE_QUERY_FAULT};
    NmPredicateQueryReceipt r=c->receipt;r.view_valid=valid(c);
    r.certain_count=c->observation.certain_count;r.possible_count=c->observation.possible_count;return r;
}
const NmPredicateQueryObservation *nm_predicate_query_observation(const NmPredicateQuery *c) {
    return c && c->receipt.status==NM_PREDICATE_QUERY_DONE && valid(c) ? &c->observation : NULL;
}
NmRegionDecision nm_predicate_query_check(const NmPredicateQuery *c,NmRegionCheck check,uint64_t target) {
    const NmPredicateQueryObservation *o=nm_predicate_query_observation(c);
    if (!o) return NM_REGION_UNAVAILABLE;
    bool enabled;
    switch (check) {
    case NM_REGION_ABSENT:enabled=o->possible_count==0;break;
    case NM_REGION_COUNT:enabled=o->possible_count==o->certain_count && o->certain_count==target;break;
    case NM_REGION_STABLE:enabled=o->possible_count==o->certain_count;break;
    default:return NM_REGION_UNAVAILABLE;
    }
    return enabled ? NM_REGION_ENABLED : NM_REGION_NOT_ENTAILED;
}
void nm_predicate_query_set_trace(NmPredicateQuery *c,NmPredicateQueryTrace trace,void *context) {
    if (c) { c->trace=trace;c->trace_context=context; }
}
