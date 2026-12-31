#include "value.h"

#include <stdlib.h>

bool cetta_gslt_retain(CettaGslt *l) {
    if (!l) return false;
    size_t n=atomic_load_explicit(&l->users,memory_order_relaxed);
    while (n && n<SIZE_MAX) {
        if (atomic_compare_exchange_weak_explicit(&l->users,&n,n+1,
                memory_order_relaxed,memory_order_relaxed)) return true;
    }
    return false;
}

void cetta_gslt_close(CettaGslt *l) {
    if (!l || atomic_fetch_sub_explicit(&l->users,1,memory_order_acq_rel)!=1) return;
    ce_grammar_free(&l->grammar);
    ce_arena_free(&l->arena);
    free(l);
}

CettaGslt *cetta_gslt_open_checked(GsltInput input, CettaGsltReading reading,
                                     GsltCheck discharge, FILE *err) {
    if (!err) return NULL;
    CettaGslt *l=calloc(1,sizeof(*l));
    if (!l) { fputs("gslt: cannot allocate a presentation\n",err); return NULL; }
    atomic_init(&l->users,1);
    if (reading.allocate) l->reading.allocate=ce_format(&l->arena,"%s",reading.allocate);
    if (reading.reflect) l->reading.reflect=ce_format(&l->arena,"%s",reading.reflect);
    if (reading.strategy) l->reading.strategy=ce_format(&l->arena,"%s",reading.strategy);
    if (reading.notation) l->reading.notation=ce_format(&l->arena,"%s",reading.notation);
    CeError error={0};
    input.library=reading.library;
    GsltReader reader={.arena=&l->arena,.grammar=&l->grammar,.error=&error,.collect_obligations=discharge!=NULL,
                       .allocate=l->reading.allocate,.reflect=l->reading.reflect,
                       .strategy=l->reading.strategy,.notation=l->reading.notation};
    if (cetta_gslt_grammar(&l->grammar,&l->arena,&error) &&
        cetta_gslt_read(&reader,&l->theory,input)) {
        l->reading.allocate=reader.allocate;
        if (!discharge || discharge(l,&error)) return l;
    }
    fprintf(err,"gslt: error at byte %zu: %s\n",error.offset,error.message);
    cetta_gslt_close(l);
    return NULL;
}

CettaGslt *cetta_gslt_open(const char *path, const char *theory, CettaGsltReading reading, FILE *err) {
    return cetta_gslt_open_checked((GsltInput){.path=path,.theory=theory},reading,NULL,err);
}

CettaGslt *cetta_gslt_open_sources(const CettaGsltSource *sources, size_t count, const char *theory,
                                   CettaGsltReading reading, FILE *err) {
    return cetta_gslt_open_checked((GsltInput){.sources=sources,.count=count,.theory=theory},reading,NULL,err);
}

const char *cetta_gslt_name(const CettaGslt *l) { return l?l->theory.name:NULL; }
const char *cetta_gslt_program(const CettaGslt *l) { return l?l->theory.program:NULL; }
size_t cetta_gslt_constructors(const CettaGslt *l) { return l?l->theory.nterms:0; }

bool cetta_gslt_constructor(const CettaGslt *l, size_t index, const char **name,
                            const char **result, size_t *arity) {
    if (!l || index>=l->theory.nterms) return false;
    const Constructor *c=l->theory.terms+index;
    if (name) *name=c->name;
    if (result) *result=c->sort;
    if (arity) *arity=c->arity;
    return true;
}

bool cetta_gslt_port(const CettaGslt *l, size_t index, size_t argument, CettaGsltPort *port) {
    if (!port || !l || index>=l->theory.nterms) return false;
    const Constructor *c=l->theory.terms+index;
    if (argument>=c->arity) return false;
    const Slot *p=c->args+argument;
    *port=(CettaGsltPort){p->name,c->wrapped?c->wrapped->sort:p->sort,p->levels,p->domains,p->names};
    return true;
}

bool cetta_gslt_telescope(const CettaGslt *l, size_t index, const char **type, size_t *sort_parameters) {
    if (!l || index>=l->theory.nterms) return false;
    const Telescope *tel=l->theory.terms[index].telescope;
    if (!tel) return false;
    if (type) *type=tel->text;
    if (sort_parameters) *sort_parameters=tel->hidden;
    return true;
}

bool cetta_gslt_variadic(const CettaGslt *l, size_t index, size_t argument) {
    if (!l || index>=l->theory.nterms) return false;
    const Constructor *c=l->theory.terms+index;
    return argument<c->arity && c->args[argument].variadic;
}
