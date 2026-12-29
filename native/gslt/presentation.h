#ifndef CETTA_GSLT_PRESENTATION_H
#define CETTA_GSLT_PRESENTATION_H

#include "parse.h"
#include "source.h"
#include <stdint.h>
#include <string.h>

/* In a presentation with an open supply, every public spelling must
 * remain disjoint from every handle that an allocator can issue. */
static inline const char *gslt_public_atom(CeArena *a, const char *name) {
    return ce_format(a,"var:%s",name);
}

/* Resolved declarations retain their typed ports, source trees, structural
 * equations and ordered rule occurrences alongside the executable program.
 * All storage belongs to the reader's arena and grammar. */
typedef struct {
    const char *name, *sort, *binder;
    const char **domains, **names;
    size_t levels;
    struct Constructor *collection;
} Slot;

typedef struct {
    const char *name, *mode;
    Slot *ports;
    size_t inputs, arity;
    bool assumed;
    const char *formation;
    const char *observation;
} Judgment;

typedef struct {
    const char *name, *text;
    Judgment *conclusion;
    size_t premises;
} Inference;

typedef enum { COLLECTION_NONE, BAG, SET, VECTOR } Collection;

typedef struct Constructor {
    const char *name, *sort, *element, *unit, *cancel;
    const char *word;
    size_t introduced;
    Slot *args;
    size_t arity;
    bool *reactive;
    bool transparent, constructed, inspected;
    bool each, covered, redex, guarded, boundary;
    struct Constructor *prefix, *wrapped;
    Collection kind;
    bool structural;
    const char *representative;
    struct Constructor *next_carrier;
    const char *alias;
    bool in_field;
} Constructor;

/* Rigid constructor observations of a rule. A port refers to the same
 * captured value on both sides. A null view gives no information, in
 * particular about the result of a scoped application. */
typedef struct RuleView {
    Constructor *head;
    struct RuleView **parts;
    size_t arity, port;
} RuleView;

typedef struct QueryView {
    struct External *table;
    RuleView **arguments;
    struct QueryView *next;
} QueryView;

/* One label may have several well-sorted readings. Keep the two
 * endpoints together. For x -> x, two sorts give two pairs, not four. */
typedef struct {
    const char *from, *to, *label;
} RuleSorts;

typedef struct {
    const char *name, *from, *to, *text, *inverse, *law;
    RuleSorts *forms;
    size_t nforms;
    bool context, equation, projected, conditional, step_premise;
    bool issues, takes_rest, keeps_rest;
    Constructor **opens;
    size_t nopens;
    Constructor *owner;
    size_t slot;
    CeTree *source, *declaration;
    RuleView *input, *output;
    QueryView *queries;
} Rule;

typedef struct {
    const char *relation;
    Constructor *call, *zero, *successor, *nil, *cons;
} BodyProvider;

typedef struct {
    Constructor *start, *reserve, *run;
    size_t world_slot, prior_slot;
} Allocation;

typedef struct Tuple {
    const char *values, *first;
    struct Tuple *next;
} Tuple;

typedef struct External {
    const char *name, *types, **sorts;
    size_t arity, count;
    Constructor *via;
    Tuple *first, *last;
    bool declared, supplied, closed;
    struct External *negative;
    struct External *next;
} External;

typedef struct Precedence {
    const char *sort;
    unsigned long through;
    struct Precedence *next;
} Precedence;

typedef struct {
    const char *name;
    struct Instance *instances;
    Precedence *levels;
    const char **sorts;
    size_t nsorts;
    const char **exports;
    size_t nexports;
    Constructor *terms, *bag;
    size_t nterms;
    Constructor *carriers;
    size_t ncarriers;
    Rule *rules;
    size_t nrules, nequations;
    Judgment *judgments;
    Inference *inferences;
    size_t njudgments, ninferences;
    const char *families;
    size_t ports;
    const char *signature, *program, *reverse, *string_sort, *integer_sort;
    Constructor *restriction, *replicate, *choice;
    Constructor *action, *identity, *compose;
    BodyProvider bodies;
    External *relations;
    const char **literals;
    size_t nliterals;
    Allocation allocation;
    Constructor *quotation, *drop;
    const char *received;
    unsigned laws;
    size_t demand;
    bool structural_steps, collections, needs_domains;
    bool inverse_complete, simple_effects;
} Theory;

enum {
    RESTRICT_ZERO=1, EXCHANGE=2, EXTRUDE=4, BOUNDARY=8, CHOICE_ZERO=16,
    UNFOLD=32, REPEAT_ZERO=64, REPEAT_TWICE=128, DISTRIBUTE=256, CONTRACT=512,
    ACT_IDENTITY=1024, ACT_COMPOSE=2048, ACT_PREFIX=4096,
    REPEAT_LAWS=UNFOLD|REPEAT_ZERO|REPEAT_TWICE|DISTRIBUTE|CONTRACT
};

static inline bool has_laws(const Theory *t, unsigned mask) {
    return (t->laws & mask)==mask;
}

typedef struct Instance {
    const char *theory, *parameter, *required, *argument;
    bool inherited;
    struct Instance *next;
} Instance;


typedef struct {
    CeArena *arena;
    CeGrammar *grammar;
    CeError *error;
    const char *allocate, *reflect;
    Instance *instances;
    /* A request for all declared formations, including separate structural
     * carriers. The observer instead selects the named sort of its subject. */
    bool declared;
    size_t additional_frames;
} GsltReader;

/* Supply a path or a closed catalog of texts. An empty selection uses the
 * module entry. A signature reading stops before rule interpretation. */
typedef struct {
    const char *path, *theory;
    const CettaGsltSource *sources;
    size_t count;
    bool signature_only;
} GsltInput;

bool cetta_gslt_read(GsltReader *reader, Theory *theory, GsltInput input);

typedef struct {
    Constructor *head;
    CeTree *arguments;
    bool collection;
} GsltOperands;
bool cetta_gslt_operands(GsltReader *reader, Theory *theory, CeTree *term,
                         const char *sort, GsltOperands *result);

static inline bool same(const char *a, const char *b) {
    return a && b && !strcmp(a,b);
}
static inline const char *collection_type(Collection kind) {
    return kind==BAG ? "HashBag" : kind==SET ? "HashSet" : kind==VECTOR ? "Vec" : NULL;
}
static inline const char *collection_word(Collection kind) {
    return kind==BAG ? "bag" : kind==SET ? "set" : kind==VECTOR ? "vec" : NULL;
}
static inline Collection collection_kind(const char *name, bool query_syntax) {
    for (Collection k=BAG;k<=VECTOR;++k)
        if (same(name,query_syntax?collection_word(k):collection_type(k))) return k;
    return COLLECTION_NONE;
}
/* A result sort selects a carrier. A bare source without that
 * information must have one unambiguous reading. */
static inline Constructor *collection_at(Theory *t, Collection kind, const char *sort) {
    if (!kind) return NULL;
    if (sort) for (Constructor *c=t->carriers;c;c=c->next_carrier)
        if (c->kind==kind && same(sort,c->sort)) return c;
    Constructor *found=NULL;
    for (size_t i=0;i<t->nterms;++i) {
        Constructor *c=&t->terms[i];
        if (c->wrapped) c=c->wrapped;
        if (c->kind!=kind || (sort?!same(sort,c->sort):c->structural)) continue;
        if (found && found!=c) return NULL;
        found=c;
    }
    return found;
}
static inline const char *quote(CeArena *a, const char *text) {
    return (char *)ce_quoted(a, (CeText){(unsigned char *)text,strlen(text)}).data;
}
static inline const Constructor *sort_carrier(const Theory *t, const char *sort) {
    for (const Constructor *c=t->carriers;c;c=c->next_carrier)
        if (same(sort,c->sort)) return c;
    return NULL;
}
/* A structural sort is a type expression. Only a registered carrier
 * supplies such a term. Ordinary sort names are always quoted. */
static inline const char *wire_sort(CeArena *a, const Theory *t, const char *sort) {
    const Constructor *carrier=sort_carrier(t,sort);
    return carrier?carrier->sort:quote(a,sort);
}
static inline const char *structural_sort(CeArena *a, const Theory *t, Collection kind, const char *element) {
    return ce_format(a,"(%s %s)",collection_type(kind),wire_sort(a,t,element));
}
static inline const char *named_sort(const Theory *t, const char *sort) {
    const Constructor *carrier=sort_carrier(t,sort);
    return carrier?carrier->alias:sort;
}
static inline bool binds_sort(Slot p, const char *sort) {
    for (size_t i=0;i<p.levels;++i) if (same(p.domains[i],sort)) return true;
    return false;
}
static inline bool declared_binding_sort(const Theory *t, const char *sort) {
    for (size_t i=0;i<t->nterms;++i)
        for (size_t j=0;j<t->terms[i].arity;++j)
            if (binds_sort(t->terms[i].args[j],sort)) return true;
    return false;
}

static inline bool same_slot(Slot x, Slot y) {
    if (!same(x.sort,y.sort) || x.levels!=y.levels) return false;
    for (size_t i=0;i<x.levels;++i)
        if (!same(x.domains[i],y.domains[i])) return false;
    return true;
}

/* Domains run from the outermost local to the innermost. The same
 * telescope sorts rules, observations and generated predicates.
 * A Transform destination supplies its sort registry. The observer
 * uses the local type spelling for comparing open bodies. */
static inline const char *slot_type(CeArena *a, Slot p, size_t first, const Theory *wire) {
    const char *type=wire?wire_sort(a,wire,p.sort):p.sort;
    for (size_t i=p.levels;i>first;--i) {
        const char *d=p.domains[i-1];
        type=wire?ce_format(a,"(Arrow %s %s)",wire_sort(a,wire,d),type):ce_format(a,"(%s -> %s)",d,type);
    }
    return type;
}

static inline const char *atom_text(const CeAtom *a) {
    return a && a->kind != CE_ATOM_LIST && !memchr(a->text.data,0,a->text.len) ?
        (const char *)a->text.data : NULL;
}
static inline bool form(const CeAtom *a, const char *head, size_t arity) {
    return a && a->len == arity + 1 && same(atom_text(a->items[0]),head);
}
static inline Constructor *constructor(Theory *t, const char *name) {
    for (size_t i = 0; i < t->nterms; i++)
        if (same(t->terms[i].name, name)) return &t->terms[i];
    return NULL;
}
static inline Judgment *judgment(Theory *t, const char *name) {
    for (size_t i=0;i<t->njudgments;++i)
        if (same(t->judgments[i].name,name)) return t->judgments+i;
    return NULL;
}
static inline External *relation_named(Theory *t, const char *name) {
    for (External *r=t->relations;r;r=r->next) if (same(r->name,name)) return r;
    return NULL;
}
static inline bool known_sort(const Theory *t, const char *name) {
    for (size_t i = 0; i < t->nsorts; ++i) if (same(t->sorts[i],name)) return true;
    return false;
}
static inline bool rule_returns(const Theory *t, const Rule *r, const char *sort) {
    return r->to?same(r->to,sort):r->nforms && known_sort(t,sort);
}
static inline bool rule_starts(const Theory *t, const Rule *r, const char *sort) {
    return r->from?same(r->from,sort):r->nforms && known_sort(t,sort);
}
static inline bool rule_pair(const Rule *r, const char *from, const char *to) {
    if (!r->nforms) return same(r->from,from) && same(r->to,to);
    for (size_t i=0;i<r->nforms;++i)
        if (same(r->forms[i].from,from) && same(r->forms[i].to,to)) return true;
    return false;
}
static inline const RuleSorts *rule_form(const Rule *r, const char *label) {
    for (size_t i=0;i<r->nforms;++i) if (same(r->forms[i].label,label)) return r->forms+i;
    return NULL;
}
#endif
