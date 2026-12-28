#ifndef CETTA_OSLF_INTERNAL_H
#define CETTA_OSLF_INTERNAL_H

#include "cesta.h"
#include <string.h>
#include <stdint.h>

typedef struct {
    const char *name, *sort, *domain, *binder;
} Slot;

typedef enum { COLLECTION_NONE, BAG, SET, VECTOR } Collection;

typedef struct Constructor {
    const char *name, *sort, *element, *unit, *cancel;
    Slot *args;
    size_t arity;
    bool *reactive;
    bool transparent, constructed, inspected;
    bool each, covered, redex, guarded, boundary;
    struct Constructor *prefix, *wrapped;
    Collection kind;
    bool structural;
    const char *representative;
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

typedef struct {
    const char *name, *from, *to, *text, *inverse, *law;
    bool context, equation, projected, conditional;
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
    Constructor *start, *reserve, *run, *fresh;
    bool root, among;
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

typedef struct {
    const char *name;
    const char **sorts;
    size_t nsorts;
    Constructor *terms, *bag;
    size_t nterms;
    Rule *rules;
    size_t nrules, nequations;
    size_t ports;
    const char *signature, *program, *reverse, *string_sort;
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
    bool structural_steps, collections;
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

typedef struct {
    CeArena arena;
    CeGrammar grammar;
    Theory logic, guest;
    struct PredicateCache *predicates;
    CeText definitions;
    const char *allocate, *reflect;
    const char *tables, *via;
    CeError error;
} Oslf;

static inline bool same(const char *a, const char *b) {
    return a && b && !strcmp(a,b);
}
static inline const char *collection_type(Collection kind) {
    return kind==BAG ? "HashBag" : kind==SET ? "HashSet" : kind==VECTOR ? "Vec" : NULL;
}
static inline const char *collection_word(Collection kind) {
    return kind==BAG ? "bag" : kind==SET ? "set" : kind==VECTOR ? "vec" : NULL;
}
static inline Collection collection_kind(const char *name, bool surface) {
    for (Collection k=BAG;k<=VECTOR;++k)
        if (same(name,surface?collection_word(k):collection_type(k))) return k;
    return COLLECTION_NONE;
}
/* A result sort selects a carrier. A bare source without that
 * information must have one unambiguous reading. */
static inline Constructor *collection_at(Theory *t, Collection kind, const char *sort) {
    if (!kind) return NULL;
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
static inline External *relation_named(Theory *t, const char *name) {
    for (External *r=t->relations;r;r=r->next) if (same(r->name,name)) return r;
    return NULL;
}
static inline bool known_sort(const Theory *t, const char *name) {
    for (size_t i = 0; i < t->nsorts; ++i) if (same(t->sorts[i],name)) return true;
    return false;
}
bool oslf_load(Oslf *o, const char *path);
bool oslf_read_predicate_module(Oslf *o, Theory *predicates);
bool oslf_predicate_signature(Oslf *o, Theory *predicates);
void oslf_transform_facts(const char *text, FILE *out);
int oslf_evidence_main(int argc, char **argv);
bool oslf_program(Oslf *o, size_t work, FILE *out);
bool oslf_tables(Oslf *o);
int oslf_protocol(const char *path, FILE *out);
void oslf_print_image(Oslf *o, FILE *out);
void oslf_print_reading(Oslf *o, FILE *out);
void oslf_print_vocabulary(Oslf *o, FILE *out);
void oslf_json(FILE *out, const char *text);
bool oslf_ask(Oslf *o, const char *formula, const char *subject,
              const size_t *rounds, size_t count, size_t work, FILE *out);
#endif
