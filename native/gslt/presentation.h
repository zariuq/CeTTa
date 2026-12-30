#ifndef CETTA_GSLT_PRESENTATION_H
#define CETTA_GSLT_PRESENTATION_H

#include "parse.h"
#include "source.h"
#include "../../src/string_literal.h"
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
/* A reference to an earlier parameter is distinct from a local binder
 * and from a global constructor with the same spelling. Positions in a
 * telescope are counted from the outside. */
typedef enum {
    INDEX_HEAD, INDEX_PORT, INDEX_LOCAL, INDEX_FUNCTION, INDEX_SECTION, INDEX_BUILTIN,
    INDEX_META /* local to elaboration, never stored in a declaration */
} IndexForm;
typedef struct IndexType {
    IndexForm form;
    const char *name;
    size_t position, count;
    struct IndexType **args;
    bool quoted_operands;
} IndexType;

typedef struct {
    IndexType *result;
    const char *text;
    size_t hidden;
    bool family, scheme;
} Telescope;

typedef struct {
    const char *source, *code;
    size_t arity;
    bool indexed;
} SortEntry;

typedef struct {
    const char *name, *sort, *binder;
    const char **domains, **names;
    size_t levels;
    struct Constructor *collection;
    IndexType *type;
    const char *wire;
    const char *const *actual;
    size_t position;
    bool variadic, function;
} Slot;

typedef struct FunctionSort {
    const char *name, *wire;
    Slot slot;
    struct FunctionSort *next;
    const char *alias;
    CeAtom *normalized;
} FunctionSort;

typedef struct {
    const char *name, *mode;
    Slot *ports;
    size_t inputs, arity;
    bool assumed;
    const char *absence_of;
    const char *formation;
    const char *observation;
    Telescope *telescope;
} Judgment;

typedef struct {
    const char *name, *text;
    Judgment *conclusion;
    size_t premises;
    CeTree *origin;
    bool from_equation;
} Inference;

typedef struct DerivedLaw {
    Inference reading;
    struct DerivedLaw *next;
} DerivedLaw;

typedef enum { COLLECTION_NONE, BAG, SET, VECTOR } Collection;

typedef struct Constructor {
    const char *name, *sort, *element, *unit, *cancel;
    const char *word;
    const char *policy;
    CeTree *context_line;
    size_t *contexts, ncontexts;
    size_t introduced;
    Slot *args;
    size_t arity;
    bool *reactive, *tested;
    bool transparent, constructed, inspected, silent;
    bool each, covered, redex, guarded, boundary;
    struct Constructor *prefix, *wrapped;
    Collection kind;
    bool structural, bare, flatten;
    const char *representative;
    struct Constructor *next_carrier;
    const char *alias;
    bool in_field;
    bool sort_code;
    Telescope *telescope;
} Constructor;

/* Rigid constructor observations of a rule. A port refers to the same
 * captured value on both sides. A null view gives no information, in
 * particular about the result of a scoped application. */
typedef struct RuleView {
    Constructor *head;
    struct RuleView **parts;
    size_t arity, port;
    /* A positive index denotes an object binder, nearest first. */
    size_t local;
} RuleView;

typedef struct {
    const char *relation, *transition;
    RuleView **arguments, *left, *right;
    size_t arity;
    Judgment *positive;
    bool negative;
} PremiseView;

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
    const char *sort;
    RuleView input, output;
} StructuralForm;

typedef struct Rule {
    const char *name, *from, *to, *text, *inverse, *law;
    struct Rule *first_case, *next_case;
    RuleSorts *forms;
    StructuralForm *structural;
    size_t nforms;
    bool context, equation, projected, constant_alias, conditional, step_premise;
    bool issues, takes_rest, keeps_rest;
    Constructor **opens;
    size_t nopens;
    Constructor *owner;
    size_t slot, block;
    CeTree *source, *declaration;
    struct SchemeUse *instances;
    RuleView *input, *output;
    QueryView *queries;
    /* Domains of the free variables of a typed law. Numbered entries
     * correspond to the ports in both views. */
    const char **domains;
    size_t ndomains;
    bool value_ports;
    PremiseView *premises;
    size_t npremises;
} Rule;

static inline RuleView *rule_input_at(const Rule *r, const char *sort) {
    return r->structural && sort && !strcmp(r->structural->sort,sort)?&r->structural->input:r->input;
}

static inline RuleView *rule_output_at(const Rule *r, const char *sort) {
    return r->structural && sort && !strcmp(r->structural->sort,sort)?&r->structural->output:r->output;
}

/* The prefix arguments inferred for this occurrence, in the order of
 * the constructor or judgment telescope. */
const char *const *gslt_sort_arguments(const Rule *, const CeTree *);

static inline bool gslt_sort_head(const Constructor *c) {
    return c && (c->sort_code || (c->telescope && c->telescope->family));
}

typedef struct {
    const char *relation;
    Constructor *call, *zero, *successor, *nil, *cons;
} BodyProvider;

typedef struct {
    Constructor *start, *reserve, *run;
    size_t world_slot, prior_slot;
} Allocation;

typedef struct Tuple {
    const char *values, **columns;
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

typedef struct FamilyName {
    const char *name;
    CeTree *value;
    struct FamilyName *prior;
} FamilyName;

typedef struct RequiredFamily {
    const char *name, **domains;
    size_t arity;
    struct RequiredFamily *next;
} RequiredFamily;

typedef struct FamilyInquiry {
    const char *family, *name;
    CeTree *stage, *body;
    FamilyName *env;
    struct FamilyInquiry *next;
} FamilyInquiry;

typedef struct {
    uint32_t first, last, target;
} GsltInterval;

typedef struct {
    bool accepts, productive;
    size_t count;
    GsltInterval *edges;
} GsltState;

typedef struct GsltToken {
    const char *sort, *table;
    CeTree *source;
    size_t count, start;
    GsltState *states;
    struct GsltToken *next;
} GsltToken;

typedef struct {
    const char *sort, *run, *result, *ready;
} ControlPort;

typedef struct ControlTable {
    const char *relation, *test;
    struct ControlTable *next;
} ControlTable;

typedef struct {
    const char *name, *state, *prefix;
    ControlPort *ports;
    size_t count;
    struct StepGraph *graph;
    ControlTable *tables;
    const char *before_tables;
    size_t original_blocks;
    bool words;
} LocalControl;

typedef struct {
    const char *name;
    struct Instance *instances;
    FamilyInquiry *inquiries;
    size_t strategies;
    LocalControl *control;
    const char *notation;
    struct Priority *priorities;
    GsltToken *tokens;
    struct Sign *signs;
    struct Source *origin;
    Precedence *levels;
    const char **sorts, **scalar;
    size_t nsorts;
    const char **exports;
    size_t nexports;
    Constructor *terms, *bag;
    size_t nterms;
    struct BlockOrigin **origins;
    size_t nblocks;
    Constructor *carriers;
    FunctionSort *functions;
    size_t ncarriers;
    Rule *rules;
    size_t nrules, nequations;
    CettaGsltLaw *assumptions;
    size_t nassumptions;
    Judgment *judgments;
    struct QuestionEdge *questions;
    bool checks_absence;
    bool operations_only;
    RequiredFamily *required;
    Inference *inferences;
    DerivedLaw *conversions, *last_conversion;
    size_t njudgments, ninferences, inference_capacity;
    const char *families;
    size_t ports;
    const char *signature, *program, *reverse, *string_sort, *integer_sort, *all_objects;
    const char *boolean_sort, *decimal_sort;
    size_t explicit_sorts;
    bool string_literal;
    const char *universe;
    SortEntry *kinds;
    size_t nkinds;
    Constructor *sort_operators;
    size_t noperators;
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
    bool structural_steps, collections, needs_domains, indexed, handed, forming;
    /* Equality is observed through the typed conversion relation when
     * the presentation has no complete structural projection. */
    bool explicit_equations;
    bool inverse_complete, simple_effects, judgment_steps;
} Theory;

/* Instantiate only the earlier fields. A section's own local arguments
 * remain bound until its body is inspected. All results belong to a. */
Slot gslt_instance_slot(CeArena *a, const Theory *t, Slot slot,
                        const char *const *values, const char *const *locals);
const char *gslt_instance_sort(CeArena *a, const Theory *t, const Constructor *c,
                               const char *const *values);
const char *gslt_open_indices(CeArena *a, const Theory *t, const char *sort,
                              const char *const *values, size_t count, size_t lift);

enum {
    RESTRICT_ZERO=1, EXCHANGE=2, EXTRUDE=4, BOUNDARY=8, CHOICE_ZERO=16,
    UNFOLD=32, REPEAT_ZERO=64, REPEAT_TWICE=128, DISTRIBUTE=256, CONTRACT=512,
    ACT_IDENTITY=1024, ACT_COMPOSE=2048, ACT_PREFIX=4096,
    REPEAT_LAWS=UNFOLD|REPEAT_ZERO|REPEAT_TWICE|DISTRIBUTE|CONTRACT
};

static inline bool has_laws(const Theory *t, unsigned mask) {
    return (t->laws & mask)==mask;
}

typedef struct Obligation {
    CeTree *row;
    Rule *law;
    const char *goal, *evidence, *extended;
    struct Obligation *next;
} Obligation;

typedef struct Instance {
    const char *theory, *parameter, *required, *argument;
    bool inherited;
    struct Instance *next;
    Theory *supplied;
    Obligation *obligations;
} Instance;


typedef struct {
    CeArena *arena;
    CeGrammar *grammar;
    CeError *error;
    const char *allocate, *reflect, *strategy, *notation;
    Instance *instances;
    /* A request for all declared formations, including separate structural
     * carriers. The observer instead selects the named sort of its subject. */
    bool declared;
    bool collect_obligations;
    struct GlobalReference *globals;
    size_t additional_frames;
    size_t next_instance;
} GsltReader;

bool gslt_token(GsltReader *, Theory *, const char *sort, CeTree *items);
bool gslt_token_accepts(const GsltToken *, const char *text);
void gslt_control_tables(Theory *t, FILE *out);

/* Supply a path or a closed catalog of texts. An empty selection uses the
 * module entry. A signature reading stops before rule interpretation. */
typedef struct {
    const char *path, *theory;
    const CettaGsltSource *sources;
    CettaGsltLibrary library;
    size_t count;
    bool signature_only;
} GsltInput;

bool cetta_gslt_read(GsltReader *reader, Theory *theory, GsltInput input);
bool cetta_gslt_formal(GsltReader *reader, const Theory *installed, const char *name, Theory *formal);

typedef struct {
    Constructor *head;
    CeTree *arguments, *rest;
    bool collection, literal;
} GsltOperands;
bool cetta_gslt_operands(GsltReader *reader, Theory *theory, size_t block, CeTree *term,
                         const char *sort, GsltOperands *result);

static inline bool same(const char *a, const char *b) {
    return a && b && !strcmp(a,b);
}
static inline const GsltToken *token_at(const Theory *t, const char *sort) {
    for (const GsltToken *p=t->tokens;p;p=p->next) if (same(sort,p->sort)) return p;
    return NULL;
}
/* Checking a literal uses the field's expected sort. Inference without
 * a field must find a unique carrier, even for two sorts both declared
 * as String. A quoted label is never an implicit conversion between them. */
static inline const char *scalar_kind(const Theory *t, const char *sort) {
    if (t->scalar && sort) for (size_t i=0;i<t->nsorts;++i)
        if (same(sort,t->sorts[i])) return t->scalar[i];
    return NULL;
}
static inline const char *literal_sort(const Theory *t, const char *kind, const char *expected) {
    const char *result=NULL;
    if (t->scalar) for (size_t i=0;i<t->nsorts;++i) {
        if (!same(kind,t->scalar[i]) || (expected && !same(expected,t->sorts[i]))) continue;
        if (result) return NULL;
        result=t->sorts[i];
    }
    return result;
}
static inline bool typed_strings(const Theory *t) {
    return t->njudgments || t->integer_sort || t->boolean_sort || t->decimal_sort || t->tokens || t->string_literal;
}
static inline const SortEntry *original_sort(const Theory *t, const char *name) {
    for (size_t i=0;i<t->nkinds;++i) if (same(name,t->kinds[i].source)) return t->kinds+i;
    return NULL;
}
static inline const char *sort_code_name(const Theory *t, const char *name) {
    const SortEntry *k=original_sort(t,name);
    return k?k->code:name;
}
static inline Constructor *sort_operator(const Theory *t, const char *name) {
    for (size_t i=0;i<t->noperators;++i)
        if (same(name,t->sort_operators[i].name)) return t->sort_operators+i;
    return NULL;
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
/* Both languages use UTF-8 directly. The authored Transform writer
 * leaves newlines in strings. A module token must escape them. Byte
 * escapes from a Cesta atom are outside the module string grammar. */
static inline void gslt_emit_bytes(void *context, const char *bytes, size_t n) {
    char **p=context;
    memcpy(*p,bytes,n);
    *p+=n;
}

static inline const char *gslt_string(CeArena *a, const char *text, bool raw_newlines) {
    size_t n=strlen(text);
    char *start=ce_alloc(a,2*n+3), *p=start;
    *p++='"';
    cetta_string_literal_escape(text,n,CETTA_STRING_LITERAL_RAW,raw_newlines,gslt_emit_bytes,&p);
    *p++='"';
    *p=0;
    return start;
}

static inline const char *quote(CeArena *a, const char *text) {
    return gslt_string(a,text,true);
}

static inline const char *gslt_quoted_label(CeArena *a, const char *text) {
    return gslt_string(a,text,false);
}

static inline void gslt_emit_file(void *out, const char *bytes, size_t n) {
    fwrite(bytes,1,n,out);
}

static inline void gslt_write_string(FILE *out, const char *text, size_t len) {
    fputc('"',out);
    cetta_string_literal_escape(text,len,CETTA_STRING_LITERAL_RAW,true,gslt_emit_file,out);
    fputc('"',out);
}
static inline const Constructor *sort_carrier(const Theory *t, const char *sort) {
    for (const Constructor *c=t->carriers;c;c=c->next_carrier)
        if (same(sort,c->sort)) return c;
    return NULL;
}
static inline const FunctionSort *function_sort(const Theory *t, const char *sort) {
    for (FunctionSort *p=t->functions;p;p=p->next) if (same(sort,p->name)) return p;
    return NULL;
}
/* A structural sort is a type expression. Only a registered carrier
 * supplies such a term. Ordinary sort names are always quoted. */
static inline const char *wire_sort(CeArena *a, const Theory *t, const char *sort) {
    const FunctionSort *function=function_sort(t,sort);
    if (function) return function->wire;
    if (t->indexed && (*sort=='(' || *sort=='$' || *sort=='^')) return sort;
    const Constructor *carrier=sort_carrier(t,sort);
    return carrier?carrier->sort:quote(a,sort);
}
static inline const char *structural_sort(CeArena *a, const Theory *t, Collection kind, const char *element) {
    return ce_format(a,"(%s %s)",collection_type(kind),wire_sort(a,t,element));
}

/* A structural collection in a polymorphic field may first acquire its
 * closed element sort in a consumer. Keep that specialization in the
 * consumer's arena rather than modifying the shared presentation. */
Constructor *gslt_structural_carrier(CeArena *a, const Theory *t, Collection kind, const char *element);
static inline const char *named_sort(const Theory *t, const char *sort) {
    const FunctionSort *function=function_sort(t,sort);
    if (function && function->alias) return function->alias;
    const Constructor *carrier=sort_carrier(t,sort);
    return carrier?carrier->alias:sort;
}
static inline bool binds_sort(Slot p, const char *sort) {
    for (size_t i=0;i<p.levels;++i) if (same(p.domains[i],sort)) return true;
    return false;
}
static inline bool declared_binding_sort(const Theory *t, const char *sort) {
    for (Constructor *c=t->carriers;c;c=c->next_carrier)
        if (binds_sort(c->args[0],sort)) return true;
    for (size_t i=0;i<t->nterms;++i)
        for (size_t j=0;j<t->terms[i].arity;++j)
            if (binds_sort(t->terms[i].args[j],sort)) return true;
    return false;
}

static inline bool same_slot(Slot x, Slot y) {
    if (!same(x.sort,y.sort) || x.levels!=y.levels || x.variadic!=y.variadic) return false;
    for (size_t i=0;i<x.levels;++i)
        if (!same(x.domains[i],y.domains[i])) return false;
    return true;
}

/* Domains run from the outermost local to the innermost. The same
 * telescope sorts rules, observations and generated predicates.
 * A Transform destination supplies its sort registry. The observer
 * uses the local type spelling for comparing open bodies. */
static inline const char *slot_type(CeArena *a, Slot p, size_t first, const Theory *wire) {
    if (wire && !first && p.wire) return p.wire;
    const char *type=wire?wire_sort(a,wire,p.sort):p.sort;
    for (size_t i=p.levels;i>first;--i) {
        const char *d=p.domains[i-1];
        if (wire) d=wire_sort(a,wire,d);
        if (p.variadic && i==1) d=ce_format(a,"(Multi %s)",d);
        type=wire?ce_format(a,"(Arrow %s %s)",d,type):ce_format(a,"(%s -> %s)",d,type);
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
/* A predicate on the total space can range over every fibre of one
 * family. Terms and transitions keep their full instantiated sort.
 * The domain of a field selected by a variable ranges over all objects. */
static inline const char *family_sort(const Theory *t, const char *sort) {
    const FunctionSort *function=function_sort(t,sort);
    if (!t->all_objects || known_sort(t,sort) || sort_carrier(t,sort) || (function && function->alias))
        return named_sort(t,sort);
    if (sort && sort[0]=='(' && sort[1]=='"') {
        const char *e=strchr(sort+2,'"');
        size_t k=e?(size_t)(e-sort-2):0;
        for (size_t i=0;i<t->nsorts;++i)
            if (k && strlen(t->sorts[i])==k && !memcmp(sort+2,t->sorts[i],k)) return t->sorts[i];
    }
    return t->all_objects;
}
/* This is a necessary type compatibility test, never a proof of a rule
 * application. Free indices in a schema can be determined by the actual
 * firing. Rejecting a closed instance just because the template contains
 * a variable would make a labeled diamond incorrectly refutable. */
static inline bool endpoint_compatible(const char *pattern, const char *actual) {
    if (same(pattern,actual)) return true;
    if (!pattern || !actual) return false;
    if (*pattern=='$') return true;
    if (*pattern!='(' || !strchr(pattern,'$')) return false;
    size_t prefix=strcspn(pattern," ");
    return !strncmp(pattern,actual,prefix) && actual[prefix]==' ';
}
static inline bool rule_returns(const Theory *t, const Rule *r, const char *sort) {
    (void)t;
    if (endpoint_compatible(r->to,sort)) return true;
    for (size_t i=0;i<r->nforms;++i) if (endpoint_compatible(r->forms[i].to,sort)) return true;
    return false;
}
static inline bool rule_starts(const Theory *t, const Rule *r, const char *sort) {
    (void)t;
    if (endpoint_compatible(r->from,sort)) return true;
    for (size_t i=0;i<r->nforms;++i) if (endpoint_compatible(r->forms[i].from,sort)) return true;
    return false;
}
static inline bool rule_pair(const Rule *r, const char *from, const char *to) {
    if (!r->nforms) return endpoint_compatible(r->from,from) && endpoint_compatible(r->to,to);
    for (size_t i=0;i<r->nforms;++i)
        if (same(r->forms[i].from,from) && same(r->forms[i].to,to)) return true;
    return false;
}
static inline const RuleSorts *rule_form(const Rule *r, const char *label) {
    for (size_t i=0;i<r->nforms;++i) if (same(r->forms[i].label,label)) return r->forms+i;
    return NULL;
}
#endif
