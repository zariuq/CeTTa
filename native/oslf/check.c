#if defined(__linux__) && !defined(_GNU_SOURCE)
#define _GNU_SOURCE
#endif
#define _POSIX_C_SOURCE 200809L
#include "internal.h"
#include "../open_memstream_v1.h"
#include "tcalc_cli.h"
#include "tcalc_formation.h"
#include "../../src/utf8.h"

#include <errno.h>
#include <stdlib.h>

/* Truth is ordered for conjunction and disjunction. An incomplete listing
 * can witness a diamond or defeat a box. Exhaustion alone proves neither. */
typedef enum { NO, OPEN, YES } Truth;
static Truth negate(Truth v) { return (Truth)(YES-v); }
static Truth both(Truth x, Truth y) { return x<y ? x : y; }
static Truth either(Truth x, Truth y) { return x>y ? x : y; }
static Truth truth(bool b) { return b ? YES : NO; }

typedef struct Node Node;
/* Object quantifiers bind closed guest values in the law. Lexical
 * references have a separate namespace from binders inside guest terms. */
typedef struct Quantifier {
    const char *name, *sort;
    Node *value;
    struct Quantifier *outer;
} Quantifier;
typedef struct {
    const char *from, *to, *rule;
    CeAtom *source, *at, *premises;
} StepTrace;

typedef struct Edge {
    Node *target;
    const char *proof;
    StepTrace trace;
    struct Edge *next;
    bool retained;
} Edge;

typedef struct TargetSearch {
    Node *target;
    const char *status;
    size_t first, count;
    struct TargetSearch *next;
} TargetSearch;

typedef struct InverseSource {
    Node *node;
    const char *status;
    size_t count;
    struct InverseSource *next;
} InverseSource;

typedef struct {
    bool asked, complete, enumerated;
    Edge *edges;
    Node *equality_source;
    const char *status, *provider, *parameters, *representative, *program;
    TargetSearch *searches;
    InverseSource *sources;
} Listing;

struct Node {
    Node *next, *bucket, *normal;
    size_t hash;
    const char *literal, *atom;
    const char *sort, *text;
    Constructor *head;
    Node **parts;
    Quantifier *parameter;
    size_t n, index, open, proof_id;
    bool lambda, bound, group;
    struct Discovery *discovery;
    struct Conversion *conversion;
    Listing forward, backward;
};

/* One unresolved subquestion, after instantiating any enclosing
 * parameters. These are possible continuations of a search. */
typedef struct ObligationSite {
    unsigned why;
    const char *op, *sort, *term, *relation, *arguments;
    size_t bound, found;
    struct ObligationSite *prior;
} ObligationSite;

typedef struct {
    Oslf *o;
    CeArena arena, predicate_terms;
    ObligationSite *outstanding;
    Quantifier *parameters;
    struct Formula *contexts;
    Constructor *carriers;
    Node *nodes;
    Node **table;
    size_t capacity, size;
    struct Split *splits;
    struct Presented *presentations;
    struct Incoming *incoming;
    struct Excluded *excluded;
    struct Definition *defs;
    struct Answer *answers, *submitted;
    struct Conversion *conversions;
    struct Valuation *valuation;
    struct Proof *proof;
    struct FixCache *fixed_cache;
    struct TreeBasis *bases;
    struct Advance *advance;
    const struct OfferedStep *offers;
    TcalcSession *session, *checking;
    const char *body_program;
    size_t ndefs;
    size_t work, remaining, visits, canonical, replay_work, reading;
    const char *invariant;
    const char *serial, *terminal, *embedding, *predicate_sort;
    size_t opened;
    unsigned limits;
    bool *unit_lifts;
    struct Discovery *path, *ranked;
    size_t loop;
    bool counterexample, shortest, require_move;
    bool failed, incomplete, selected;
} Graph;

enum {
    LIMIT_WORK=1u<<0, LIMIT_ROUNDS=1u<<1, LIMIT_STACK=1u<<2, LIMIT_LISTING=1u<<3,
    LIMIT_INVERSE=1u<<4, LIMIT_LABEL=1u<<5, LIMIT_STRUCTURE=1u<<6, LIMIT_DOMAIN=1u<<7,
    LIMIT_RELATION=1u<<8, LIMIT_FORM=1u<<9, LIMIT_SPLITS=1u<<10, LIMIT_REPEAT=1u<<11,
    LIMIT_JUDGMENT=1u<<12, LIMIT_EQUATION=1u<<13, LIMIT_TERM=1u<<14,
    LIMIT_NUMBER=1u<<15, LIMIT_MEMORY=1u<<16, LIMIT_INTERFACE=1u<<17
};

static Truth suspended(Graph *g, unsigned reason) {
    g->limits|=reason;
    return OPEN;
}

static Truth waiting_for(Graph *g, ObligationSite site) {
    if (g->proof && !g->replay_work) {
        site.prior=g->outstanding;
        g->outstanding=ce_alloc(&g->arena,sizeof(site));
        *g->outstanding=site;
    }
    return suspended(g,site.why);
}

static void limits(Graph *g, FILE *out) {
    static const struct { unsigned flag; const char *description; } kinds[]={
        {LIMIT_WORK,"work"}, {LIMIT_ROUNDS,"rounds"}, {LIMIT_STACK,"nesting"},
        {LIMIT_LISTING,"step-listing"}, {LIMIT_INVERSE,"predecessor-coverage"},
        {LIMIT_LABEL,"label-coverage"}, {LIMIT_STRUCTURE,"structural-coverage"},
        {LIMIT_DOMAIN,"sort-enumeration"}, {LIMIT_RELATION,"relation-interpretation"},
        {LIMIT_FORM,"constructor-presentations"}, {LIMIT_SPLITS,"scope-factorization"},
        {LIMIT_REPEAT,"replication-prefix"},{LIMIT_JUDGMENT,"judgment-search"},
        {LIMIT_EQUATION,"equation-class"},{LIMIT_TERM,"term-size"},
        {LIMIT_NUMBER,"number-size"},{LIMIT_MEMORY,"memory"},{LIMIT_INTERFACE,"operation-interface"}
    };
    if (g->incomplete) g->limits|=LIMIT_STRUCTURE;
    if (!g->remaining || !g->canonical) g->limits|=LIMIT_WORK;
    fprintf(out,",\"work\":%zu,\"limits\":[",g->work);
    bool comma=false;
    for (size_t i=0;i<sizeof(kinds)/sizeof(*kinds);++i) if (g->limits&kinds[i].flag) {
        if (comma) fputc(',',out);
        oslf_json(out,kinds[i].description);
        comma=true;
    }
    fputs("],\"obligations\":[",out);
    comma=false;
    for (size_t i=0;i<sizeof(kinds)/sizeof(*kinds);++i) if (g->limits&kinds[i].flag) {
        bool seen=false;
        for (const ObligationSite *p=g->outstanding;p;p=p->prior) {
            if (!(p->why&kinds[i].flag)) continue;
            if (comma) fputc(',',out);
            fputs("{\"kind\":",out); oslf_json(out,kinds[i].description);
            if (p->op) { fputs(",\"operator\":",out); oslf_json(out,p->op); }
            if (p->sort && *p->sort) { fputs(",\"sort\":",out); oslf_json(out,p->sort); }
            if (p->term) { fputs(",\"subject\":",out); oslf_json(out,p->term); }
            if (p->relation) { fputs(",\"relation\":",out); oslf_json(out,p->relation); }
            if (p->arguments) { fputs(",\"arguments\":",out); oslf_json(out,p->arguments); }
            if (p->bound) fprintf(out,",\"required\":%zu,\"confirmed\":%zu",p->bound,p->found);
            fputc('}',out);
            seen=comma=true;
        }
        if (!seen) {
            if (comma) fputc(',',out);
            fputs("{\"kind\":",out); oslf_json(out,kinds[i].description);
            fputc('}',out);
            comma=true;
        }
    }
    fputc(']',out);
}

static bool fail(Graph *g, const char *reason) {
    g->failed=true;
    return ce_error(&g->o->error,0,"%s",reason);
}

static bool natural(const char *s, size_t *v) {
    if (!s || !*s || strspn(s,"0123456789")!=strlen(s)) return false;
    errno=0;
    *v=strtoul(s,NULL,10);
    return !errno;
}

static int order(const void *p, const void *q) {
    return strcmp((*(Node *const *)p)->text,(*(Node *const *)q)->text);
}

static Node *intern(Graph *g, Node value) {
    /* Hashes index the canonical terms. Equality checks the full typed
     * spelling, and traversal order remains independent of the index. */
    if (g->size==g->capacity) {
        g->capacity=g->capacity?2*g->capacity:128;
        g->table=ce_alloc(&g->arena,g->capacity*sizeof(*g->table));
        for (Node *n=g->nodes;n;n=n->next) {
            size_t i=n->hash%g->capacity;
            n->bucket=g->table[i];
            g->table[i]=n;
        }
    }
    for (const unsigned char *p=(const unsigned char *)value.text;*p;++p)
        value.hash=31*value.hash+*p;
    size_t i=value.hash%g->capacity;
    for (Node *n=g->table[i];n;n=n->bucket)
        if (n->hash==value.hash && same(n->text,value.text) && same(n->sort,value.sort)) return n;
    Node *n=ce_alloc(&g->arena,sizeof(*n));
    *n=value;
    n->next=g->nodes;
    g->nodes=n;
    n->bucket=g->table[i];
    g->table[i]=n;
    ++g->size;
    return n;
}

/* A template can use an earlier law variable as a type index. Give
 * these pending references lexical positions. No address or user name
 * becomes a Transform variable and no template enters the object table. */
static const char *index_argument(Graph *g, Node *term) {
    if (term->text) return term->text;
    if (!term->head && !term->lambda) {
        size_t depth=0;
        for (Quantifier *b=term->parameter;b;b=b->outer) ++depth;
        return ce_format(&g->arena,"$parameter%zu",depth);
    }
    const char *head=term->group?ce_format(&g->arena,"@bind %zu",term->index):
                     term->lambda?"lam":term->head->structural?term->head->name:quote(&g->arena,term->head->name);
    for (size_t i=0;i<term->n;++i)
        head=ce_format(&g->arena,"%s %s",head,index_argument(g,term->parts[i]));
    return ce_format(&g->arena,"(%s)",head);
}

static const char *fibre_sort(Graph *, Node *);
static Node *sort_code(Graph *, const char *);

static Node *index_code_term(Graph *g, const char *sort) {
    if (!g->o->guest.universe || !sort || sort[0]!='(' || sort[1]=='"') return NULL;
    Node *type=sort_code(g,sort);
    return type && type->head->structural?type:NULL;
}

static const char *object_sort(Graph *g, const char *sort) {
    Node *code=index_code_term(g,sort);
    const char *actual=code?fibre_sort(g,code):NULL;
    return actual?actual:sort;
}

/* Sort parameters may yield an arrow absent from the source's named
 * endpoints. Resolve its two fields with the same function slot used
 * by declared endpoints, without adding a declaration to the theory. */
static bool code_slot(Graph *g, Node *type, Slot *slot) {
    Theory *t=&g->o->guest;
    if (!type || !type->head || type->head!=sort_operator(t,"Arrow")) return false;
    Node *from=type->parts[0];
    bool many=from->head==sort_operator(t,"Multi");
    const char *domain=fibre_sort(g,many?from->parts[0]:from);
    const char *range=fibre_sort(g,type->parts[1]);
    if (!domain || !range) return false;
    if (slot) {
        *slot=(Slot){.levels=1,.domains=ce_alloc(&g->arena,sizeof(*slot->domains)),
                     .sort=range,.variadic=many,.function=true};
        slot->domains[0]=domain;
    }
    return true;
}

static bool arrow_slot(Graph *g, const char *sort, Slot *slot) {
    const FunctionSort *p=function_sort(&g->o->guest,sort);
    if (!p) return code_slot(g,index_code_term(g,sort),slot);
    if (slot) *slot=p->slot;
    return true;
}

static const char *application_sort(Graph *g, Constructor *c, Node **parts) {
    if (!c->telescope) return c->sort;
    const char **values=ce_alloc(&g->arena,c->arity*sizeof(*values));
    for (size_t i=0;i<c->arity;++i) values[i]=index_argument(g,parts[i]);
    return object_sort(g,gslt_instance_sort(&g->arena,&g->o->guest,c,values));
}

static Node *raw_application(Graph *g, Constructor *c, Node **parts, size_t n) {
    CeArena *a=&g->arena;
    if (!same(c->name,c->representative)) c=constructor(&g->o->guest,c->representative);
    if (c->transparent) return parts[0];
    if (c->cancel && parts[0]->head && same(parts[0]->head->name,c->cancel))
        return parts[0]->parts[0];
    if (c->flatten || c->unit) {
        size_t slots=0;
        for (size_t i=0;i<n;++i) slots+=c->flatten && parts[i]->head==c ? parts[i]->n : 1;
        Node **flat=ce_alloc(a,slots*sizeof(*flat));
        size_t k=0;
        for (size_t i=0;i<n;++i) {
            Node *item=parts[i];
            if (c->flatten && item->head==c) {
                for (size_t j=0;j<item->n;++j) flat[k++]=item->parts[j];
            } else if (!item->head || !same(item->head->name,c->unit)) flat[k++]=item;
        }
        if (!k && c->unit) return raw_application(g,constructor(&g->o->guest,c->unit),NULL,0);
        if (k==1 && c->flatten) return flat[0];
        n=k;
        parts=flat;
    }
    if (c->element && c->kind!=VECTOR && n>1) qsort(parts,n,sizeof(*parts),order);
    if (c->kind==SET && n>1) {
        size_t used=1;
        for (size_t j=1;j<n;++j) if (parts[j]!=parts[used-1]) parts[used++]=parts[j];
        n=used;
        if (n==1 && c->flatten) return parts[0];
    }
    const char *head=c->structural?c->name:quote(a,c->representative);
    size_t open=0, len=strlen(head)+3;
    for (size_t i=0;i<n;++i) {
        len+=strlen(parts[i]->text)+1;
        if (open<parts[i]->open) open=parts[i]->open;
    }
    char *s=ce_alloc(a,len);
    *s='(';
    char *end=stpcpy(s+1,head);
    for (size_t i=0;i<n;++i) {
        *end++=' ';
        end=stpcpy(end,parts[i]->text);
    }
    *end++=')';
    *end=0;
    return intern(g,(Node){.text=s,.sort=application_sort(g,c,parts),.head=c,.parts=parts,.n=n,.open=open});
}

#include "process.inc"

/* A term with a law parameter has been sort checked, but can only be
 * normalized after instantiation. Templates never enter the interning
 * table or contribute inhabitants of an enumerated domain. */
static Node *instance(Graph *g, Node *term) {
    if (!term || !term->parameter) return term;
    if (!term->head && !term->lambda) return term->parameter->value;
    if (term->lambda) {
        Node *body=instance(g,term->parts[0]);
        return body?reclose(g,term,body):NULL;
    }
    Node **parts=ce_alloc(&g->arena,term->n*sizeof(*parts));
    for (size_t i=0;i<term->n;++i)
        if (!(parts[i]=instance(g,term->parts[i]))) return NULL;
    return application(g,term->head,parts,term->n);
}

typedef struct Scope { const char *sort; struct Scope *outer; const char *hint; } Scope;
typedef struct { const char *name; Node *value; size_t uses; } Hole;

/* During formation a hole is a parameter. If the enclosing operator
 * changes sorts, the port supplies the first known type of that hole. */
static bool uses_hole(Hole *hole, const char *expected) {
    if (hole->uses++) return false;
    if (!hole->value->sort && hole->value->parameter)
        hole->value->sort=expected?expected:"";
    return !expected || same(expected,hole->value->sort);
}

/* The explicitly named atoms of a binding domain are additional
 * parameters in an open presentation. Its fibre is not enumerated. */
static bool binding_sort(const Theory *t, const char *sort) {
    const Allocation *a=&t->allocation;
    if (a->reserve && same(a->reserve->args[1-a->prior_slot].sort,sort)) return true;
    return declared_binding_sort(t,sort);
}

static Node *free_name(Graph *g, const char *sort, const char *name) {
    CeArena *a=&g->arena;
    return intern(g,(Node){.atom=name,.sort=sort,
           .text=ce_format(a,"((Free %s) %s)",wire_sort(a,&g->o->guest,sort),quote(a,name))});
}

static const char *trace_sort(Graph *, CeAtom *);

static Constructor *collection_for(Graph *g, Collection kind, const char *sort) {
    Theory *t=&g->o->guest;
    Constructor *op=collection_at(t,kind,sort);
    if (op || !t->indexed || !sort || *sort!='(' || !kind) return op;
    for (Constructor *c=g->carriers;c;c=c->next_carrier)
        if (c->kind==kind && same(c->sort,sort)) return c;
    CeError error={0};
    CeAtom *app=NULL;
    if (!ce_atom_read(&g->arena,ce_cstr(&g->arena,sort),&app,&error) ||
        !form(app,collection_type(kind),1)) return NULL;
    const char *element=trace_sort(g,app->items[1]);
    if (!element) return NULL;
    op=gslt_structural_carrier(&g->arena,t,kind,element);
    if (!same(op->sort,sort)) return NULL;
    op->next_carrier=g->carriers;
    g->carriers=op;
    return op;
}
static Node *read_term(Graph *, CeAtom *, const char *, Scope *, Hole *, bool);

/* The subject of a context can mention names bound outside it. No
 * binder of the context may catch one of them. */
static Node *plugged(Graph *g, const Hole *hole, const Scope *scope) {
    Node *value=hole->value;
    for (;scope;scope=scope->outer) value=shift(g,value,0,true);
    return value;
}

static Slot expanded_block(Graph *g, Slot slot, size_t count) {
    size_t levels=count+slot.levels-1;
    const char **domains=ce_alloc(&g->arena,levels*sizeof(*domains));
    for (size_t i=0;i<levels;++i) domains[i]=slot.domains[i<count?0:i-count+1];
    /* A block in a dependent result can still see the fixed locals
     * outside it. Opening the block puts count positions before them. */
    const char *sort=slot.function && slot.levels==1?
        gslt_open_indices(&g->arena,&g->o->guest,slot.sort,NULL,0,count):slot.sort;
    return (Slot){.levels=levels,.domains=domains,.sort=sort};
}

static Node *read_abstraction_at(Graph *g, CeAtom *x, Slot slot, Scope *scope, Hole *hole, bool wire,
                                 const char *annotation) {
    Slot profile=slot;
    size_t count=0;
    if (slot.variadic) {
        if (!form(x,"@bind",2) || x->items[1]->kind!=CE_ATOM_SYMBOL ||
            !natural(atom_text(x->items[1]),&count) || count>UINT32_MAX) return NULL;
        x=x->items[2];
        /* Verify that the stated width is present before allocating a
         * slot array. Extra lambdas belong to the result type. */
        CeAtom *body=x;
        for (size_t i=0;i<count;++i) {
            if (!form(body,"lam",1) && (wire || !form(body,"lam",2))) return NULL;
            body=body->items[body->len-1];
        }
        slot=expanded_block(g,slot,count);
        if (!slot.sort) return NULL;
    }
    for (size_t d=0;d<slot.levels;++d) {
        if (!form(x,"lam",1) && (wire || !form(x,"lam",2) || !atom_text(x->items[1]))) return NULL;
        Scope *local=ce_alloc(&g->arena,sizeof(*local));
        *local=(Scope){slot.domains[d],scope,x->len==3?atom_text(x->items[1]):NULL};
        x=x->items[x->len-1];
        scope=local;
    }
    Node *body=read_term(g,x,slot.sort,scope,hole,wire);
    for (size_t d=slot.levels;body && d;--d) {
        const char *type=annotation && !profile.variadic && d==1?annotation:slot_type(&g->arena,slot,d-1,NULL);
        body=abstraction(g,type,body);
    }
    if (body && profile.variadic)
        body=binder_block(g,annotation?annotation:slot_type(&g->arena,profile,0,NULL),count,body);
    return body;
}

static Node *read_abstraction(Graph *g, CeAtom *x, Slot slot, Scope *scope, Hole *hole, bool wire) {
    return read_abstraction_at(g,x,slot,scope,hole,wire,NULL);
}

static const char *concrete_sort(Theory *t, const char *name) {
    if (!name) return NULL;
    if (known_sort(t,name)) return name;
    for (const FunctionSort *p=t->functions;p;p=p->next)
        if (p->alias && (same(name,p->alias) || same(name,p->name))) return p->name;
    for (Constructor *c=t->carriers;c;c=c->next_carrier)
        if (same(name,c->alias) || same(name,c->sort)) return c->sort;
    return NULL;
}

static const char *structural_type(Graph *g, CeAtom *x) {
    Theory *t=&g->o->guest;
    if (x->len==2) {
        Collection kind=collection_kind(atom_text(x->items[0]),true);
        if (kind) {
            const char *element=structural_type(g,x->items[1]);
            for (Constructor *c=t->carriers;c;c=c->next_carrier)
                if (c->kind==kind && same(c->element,element)) return c->sort;
        }
    }
    if (form(x,"arrow",2) || form(x,"Arrow",2)) {
        const char *from=structural_type(g,x->items[1]), *to=structural_type(g,x->items[2]);
        return from && to?ce_format(&g->arena,"(%s -> %s)",from,to):NULL;
    }
    return concrete_sort(t,sort_code_name(t,atom_text(x)));
}

typedef struct DomainLayer {
    Collection kind;
    struct DomainLayer *outer;
} DomainLayer;

static const char *query_sort(Graph *, CeAtom *, Node **, DomainLayer **);

/* Public query terms and closed Transform answers use the same signature.
 * Interned subjects erase binder spelling and sort bag elements, retaining
 * multiplicity. A context accepts exactly one occurrence of its hole. */
static Node *read_term(Graph *g, CeAtom *x, const char *expected, Scope *scope, Hole *hole, bool wire) {
    Theory *t=&g->o->guest;
    CeArena *a=&g->arena;
    expected=object_sort(g,expected);
    if (!wire && form(x,"as",2) && x->items[0]->kind==CE_ATOM_SYMBOL && !constructor(t,"as")) {
        Node *index=NULL;
        const char *sort=query_sort(g,x->items[1],&index,NULL);
        if (!sort || (index && index->parameter) || (expected && !same(expected,sort))) return NULL;
        return read_term(g,x->items[2],sort,scope,hole,false);
    }
    if (!wire && g->parameters && form(x,"var",1) && x->items[0]->kind==CE_ATOM_SYMBOL) {
        const char *name=atom_text(x->items[1]);
        for (Quantifier *b=g->parameters;b;b=b->outer) if (same(name,b->name)) {
            if (expected && !same(expected,b->sort)) return NULL;
            Node *n=ce_alloc(a,sizeof(*n));
            *n=(Node){.sort=b->sort,.parameter=b};
            return n;
        }
        return NULL;
    }
    if (wire && x->len==2 && form(x->items[0],"Free",1)) {
        const char *sort=trace_sort(g,x->items[0]->items[1]), *name=atom_text(x->items[1]);
        if (!same(expected,sort)) return NULL;
        for (Node *k=g->nodes;k;k=k->next)
            if (same(k->atom,name) && same(k->sort,sort)) return k;
        if (g->o->tables && name && !strncmp(name,"var:",4)) return free_name(g,sort,name);
        return NULL;
    }
    if (wire && t->received && form(x,t->received,1) && same(expected,t->quotation->sort))
        return read_term(g,x->items[1],expected,scope,hole,true);
    const char *label=x->len ? atom_text(x->items[0]) : atom_text(x);
    Collection kind=!wire && x->len ? collection_kind(label,true) : COLLECTION_NONE;
    if (wire && x->len && x->items[0]->len==2) {
        CeAtom *app=x->items[0];
        kind=collection_kind(atom_text(app->items[0]),false);
        Constructor *inner=collection_for(g,kind,expected);
        if (!inner || !inner->structural || !same(trace_sort(g,app->items[1]),inner->element)) return NULL;
        label=collection_word(kind);
    }
    if (!label) return NULL;
    if (expected && (form(x,"lam",1) || (!wire && form(x,"lam",2)) || form(x,"@bind",2))) {
        Slot slot;
        if (arrow_slot(g,expected,&slot))
            return read_abstraction_at(g,x,slot,scope,hole,wire,expected);
    }
    /* A continuation can itself be the subject of a question. Without
     * an enclosing slot we need a unique abstraction signature. */
    if (!wire && !expected &&
        (form(x,"lam",1) || (form(x,"lam",2) && atom_text(x->items[1])))) {
        Slot *only=NULL;
        for (size_t i=0;i<t->nterms;++i) for (size_t j=0;j<t->terms[i].arity;++j) {
            Slot *p=t->terms[i].args+j;
            if (!p->levels) continue;
            if (only && !same_slot(*only,*p)) return NULL;
            only=p;
        }
        return only?read_abstraction(g,x,*only,scope,hole,false):NULL;
    }
    if (hole && form(x,"fvar",1) && same(atom_text(x->items[1]),hole->name)) {
        return uses_hole(hole,expected) ? plugged(g,hole,scope) : NULL;
    }
    if (!wire && x->kind==CE_ATOM_SYMBOL) {
        size_t k=0;
        for (Scope *b=scope;b;b=b->outer,++k) if (same(b->hint,label)) {
            if (!same(expected,gslt_open_indices(a,t,b->sort,NULL,0,k+1))) return NULL;
            return intern(g,(Node){.text=ce_format(a,"^%zu",k),.bound=true,.index=k,.open=k+1,.sort=expected});
        }
    }
    if ((!wire && form(x,"bvar",1)) || (wire && !x->len && label[0]=='^')) {
        size_t k;
        if (!natural(wire ? label+1 : atom_text(x->items[1]),&k)) return NULL;
        for (size_t i=0;i<k && scope;++i) scope=scope->outer;
        if (!scope || !same(expected,gslt_open_indices(a,t,scope->sort,NULL,0,k+1))) return NULL;
        return intern(g,(Node){.text=ce_format(a,"^%zu",k),.bound=true,.index=k,.open=k+1,.sort=expected});
    }
    if (!x->len && x->kind==CE_ATOM_TEXT && typed_strings(t)) {
        const char *found=literal_sort(t,"String",expected);
        if (!expected && t->string_sort && !found) return NULL;
        for (const GsltToken *p=t->tokens;p;p=p->next) {
            if ((expected && !same(expected,p->sort)) || !gslt_token_accepts(p,label)) continue;
            if (found) return NULL;
            found=p->sort;
        }
        if (found) return intern(g,(Node){.text=quote(a,label),.sort=found});
        if (expected && token_at(t,expected)) return NULL;
    }
    if (!x->len && x->kind==CE_ATOM_SYMBOL && t->boolean_sort &&
        (same(label,"true") || same(label,"false"))) {
        const char *sort=literal_sort(t,"Bool",expected);
        if (sort) return intern(g,(Node){.text=label,.sort=sort});
        if (!expected) return NULL;
    }
    if (!x->len && x->kind==CE_ATOM_SYMBOL && t->decimal_sort &&
        (!expected || same(expected,t->decimal_sort)) && tc_decimal_token(label,strlen(label))) {
        double d;
        char text[48];
        if (!tc_parse_double(label,strlen(label),&d) || !tc_format_double(text,sizeof(text),d)) return NULL;
        return intern(g,(Node){.text=ce_format(a,"%s",text),.sort=t->decimal_sort});
    }
    if (!x->len && t->integer_sort && x->kind==CE_ATOM_SYMBOL &&
        (!expected || same(scalar_kind(t,expected),"Integer"))) {
        const char *digits=label+(*label=='-');
        if (*digits && !digits[strspn(digits,"0123456789")]) {
            const char *sort=literal_sort(t,"Integer",expected);
            if (!sort) return NULL;
            while (*digits=='0' && digits[1]) ++digits;
            const char *number=*label=='-' && *digits!='0'?ce_format(a,"-%s",digits):digits;
            return intern(g,(Node){.text=number,.sort=sort});
        }
    }
    if (!wire && same(expected,t->universe) && same(label,"arrow") && !constructor(t,label)) label="Arrow";
    Constructor *op=same(expected,t->universe) && x->len && x->items[0]->kind==CE_ATOM_SYMBOL?
                    sort_operator(t,label):NULL;
    if (!wire && same(expected,t->universe)) label=sort_code_name(t,label);
    Constructor *c=op?op:kind?collection_for(g,kind,expected):constructor(t,label);
    if (wire && !c)
        for (Node *k=g->nodes;k;k=k->next)
            if (same(k->literal,label) && same(k->sort,expected) && x->len==1) return k;
    if (!wire && form(x,"fvar",1) && expected && atom_text(x->items[1]) &&
        binding_sort(t,expected)) {
        return free_name(g,expected,gslt_public_atom(a,atom_text(x->items[1])));
    }
    if (!c && !typed_strings(t) && same(expected,t->string_sort) && (!x->len || x->len==1))
        return intern(g,(Node){.text=ce_format(a,"(%s)",quote(a,label)),.sort=expected,.literal=label});
    if (!c || (!c->telescope && expected && !same(expected,c->sort))) return NULL;
    size_t n=x->len ? x->len-1 : 0;
    if (!c->element && c->arity!=n) return NULL;
    Node **parts=ce_alloc(a,(n+(hole?hole->value->n:0))*sizeof(*parts));
    const char **values=c->telescope?ce_alloc(a,n*sizeof(*values)):NULL;
    size_t used=0;
    for (size_t i=0;i<n;++i) {
        Slot slot=c->args[c->element?0:i];
        if (values) slot=gslt_instance_slot(a,t,slot,values,NULL);
        CeAtom *part=x->items[i+1];
        const char *word=atom_text(part);
        if (c->element && hole && word && !strncmp(word,"...",3) && same(word+3,hole->name)) {
            if (i+1!=n || !uses_hole(hole,c->sort)) return NULL;
            Node *value=plugged(g,hole,scope);
            if (value->parameter) parts[used++]=value;
            else if (value->head==c)
                for (size_t j=0;j<value->n;++j) parts[used++]=value->parts[j];
            else if (c->flatten || (c->unit && value->head && same(value->head->name,c->unit)))
                parts[used++]=value;
            else return NULL;
            continue;
        }
        if (slot.levels) parts[used]=read_abstraction(g,part,slot,scope,hole,wire);
        else parts[used]=read_term(g,part,c->wrapped?c->wrapped->sort:slot.sort,scope,hole,wire);
        if (!parts[used++]) return NULL;
        if (values) values[i]=index_argument(g,parts[i]);
    }
    if (wire && c==t->drop && form(x->items[1],t->received,1) && parts[0]->head==t->quotation)
        return parts[0]->parts[0];
    Node *result=application(g,c,parts,used);
    if (c->telescope && expected && !same(expected,result->sort)) return NULL;
    /* A resolved quotation seals its payload. The retract can still
     * expose an outer name, for example the channel @(*x). */
    if (c==t->quotation && result->head==c && result->open) return NULL;
    return result;
}

#include "definitions.inc"
#include "allocation.inc"

static bool supplied_literal(Theory *t, const char *name) {
    for (size_t i=0;i<t->nliterals;++i) if (same(t->literals[i],name)) return true;
    return false;
}

bool oslf_program(Oslf *o, size_t work, FILE *out) {
    Graph g={.o=o,.work=work,.canonical=work};
    bool ok=compile_definitions(&g);
    if (ok && g.incomplete) ok=fail(&g,"incomplete structural coverage of the supplied definitions");
    if (ok) {
        fputs(o->guest.program,out);
        if (g.body_program) fputs(g.body_program,out);
    }
    ce_arena_free(&g.arena);
    return ok;
}

/* A Transform record quotes only quotes and backslashes. In particular
 * the bytes for a Unicode name and a literal backslash remain distinct.
 * The declaration printer uses this same string convention. */
static void write_record(const CeAtom *x, FILE *out) {
    if (x->kind==CE_ATOM_TEXT) gslt_write_string(out,(const char *)x->text.data,x->text.len);
    else if (x->kind==CE_ATOM_SYMBOL) fwrite(x->text.data,1,x->text.len,out);
    else {
        fputc('(',out);
        for (size_t i=0;i<x->len;++i) {
            if (i) fputc(' ',out);
            write_record(x->items[i],out);
        }
        fputc(')',out);
    }
}

/* Paths and premise derivations are given at the original redex.
 * Keep that syntax so each position refers to the same binder and
 * occurrence as in the proof, even when projection changes its shape. */
static const char *trace_sort(Graph *g, CeAtom *type) {
    Theory *t=&g->o->guest;
    if (type && (form(type,"Pi",2) || form(type,"Arrow",2)))
        for (const FunctionSort *p=t->functions;p;p=p->next)
            if (p->normalized && ce_atom_equal(type,p->normalized)) return p->name;
    if (type && t->functions && form(type,"Arrow",2)) {
        const char *domain=trace_sort(g,type->items[1]), *body=trace_sort(g,type->items[2]);
        if (domain && body) {
            const char *name=ce_format(&g->arena,"(%s -> %s)",domain,body);
            if (function_sort(t,name)) return name;
        }
    }
    /* A nullary index can arrive as either a name or its nullary
     * application. Read the type through the same code constructors as
     * user-supplied indices. A term at sort Sort is an object too. */
    if (t->universe && type && type->len && type->items[0]->kind==CE_ATOM_TEXT) {
        Node *code=read_term(g,type,t->universe,NULL,NULL,true);
        if (code && gslt_sort_head(code->head)) return code->n?code->text:code->head->name;
    }
    if (type && type->len==2 && type->items[0]->kind==CE_ATOM_SYMBOL) {
        Collection kind=collection_kind(atom_text(type->items[0]),false);
        if (kind) {
            const char *element=trace_sort(g,type->items[1]);
            for (Constructor *c=t->carriers;c;c=c->next_carrier)
                if (c->kind==kind && same(c->element,element)) return c->sort;
        }
    }
    if (type && type->len && t->indexed) {
        char *data=NULL;
        size_t bytes=0;
        FILE *out=open_memstream(&data,&bytes);
        if (!out) return NULL;
        write_record(type,out);
        const char *sort=fclose(out)?NULL:(char *)ce_text(&g->arena,data,bytes).data;
        free(data);
        return sort;
    }
    return atom_text(type);
}

static bool trace_of(Graph *g, CeAtom *type, CeAtom *source, CeAtom *witness, StepTrace *trace) {
    if (!witness->len || !same(atom_text(witness->items[0]),"witness")) return false;
    bool pair=form(type,"sorts",2);
    *trace=(StepTrace){.source=source,.from=trace_sort(g,pair?type->items[1]:type),
                       .to=trace_sort(g,pair?type->items[2]:type)};
    for (size_t i=1;i<witness->len;++i) {
        CeAtom *part=witness->items[i];
        if (!trace->rule && part->len>=4 &&
            (same(atom_text(part->items[0]),"forward") || same(atom_text(part->items[0]),"reverse")))
            trace->source=part->items[3];
        if (part->len<4 || !same(atom_text(part->items[0]),"rewrite")) continue;
        trace->rule=atom_text(part->items[1]);
        trace->at=part->items[2];
        for (size_t j=4;j<part->len;++j) {
            CeAtom *p=part->items[j];
            if (p->len && same(atom_text(p->items[0]),"premises")) trace->premises=p;
        }
    }
    return trace->from && trace->to && trace->rule && trace->at->len &&
           same(atom_text(trace->at->items[0]),"at");
}

static bool add_claim(Graph *g, Listing *listing, CeAtom *claim, const char *line) {
    if (listing->equality_source) {
        Node *from=listing->equality_source;
        if (!form(claim,"prove",5) || !same(atom_text(claim->items[3]),"=") ||
            !same(trace_sort(g,claim->items[1]),from->sort))
            return fail(g,"malformed conversion claim");
        Node *to=read_term(g,claim->items[4],from->sort,NULL,NULL,true);
        if (!to || to->open) return fail(g,"unformed result of conversion");
        Edge *e=ce_alloc(&g->arena,sizeof(*e));
        *e=(Edge){.target=to,.proof=line,.next=listing->edges};
        listing->edges=e;
        return true;
    }
    if (!form(claim,"prove",5) || !same(atom_text(claim->items[3]),"~>"))
        return fail(g,"malformed step claim");
    /* A program with judgments supplies their derivations before the
     * computed root. Select the root's witness for the label, keeping
     * the complete claim (including every premise) for replay. */
    CeAtom *witness=claim->items[5];
    if (witness->len && same(atom_text(witness->items[0]),"derivation")) {
        CeAtom *root=witness->items[witness->len-1];
        if (root->len<4 || !same(atom_text(root->items[0]),"computed") ||
            !form(root->items[3],"prove",5)) return fail(g,"missing computed step conclusion");
        CeAtom *conclusion=root->items[3];
        for (size_t i=1;i<5;++i) if (!ce_atom_equal(claim->items[i],conclusion->items[i]))
            return fail(g,"computed step does not match the listed transition");
        witness=conclusion->items[5];
    }
    Edge *edge=ce_alloc(&g->arena,sizeof(*edge));
    if (!trace_of(g,claim->items[1],claim->items[2],witness,&edge->trace))
        return fail(g,"step without a rule or position");
    edge->target=read_term(g,claim->items[4],edge->trace.to,NULL,NULL,true);
    if (!edge->target || edge->target->open) return fail(g,"the step has no well-sorted target");
    edge->proof=line;
    edge->next=listing->edges;
    listing->edges=edge;
    return true;
}

#include "memo.inc"

static size_t listing_bytes(size_t work, size_t rate) {
    return work>(SIZE_MAX-3)/rate?SIZE_MAX-3:work*rate;
}

static char *run_listing(Graph *g, const char *text, size_t allowance, bool check_direct) {
    char *profile=ce_format(&g->arena,"budget=%zu",allowance);
    char *data=NULL,*errors=NULL;
    size_t bytes=0, len=0;
    size_t prefix=listing_bytes(allowance,64)+1;
    FILE *out=cetta_open_prefix_v1(&data,&bytes,prefix,NULL);
    FILE *err=cetta_open_memstream_v1(&errors,&len,NULL);
    if (!out || !err) {
        if (out) fclose(out);
        if (err) fclose(err);
        free(data); free(errors);
        fail(g,"cannot open the step result stream");
        return NULL;
    }
    /* A public fvar in a subject is a particular atom. It cannot
     * become the empty collection during observation. */
    const TcalcRunOptions options={.rigid_free_collections=true};
    int status=check_direct ? tcalc_checked_listing(text,strlen(text),allowance,g->replay_work,out,err) :
                            tcalc_run_text_options(text,strlen(text),"tcalc",profile,&options,out,err);
    bool damaged=ferror(out) || ferror(err);
    int end=fclose(out), diagnostics=fclose(err);
    if (status || damaged || end || diagnostics) fail(g,len && errors?errors:"step request failed");
    if (bytes>prefix && data) data[prefix]=0;
    free(errors);
    return data;
}

/* Replace the trusted terminal listing request with the check of one
 * closed claim. This also handles a judgment derivation in a premise. */
static void check_edge(Graph *g, const char *program, CeText edge) {
    size_t base=strlen(program);
    if (edge.len<8 || memcmp(edge.data,"(edge ",6) || edge.data[edge.len-1]!=')' ||
        base>SIZE_MAX-edge.len-32) {
        fail(g,"malformed step witness");
        return;
    }
    char *input=malloc(base+edge.len+32);
    if (!input) { fail(g,"cannot allocate step witness input"); return; }
    memcpy(input,program,base);
    char *p=stpcpy(input+base,"(check-proof ");
    memcpy(p,edge.data+6,edge.len-7);
    strcpy(p+edge.len-7,")\n");
    char *report=run_listing(g,input,g->replay_work?g->replay_work:g->work,false);
    if (!report || strncmp(report,"(proof checked ",15)) fail(g,"step witness did not check");
    free(report);
    free(input);
}

/* A selected edge is an input to the checker, never a command. Require
 * exactly one canonical atom, with the current source and source sort,
 * before using the enclosed proof. The result is deliberately partial. */
static bool canonical_edge(CeAtom *edge, CeText text) {
    char *data=NULL;
    size_t size=0;
    FILE *out=open_memstream(&data,&size);
    if (!out) return false;
    write_record(edge,out);
    bool ok=!fclose(out) && size==text.len && !memcmp(data,text.data,size);
    free(data);
    return ok;
}

static void selected_steps(Graph *g, Node *n, Node *source, Listing *l, bool back) {
    l->asked=true;
    l->status="selected witnesses";
    CeAtom *from;
    if (!ce_atom_read(&g->arena,ce_cstr(&g->arena,source->text),&from,&g->o->error)) {
        fail(g,"cannot read the current redex");
        return;
    }
    for (const OfferedStep *s=g->offers;s && !g->failed;s=s->next) {
        if (s->inverse!=back || !same(s->sort,n->sort) || !same(s->source,n->text)) continue;
        if (g->advance) ++g->advance->reuse.attempted_steps;
        CeAtom *row;
        CeText chars=ce_cstr(&g->arena,s->edge);
        if (!g->remaining || !ce_atom_read(&g->arena,chars,&row,&g->o->error) ||
            !form(row,"edge",1) || !canonical_edge(row,chars)) {
            fail(g,"invalid selected step or checking allowance exhausted");
            return;
        }
        --g->remaining;
        CeAtom *claim=row->items[1];
        if (!form(claim,"prove",5) || !same(atom_text(claim->items[3]),"~>") ||
            !ce_atom_equal(claim->items[2],from)) {
            fail(g,"step witness starts at the wrong subject");
            return;
        }
        CeAtom *sort=claim->items[1];
        if (form(sort,"sorts",2)) sort=sort->items[1];
        if (!same(trace_sort(g,sort),n->sort)) {
            fail(g,"step witness starts in the wrong sort");
            return;
        }
        check_edge(g,l->program,chars);
        if (g->failed || !add_claim(g,l,claim,s->edge)) return;
        if (g->advance) ++g->advance->reuse.rechecked_steps;
    }
    if (!l->edges) { fail(g,"no step witness for the requested subject"); return; }
    if (g->advance && remember_program(g,back)) {
        ++g->advance->current.selected_sources;
        ++g->advance->reuse.reused;
    }
}

/* Where the last whole observation within this many bytes ends. A quoted
 * value can hold line breaks and parentheses. */
static size_t whole_observations(const char *report, size_t limit) {
    size_t end=0, depth=0;
    bool quoted=false;
    for (size_t i=0;i<limit && report[i];++i) {
        if (quoted && report[i]=='\\') ++i;
        else if (report[i]=='"') quoted=!quoted;
        else if (quoted) continue;
        else if (report[i]=='(') ++depth;
        else if (report[i]==')' && depth && !--depth) end=i+1;
    }
    return end;
}

static Listing *read_listing(Graph *g, Listing *l, const char *text, bool back) {
    Theory *t=&g->o->guest;
    Observation *saved=remember(g,back,false,text);
    bool infer=g->replay_work && t->njudgments;
    char *fresh=saved && saved->report?NULL:run_listing(g,text,g->work,g->replay_work && !infer);
    const char *report=fresh?fresh:saved?saved->report:NULL;
    l->asked=true;
    /* A step can double a term, so the number of visits bounds no space.
     * One listing has room for 64 bytes for each unit of work, and all
     * long ones together for 256. A replay reads the same listings in the
     * same order, so it cuts them at the same places. */
    size_t length=report?strlen(report):0;
    size_t limit=listing_bytes(g->work,64);
    bool cut=length>limit;
    if (cut) length=whole_observations(report,limit);
    if (length>4096) {
        size_t total=listing_bytes(g->work,256);
        if (length>total-g->reading) { cut=true; length=0; }
        else g->reading+=length;
    }
    /* A quoted value can span physical lines. Parse the sequence once
     * and retain the original bytes of each complete observation. */
    CeAtom *rows=NULL;
    size_t size=length+2;
    char *sequence=NULL;
    if (report) {
        sequence=ce_alloc(&g->arena,size+1);
        sequence[0]='(';
        memcpy(sequence+1,report,length);
        sequence[length+1]=')';
        sequence[size]=0;
    }
    if (sequence && !ce_atom_read(&g->arena,(CeText){(unsigned char *)sequence,size},
                                  &rows,&g->o->error)) g->failed=true;
    for (size_t i=0;rows && i<rows->len && !g->failed;++i) {
        CeAtom *row=rows->items[i];
        size_t end=i+1<rows->len?rows->items[i+1]->offset:size-1;
        while (end>row->offset && strchr(" \t\r\n",sequence[end-1])) --end;
        CeText chars=ce_text(&g->arena,sequence+row->offset,end-row->offset);
        if (form(row,"edge",1)) {
            if (infer) check_edge(g,l->program,chars);
            if (!g->failed) add_claim(g,l,row->items[1],(char *)chars.data);
        }
        else if (form(row,l->equality_source?"representatives":"derivations",2)) {
            l->status=(char *)chars.data;
            l->enumerated=same(atom_text(row->items[1]),"complete");
            l->complete=!g->incomplete && l->enumerated && (!back || t->inverse_complete) &&
                        (!t->laws || t->structural_steps);
        } else fail(g,"unknown Transform observation");
    }
    if (!g->failed && cut) {
        l->status=l->equality_source?"(representatives unfinished (size))":"(derivations unfinished (size))";
        l->enumerated=l->complete=false;
        suspended(g,LIMIT_TERM);
    }
    if (!g->failed && !l->status) fail(g,"missing Transform coverage");
    remember_result(g,saved,report,l->enumerated);
    free(fresh);
    return l;
}

/* The console request copies the guest program. Only the resulting
 * terms, proofs and coverage survive the call, even on a large class. */
static void read_at(Graph *g, Listing *l, Node *source, bool back) {
    CeArena tmp={0};
    const char *request=l->equality_source?"representatives":"derivations";
    const char *sort=wire_sort(&tmp,&g->o->guest,source->sort);
    const char *text=ce_format(&tmp,"%s(%s %s %s)\n",l->program,request,sort,source->text);
    read_listing(g,l,text,back);
    ce_arena_free(&tmp);
}

#include "conversions.inc"

/* A term below a binder steps as it does with a fresh name for each
 * free index. The names are private to this listing. Its targets get
 * their indices back. */
static Node *name_indices(Graph *g, Node *n, size_t level) {
    if (n->open<=level) return n;
    if (n->bound) return free_name(g,n->sort,ce_format(&g->arena,"^%zu",n->index-level));
    if (n->lambda) return reclose(g,n,name_indices(g,n->parts[0],level+!n->group));
    Node **parts=ce_alloc(&g->arena,n->n*sizeof(*parts));
    for (size_t i=0;i<n->n;++i) parts[i]=name_indices(g,n->parts[i],level);
    return application(g,n->head,parts,n->n);
}

static Node *restore_indices(Graph *g, Node *n, size_t level) {
    if (n->atom && *n->atom=='^') {
        size_t k=strtoul(n->atom+1,NULL,10)+level;
        return intern(g,(Node){.text=ce_format(&g->arena,"^%zu",k),.bound=true,.index=k,.open=k+1,.sort=n->sort});
    }
    if (n->lambda) return reclose(g,n,restore_indices(g,n->parts[0],level+!n->group));
    if (!n->n) return n;
    Node **parts=ce_alloc(&g->arena,n->n*sizeof(*parts));
    for (size_t i=0;i<n->n;++i) parts[i]=restore_indices(g,n->parts[i],level);
    return application(g,n->head,parts,n->n);
}

/* Retain a proof-relevant listing at each subject, independent of the
 * calling formula. Derivations with the same target count once as a state. */
static Listing *steps(Graph *g, Node *n, bool back) {
    Listing *l=back?&n->backward:&n->forward;
    Theory *t=&g->o->guest;
    if (l->asked) return l;
    bool outside=n->open || (n->lambda && !arrow_slot(g,n->sort,NULL));
    if (g->selected && ((back && !t->inverse_complete) || outside || t->explicit_equations)) {
        fail(g,"a selected step requires a closed subject and an admitted direction");
        return l;
    }
    if (outside) {
        bool state=n->open && (!n->lambda || arrow_slot(g,n->sort,NULL));
        if (state && !back && !t->needs_domains && !t->laws && !t->nequations && !g->o->allocate) {
            Listing *named=steps(g,name_indices(g,n,0),false);
            if (g->failed) return l;
            l->program=named->program;
            l->status=named->status;
            l->complete=named->complete;
            l->enumerated=named->enumerated;
            Edge **tail=&l->edges;
            for (Edge *e=named->edges;e;e=e->next) {
                Edge *copy=ce_alloc(&g->arena,sizeof(*copy));
                *copy=*e;
                copy->next=NULL;
                copy->target=restore_indices(g,e->target,0);
                *tail=copy;
                tail=&copy->next;
            }
            l->asked=true;
            return l;
        }
        l->asked=true;
        l->complete=l->enumerated=!state;
        l->status="outside closed states";
        return l;
    }
    const char *program=back?t->reverse:t->program;
    if (!back && g->body_program) program=ce_format(&g->arena,"%s%s",program,g->body_program);
    if (!back && g->o->allocate) {
        l->provider=allocation_table(g,n);
        if (g->failed) return l;
        if (l->provider) program=ce_format(&g->arena,"%s%s\n",program,l->provider);
    }
    const char *extra="";
    for (Node *k=g->nodes;k;k=k->next)
        if (k->literal && (back || !supplied_literal(t,k->literal)))
            extra=ce_format(&g->arena,"%s(result-sort %s %s)\n",extra,quote(&g->arena,k->literal),
                quote(&g->arena,k->sort));
    if (*extra) {
        l->parameters=extra;
        program=ce_format(&g->arena,"%s%s",program,extra);
    }
    Node *source=t->laws && !back ? expose(g,n) : n;
    if (source!=n) l->representative=source->text;
    l->program=program;
    if (g->selected) {
        selected_steps(g,n,source,l,back);
        return l;
    }
    if (back && t->explicit_equations) inverse_class(g,n,l);
    else read_at(g,l,source,back);
    if (t->explicit_equations) for (Edge *e=l->edges;e && !g->failed;e=e->next)
        e->target=class_representative(g,e->target);
    return l;
}

/* A requested endpoint can guide a search without extending the
 * source's world. In particular a new free name in a predicate cannot
 * serve as the missing value of a result parameter. */
static bool supported_target(Node *source, Node *part) {
    if (part->atom || part->literal) return contains_node(source,part);
    for (size_t i=0;i<part->n;++i)
        if (!supported_target(source,part->parts[i])) return false;
    return true;
}

/* Complete only the evidence for this particular endpoint. Preserve
 * every index already used in a path and leave global coverage alone. */
static void seek_target(Graph *g, Node *source, Node *target) {
    Listing *l=&source->forward;
    Theory *t=&g->o->guest;
    if (g->failed || g->incomplete || g->selected || l->enumerated || !l->program || !t->needs_domains ||
        t->nequations || t->laws || target->open || target->lambda || !g->remaining) return;
    for (TargetSearch *p=l->searches;p;p=p->next) if (p->target==target) return;
    Edge **tail=&l->edges;
    size_t index=0;
    for (;*tail;tail=&(*tail)->next,++index) if ((*tail)->target==target) return;
    if (!supported_target(source,target)) return;
    --g->remaining;
    CeArena *a=&g->arena;
    const char *sort=wire_sort(a,t,source->sort);
    if (!same(source->sort,target->sort))
        sort=ce_format(a,"(sorts %s %s)",sort,wire_sort(a,t,target->sort));
    const char *text=ce_format(a,"%s(derivations %s %s ~> %s)\n",l->program,sort,source->text,target->text);
    Listing extra={.program=l->program};
    read_listing(g,&extra,text,false);
    if (g->failed) return;
    size_t count=0;
    for (Edge *e=extra.edges;e;e=e->next) {
        if (e->target!=target) { fail(g,"a requested step has a different endpoint"); return; }
        ++count;
    }
    *tail=extra.edges;
    TargetSearch *p=ce_alloc(a,sizeof(*p));
    *p=(TargetSearch){target,extra.status,index,count,l->searches};
    l->searches=p;
}

typedef struct Formula {
    const char *op, *name, *hole;
    size_t count, n;
    struct Formula **args, *parent, *binder, *object, *block, *next_context;
    Quantifier *scope, *quantifier;
    size_t level, proof_id, inner_binders, test_index;
    bool negative, backward, universal, group;
    Node **targets;
    Node *point, *index;
    DomainLayer *layers;
    bool checked_point;
    unsigned memo_scope;
    Judgment *judgment;
    Node *claim;
    Slot *focus;
    CeAtom *context, *label;
} Formula;

#include "observed_judgments.inc"

/* The head and all arguments of a family retain their term syntax.
 * A structural collection instead takes an element sort. For example
 * the code (HashSet ("Bit")) denotes the carrier (HashSet "Bit"). */
static const char *fibre_sort(Graph *g, Node *code) {
    if (!code) return NULL;
    if (!code->head && code->parameter) return index_argument(g,code);
    if (!gslt_sort_head(code->head)) return NULL;
    if (code->head->structural && code->n==2) {
        Slot slot;
        if (!code_slot(g,code,&slot)) return NULL;
        const char *name=slot_type(&g->arena,slot,0,NULL);
        const FunctionSort *p=function_sort(&g->o->guest,name);
        if (p) return p->name;
    }
    if (code->head->structural && code->n==1) {
        Collection kind=collection_kind(code->head->name,false);
        if (kind) {
            const char *element=fibre_sort(g,code->parts[0]);
            if (!element) return NULL;
            const char *sort=structural_sort(&g->arena,&g->o->guest,kind,element);
            if (code->parameter) return sort;
            Constructor *c=collection_for(g,kind,sort);
            return c?c->sort:NULL;
        }
    }
    return code->n?index_argument(g,code):code->head->name;
}

/* Quantification over a fibre needs an actual family application.
 * Earlier law variables may occur among its indices. */
static const char *query_sort(Graph *g, CeAtom *x, Node **index, DomainLayer **layers) {
    Theory *t=&g->o->guest;
    /* A structural type can wrap an indexed family without being
     * a term in the language's universe. Keep the wrappers outside
     * the code of the element while a law variable is still open. */
    if (t->indexed && x->len==2 && x->items[0]->kind==CE_ATOM_SYMBOL) {
        Collection kind=collection_kind(atom_text(x->items[0]),true);
        if (kind) {
            DomainLayer *outer=layers?*layers:NULL;
            if (layers) {
                *layers=ce_alloc(&g->arena,sizeof(**layers));
                **layers=(DomainLayer){kind,outer};
            }
            const char *element=query_sort(g,x->items[1],index,layers);
            if (!element) return NULL;
            const char *sort=structural_sort(&g->arena,t,kind,element);
            if (*index && (*index)->parameter) return sort;
            Constructor *c=collection_for(g,kind,sort);
            return c?c->sort:NULL;
        }
    }
    const char *name=concrete_sort(t,structural_type(g,x));
    if (name) {
        Constructor *head=constructor(t,name);
        if (gslt_sort_head(head) && head->arity) return NULL;
        return name;
    }
    if (!t->indexed || !x->len) return NULL;
    Node *code=read_term(g,x,t->universe,NULL,NULL,false);
    if (!code || code->open) return NULL;
    if (code->parameter && !code->head) {
        /* A term can choose a domain only if it ranges over actual
         * type codes. Each assignment is checked again on entry. */
        bool universe=same(t->universe,code->sort);
        for (size_t i=0;!universe && i<t->nterms;++i) {
            Constructor *c=t->terms+i;
            universe=gslt_sort_head(c) && same(c->sort,code->sort);
        }
        if (!universe) return NULL;
        *index=code;
        return index_argument(g,code);
    }
    *index=code;
    return fibre_sort(g,code);
}

static const char *queried_sort(Graph *g, const Formula *f) {
    if (!f->index) return f->name;
    const char *sort=fibre_sort(g,instance(g,f->index));
    for (DomainLayer *p=f->layers;sort && p;p=p->outer) {
        sort=structural_sort(&g->arena,&g->o->guest,p->kind,sort);
        if (!collection_for(g,p->kind,sort)) return NULL;
    }
    return sort;
}

static bool modal(const char *op) {
    return same(op,"dia") || same(op,"box") || same(op,"before") || same(op,"alwaysBefore") ||
        same(op,"atLeast") || same(op,"allButFewer");
}

static bool check_label(Graph *g, CeAtom *label) {
    if (same(atom_text(label),"any")) return true;
    bool under=form(label,"under",2);
    if (!under && !form(label,"rule",1)) return false;
    const char *name=atom_text(label->items[1]);
    Theory *t=&g->o->guest;
    size_t index=0,number;
    bool numbered=natural(name,&number);
    for (size_t i=0;i<t->nrules;++i) {
        Rule *r=&t->rules[i];
        if (r->equation) continue;
        if (rule_form(r,name)) return !under || check_label(g,label->items[2]);
        if (same(name,r->name) || (numbered && index==number)) {
            label->items[1]->text=ce_cstr(&g->arena,r->name);
            return !under || check_label(g,label->items[2]);
        }
        ++index;
    }
    return false;
}

static Formula *law_formula(Graph *, Formula *, CeAtom **, size_t);
static Formula *value_formula(Graph *, Formula *, CeAtom **, size_t);

static Formula *formula(Graph *g, CeAtom *x, Formula *parent, bool negative) {
    const char *op=x->len ? atom_text(x->items[0]) : atom_text(x);
    if (!op) return NULL;
    Formula *f=ce_alloc(&g->arena,sizeof(*f));
    f->op=op; f->parent=parent; f->negative=negative;
    f->scope=g->parameters;
    CeAtom **v=x->len?x->items+1:NULL;
    size_t n=x->len ? x->len-1 : 0;
    Theory *t=&g->o->guest;
    if (!x->len) for (Formula *p=parent;p;p=p->parent) {
        if (p->block) for (size_t i=0;i<p->block->n;++i) {
            Formula *coordinate=p->block->args[i];
            if (!same(coordinate->name,op)) continue;
            if (coordinate->negative!=negative) return NULL;
            f->binder=coordinate;
            return f;
        }
        if ((same(p->op,"mu") || same(p->op,"nu")) && same(p->name,op)) {
            if (p->negative!=negative) return NULL;
            f->binder=p;
            return f;
        }
    }
    if (same(op,"value")) return value_formula(g,f,v,n);
    if (same(op,"forall") || same(op,"exists") || same(op,"countOf") ||
        same(op,"at") || same(op,"equal") || same(op,"rel") ||
        same(op,"implies") || same(op,"inhabited") ||
        (same(op,"atLeast") && n==4 && !same(atom_text(v[1]),"forward") &&
         !same(atom_text(v[1]),"backward")))
        return law_formula(g,f,v,n);
    if (same(op,"judges")) return n==1?judgment_test(g,f,*v):NULL;
    if (same(op,"reach") || same(op,"is") || same(op,"isNot")) {
        if (!n || (!same(op,"reach") && n!=1)) return NULL;
        f->targets=ce_alloc(&g->arena,n*sizeof(*f->targets));
        f->n=n;
        for (size_t i=0;i<n;++i)
            if (!(f->targets[i]=read_term(g,v[i],NULL,NULL,NULL,false))) return NULL;
        return f;
    }
    if (same(op,"built") || same(op,"everyBuilt")) {
        if (!n || !(f->name=atom_text(*v))) return NULL;
        Constructor *c=constructor(t,f->name);
        if (!c || c->arity!=n-1) return NULL;
        ++v; --n;
    } else {
        Constructor *def=constructor(&g->o->logic,op);
        if (!def || n<def->arity) return NULL;
        if (modal(op)) {
            f->universal=same(op,"box") || same(op,"alwaysBefore") || same(op,"allButFewer");
            f->backward=same(op,"before") || same(op,"alwaysBefore");
            if (def->arity==2) {
                if (!natural(atom_text(*v),&f->count)) return NULL;
                ++v; --n;
                if (n>1 && (same(atom_text(*v),"forward") || same(atom_text(*v),"backward"))) {
                    f->backward=same(atom_text(*v),"backward");
                    ++v; --n;
                }
            } else f->count=1;
            if (n==2) {
                CeAtom *l=*v;
                if (form(l,"in",3)) {
                    if (f->backward || !(f->hole=atom_text(l->items[1]))) return NULL;
                    f->context=l->items[2];
                    f->next_context=g->contexts;
                    g->contexts=f;
                    l=l->items[3];
                }
                if (!check_label(g,l)) return NULL;
                f->label=l;
                ++v; --n;
            }
            if (n!=1) return NULL;
        } else {
            if (n!=def->arity) return NULL;
            if (n && !same(def->args[0].sort,"Formula")) {
                const char *type=def->args[0].sort;
                bool typing=same(op,"typed") || same(op,"untyped");
                bool arrow=typing && !t->universe && form(*v,"arrow",2);
                Collection group=typing && (*v)->len==2 ?
                    collection_kind(atom_text((*v)->items[0]),true):COLLECTION_NONE;
                if (arrow) {
                    if (!(f->name=structural_type(g,*v))) return NULL;
                } else if (group && !t->indexed) {
                    const char *member=atom_text((*v)->items[1]);
                    if (!known_sort(t,member)) return NULL;
                    f->name=ce_format(&g->arena,"(%s %s)",collection_type(group),quote(&g->arena,member));
                } else if (same(type,"Sort")) {
                    if (!(f->name=query_sort(g,*v,&f->index,&f->layers))) return NULL;
                } else if (!(f->name=atom_text(*v))) return NULL;
                if (same(type,"Count") && !natural(f->name,&f->count)) return NULL;
                if (same(type,"Kind") && !collection_kind(f->name,true)) return NULL;
                if (same(type,"Relation")) {
                    External *rel=relation_named(t,f->name);
                    if (rel && rel->arity!=1) return NULL;
                }
                if (same(type,"Variable") && (same(f->name,"top") || same(f->name,"bot"))) return NULL;
                ++v; --n;
            }
        }
    }
    f->n=n;
    f->args=ce_alloc(&g->arena,n*sizeof(*f->args));
    for (size_t i=0;i<n;++i) {
        f->args[i]=formula(g,v[i],f,negative!=same(op,"not"));
        if (!f->args[i]) return NULL;
    }
    return f;
}

#include "predicates.inc"

typedef struct Visit { Node *node; struct Visit *prior; size_t opened; Formula *coordinate; } Visit;
typedef struct Env {
    Formula *fix;
    Visit *path;
    struct Env *outer;
} Env;
static Truth evaluate(Graph *, Formula *, Node *, Env *, size_t, size_t);

#include "values.inc"

/* A recursive call to X reinstates the environment of X, discarding
 * visits in inner fixed points. A repeated position then closes the
 * outermost recurring binder, losing for mu and winning for nu. */
static Truth fixed(Graph *g, Env *env, Node *n, size_t depth, size_t stack) {
    for (Visit *p=env->path;p;p=p->prior)
        if (p->node==n && p->opened==g->opened && p->coordinate==env->fix)
        return truth(same(env->fix->op,"nu"));
    Visit v={n,env->path,g->opened,env->fix};
    Env next={env->fix,&v,env->outer};
    return evaluate(g,env->fix->args[0],n,&next,depth,stack+1);
}

#include "modal.inc"
#include "reachability.inc"
#include "progress.inc"
#include "proof.inc"
#include "fixed_cache.inc"

static Truth term_equality(Graph *, Node *, Node *);
static Truth reaches(Graph *, Formula *, Node *, Node *, Visit *, bool, size_t);

static Truth reach_cases(Graph *g, Formula *f, Node *n, Node *goal, Visit *seen, bool back, size_t depth) {
    Truth here=term_equality(g,n,goal);
    if (here==YES) return YES;
    for (Visit *v=seen;v;v=v->prior) if (v->node==n) return here;
    if (!depth || !g->remaining || g->failed) return suspended(g,depth?LIMIT_WORK:LIMIT_ROUNDS);
    --g->remaining;
    Visit path={n,seen,g->opened,NULL};
    Listing *l=steps(g,n,back);
    Truth v=l->complete?here:suspended(g,l->enumerated?LIMIT_STRUCTURE:LIMIT_LISTING);
    for (Edge *e=l->edges;e && v!=YES;e=e->next)
        v=either(v,reaches(g,f,e->target,goal,&path,back,depth-1));
    return v;
}

static Truth reaches(Graph *g, Formula *f, Node *n, Node *goal, Visit *seen, bool back, size_t depth) {
    if (!n || !goal) return suspended(g,LIMIT_DOMAIN);
    Proof *p=g->proof;
    if (p) proof_label(p,f,n);
    size_t start=p?p->stack.n:0;
    Truth result=reach_cases(g,f,n,goal,seen,back,depth);
    if (p) proof_record(p,f,n,depth,result,start);
    return result;
}

/* A single outer reach has precisely the test of μX.(is goal or ◇X).
 * Use the same breadth-first cut before considering a backwards search.
 * The test is a real formula occurrence retained for evidence and replay. */
static Formula *reach_point(Graph *g, Formula *f) {
    Formula *test=ce_alloc(&g->arena,sizeof(*test));
    *test=(Formula){.op="is",.n=1,.targets=f->targets,.parent=f};
    return test;
}

/* The constructor algebra in a one-variable context has one extra
 * generator at the variable's sort. Open nodes are shared with other
 * queries in this formula. Only admit the indicated variable, including
 * in a compound body. A further binder needs its own context. */
typedef struct Domain {
    const char *sort;
    struct Domain *outer;
    Node *local;
} Domain;

static bool fits_context(const Node *n, const Node *local) {
    if (!n->open) return true;
    if (!local || n->open!=1) return false;
    if (!n->head) return n==local;
    for (size_t i=0;i<n->n;++i)
        if (!fits_context(n->parts[i],local)) return false;
    return true;
}

/* Enumerate a finite sort by sums of constructor products. A cycle,
 * binding slot, external carrier or exhausted account leaves an open
 * domain. A discovered inhabitant still supplies existential evidence. */
static bool products(Graph *g, Constructor *c, Node **args, size_t pos, Node *local) {
    if (!g->remaining) return false;
    --g->remaining;
    if (pos==c->arity) {
        Node **copy=ce_alloc(&g->arena,pos*sizeof(*copy));
        if (pos) memcpy(copy,args,pos*sizeof(*copy));
        application(g,c,copy,pos);
        return true;
    }
    const char *sort=c->wrapped?c->wrapped->sort:c->args[pos].sort;
    for (Node *n=g->nodes;n;n=n->next) {
        if (!same(n->sort,sort) || !fits_context(n,local)) continue;
        args[pos]=n;
        if (!products(g,c,args,pos+1,local)) return false;
    }
    return true;
}

static bool enumerate(Graph *, const char *, Domain *);

#include "fibres.inc"
#include "words.inc"

/* A set over a covered finite domain is finite too. The empty set is
 * always available, even if a recursive type prevents full enumeration.
 * The table holds one node per member, regardless of its derivations. */
static bool collection_domain(Graph *g, Constructor *c, Domain *scope) {
    application(g,c,NULL,0);
    bool covered=enumerate(g,c->element,scope);
    size_t count=0;
    for (Node *n=g->nodes;n;n=n->next) if (same(n->sort,c->element) && fits_context(n,scope->local)) ++count;
    if (!count) return covered;
    size_t size=c->kind==SET && covered && count<sizeof(size_t)*8?(size_t)1<<count:0;
    if (!size || size-1>g->remaining) {
        /* Even in an unbounded collection a known member witnesses a
         * singleton. This never certifies exhaustion of the domain. */
        for (Node *n=g->nodes;n && g->remaining>1;n=n->next) {
            if (!same(n->sort,c->element) || !fits_context(n,scope->local)) continue;
            --g->remaining;
            Node **member=ce_alloc(&g->arena,sizeof(*member));
            *member=n;
            application(g,c,member,1);
        }
        return false;
    }
    Node **values=ce_alloc(&g->arena,count*sizeof(*values));
    size_t k=0;
    for (Node *n=g->nodes;n;n=n->next)
        if (same(n->sort,c->element) && fits_context(n,scope->local)) values[k++]=n;
    for (size_t mask=1;mask<size;++mask) {
        --g->remaining;
        size_t used=0;
        for (size_t bits=mask;bits;bits&=bits-1) ++used;
        Node **members=ce_alloc(&g->arena,used*sizeof(*members));
        size_t j=0;
        for (size_t i=0;i<count;++i) if ((mask>>i)&1) members[j++]=values[i];
        application(g,c,members,used);
    }
    return true;
}

static bool enumerate(Graph *g, const char *sort, Domain *outer) {
    Theory *t=&g->o->guest;
    size_t height=0;
    for (Domain *p=outer;p;p=p->outer)
        if (same(sort,p->sort) || ++height>1024) return false;
    if (!g->remaining) return false;
    --g->remaining;
    Domain current={.sort=sort,.outer=outer,.local=outer?outer->local:NULL};
    Slot function;
    if (arrow_slot(g,sort,&function)) return arrow_members(g,function,&current);
    for (Constructor *c=t->carriers;c;c=c->next_carrier)
        if (same(sort,c->sort)) return collection_domain(g,c,&current);
    for (Constructor *c=g->carriers;c;c=c->next_carrier)
        if (same(sort,c->sort)) return collection_domain(g,c,&current);
    if (t->universe && sort[0]=='(' && sort[1]!='"') return false;
    /* A kind of sort codes includes structural arrows and collections
     * even if all of its declared heads happen to be nullary. */
    const char *kind=scalar_kind(t,sort);
    bool complete=!same(t->universe,sort) && (!kind || same(kind,"Bool")) && !binding_sort(t,sort);
    if (same(kind,"Bool")) {
        intern(g,(Node){.text="false",.sort=sort});
        intern(g,(Node){.text="true",.sort=sort});
    }
    const GsltToken *token=token_at(t,sort);
    if (token && !token_domain(g,token)) complete=false;
    Constructor *involution=NULL;
    for (size_t i=0;i<t->nterms;++i) {
        Constructor *c=&t->terms[i];
        if (c->telescope) {
            if (!fibre_members(g,c,&current)) complete=false;
            continue;
        }
        if (!same(c->sort,sort)) continue;
        if (c->transparent) continue;
        if (same(c->cancel,c->name)) {
            if (involution) return false;
            involution=c;
            continue;
        }
        if (c->element) { if (!collection_domain(g,c,&current)) complete=false; continue; }
        bool finite=true;
        for (size_t j=0;finite && j<c->arity;++j)
            finite=!c->args[j].levels && enumerate(g,c->wrapped?c->wrapped->sort:c->args[j].sort,&current);
        if (!finite || !products(g,c,ce_alloc(&g->arena,c->arity*sizeof(Node *)),0,current.local)) complete=false;
    }
    /* Each normal form is a value from a different constructor or a
     * single application of the involution to such a value. Applying
     * it again returns the original. Other recursive constructors
     * retain their own coverage obligations. */
    if (involution) for (Node *n=g->nodes;n;n=n->next) {
        if (!same(n->sort,sort) || !fits_context(n,current.local) || n->head==involution) continue;
        if (!g->remaining) return false;
        --g->remaining;
        unary(g,involution,n);
    }
    return complete;
}

static bool serial(Theory *t, const char *sort, bool closed) {
    if (!t->simple_effects || t->collections || binding_sort(t,sort) ||
        scalar_kind(t,sort) || token_at(t,sort)) return false;
    for (size_t i=0;i<t->nterms;++i)
        if (same(sort,t->terms[i].sort) && !t->terms[i].covered) return false;
    if (closed) for (size_t i=0;i<t->nrules;++i)
        if (rule_starts(t,t->rules+i,sort) && !same(sort,t->rules[i].to)) return false;
    return true;
}

/* Sort codes can recursively mention their own kind. Try closed codes
 * before spending the allowance on larger applications. Enumerating
 * the rest prepends newly formed nodes to the same intern table, so
 * each candidate is still visited once and coverage is never assumed. */
typedef struct {
    const char *sort;
    Node *next, *first, *stop;
    bool expanded, covered;
} DomainScan;

static DomainScan domain_scan(Graph *g, const char *sort) {
    Theory *t=&g->o->guest;
    Node *first=NULL;
    if (t->indexed && same(sort,domain_kind(t))) {
        for (size_t i=0;i<t->nterms && g->remaining>1;++i) {
            Constructor *c=t->terms+i;
            if (gslt_sort_head(c) && !c->arity && same(c->sort,sort)) {
                --g->remaining;
                application(g,c,NULL,0);
            }
        }
        first=g->nodes;
    }
    return (DomainScan){.sort=sort,.first=first,.next=first};
}

static Node *next_member(Graph *g, DomainScan *scan) {
    while (!g->failed) {
        if (scan->next==scan->stop) {
            if (scan->expanded) return NULL;
            scan->expanded=true;
            scan->covered=enumerate(g,scan->sort,NULL);
            scan->next=g->nodes;
            scan->stop=scan->first;
            continue;
        }
        Node *n=scan->next;
        scan->next=n->next;
        if (!n->open && same(n->sort,scan->sort)) return n;
    }
    return NULL;
}

#include "trees.inc"

static Truth quantify(Graph *g, Formula *f, Env *env, size_t depth, size_t stack) {
    bool all=same(f->op,"everyOf");
    Formula *body=f->args[0];
    const char *sort=queried_sort(g,f);
    if (!sort) return suspended(g,LIMIT_DOMAIN);
    if (plain(body,all?"dia":"box") && plain(body->args[0],all?"top":"bot") &&
        serial(&g->o->guest,sort,false)) {
        g->serial=sort;
        return truth(all);
    }
    DomainScan scan=domain_scan(g,sort);
    Truth v=all?YES:NO;
    for (Node *n;(n=next_member(g,&scan));) {
        Truth part=evaluate(g,f->args[0],n,env,depth,stack+1);
        v=all?both(v,part):either(v,part);
        if (v==(all?NO:YES)) return v;
    }
    if (scan.covered) return v;
    v=tree_basis(g,f,sort,env,depth,stack);
    return v!=OPEN?v:waiting_for(g,(ObligationSite){.why=LIMIT_DOMAIN,.op=f->op,.sort=sort});
}

#include "tables.inc"
#include "authored.inc"
#include "models.inc"
#include "query.inc"
#include "spatial.inc"
#include "invariant.inc"

static bool contains_head(Node *n, Constructor *head) {
    if (n->head==head) return true;
    for (size_t i=0;i<n->n;++i) if (contains_head(n->parts[i],head)) return true;
    return false;
}

/* For contexts and unconditional, range-restricted rules, a constructor
 * absent from all contracta cannot be introduced into a term lacking it.
 * Capture-avoiding substitution preserves this property. */
static Truth absent_invariant(Graph *g, Formula *fix, Node *n) {
    bool nu=same(fix->op,"nu");
    Formula *body=fix->args[0];
    if (!g->o->guest.simple_effects || body->binder || !same(body->op,nu?"and":"or")) return OPEN;
    Formula *atom=body->args[0], *step=body->args[1];
    if (atom->binder || step->binder || !same(atom->op,nu?"isNot":"is") ||
        !same(step->op,nu?"box":"dia") || step->context || step->args[0]->binder!=fix) return OPEN;
    Constructor *head=atom->targets[0]->head;
    if (!head || head->constructed || contains_head(n,head)) return OPEN;
    g->invariant=head->name;
    return truth(nu);
}

/* If p steps to C[p] through reactive slots, congruence gives the
 * infinite chain p, C[p], C[C[p]], ... . Only plain slots are used. */
static bool embeds(Node *target, Node *n) {
    if (target==n) return true;
    Constructor *c=target->head;
    if (!c || c->element) return false;
    for (size_t i=0;i<c->arity;++i)
        if (c->reactive[i] && !c->args[i].levels && embeds(target->parts[i],n)) return true;
    return false;
}

static Truth recurrence(Graph *g, Formula *f, Node *n, size_t depth) {
    Theory *t=&g->o->guest;
    bool nu=same(f->op,"nu");
    Formula *body=f->args[0];
    if (!n->head || n->open || !t->simple_effects) return OPEN;
    if (plain(body,nu?"dia":"box") && body->args[0]->binder==f) {
        if (serial(t,n->sort,true)) { g->serial=n->sort; return truth(nu); }
        if (!depth) return OPEN;
        for (Edge *e=steps(g,n,false)->edges;e;e=e->next)
            if (embeds(e->target,n)) { g->embedding=e->target->text; return truth(nu); }
    }
    if (!plain(body,nu?"and":"or")) return OPEN;
    Formula *progress=body->args[0], *retained=body->args[1];
    if (plain(progress,nu?"dia":"box") && plain(progress->args[0],nu?"top":"bot") &&
        plain(retained,nu?"box":"dia") && retained->args[0]->binder==f && serial(t,n->sort,true)) {
        g->serial=n->sort;
        return truth(nu);
    }
    return OPEN;
}

static Truth unary_relation(Graph *g, Formula *f, Node *n) {
    External *rel=relation_named(&g->o->guest,f->name);
    ObligationSite site={.why=LIMIT_RELATION,.op=f->op,.sort=n->sort,.term=n->text,.relation=f->name};
    if (!rel || !rel->supplied) return waiting_for(g,site);
    External *base=rel->negative?rel->negative:rel;
    Truth in=NO;
    if (same(n->sort,base->sorts[0])) {
        in=related(g,base,&n,ce_format(&g->arena," %s",n->text));
        if (in==OPEN) return base->closed?suspended(g,LIMIT_EQUATION):waiting_for(g,site);
        if (rel->negative) in=negate(in);
    }
    return same(f->op,"inRelation")?in:negate(in);
}

static Truth constructor_test(Graph *g, Formula *f, Node *n, Env *env, size_t depth, size_t stack) {
    const char *op=f->op;
    bool all=same(op,"everyBuilt");
    Constructor *c=constructor(&g->o->guest,f->name);
    Theory *t=&g->o->guest;
    /* Bare syntax elaborates to a collection, not an application.
     * Its shape test is a split with two unrestricted arguments. */
    if (c->element) return truth(all);
    if (t->explicit_equations) {
        if (!c->telescope && !same(c->sort,n->sort)) return truth(all);
        Truth answer=truth(all);
        if (n->head==c) answer=arguments(g,f,n,env,depth,stack);
        if (answer==truth(!all)) return answer;
        Conversion *set=conversions(g,n);
        for (Edge *e=set?set->members.edges:NULL;e && !g->failed;e=e->next) {
            if (e->target==n || e->target->head!=c) continue;
            Truth other=arguments(g,f,e->target,env,depth,stack);
            answer=all?both(answer,other):either(answer,other);
            if (answer==truth(!all)) return answer;
        }
        return class_covered(g,n)?answer:suspended(g,LIMIT_EQUATION);
    }
    /* These heads can have many presentations in the same class. A
     * guarded constructor has one tuple of argument classes. */
    if (c==t->restriction || c==t->replicate || c->boundary || c==t->action)
        return structural_form(g,f,n,c,env,depth,stack);
    if (c==t->choice && has_laws(t,CHOICE_ZERO|RESTRICT_ZERO) && n->head &&
        same(n->head->name,t->bag->unit))
        return evaluate(g,f->args[0],application(g,c->wrapped,NULL,0),env,depth,stack+1);
    if (c->cancel) {
        /* For a retract A(B x) = x, a canonical t can be A(u)
         * either directly or by taking u = B(t). This is only
         * a presentation of t. It adds no equation B(A u) = u. */
        if (!same(c->sort,n->sort)) return truth(all);
        Node *inner=unary(g,constructor(&g->o->guest,c->cancel),n);
        Truth v=evaluate(g,f->args[0],inner,env,depth,stack+1);
        if (n->head!=c || v==truth(!all)) return v;
        Truth own=evaluate(g,f->args[0],n->parts[0],env,depth,stack+1);
        return all?both(v,own):either(v,own);
    }
    if (c->transparent) return same(n->sort,c->sort) ?
        evaluate(g,f->args[0],n,env,depth,stack+1) : truth(all);
    if (!n->head || !same(c->representative,n->head->representative)) return truth(all);
    return arguments(g,f,n,env,depth,stack);
}

/* A missing canonical presentation prevents a structural observation.
 * It says nothing about a propositional constant or a Boolean connective.
 * Check every requested premise separately. This permits e.g. an unknown
 * disjunct and a proved one, without certifying the unknown premise. */
static bool needs_presentation(Graph *g, Formula *f, Node *n) {
    if (!g->incomplete) return false;
    if (f->binder) return true;
    const char *op=f->op;
    if (same(op,"top") || same(op,"bot") || same(op,"and") || same(op,"or") || same(op,"not"))
        return false;
    /* A missing structural law leaves reflexivity intact. If building
     * the two representatives ran out of work, their interned identity
     * alone cannot certify that comparison. */
    if (same(op,"is") || same(op,"isNot")) return !g->canonical || n!=f->targets[0];
    if (modal(op)) return f->count && !plain(f->args[0],f->universal?"top":"bot");
    return true;
}

static Truth meaning(Graph *g, Formula *f, Node *n, Env *env, size_t depth, size_t stack) {
    if (!g->remaining || g->failed || stack>1024)
        return suspended(g,stack>1024?LIMIT_STACK:LIMIT_WORK);
    --g->remaining;
    ++g->visits;
    const char *op=f->op;
    if (needs_presentation(g,f,n)) return suspended(g,LIMIT_STRUCTURE);
    if (f->binder) {
        while (env && env->fix!=f->binder &&
               (!f->binder->block || env->fix->block!=f->binder->block)) env=env->outer;
        if (!env) return OPEN;
        Env target={f->binder,env->path,env->outer};
        return fixed(g,&target,n,depth,stack);
    }
    if (same(op,"value")) return read_value(g,f,n,env,depth,stack);
    if (same(op,"top")) return YES;
    if (same(op,"bot")) return NO;
    if (f->quantifier) return quantified(g,f,env,depth,stack);
    if (same(op,"at")) return evaluate(g,f->args[0],instance(g,f->targets[0]),env,depth,stack+1);
    if (same(op,"as")) return same(f->name,family_sort(&g->o->guest,n->sort))?
        evaluate(g,f->args[0],n,env,depth,stack+1):NO;
    if (same(op,"equal")) return term_equality(g,instance(g,f->targets[0]),instance(g,f->targets[1]));
    if (same(op,"rel") && !f->judgment) return relation_test(g,f);
    if (f->judgment) {
        Truth answer=asks_judgment(g,f,n);
        return same(op,"notHolds")?negate(answer):answer;
    }
    if (same(op,"and") || same(op,"or") || same(op,"not")) {
        Truth a=evaluate(g,f->args[0],n,env,depth,stack+1);
        if (same(op,"not")) return negate(a);
        if (same(op,"and")) return a==NO ? NO : both(a,evaluate(g,f->args[1],n,env,depth,stack+1));
        return a==YES ? YES : either(a,evaluate(g,f->args[1],n,env,depth,stack+1));
    }
    if (same(op,"mu") || same(op,"nu")) {
        if (f->block) return fixed(g,&(Env){f,NULL,env},n,depth,stack);
        Truth invariant=absent_invariant(g,f,n);
        if (invariant==OPEN) invariant=recurrence(g,f,n,depth);
        if (invariant!=OPEN) return invariant;
        if (!stack) {
            bool nu=same(op,"nu");
            Formula *test=reach_test(f,nu);
            if (test) return reachable_test(g,n,test,nu,depth);
            bool require_move;
            if (progress_test(f,nu,&test,&require_move))
                return progress(g,n,test,nu,require_move,depth);
        }
        Env start={f,NULL,env};
        return fixed(g,&start,n,depth,stack);
    }
    if (same(op,"is") || same(op,"isNot")) {
        Truth equal=term_equality(g,n,instance(g,f->targets[0]));
        return same(op,"is")?equal:negate(equal);
    }
    if (same(op,"reach")) {
        Truth v=NO;
        for (size_t i=0;i<f->n;++i) {
            size_t limit=depth<1024?depth:1024;
            Node *target=instance(g,f->targets[i]);
            Truth q=!stack && f->n==1 && !g->selected ?
                reachable_test(g,n,reach_point(g,f),false,limit) :
                reaches(g,f,n,target,NULL,false,limit);
            if (q==OPEN && g->o->guest.inverse_complete)
                q=reaches(g,f,target,n,NULL,true,limit);
            v=either(v,q);
        }
        return v;
    }
    if (modal(op)) return observe(g,f,n,env,depth,stack);
    if (same(op,"typed") || same(op,"untyped")) {
        const char *sort=queried_sort(g,f);
        return sort?truth((!n->open && same(sort,n->sort))==same(op,"typed")):suspended(g,LIMIT_DOMAIN);
    }
    if (same(op,"inRelation") || same(op,"notInRelation")) return unary_relation(g,f,n);
    if (same(op,"built") || same(op,"everyBuilt")) return constructor_test(g,f,n,env,depth,stack);
    if (same(op,"someOf") || same(op,"everyOf")) return quantify(g,f,env,depth,stack);
    if (same(op,"bound") || same(op,"notBound")) {
        size_t index=f->object ? g->opened-f->object->level : f->count;
        return truth((n->bound && n->index==index)==same(op,"bound"));
    }
    if (same(op,"body") || same(op,"everyBody")) {
        if (!n->lambda || (f->group && (!n->group || f->count!=n->index)))
            return truth(same(op,"everyBody"));
        if (n->group || !g->predicate_sort) return evaluate(g,f->args[0],n->parts[0],env,depth,stack+1);
        /* Re-entering a predicate under a binder changes the distance
         * to an outer object. Its defining level remains in scope. */
        size_t previous=f->level;
        f->level=++g->opened;
        Truth answer=evaluate(g,f->args[0],n->parts[0],env,depth,stack+1);
        --g->opened;
        f->level=previous;
        return answer;
    }
    return spatial(g,f,n,env,depth,stack);
}

#include "verify.inc"

/* An open alternative can be superseded by a definite witness. Only
 * keep limits encountered in unresolved parts of the question. */
static Truth evaluate(Graph *g, Formula *f, Node *n, Env *env, size_t depth, size_t stack) {
    unsigned previous=g->limits;
    Proof *p=g->proof;
    if (!n) return suspended(g,LIMIT_DOMAIN);
    if (p && p->reading) return verify_claim(g,f,n,env,depth,stack);
    FixKey key={0};
    if (fix_candidate(f,env)) {
        Reuse *old=fixed_lookup(g,f,n,env,depth,false,0,&key);
        if (old) {
            if (p) proof_append(&p->stack,old->claim);
            if (old->truth==OPEN) {
                if (old->open) return waiting_for(g,*old->open);
                return suspended(g,LIMIT_ROUNDS);
            }
            return old->truth;
        }
    }
    ObligationSite *prior=g->outstanding;
    g->limits=0;
    if (p) proof_label(p,f,n);
    size_t start=p?p->stack.n:0;
    Truth v=meaning(g,f,n,env,depth,stack);
    if (v!=OPEN && needs_presentation(g,f,n)) v=suspended(g,LIMIT_STRUCTURE);
    if (p) proof_record(p,f,n,depth,v,start);
    if (v==OPEN && g->limits && g->outstanding==prior)
        waiting_for(g,(ObligationSite){.why=g->limits,.op=f->op,.sort=n->sort,
                                       .term=n->sort && *n->sort?n->text:NULL});
    if (key.use) fixed_remember(g,&key,v,p?p->stack.v[start]:0);
    if (v!=OPEN) {
        g->limits=previous;
        g->outstanding=prior;
    } else {
        g->limits|=previous;
    }
    return v;
}

static void evidence(Graph *g, FILE *out) {
    tree_evidence(g,out);
    value_evidence(g,out);
    conversion_evidence(g,out);
    judgment_evidence(g,out);
    label_evidence(g,out);
    presentation_evidence(g,out);
    if (g->body_program) {
        fputs(",\"definitions\":",out);
        oslf_json(out,g->body_program);
    }
    bool first=true;
    split_evidence(g,out);
    if (g->invariant) { fputs(",\"absent_constructor\":",out); oslf_json(out,g->invariant); }
    if (g->serial) { fputs(",\"serial_sort\":",out); oslf_json(out,g->serial); }
    if (g->terminal) { fputs(",\"terminal_head\":",out); oslf_json(out,g->terminal); }
    if (g->embedding) { fputs(",\"reactive_embedding\":",out); oslf_json(out,g->embedding); }
    fputs(",\"observations\":[",out);
    for (Node *n=g->nodes;n;n=n->next) for (unsigned back=0;back<2;++back) {
        Listing *l=back?&n->backward:&n->forward;
        if (!l->asked) continue;
        if (!first) fputc(',',out);
        first=false;
        fputs("{\"term\":",out); oslf_json(out,n->text);
        fprintf(out,",\"direction\":\"%s\",\"complete\":%s,\"status\":",
                back?"backward":"forward",l->complete?"true":"false");
        oslf_json(out,l->status);
        if (g->selected) { fputs(",\"source_sort\":",out); oslf_json(out,n->sort); }
        if (l->provider) { fputs(",\"provider\":",out); oslf_json(out,l->provider); }
        if (l->parameters) { fputs(",\"parameters\":",out); oslf_json(out,l->parameters); }
        if (l->sources) {
            fputs(",\"inverse_sources\":[",out);
            for (InverseSource *p=l->sources;p;p=p->next) {
                if (p!=l->sources) fputc(',',out);
                fputs("{\"term\":",out); oslf_json(out,p->node->text);
                fputs(",\"status\":",out); oslf_json(out,p->status);
                fprintf(out,",\"count\":%zu}",p->count);
            }
            fputc(']',out);
        }
        if (l->searches) {
            fputs(",\"endpoint_searches\":[",out);
            for (TargetSearch *p=l->searches;p;p=p->next) {
                if (p!=l->searches) fputc(',',out);
                fputs("{\"target\":",out); oslf_json(out,p->target->text);
                fputs(",\"status\":",out); oslf_json(out,p->status);
                fprintf(out,",\"first\":%zu,\"count\":%zu}",p->first,p->count);
            }
            fputc(']',out);
        }
        if (l->representative) { fputs(",\"representative\":",out); oslf_json(out,l->representative); }
        fputs(",\"edges\":[",out);
        for (Edge *e=l->edges;e;e=e->next) {
            if (e!=l->edges) fputc(',',out);
            oslf_json(out,e->proof);
        }
        fputs("],\"targets\":[",out);
        for (Edge *e=l->edges;e;e=e->next) {
            if (e!=l->edges) fputc(',',out);
            oslf_json(out,e->target->text);
        }
        fputs("]}",out);
    }
    fputs("]}\n",out);
}

const char *cetta_oslf_verdict(CettaOslfVerdict result) {
    switch (result) {
    case CETTA_OSLF_ESTABLISHED: return "established";
    case CETTA_OSLF_REFUTED: return "refuted";
    case CETTA_OSLF_SUSPENDED: return "suspended";
    default: return "error";
    }
}

#include "sessions.inc"
