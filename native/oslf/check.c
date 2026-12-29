#define _POSIX_C_SOURCE 200809L
#include "internal.h"
#include "tcalc_cli.h"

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
typedef struct {
    const char *from, *to, *rule;
    CeAtom *source, *at, *premises;
} StepTrace;

typedef struct Edge {
    Node *target;
    const char *proof;
    StepTrace trace;
    struct Edge *next;
} Edge;

typedef struct TargetSearch {
    Node *target;
    const char *status;
    size_t first, count;
    struct TargetSearch *next;
} TargetSearch;

typedef struct {
    bool asked, complete, enumerated;
    Edge *edges;
    const char *status, *provider, *parameters, *representative, *program;
    TargetSearch *searches;
} Listing;

struct Node {
    Node *next, *bucket, *normal;
    size_t hash;
    const char *literal, *atom;
    const char *sort, *text;
    Constructor *head;
    Node **parts;
    size_t n, index, open;
    bool lambda, bound;
    struct Discovery *discovery;
    Listing forward, backward;
};

typedef struct {
    Oslf *o;
    CeArena arena, predicate_terms;
    Node *nodes;
    Node **table;
    size_t capacity, size;
    struct Split *splits;
    struct Presented *presentations;
    struct Incoming *incoming;
    struct Excluded *excluded;
    struct Definition *defs;
    struct Answer *answers;
    TcalcSession *session;
    const char *body_program;
    size_t ndefs;
    size_t work, remaining, visits, canonical;
    const char *invariant;
    const char *serial, *terminal, *embedding, *predicate_sort;
    size_t opened;
    unsigned limits;
    bool *unit_lifts;
    struct Discovery *path, *ranked;
    size_t loop;
    bool counterexample, shortest, require_move;
    bool failed, incomplete, named_binders;
} Graph;

enum {
    LIMIT_WORK=1u<<0, LIMIT_ROUNDS=1u<<1, LIMIT_STACK=1u<<2, LIMIT_LISTING=1u<<3,
    LIMIT_INVERSE=1u<<4, LIMIT_LABEL=1u<<5, LIMIT_STRUCTURE=1u<<6, LIMIT_DOMAIN=1u<<7,
    LIMIT_RELATION=1u<<8, LIMIT_FORM=1u<<9, LIMIT_SPLITS=1u<<10, LIMIT_REPEAT=1u<<11,
    LIMIT_JUDGMENT=1u<<12
};

static Truth suspended(Graph *g, unsigned reason) {
    g->limits|=reason;
    return OPEN;
}

static void limits(Graph *g, FILE *out) {
    static const struct { unsigned flag; const char *description; } kinds[]={
        {LIMIT_WORK,"work"}, {LIMIT_ROUNDS,"rounds"}, {LIMIT_STACK,"nesting"},
        {LIMIT_LISTING,"step-listing"}, {LIMIT_INVERSE,"predecessor-coverage"},
        {LIMIT_LABEL,"label-coverage"}, {LIMIT_STRUCTURE,"structural-coverage"},
        {LIMIT_DOMAIN,"sort-enumeration"}, {LIMIT_RELATION,"relation-interpretation"},
        {LIMIT_FORM,"constructor-presentations"}, {LIMIT_SPLITS,"scope-factorization"},
        {LIMIT_REPEAT,"replication-prefix"},{LIMIT_JUDGMENT,"judgment-search"}
    };
    if (g->incomplete) g->limits|=LIMIT_STRUCTURE;
    if (!g->remaining || !g->canonical) g->limits|=LIMIT_WORK;
    fputs(",\"limits\":[",out);
    bool comma=false;
    for (size_t i=0;i<sizeof(kinds)/sizeof(*kinds);++i) if (g->limits&kinds[i].flag) {
        if (comma) fputc(',',out);
        oslf_json(out,kinds[i].description);
        comma=true;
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

static Node *raw_application(Graph *g, Constructor *c, Node **parts, size_t n) {
    CeArena *a=&g->arena;
    if (!same(c->name,c->representative)) c=constructor(&g->o->guest,c->representative);
    if (c->transparent) return parts[0];
    if (c->cancel && parts[0]->head && same(parts[0]->head->name,c->cancel))
        return parts[0]->parts[0];
    if (c->unit) {
        size_t slots=0;
        for (size_t i=0;i<n;++i) slots+=parts[i]->head==c ? parts[i]->n : 1;
        Node **flat=ce_alloc(a,slots*sizeof(*flat));
        size_t k=0;
        for (size_t i=0;i<n;++i) {
            Node *item=parts[i];
            if (item->head==c) {
                for (size_t j=0;j<item->n;++j) flat[k++]=item->parts[j];
            } else if (!item->head || !same(item->head->name,c->unit)) flat[k++]=item;
        }
        if (!k) return raw_application(g,constructor(&g->o->guest,c->unit),NULL,0);
        if (k==1) return flat[0];
        n=k;
        parts=flat;
    }
    if (c->element && c->kind!=VECTOR && n>1) qsort(parts,n,sizeof(*parts),order);
    if (c->kind==SET && n>1) {
        size_t used=1;
        for (size_t j=1;j<n;++j) if (parts[j]!=parts[used-1]) parts[used++]=parts[j];
        n=used;
        if (n==1 && c->unit) return parts[0];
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
    return intern(g,(Node){.text=s,.sort=c->sort,.head=c,.parts=parts,.n=n,.open=open});
}

#include "process.inc"

typedef struct Scope { const char *sort; struct Scope *outer; const char *hint; } Scope;
typedef struct { const char *name; Node *value; size_t uses; } Hole;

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

static const char *trace_sort(Theory *, CeAtom *);
static Node *read_term(Graph *, CeAtom *, const char *, Scope *, Hole *, bool);

static Node *read_abstraction(Graph *g, CeAtom *x, Slot slot, Scope *scope, Hole *hole, bool wire) {
    for (size_t d=0;d<slot.levels;++d) {
        if (!form(x,"lam",1) && (wire || !form(x,"lam",2) || !atom_text(x->items[1]))) return NULL;
        if (x->len==3) g->named_binders=true;
        Scope *local=ce_alloc(&g->arena,sizeof(*local));
        *local=(Scope){slot.domains[d],scope,x->len==3?atom_text(x->items[1]):NULL};
        x=x->items[x->len-1];
        scope=local;
    }
    Node *body=read_term(g,x,slot.sort,scope,hole,wire);
    for (size_t d=slot.levels;body && d;--d)
        body=abstraction(g,slot_type(&g->arena,slot,d-1,NULL),body);
    return body;
}

/* Public query terms and closed Transform answers use the same signature.
 * Interned subjects erase binder spelling and sort bag elements, retaining
 * multiplicity. A context accepts exactly one occurrence of its hole. */
static Node *read_term(Graph *g, CeAtom *x, const char *expected, Scope *scope, Hole *hole, bool wire) {
    Theory *t=&g->o->guest;
    CeArena *a=&g->arena;
    if (wire && x->len==2 && form(x->items[0],"Free",1)) {
        const char *sort=trace_sort(t,x->items[0]->items[1]), *name=atom_text(x->items[1]);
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
        Constructor *inner=collection_at(t,kind,expected);
        if (!inner || !inner->structural || !same(trace_sort(t,app->items[1]),inner->element)) return NULL;
        label=collection_word(kind);
    }
    if (!label) return NULL;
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
        ++hole->uses;
        return (!expected || same(expected,hole->value->sort)) ? hole->value : NULL;
    }
    if (!wire && x->kind==CE_ATOM_SYMBOL) {
        size_t k=0;
        for (Scope *b=scope;b;b=b->outer,++k) if (same(b->hint,label)) {
            if (!same(expected,b->sort)) return NULL;
            return intern(g,(Node){.text=ce_format(a,"^%zu",k),.bound=true,.index=k,.open=k+1,.sort=expected});
        }
    }
    if ((!wire && form(x,"bvar",1)) || (wire && !x->len && label[0]=='^')) {
        size_t k;
        if (!natural(wire ? label+1 : atom_text(x->items[1]),&k)) return NULL;
        for (size_t i=0;i<k && scope;++i) scope=scope->outer;
        if (!scope || !same(expected,scope->sort)) return NULL;
        return intern(g,(Node){.text=ce_format(a,"^%zu",k),.bound=true,.index=k,.open=k+1,.sort=expected});
    }
    if (!x->len && (t->njudgments || t->integer_sort) && t->string_sort && x->kind==CE_ATOM_TEXT &&
        (!expected || same(expected,t->string_sort)))
        return intern(g,(Node){.text=quote(a,label),.sort=t->string_sort});
    if (!x->len && t->integer_sort && x->kind==CE_ATOM_SYMBOL &&
        (!expected || same(expected,t->integer_sort))) {
        const char *digits=label+(*label=='-');
        if (*digits && !digits[strspn(digits,"0123456789")]) {
            while (*digits=='0' && digits[1]) ++digits;
            const char *number=*label=='-' && *digits!='0'?ce_format(a,"-%s",digits):digits;
            return intern(g,(Node){.text=number,.sort=t->integer_sort});
        }
    }
    Constructor *c=kind?collection_at(t,kind,expected):constructor(t,label);
    if (wire && !c)
        for (Node *k=g->nodes;k;k=k->next)
            if (same(k->literal,label) && same(k->sort,expected) && x->len==1) return k;
    if (!wire && form(x,"fvar",1) && expected && atom_text(x->items[1]) &&
        binding_sort(t,expected)) {
        return free_name(g,expected,gslt_public_atom(a,atom_text(x->items[1])));
    }
    if (!c && !t->njudgments && !t->integer_sort && same(expected,t->string_sort) && (!x->len || x->len==1))
        return intern(g,(Node){.text=ce_format(a,"(%s)",quote(a,label)),.sort=expected,.literal=label});
    if (!c || (expected && !same(expected,c->sort))) return NULL;
    size_t n=x->len ? x->len-1 : 0;
    if (!c->element && c->arity!=n) return NULL;
    Node **parts=ce_alloc(a,(n+(hole?hole->value->n:0))*sizeof(*parts));
    size_t used=0;
    for (size_t i=0;i<n;++i) {
        Slot slot=c->args[c->element?0:i];
        CeAtom *part=x->items[i+1];
        const char *word=atom_text(part);
        if (c->element && hole && word && !strncmp(word,"...",3) && same(word+3,hole->name)) {
            if (i+1!=n || !same(hole->value->sort,c->sort)) return NULL;
            ++hole->uses;
            if (hole->value->head==c)
                for (size_t j=0;j<hole->value->n;++j) parts[used++]=hole->value->parts[j];
            else if (c->unit) parts[used++]=hole->value;
            else return NULL;
            continue;
        }
        if (slot.levels) parts[used]=read_abstraction(g,part,slot,scope,hole,wire);
        else parts[used]=read_term(g,part,c->wrapped?c->wrapped->sort:slot.sort,scope,hole,wire);
        if (!parts[used++]) return NULL;
    }
    if (wire && c==t->drop && form(x->items[1],t->received,1) && parts[0]->head==t->quotation)
        return parts[0]->parts[0];
    Node *result=application(g,c,parts,used);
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

/* Paths and premise derivations are given at the original redex.
 * Keep that syntax so each position refers to the same binder and
 * occurrence as in the proof, even when projection changes its shape. */
static const char *trace_sort(Theory *t, CeAtom *type) {
    if (type && type->len==2) {
        Collection kind=collection_kind(atom_text(type->items[0]),false);
        if (!kind) return NULL;
        const char *element=trace_sort(t,type->items[1]);
        for (Constructor *c=t->carriers;c;c=c->next_carrier)
            if (c->kind==kind && same(c->element,element)) return c->sort;
    }
    return atom_text(type);
}

static bool trace_of(Theory *t, CeAtom *type, CeAtom *source, CeAtom *witness, StepTrace *trace) {
    if (!witness->len || !same(atom_text(witness->items[0]),"witness")) return false;
    bool pair=form(type,"sorts",2);
    *trace=(StepTrace){.source=source,.from=trace_sort(t,pair?type->items[1]:type),
                       .to=trace_sort(t,pair?type->items[2]:type)};
    for (size_t i=1;i<witness->len;++i) {
        CeAtom *part=witness->items[i];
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
    if (!trace_of(&g->o->guest,claim->items[1],claim->items[2],witness,&edge->trace))
        return fail(g,"step without a rule or position");
    edge->target=read_term(g,claim->items[4],edge->trace.to,NULL,NULL,true);
    if (!edge->target || edge->target->open) return fail(g,"the step has no well-sorted target");
    edge->proof=line;
    edge->next=listing->edges;
    listing->edges=edge;
    return true;
}

static Listing *read_listing(Graph *g, Listing *l, const char *text, bool back) {
    Theory *t=&g->o->guest;
    char *profile=ce_format(&g->arena,"budget=%zu",g->work);
    char *data=NULL,*errors=NULL;
    size_t bytes=0, len=0;
    FILE *out=open_memstream(&data,&bytes), *err=open_memstream(&errors,&len);
    if (!out || !err) {
        if (out) fclose(out);
        if (err) fclose(err);
        free(data); free(errors);
        fail(g,"cannot open the step result stream");
        return l;
    }
    /* A public fvar in a subject is a particular atom. It cannot
     * become the empty collection during observation. */
    const TcalcRunOptions options={.rigid_free_collections=true};
    int status=tcalc_run_text_options(text,strlen(text),"tcalc",profile,&options,out,err);
    int end=fclose(out), diagnostics=fclose(err);
    l->asked=true;
    if (status || end || diagnostics) fail(g,len?errors:"step request failed");
    char *save=NULL;
    for (char *line=strtok_r(data,"\n",&save); line && !g->failed; line=strtok_r(NULL,"\n",&save)) {
        CeAtom *row;
        CeText chars=ce_cstr(&g->arena,line);
        if (!ce_atom_read(&g->arena,chars,&row,&g->o->error)) { g->failed=true; break; }
        if (form(row,"edge",1)) add_claim(g,l,row->items[1],(char *)chars.data);
        else if (form(row,"derivations",2)) {
            l->status=(char *)chars.data;
            l->enumerated=same(atom_text(row->items[1]),"complete");
            l->complete=!g->incomplete && l->enumerated && (!back || t->inverse_complete) &&
                        (!t->laws || t->structural_steps);
        } else fail(g,"unknown Transform observation");
    }
    if (!g->failed && !l->status) fail(g,"missing Transform coverage");
    free(errors); free(data);
    return l;
}

/* Retain a proof-relevant listing at each subject, independent of the
 * calling formula. Derivations with the same target count once as a state. */
static Listing *steps(Graph *g, Node *n, bool back) {
    Listing *l=back?&n->backward:&n->forward;
    Theory *t=&g->o->guest;
    if (l->asked) return l;
    if (n->open || n->lambda) {
        l->asked=l->complete=l->enumerated=true;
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
    char *text=ce_format(&g->arena,"%s(derivations %s %s)\n",program,wire_sort(&g->arena,t,n->sort),source->text);
    l->program=program;
    return read_listing(g,l,text,back);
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
    if (g->failed || g->incomplete || l->enumerated || !l->program || !t->needs_domains ||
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
    Listing extra={0};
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
    struct Formula **args, *parent, *binder, *object;
    size_t level;
    bool negative, backward, universal;
    Node **targets;
    Node *point;
    bool checked_point;
    Judgment *judgment;
    Node *claim;
    Slot *focus;
    CeAtom *context, *label;
} Formula;

#include "observed_judgments.inc"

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

static Formula *formula(Graph *g, CeAtom *x, Formula *parent, bool negative) {
    const char *op=x->len ? atom_text(x->items[0]) : atom_text(x);
    if (!op) return NULL;
    Formula *f=ce_alloc(&g->arena,sizeof(*f));
    f->op=op; f->parent=parent; f->negative=negative;
    CeAtom **v=x->len?x->items+1:NULL;
    size_t n=x->len ? x->len-1 : 0;
    Theory *t=&g->o->guest;
    if (!x->len) for (Formula *p=parent;p;p=p->parent) {
        if ((same(p->op,"mu") || same(p->op,"nu")) && same(p->name,op)) {
            if (p->negative!=negative) return NULL;
            f->binder=p;
            return f;
        }
    }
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
                bool arrow=typing && form(*v,"arrow",2);
                Collection group=typing && (*v)->len==2 ?
                    collection_kind(atom_text((*v)->items[0]),true):COLLECTION_NONE;
                if (arrow) {
                    const char *from=atom_text((*v)->items[1]), *to=atom_text((*v)->items[2]);
                    if (!known_sort(t,from) || !known_sort(t,to)) return NULL;
                    f->name=ce_format(&g->arena,"(%s -> %s)",from,to);
                } else if (group) {
                    const char *member=atom_text((*v)->items[1]);
                    if (!known_sort(t,member)) return NULL;
                    f->name=ce_format(&g->arena,"(%s %s)",collection_type(group),quote(&g->arena,member));
                } else if (!(f->name=atom_text(*v))) return NULL;
                if (same(type,"Count") && !natural(f->name,&f->count)) return NULL;
                if (same(type,"Sort") && !arrow && !group && !known_sort(t,f->name)) return NULL;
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

typedef struct Visit { Node *node; struct Visit *prior; size_t opened; } Visit;
typedef struct Env {
    Formula *fix;
    Visit *path;
    struct Env *outer;
} Env;
static Truth evaluate(Graph *, Formula *, Node *, Env *, size_t, size_t);

/* A recursive call to X reinstates the environment of X, discarding
 * visits in inner fixed points. A repeated position then closes the
 * outermost recurring binder, losing for mu and winning for nu. */
static Truth fixed(Graph *g, Env *env, Node *n, size_t depth, size_t stack) {
    for (Visit *p=env->path;p;p=p->prior) if (p->node==n && p->opened==g->opened)
        return truth(same(env->fix->op,"nu"));
    Visit v={n,env->path,g->opened};
    Env next={env->fix,&v,env->outer};
    return evaluate(g,env->fix->args[0],n,&next,depth,stack+1);
}

#include "modal.inc"
#include "reachability.inc"
#include "progress.inc"

static Truth reaches(Graph *g, Node *n, Node *goal, Visit *seen, bool back, size_t depth) {
    if (n==goal) return YES;
    for (Visit *v=seen;v;v=v->prior) if (v->node==n) return NO;
    if (!depth || !g->remaining || g->failed) return suspended(g,depth?LIMIT_WORK:LIMIT_ROUNDS);
    --g->remaining;
    Visit path={n,seen,g->opened};
    Listing *l=steps(g,n,back);
    Truth v=l->complete?NO:suspended(g,l->enumerated?LIMIT_STRUCTURE:LIMIT_LISTING);
    for (Edge *e=l->edges;e && v!=YES;e=e->next)
        v=either(v,reaches(g,e->target,goal,&path,back,depth-1));
    return v;
}

/* Enumerate a finite sort by sums of constructor products. A cycle,
 * binding slot, external carrier or exhausted account leaves an open
 * domain. A discovered inhabitant still supplies existential evidence. */
static bool products(Graph *g, Constructor *c, Node **args, size_t pos) {
    if (!g->remaining) return false;
    --g->remaining;
    if (pos==c->arity) {
        Node **copy=ce_alloc(&g->arena,pos*sizeof(*copy));
        if (pos) memcpy(copy,args,pos*sizeof(*copy));
        application(g,c,copy,pos);
        return true;
    }
    for (Node *n=g->nodes;n;n=n->next) {
        if (n->open || !same(n->sort,c->args[pos].sort)) continue;
        args[pos]=n;
        if (!products(g,c,args,pos+1)) return false;
    }
    return true;
}

static bool enumerate(Graph *g, const char *sort, Scope *outer) {
    Theory *t=&g->o->guest;
    for (Scope *p=outer;p;p=p->outer) if (same(sort,p->sort)) return false;
    if (!g->remaining) return false;
    --g->remaining;
    Scope current={.sort=sort,.outer=outer};
    bool complete=!same(t->string_sort,sort) && !same(t->integer_sort,sort) && !binding_sort(t,sort);
    for (size_t i=0;i<t->nterms;++i) {
        Constructor *c=&t->terms[i];
        if (!same(c->sort,sort)) continue;
        if (c->element) { application(g,c,NULL,0); complete=false; continue; }
        bool finite=!c->wrapped;
        for (size_t j=0;finite && j<c->arity;++j)
            finite=!c->args[j].levels && enumerate(g,c->args[j].sort,&current);
        if (!finite || !products(g,c,ce_alloc(&g->arena,c->arity*sizeof(Node *)),0)) complete=false;
    }
    return complete;
}

static bool serial(Theory *t, const char *sort, bool closed) {
    if (!t->simple_effects || t->collections || binding_sort(t,sort) || same(sort,t->string_sort) ||
        same(sort,t->integer_sort)) return false;
    for (size_t i=0;i<t->nterms;++i)
        if (same(sort,t->terms[i].sort) && !t->terms[i].covered) return false;
    if (closed) for (size_t i=0;i<t->nrules;++i)
        if (rule_starts(t,t->rules+i,sort) && !same(sort,t->rules[i].to)) return false;
    return true;
}

static Truth quantify(Graph *g, Formula *f, Env *env, size_t depth, size_t stack) {
    bool all=same(f->op,"everyOf");
    Formula *body=f->args[0];
    if (plain(body,all?"dia":"box") && plain(body->args[0],all?"top":"bot") &&
        serial(&g->o->guest,f->name,false)) {
        g->serial=f->name;
        return truth(all);
    }
    bool complete=enumerate(g,f->name,NULL);
    Truth v=all?YES:NO;
    for (Node *n=g->nodes;n;n=n->next) if (!n->open && same(n->sort,f->name)) {
        Truth part=evaluate(g,f->args[0],n,env,depth,stack+1);
        v=all?both(v,part):either(v,part);
        if (v==(all?NO:YES)) return v;
    }
    return complete ? v : suspended(g,LIMIT_DOMAIN);
}

#include "tables.inc"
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

static Truth meaning(Graph *g, Formula *f, Node *n, Env *env, size_t depth, size_t stack) {
    if (!g->remaining || g->failed || stack>1024)
        return suspended(g,stack>1024?LIMIT_STACK:LIMIT_WORK);
    --g->remaining;
    ++g->visits;
    const char *op=f->op;
    if (f->binder) {
        while (env && env->fix!=f->binder) env=env->outer;
        return env ? fixed(g,env,n,depth,stack) : OPEN;
    }
    if (same(op,"top")) return YES;
    if (same(op,"bot")) return NO;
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
    if (same(op,"is") || same(op,"isNot")) return truth((n==f->targets[0])==same(op,"is"));
    if (same(op,"reach")) {
        Truth v=NO;
        for (size_t i=0;i<f->n;++i) {
            size_t limit=depth<1024?depth:1024;
            Truth q=reaches(g,n,f->targets[i],NULL,false,limit);
            if (q==OPEN && g->o->guest.inverse_complete)
                q=reaches(g,f->targets[i],n,NULL,true,limit);
            v=either(v,q);
        }
        return v;
    }
    if (modal(op)) return observe(g,f,n,env,depth,stack);
    if (same(op,"typed") || same(op,"untyped")) return truth((!n->open && same(f->name,n->sort))==same(op,"typed"));
    if (same(op,"inRelation") || same(op,"notInRelation")) {
        External *rel=relation_named(&g->o->guest,f->name);
        if (!rel || !rel->supplied) return suspended(g,LIMIT_RELATION);
        External *base=rel->negative?rel->negative:rel;
        bool holds=false;
        if (same(n->sort,base->sorts[0])) {
            for (Tuple *row=base->first;row;row=row->next) if (same(row->first,n->text)) { holds=true; break; }
            if (rel->negative) holds=!holds;
        }
        return truth(holds==same(op,"inRelation"));
    }
    if (same(op,"built") || same(op,"everyBuilt")) {
        bool all=same(op,"everyBuilt");
        Constructor *c=constructor(&g->o->guest,f->name);
        Theory *t=&g->o->guest;
        /* Bare syntax elaborates to a collection, not an application.
         * Its shape test is a split with two unrestricted arguments. */
        if (c->element) return truth(all);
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
    if (same(op,"someOf") || same(op,"everyOf")) return quantify(g,f,env,depth,stack);
    if (same(op,"bound") || same(op,"notBound")) {
        size_t index=f->object ? g->opened-f->object->level : f->count;
        return truth((n->bound && n->index==index)==same(op,"bound"));
    }
    if (same(op,"body") || same(op,"everyBody")) {
        if (!n->lambda) return truth(same(op,"everyBody"));
        if (!g->predicate_sort) return evaluate(g,f->args[0],n->parts[0],env,depth,stack+1);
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

/* An open alternative can be superseded by a definite witness. Only
 * keep limits encountered in unresolved parts of the question. */
static Truth evaluate(Graph *g, Formula *f, Node *n, Env *env, size_t depth, size_t stack) {
    unsigned previous=g->limits;
    Truth v=meaning(g,f,n,env,depth,stack);
    if (v!=OPEN) g->limits=previous;
    return v;
}

static void evidence(Graph *g, FILE *out) {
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
        if (l->provider) { fputs(",\"provider\":",out); oslf_json(out,l->provider); }
        if (l->parameters) { fputs(",\"parameters\":",out); oslf_json(out,l->parameters); }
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

CettaOslfVerdict oslf_ask(Oslf *o, const char *query, const char *subject,
                           const size_t *rounds, size_t count, size_t work, FILE *out) {
    CettaOslfVerdict verdict=CETTA_OSLF_ERROR;
    Graph graph={.o=o,.work=work,.canonical=work};
    Graph *g=&graph;
    CeAtom *src,*raw;
    bool ok=compile_definitions(g) && ce_atom_read(&g->arena,ce_cstr(&g->arena,subject),&src,&o->error) &&
            ce_atom_read(&g->arena,ce_cstr(&g->arena,query),&raw,&o->error);
    const char *expected=NULL;
    const char *head=ok ? atom_text(raw->len?raw->items[0]:raw) : NULL;
    bool sorted=head && strchr(head,':');
    Formula *q=sorted ? predicate(g,raw,&expected) : NULL;
    if (sorted && !q) ok=fail(g,"ill-sorted generated predicate or unbound variable");
    Node *root=ok ? read_term(g,src,expected,NULL,NULL,false) : NULL;
    if (ok && (!root || root->open)) ok=fail(g,"subject is not a closed term of this signature");
    if (ok && !sorted) q=formula(g,raw,NULL,false);
    if (ok && !q) ok=fail(g,"malformed formula, unknown name, ill-typed term or non-positive recursion");
    for (size_t i=0;ok && i<count;++i) {
        if (i) for (Node *n=g->nodes;n;n=n->next) n->discovery=NULL;
        g->path=g->ranked=NULL;
        g->loop=0;
        g->remaining=work;
        g->visits=0;
        g->limits=0;
        g->unit_lifts=NULL;
        g->splits=NULL;
        g->presentations=NULL;
        g->incoming=NULL;
        g->excluded=NULL;
        g->invariant=g->terminal=g->serial=g->embedding=NULL;
        Truth result=evaluate(g,q,root,NULL,rounds[i],0);
        if (g->failed) { ok=false; break; }
        if (g->incomplete) result=OPEN;
        Invariant proof={0};
        if (result==OPEN && !g->incomplete && g->remaining)
            result=induction(g,root,q,&proof);
        verdict=result==YES?CETTA_OSLF_ESTABLISHED:result==NO?CETTA_OSLF_REFUTED:CETTA_OSLF_SUSPENDED;
        if (!out) continue;
        fputs("{\"theory\":",out); oslf_json(out,o->guest.name);
        oslf_print_reading(o,out);
        if (g->predicate_sort) { fputs(",\"predicate_sort\":",out); oslf_json(out,g->predicate_sort); }
        if (g->named_binders) {
            fputs(",\"input\":{\"formula\":",out); oslf_json(out,query);
            fputs(",\"subject\":",out); oslf_json(out,subject);
            fputc('}',out);
        }
        fputs(",\"sort\":",out); oslf_json(out,root->sort);
        if (g->incomplete) fputs(",\"reason\":\"incomplete structural coverage\"",out);
        fprintf(out,",\"rounds\":%zu,\"answer\":\"%s\",\"visits\":%zu",rounds[i],
                cetta_oslf_verdict(verdict),g->visits);
        if (result==OPEN) limits(g,out);
        else { path_evidence(g,out); rank_evidence(g,out); }
        print_invariant(out,&o->guest,proof);
        evidence(g,out);
    }
    tcalc_session_close(g->session);
    ce_arena_free(&g->predicate_terms);
    ce_arena_free(&g->arena);
    return ok?verdict:CETTA_OSLF_ERROR;
}
