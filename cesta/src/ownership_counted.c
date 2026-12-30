#define _POSIX_C_SOURCE 200809L
#include "ownership_internal.h"

/* COUNTED OBJECTS
 *
 * A pointer to a counted capability names an object that lives as long as
 * somebody holds a share of it. The state keeps such an object as a loan. Its
 * parent is the object it was read from, or nothing when the caller lends it
 * for the whole call. A FAMILY of its own says that the loan stands on an
 * owned share instead, and SHARES are the further owned shares of the same
 * object. Several variables may name one object, and a share may be handed on
 * through any of them.
 *
 * An object ends for this function when its last share is gone and nothing
 * lends it. What was read from it ends with it, except for the objects of
 * which the function holds a share: those go on, standing on that share. A
 * variable that named an ended object holds nothing, so that the mistake is
 * reported where such a variable is used, and never where it is not.
 *
 * In the plan every share is an owned root of its own, and what is read from
 * an object is a borrow of the root that the object stands on. */

unsigned ce_own_counted(Ownership *o, const CeType *type) {
    Capability *c = pointer(type) ? ce_own_capability(o,type->base) : NULL;
    return c && c->counted ? c->family : 0;
}
Loan *ce_own_object(Ownership *o, Reference r) {
    return names_object(&o->state,r) ? loan(o,r.via) : NULL;
}
size_t ce_own_held(const Loan *l) { return (l->family != 0) + l->nshares; }

/* ---- Names ---------------------------------------------------------------- */

/* A reference that stands on a counted object: a variable, an output or a
   record field; without a variable, an argument waiting for its call. */
typedef struct { Reference *reference; Variable *variable; bool output; CeText name; } Name;

static size_t names_in(Ownership *o, State *s, Name *out) {
    size_t n = 0;
    for (size_t i = 0; i < o->sema->nentities; ++i) {
        Variable *v = &s->variables[i]; CeText name = o->sema->entities[i]->name;
        if (!v->declared) continue;
        if (v->initialized && !v->moved && names_object(s,v->reference)) {
            if (out) out[n] = (Name){&v->reference,v,false,name};
            ++n;
        }
        if (v->output_initialized && names_object(s,v->output)) {
            if (out) out[n] = (Name){&v->output,v,true,name};
            ++n;
        }
    }
    for (StoredField *f = s->fields; f; f = f->next)
        if (f->active && f->value.initialized && !f->value.moved && names_object(s,f->value.reference)) {
            if (out) out[n] = (Name){&f->value.reference,&f->value,false,f->spec->name};
            ++n;
        }
    for (size_t i = 0; i < s->npending; ++i) if (names_object(s,s->pending[i])) {
        if (out) out[n] = (Name){&s->pending[i],NULL,false,{0}};
        ++n;
    }
    return n;
}
static Name *names(Ownership *o, State *s, size_t *count) {
    *count = names_in(o,s,NULL);
    Name *list = ce_alloc(o->arena,(*count ? *count : 1)*sizeof(*list));
    names_in(o,s,list);
    return list;
}
static void forget(Name n) {
    if (!n.variable) return;   /* the argument keeps the ended loan, and its call refuses it */
    if (n.output) n.variable->output_initialized = false;
    else {
        n.variable->moved = true;
        n.variable->reference = (Reference){.null=true,.via=SIZE_MAX};
    }
}
/* What the program calls the object ID, for a message. */
static CeText called(Ownership *o, State *s, size_t id) {
    size_t n; Name *all = names(o,s,&n);
    for (size_t i = 0; i < n; ++i) if (all[i].reference->via == id && all[i].name.len) return all[i].name;
    return ce_cstr(o->arena,"the object");
}
#define NAMED(text) (int)(text).len,(const char *)(text).data

/* ---- Shares --------------------------------------------------------------- */

/* The loans of counted objects have numbers of their own, which two paths
   never give to different objects. */
size_t ce_own_next_object(Ownership *o) { return ++o->objects; }

static void borrow_text(FILE *plan, const Loan *l) {
    if (plan) fprintf(plan," (borrow %zu %zu %zu %llu %llu %s)\n",l->id,l->parent,l->range.root,
                      l->range.first,l->range.count,l->write ? "write" : "read");
}
static void share_text(FILE *plan, size_t id, unsigned long long count, unsigned family) {
    if (plan) fprintf(plan," (root %zu %llu write heap %u)\n",id,count,family);
}
/* The live loans that were made from loan ID, the earlier first. */
static size_t *borrowed_from(Ownership *o, size_t id, size_t *count) {
    size_t *list = ce_alloc(o->arena,(o->state.nloans ? o->state.nloans : 1)*sizeof(*list)), n = 0;
    for (size_t i = 0; i < o->state.nloans; ++i)
        if (o->state.loans[i].live && ancestor(o,id,&o->state.loans[i])) list[n++] = i;
    *count = n; return list;
}
/* Before the loan that they were made from changes hands, the plan ends the
   loans KIN; afterwards those that still stand on something begin again. */
static void cut(Ownership *o, const size_t *kin, size_t count) {
    for (size_t i = count; o->plan && i > 0; --i) fprintf(o->plan," (end %zu)\n",o->state.loans[kin[i-1]].id);
}
static void regrow(Ownership *o, const size_t *kin, size_t count, size_t gone) {
    size_t n; Name *all = names(o,&o->state,&n);
    size_t *before = ce_alloc(o->arena,(count ? count : 1)*sizeof(*before));
    for (size_t i = 0; i < count; ++i) before[i] = o->state.loans[kin[i]].id;
    for (size_t i = 0; i < count; ++i) {
        Loan *l = &o->state.loans[kin[i]]; const Loan *lender = NULL;
        for (size_t j = 0; j < i && l->parent != gone; ++j)
            if (before[j] == l->parent && o->state.loans[kin[j]].live) lender = &o->state.loans[kin[j]];
        if (lender) {
            l->id = ce_own_next_object(o); l->parent = lender->id; l->range.root = lender->range.root;
            borrow_text(o->plan,l);
        } else if (l->nshares) {   /* it stands on the first of its own shares */
            l->id = l->shares[0]; ++l->shares; --l->nshares;
            l->parent = SIZE_MAX; l->range.root = l->id; l->family = l->counted; l->write = false;
        } else l->live = false;
        for (size_t k = 0; k < n; ++k) if (all[k].reference->via == before[i]) {
            if (l->live) { all[k].reference->via = l->id; all[k].reference->range.root = l->range.root; }
            else forget(all[k]);
        }
    }
}

/* A read of a name says whether a share can be handed on through it. */
void ce_own_read_object(Ownership *o, Reference *r, size_t owner) {
    Loan *l = ce_own_object(o,*r);
    if (!l) return;
    r->range = l->range;
    r->family = ce_own_held(l) ? l->counted : 0; r->owner = r->family ? owner : 0;
}

/* VARIABLE names the object of SOURCE from now on. */
bool ce_own_name_object(Ownership *o, const CeTree *site, Variable *variable, CeText name, Reference source) {
    Loan *old = variable->initialized && !variable->moved ? ce_own_object(o,variable->reference) : NULL;
    if (old && old->id != source.via && ce_own_held(old) && !old->vacant) {
        size_t n, others = 0; Name *all = names(o,&o->state,&n);
        for (size_t i = 0; i < n; ++i)
            others += all[i].variable && all[i].variable != variable && all[i].reference->via == old->id;
        if (!others) return ce_own_fail(o,site,"an owned share of %.*s is not released or handed on before this store",NAMED(name));
    }
    source.family = 0; source.owner = 0; source.exact = true;
    variable->reference = source; variable->initialized = true; variable->moved = false;
    return true;
}

/* The object read from LENDER: it lives as long as that one, or longer once
   the function holds a share of it. */
Reference ce_own_borrow_object(Ownership *o, const CeTree *site, Reference lender, unsigned family, bool nullable) {
    Loan *from = ce_own_object(o,lender);
    if (!from || from->vacant) return static_reference(nullable);
    /* what lends it is what holds a share or has a name, not a passing value */
    size_t n; Name *all = names(o,&o->state,&n);
    for (bool passing = true; passing;) {
        passing = !ce_own_held(from) && from->parent != SIZE_MAX;
        for (size_t i = 0; i < n && passing; ++i) passing = all[i].reference->via != from->id;
        if (passing) from = loan(o,from->parent);
    }
    Loan l = {.id=ce_own_next_object(o),.parent=from->id,.range=from->range,.live=true,
              .scope=o->state.scope,.site=site,.counted=family};
    append_loan(o,l);
    borrow_text(o->plan,&l);
    return (Reference){.range=l.range,.via=l.id,.exact=true,.nullable=nullable,.authority=family};
}

bool ce_own_add_shares(Ownership *o, const CeTree *site, Reference r, size_t count) {
    Loan *l = ce_own_object(o,r);
    if (!l) return r.null || !r.via || ce_own_fail(o,site,"use after move, release or end of borrow");
    if (l->vacant) return true;
    size_t *grown = ce_alloc(o->arena,(l->nshares+count+1)*sizeof(*grown));
    if (l->nshares) memcpy(grown,l->shares,l->nshares*sizeof(*grown));
    for (size_t i = 0; i < count; ++i) {
        grown[l->nshares] = ce_own_next_object(o);
        share_text(o->plan,grown[l->nshares++],l->range.count,l->counted);
    }
    l->shares = grown;
    if (count) ce_own_may_share(o,r);
    return true;
}
/* From here on somebody else may hold a share of the object. */
void ce_own_may_share(Ownership *o, Reference r) {
    for (Loan *l = ce_own_object(o,r); l; l = l->alias && l->parent != SIZE_MAX ? loan(o,l->parent) : NULL) l->write = false;
}

/* READER reads the value as a counted object and does not test whether it is
   one. If the caller need not KNOW that, the value is one from here on. */
bool ce_own_reads_object(Ownership *o, const CeTree *site, Reference r, CeText reader, bool known) {
    Loan *l = ce_own_object(o,r);
    if (l && l->vacant) return ce_own_fail(o,site,"%.*s is no counted object here, and %.*s reads it as one",
        NAMED(called(o,&o->state,l->id)),NAMED(reader));
    if (known && (l || !r.via) && !(l && l->present)) return ce_own_fail(o,site,
        "%.*s may be no counted object, and %.*s does not test for that",
        NAMED(l ? called(o,&o->state,l->id) : ce_cstr(o->arena,"this")),NAMED(reader));
    if (l) l->present = true;
    return true;
}

/* Hands on one share of the object of REFERENCE, which then names that share
   for the plan, or null where there is nothing counted to hand on. EVENT is
   the plan's word for it, with KEY where that is not negative; without one,
   the share stays in this function under another holder. */
bool ce_own_take_share(Ownership *o, const CeTree *site, Reference *r, const char *event, long long key) {
    Loan *l = ce_own_object(o,*r);
    if (!l && !r->null && r->via) return ce_own_fail(o,site,"use after move, release or end of borrow");
    if (!l || l->vacant) { *r = (Reference){.null=true,.via=SIZE_MAX}; return true; }
    if (!ce_own_held(l)) return ce_own_fail(o,site,
        "%.*s is only borrowed here, and an owned share is wanted: add a share before handing it on",
        NAMED(called(o,&o->state,l->id)));
    size_t id = l->nshares ? l->shares[l->nshares-1] : l->id, count = 0, *kin = NULL;
    unsigned family = l->counted;
    if (!l->nshares) { kin = borrowed_from(o,id,&count); cut(o,kin,count); }
    if (o->plan && event) {
        fprintf(o->plan," (%s ",event);
        if (key >= 0) fprintf(o->plan,"%lld ",key);
        fprintf(o->plan,"%zu %u)\n",id,family);
    }
    if (l->nshares) --l->nshares;
    else {
        size_t n; Name *all = names(o,&o->state,&n);
        for (size_t i = 0; i < n; ++i) if (all[i].reference->via == id) forget(all[i]);
        l->live = false;
        regrow(o,kin,count,id);
    }
    *r = (Reference){.via=id,.family=family};
    return true;
}

/* Only who holds an object's one share, or was lent it, can lend the object
   for writing, and nothing that was read from the object outlives that. */
bool ce_own_lend_unshared(Ownership *o, const CeTree *site, Reference r) {
    Loan *l = ce_own_object(o,r);
    if (!l || l->vacant || l->nshares || !l->write) return ce_own_fail(o,site,
        "%.*s may be shared, and only the holder of an object's one share can lend it for writing",
        NAMED(l ? called(o,&o->state,l->id) : ce_cstr(o->arena,"this")));
    size_t count, *kin = borrowed_from(o,l->id,&count);
    cut(o,kin,count); regrow(o,kin,count,l->id);
    return true;
}

/* ---- The end of a name ---------------------------------------------------- */

static bool has_borrowed(const State *s, size_t id) {
    for (size_t i = 0; i < s->nloans; ++i) if (s->loans[i].live && s->loans[i].parent == id) return true;
    return false;
}
static void owed_nothing_text(FILE *plan, size_t id, unsigned family) {
    if (plan) fprintf(plan," (end %zu)\n (null-owner %zu %u)\n",id,id,family);
}
/* Loan L ends here, where nothing names it any more. */
static bool drop(Ownership *o, const CeTree *site, Loan *l, CeText name) {
    if (ce_own_held(l) && !l->vacant)
        return name.len ? ce_own_fail(o,site,"an owned share of %.*s is not released or handed on",NAMED(name)) :
            ce_own_fail(o,l->site ? l->site : site,"an owned share is not released or handed on, and nothing names its object");
    if (l->family) owed_nothing_text(o->plan,l->id,l->family);
    else if (o->plan) fprintf(o->plan," (end %zu)\n",l->id);
    for (size_t i = 0; i < l->nshares; ++i) owed_nothing_text(o->plan,l->shares[i],l->counted);
    l->live = false;
    return true;
}
/* At the end of a full expression: an object that nothing names has had its use. */
bool ce_own_sweep_objects(Ownership *o, const CeTree *site) {
    size_t n; Name *all = names(o,&o->state,&n);
    for (size_t i = o->state.nloans; i > 0; --i) {
        Loan *l = &o->state.loans[i-1]; bool named = false;
        if (!l->live || !l->counted || (l->parent == SIZE_MAX && !l->family)) continue;
        for (size_t k = 0; k < n && !named; ++k) named = all[k].reference->via == l->id;
        if (named || (has_borrowed(&o->state,l->id) && (l->vacant || !ce_own_held(l)))) continue;
        if (!drop(o,site,l,(CeText){0})) return false;
    }
    return true;
}
/* The variables of SCOPE and of the scopes within it end. */
bool ce_own_close_objects(Ownership *o, const CeTree *site, size_t scope) {
    size_t n; Name *all = names(o,&o->state,&n);
    for (size_t i = o->state.nloans; i > 0; --i) {
        Loan *l = &o->state.loans[i-1]; bool kept = false; CeText name = {0};
        if (!l->live || !l->counted || l->scope < scope) continue;
        for (size_t k = 0; k < n; ++k) if (all[k].variable && all[k].reference->via == l->id) {
            if (all[k].variable->scope < scope) kept = true;
            else if (!name.len) name = all[k].name;
        }
        if (!kept && (l->vacant || !ce_own_held(l))) kept = has_borrowed(&o->state,l->id);
        if (kept) l->scope = scope-1;
        else if (!drop(o,site,l,name)) return false;
    }
    return true;
}

/* ---- Where paths meet ------------------------------------------------------
 *
 * Two paths agree when the names they share stand for corresponding objects.
 * Objects are paired by the names that both paths have for them. Each owned
 * share of either path belongs to one pair, so an object of which one path
 * holds a share more than the other is refused. A pair without a share lives
 * as long as a pair that lends it on both paths; without one its names end
 * here. A value that is no counted object on one path fits whatever the other
 * path holds.
 *
 * When path A says no more of its objects than B keeps, A stands for both,
 * and only B's loans take the names that A has for them. Otherwise both take
 * new ones. */

typedef struct { Reference *a, *b; Variable *va, *vb; bool output; size_t pair; } Met;
typedef struct { Variable *a, *b; bool output; } Parted;
typedef struct { size_t a, b, shares, lender, target; bool input, alive, placed; } Pair;
typedef struct {
    State *a, *b;
    Met *met; size_t nmet;
    Parted *parted; size_t nparted;   /* names that only one path still has */
    Pair *pairs; size_t npairs;
    size_t *rest_a, *rest_b;   /* by loan index: the shares not yet given to a pair */
    bool lost;                 /* a name of A that B no longer has */
    bool *keep;                /* by loan index in A: a loan that is the same in both */
    size_t *extra, **extras;   /* by loan index in A: the shares that a kept loan has beside its own */
    Loan *targets; size_t ntargets;
} Merge;

static size_t index_in(const State *s, size_t id) {
    for (size_t i = 0; i < s->nloans; ++i) if (s->loans[i].live && s->loans[i].id == id) return i;
    return SIZE_MAX;
}
static void unset(Variable *v, bool output) {
    if (output) { v->output_initialized = false; return; }
    v->initialized = v->moved = false;
    v->reference = (Reference){.null=true,.via=SIZE_MAX};
}
static void meet(Merge *m, Met n) {
    n.pair = SIZE_MAX;
    m->met[m->nmet++] = n;
}
static void part(Merge *m, Variable *a, Variable *b, bool output, bool lost) {
    m->parted[m->nparted++] = (Parted){a,b,output};
    m->lost |= lost;
}
static bool ended(const State *s, Reference r) {
    return !r.null && r.via && (r.via == SIZE_MAX || !loan_in(s,r.via));
}
static void meet_names(Ownership *o, Merge *m, Reference *ra, Reference *rb) {
    State *a = m->a, *b = m->b; size_t fields = 0;
    for (StoredField *f = a->fields; f; f = f->next) ++fields;
    m->met = ce_alloc(o->arena,(2*o->sema->nentities+fields+a->npending+1)*sizeof(*m->met));
    m->parted = ce_alloc(o->arena,(2*o->sema->nentities+1)*sizeof(*m->parted));
    for (size_t i = 0; i < o->sema->nentities; ++i) {
        Variable *x = &a->variables[i], *y = &b->variables[i];
        if (!x->declared || !y->declared) continue;
        bool lx = x->initialized && !x->moved, ly = y->initialized && !y->moved;
        if ((lx && names_object(a,x->reference)) || (ly && names_object(b,y->reference)) ||
            ((lx || ly) && ce_own_counted(o,o->sema->entities[i]->type))) {
            if (lx && ly) meet(m,(Met){.a=&x->reference,.b=&y->reference,.va=x,.vb=y});
            else part(m,x,y,false,lx);
        }
        lx = x->output_initialized; ly = y->output_initialized;
        if ((lx && names_object(a,x->output)) || (ly && names_object(b,y->output))) {
            if (lx && ly) meet(m,(Met){.a=&x->output,.b=&y->output,.va=x,.vb=y,.output=true});
            else part(m,x,y,true,lx);
        }
    }
    for (StoredField *f = a->fields; f; f = f->next) for (StoredField *g = b->fields; g; g = g->next)
        if (f->active && g->active && g->entity.id == f->entity.id) {
            Variable *x = &f->value, *y = &g->value;
            if (x->initialized && !x->moved && y->initialized && !y->moved &&
                (names_object(a,x->reference) || names_object(b,y->reference)))
                meet(m,(Met){.a=&x->reference,.b=&y->reference,.va=x,.vb=y});
        }
    for (size_t i = 0; i < a->npending && i < b->npending; ++i) {
        Reference *x = &a->pending[i], *y = &b->pending[i];
        if (ended(a,*x) || ended(b,*y)) *x = *y = (Reference){.via=SIZE_MAX};
        else if (names_object(a,*x) || names_object(b,*y)) meet(m,(Met){.a=x,.b=y});
    }
    if (ra && rb) meet(m,(Met){.a=ra,.b=rb});
}

/* The object of a reference, unless this path knows that it is none. */
static size_t object_of(const State *s, const Reference *r) {
    return names_object(s,*r) && !loan_in(s,r->via)->vacant ? r->via : SIZE_MAX;
}
static size_t pair_of(Merge *m, size_t a, size_t b) {
    for (size_t i = 0; i < m->npairs; ++i) if (m->pairs[i].a == a && m->pairs[i].b == b) return i;
    m->pairs[m->npairs] = (Pair){.a=a,.b=b,.lender=SIZE_MAX,.target=SIZE_MAX};
    return m->npairs++;
}
/* The pair of a loan that both paths have. */
static Pair *pair_in_both(Merge *m, const Loan *x, const Loan *y) {
    size_t a = x->vacant ? SIZE_MAX : x->id, b = y->vacant ? SIZE_MAX : y->id;
    for (size_t i = 0; i < m->npairs; ++i) if (m->pairs[i].a == a && m->pairs[i].b == b) return &m->pairs[i];
    return NULL;
}
static bool share_out(Ownership *o, const CeTree *site, Merge *m) {
    size_t na = m->a->nloans, nb = m->b->nloans;
    m->rest_a = ce_alloc(o->arena,(na+1)*sizeof(*m->rest_a)); m->rest_b = ce_alloc(o->arena,(nb+1)*sizeof(*m->rest_b));
    for (size_t i = 0; i < na; ++i) {
        const Loan *l = &m->a->loans[i];
        m->rest_a[i] = l->live && l->counted && !l->vacant ? ce_own_held(l) : 0;
    }
    for (size_t i = 0; i < nb; ++i) {
        const Loan *l = &m->b->loans[i];
        m->rest_b[i] = l->live && l->counted && !l->vacant ? ce_own_held(l) : 0;
    }
    /* first the objects that both paths have, then those that take each
       other's place, then those that are no object on one path */
    for (int pass = 0; pass < 3; ++pass) for (size_t i = 0; i < m->npairs; ++i) {
        Pair *p = &m->pairs[i]; bool both = p->a != SIZE_MAX && p->b != SIZE_MAX;
        if (pass != (!both ? 2 : p->a == p->b ? 0 : 1)) continue;
        size_t *x = p->a == SIZE_MAX ? NULL : &m->rest_a[index_in(m->a,p->a)];
        size_t *y = p->b == SIZE_MAX ? NULL : &m->rest_b[index_in(m->b,p->b)];
        size_t n = !x ? *y : !y || *x < *y ? *x : *y;
        p->shares = n;
        if (x) *x -= n;
        if (y) *y -= n;
    }
    for (int path = 0; path < 2; ++path) {
        State *s = path ? m->b : m->a; const size_t *rest = path ? m->rest_b : m->rest_a;
        for (size_t i = 0; i < (path ? nb : na); ++i) if (rest[i])
            return ce_own_fail(o,site,"the paths that meet here disagree: one still holds an owned share of %.*s, the other does not",
                               NAMED(called(o,s,s->loans[i].id)));
    }
    return true;
}
static bool in_chain(const State *s, size_t from, size_t id) {
    while (from != SIZE_MAX) {
        if (from == id) return true;
        const Loan *l = loan_in(s,from); from = l ? l->parent : SIZE_MAX;
    }
    return false;
}
/* The nearest pair that holds pair P up on both paths. */
static size_t lender_of(const Merge *m, size_t p) {
    size_t a = m->pairs[p].a, b = m->pairs[p].b;
    const State *s = a == SIZE_MAX ? m->b : m->a;
    for (size_t at = a == SIZE_MAX ? b : a; at != SIZE_MAX; at = loan_in(s,at)->parent)
        for (size_t i = 0; i < m->npairs; ++i) {
            const Pair *q = &m->pairs[i];
            if (i == p || (!q->shares && !q->input) || (a == SIZE_MAX ? q->b : q->a) != at) continue;
            if ((a == SIZE_MAX || (q->a != SIZE_MAX && in_chain(m->a,a,q->a))) &&
                (b == SIZE_MAX || (q->b != SIZE_MAX && in_chain(m->b,b,q->b)))) return i;
        }
    return SIZE_MAX;
}
/* The same for path A alone. */
static size_t lent_by(const State *s, const Loan *l) {
    for (size_t id = l->parent; id != SIZE_MAX;) {
        const Loan *p = loan_in(s,id);
        if (ce_own_held(p) || p->parent == SIZE_MAX) return id;
        id = p->parent;
    }
    return SIZE_MAX;
}
static bool unshared(const State *s, size_t id) { return id == SIZE_MAX || loan_in(s,id)->write; }
static bool present(const State *s, size_t id) { return id != SIZE_MAX && loan_in(s,id)->present; }

/* Whether B keeps all that A says of its objects. */
static bool stands_for_both(const Merge *m) {
    if (m->lost) return false;
    for (size_t i = 0; i < m->nmet; ++i) {
        const Reference *x = m->met[i].a, *y = m->met[i].b;
        if ((x->null && !y->null) || (!x->null && !x->nullable && (y->null || y->nullable))) return false;
        if (m->met[i].pair == SIZE_MAX) continue;
        const Pair *p = &m->pairs[m->met[i].pair];
        if (!p->alive || p->a == SIZE_MAX) return false;
        for (size_t k = 0; k < i; ++k)   /* one object on A, two where the paths have met */
            if (m->met[k].pair != SIZE_MAX && m->met[k].pair != m->met[i].pair && m->pairs[m->met[k].pair].a == p->a) return false;
        const Loan *l = loan_in(m->a,p->a);
        size_t lender = p->lender == SIZE_MAX ? SIZE_MAX : m->pairs[p->lender].a;
        if (p->shares != ce_own_held(l) || (l->write && !unshared(m->b,p->b)) || (l->present && !present(m->b,p->b)) ||
            (lender != p->a && lent_by(m->a,l) != lender)) return false;
    }
    return true;
}

/* How much a state says of its counted objects, the weightier first: the
   values it has; those that are no object; those whose object stands by itself;
   pairs of values that are one object; how far each object is from what lends
   it; and what is known of null, of the one share and of being an object. */
enum { SAYS = 6 };
static void says_of(const State *s, Reference r, size_t *ids, size_t *count, size_t much[SAYS]) {
    ++much[0]; much[5] += r.null ? 2 : !r.nullable;
    if (object_of(s,&r) == SIZE_MAX) { ++much[1]; return; }
    const Loan *l = loan_in(s,r.via);
    much[2] += l->parent == SIZE_MAX; much[5] += l->write+l->present;
    for (size_t i = 0; i < *count; ++i) much[3] += ids[i] == l->id;
    ids[(*count)++] = l->id;
    for (; l && l->parent != SIZE_MAX; l = loan_in(s,l->parent)) ++much[4];
}
static void says(Ownership *o, const State *s, size_t much[SAYS]) {
    size_t fields = 0, count = 0;
    for (const StoredField *f = s->fields; f; f = f->next) ++fields;
    size_t *ids = ce_alloc(o->arena,(2*o->sema->nentities+fields+s->npending+1)*sizeof(*ids));
    memset(much,0,SAYS*sizeof(*much));
    for (size_t i = 0; i < o->sema->nentities; ++i) {
        const Variable *v = &s->variables[i];
        if (v->declared && v->initialized && !v->moved) says_of(s,v->reference,ids,&count,much);
        if (v->declared && v->output_initialized) says_of(s,v->output,ids,&count,much);
    }
    for (const StoredField *f = s->fields; f; f = f->next)
        if (f->active && f->value.initialized && !f->value.moved) says_of(s,f->value.reference,ids,&count,much);
    for (size_t i = 0; i < s->npending; ++i) says_of(s,s->pending[i],ids,&count,much);
}
static bool says_less(const size_t now[SAYS], const size_t before[SAYS]) {
    for (size_t i = 0; i < SAYS; ++i) if (now[i] != before[i]) return now[i] < before[i];
    return false;
}

/* A recorded loop gives its entry back with the loans in their old order. A
   loan that comes after one which followed it before was made anew. */
static bool in_place(const State *a, const State *b, size_t at) {
    size_t now = index_in(b,a->loans[at].id);
    if (a->loans[at].displaced || b->loans[now].displaced) return false;
    for (size_t i = at+1; i < a->nloans; ++i) {
        size_t then = a->loans[i].live ? index_in(b,a->loans[i].id) : SIZE_MAX;
        if (then != SIZE_MAX && then < now) return false;
    }
    return true;
}
/* A loan that is the same on both paths stays, on a lender that stays. */
static void keep_loans(Ownership *o, Merge *m, bool as_a, bool ordered) {
    size_t n = m->a->nloans;
    m->keep = ce_alloc(o->arena,(n+1)*sizeof(*m->keep)); memset(m->keep,0,(n+1)*sizeof(*m->keep));
    m->extra = ce_alloc(o->arena,(n+1)*sizeof(*m->extra)); m->extras = ce_alloc(o->arena,(n+1)*sizeof(*m->extras));
    for (size_t i = 0; i < n; ++i) {
        const Loan *x = &m->a->loans[i];
        const Loan *y = x->live && x->counted && !x->moving ? loan_in(m->b,x->id) : NULL;
        m->extra[i] = 0; m->extras[i] = NULL;
        if (!y || !y->counted || y->parent != x->parent || y->family != x->family || (ordered && !in_place(m->a,m->b,i)) ||
            (x->parent != SIZE_MAX && !m->keep[index_in(m->a,x->parent)])) continue;
        const Pair *p = pair_in_both(m,x,y);
        size_t shares = p ? p->shares : x->family ? 1 : 0;
        if (x->family && !shares) continue;
        m->keep[i] = true;
        m->extra[i] = as_a ? x->nshares : shares-(x->family != 0); m->extras[i] = x->shares;
        if (as_a || (x->nshares == m->extra[i] && y->nshares == m->extra[i] &&
            (!m->extra[i] || !memcmp(x->shares,y->shares,m->extra[i]*sizeof(*x->shares))))) continue;
        m->extras[i] = ce_alloc(o->arena,(m->extra[i]+1)*sizeof(**m->extras));
        for (size_t k = 0; k < m->extra[i]; ++k) m->extras[i][k] = ce_own_next_object(o);
    }
}
static bool kept(const Merge *m, const Pair *p) {
    size_t id = p->a != SIZE_MAX ? p->a : p->b, at = index_in(m->a,id);
    if (at == SIZE_MAX || !m->keep[at] || !loan_in(m->b,id)) return false;
    return (p->a == id || (p->a == SIZE_MAX && m->a->loans[at].vacant)) &&
           (p->b == id || (p->b == SIZE_MAX && loan_in(m->b,id)->vacant));
}
/* Whether loan ID may be the object LENDER itself. */
static bool may_be(const State *s, size_t id, size_t lender) {
    while (id != lender) {
        const Loan *l = id == SIZE_MAX ? NULL : loan_in(s,id);
        if (!l || !l->alias) return false;
        id = l->parent;
    }
    return id != SIZE_MAX;
}
/* A new loan for pair P, after one for its lender. */
static Loan *place_pair(Ownership *o, Merge *m, size_t index) {
    Pair *p = &m->pairs[index];
    if (p->placed) return &m->targets[p->target];
    p->placed = true;
    const Loan *x = p->a == SIZE_MAX ? NULL : loan_in(m->a,p->a), *y = p->b == SIZE_MAX ? NULL : loan_in(m->b,p->b);
    const Loan *from = x ? x : y, *lender = NULL;
    if (p->lender != SIZE_MAX) {
        const Pair *q = &m->pairs[p->lender];
        lender = kept(m,q) ? loan_in(m->a,q->a != SIZE_MAX ? q->a : q->b) : place_pair(o,m,p->lender);
    }
    Loan l = {.id=ce_own_next_object(o),.parent=lender ? lender->id : SIZE_MAX,.range=from->range,.live=true,
              .write=!lender && unshared(m->a,p->a) && unshared(m->b,p->b),.family=lender ? 0 : from->counted,
              .scope=x && y && y->scope < x->scope ? y->scope : from->scope,.site=from->site,.counted=from->counted,
              .nshares=p->shares-(lender ? 0 : 1),.present=present(m->a,p->a) && present(m->b,p->b)};
    l.range.root = lender ? lender->range.root : l.id;
    if (lender) {
        const Pair *q = &m->pairs[p->lender];
        l.alias = may_be(m->a,p->a,q->a) || may_be(m->b,p->b,q->b);
    }
    l.shares = ce_alloc(o->arena,(l.nshares+1)*sizeof(*l.shares));
    for (size_t i = 0; i < l.nshares; ++i) l.shares[i] = ce_own_next_object(o);
    p->target = m->ntargets;
    m->targets[m->ntargets++] = l;
    return &m->targets[p->target];
}

static bool among(const size_t *list, size_t count, size_t id) {
    for (size_t i = 0; i < count; ++i) if (list[i] == id) return true;
    return false;
}
/* The shares of FAMILY that path S has go through a call that gives them back
   under the names they have from here on. */
static void rename_shares(Ownership *o, const Merge *m, const State *s, FILE *text, unsigned family) {
    size_t held = 0, ngone = 0, nmade = 0;
    for (size_t i = 0; i < s->nloans; ++i) if (s->loans[i].live && s->loans[i].counted == family) held += 1+s->loans[i].nshares;
    size_t *gone = ce_alloc(o->arena,(held+1)*sizeof(*gone));
    for (size_t i = 0; i < s->nloans; ++i) {
        const Loan *l = &s->loans[i];
        if (!l->live || l->counted != family) continue;
        size_t at = index_in(m->a,l->id); bool stays = at != SIZE_MAX && m->keep[at];
        for (size_t k = 0; k <= l->nshares; ++k) {
            if (k == l->nshares ? stays || !l->family : stays && among(m->extras[at],m->extra[at],l->shares[k])) continue;
            size_t id = k == l->nshares ? l->id : l->shares[k];
            if (l->vacant) owed_nothing_text(text,id,family);
            else {
                fprintf(text," (handoff %zu %u)\n",id,family);
                gone[ngone++] = id;
            }
        }
        for (size_t k = 0; stays && k < m->extra[at]; ++k) nmade += !among(l->shares,l->nshares,m->extras[at][k]);
    }
    for (size_t i = 0; i < m->ntargets; ++i) if (m->targets[i].counted == family) nmade += ce_own_held(&m->targets[i]);
    for (size_t i = 0; i < (ngone > nmade ? ngone : nmade); ++i) {
        CeText name = o->families[family-1];
        fprintf(text," (invoke @share/%.*s (arguments (",(int)name.len,name.data);
        if (i < ngone) fprintf(text,"owned %zu)))\n",gone[i]); else fputs("null)))\n",text);
        o->renames = true;
    }
}
/* Turns the loans of path S into the merged ones in the plan. A value that is
   no counted object where the other path has one passes the call as null. */
static void settle(Ownership *o, const Merge *m, const State *s, FILE *text) {
    for (size_t i = s->nloans; i > 0; --i) {
        const Loan *l = &s->loans[i-1]; size_t at = l->live && l->counted ? index_in(m->a,l->id) : SIZE_MAX;
        if (l->live && l->counted && l->parent != SIZE_MAX && !(at != SIZE_MAX && m->keep[at])) fprintf(text," (end %zu)\n",l->id);
    }
    for (size_t c = 0; c < o->ncapabilities; ++c)
        if (o->capabilities[c].counted) rename_shares(o,m,s,text,o->capabilities[c].family);
    for (size_t i = 0; i < m->ntargets; ++i) {
        const Loan *l = &m->targets[i];
        if (l->family) share_text(text,l->id,l->range.count,l->counted); else borrow_text(text,l);
        for (size_t k = 0; k < l->nshares; ++k) share_text(text,l->shares[k],l->range.count,l->counted);
    }
    for (size_t i = 0; i < s->nloans; ++i) {
        const Loan *l = &s->loans[i];
        size_t at = l->live && l->counted ? index_in(m->a,l->id) : SIZE_MAX;
        if (at == SIZE_MAX || !m->keep[at]) continue;
        for (size_t k = 0; k < m->extra[at]; ++k)
            if (!among(l->shares,l->nshares,m->extras[at][k])) share_text(text,m->extras[at][k],l->range.count,l->counted);
    }
}
static void replace_loans(Ownership *o, const Merge *m, State *s) {
    for (size_t i = 0; i < s->nloans; ++i) {
        Loan *l = &s->loans[i];
        if (!l->live || !l->counted) continue;
        size_t at = index_in(m->a,l->id);
        if (at == SIZE_MAX || !m->keep[at]) l->live = false;
        else { l->nshares = m->extra[at]; l->shares = m->extras[at]; }
    }
    for (size_t i = 0; i < m->ntargets; ++i) append_loan_to(o,s,m->targets[i]);
}
static bool settled(const Merge *m, const State *s) {
    if (m->ntargets) return false;
    for (size_t i = 0; i < s->nloans; ++i) {
        const Loan *l = &s->loans[i];
        if (!l->live || !l->counted) continue;
        size_t at = index_in(m->a,l->id);
        if (at == SIZE_MAX || !m->keep[at] || l->nshares != m->extra[at] ||
            (l->nshares && memcmp(l->shares,m->extras[at],l->nshares*sizeof(*l->shares)))) return false;
    }
    return true;
}
static bool settle_path(Ownership *o, const CeTree *site, const Merge *m, Path *p) {
    if (!o->plan || p->apart || settled(m,p->state)) return true;
    if (!p->text) return ce_own_fail(o,site,"the plan has no place here to rename the shares of a path that has ended");
    settle(o,m,p->state,p->text);
    return true;
}

static bool counting(const Ownership *o) {
    for (size_t i = 0; i < o->ncapabilities; ++i) if (o->capabilities[i].counted) return true;
    return false;
}
/* Makes the two paths agree on their counted objects. FIRST changes only when
   it says something that SECOND does not keep; the result reports that. */
bool ce_own_merge_objects(Ownership *o, const CeTree *site, Path first, Path second,
                          Reference *ra, Reference *rb, bool *changed) {
    if (!counting(o)) return true;
    Merge m = {.a=first.state,.b=second.state};
    size_t before[SAYS], after[SAYS];
    if (changed) says(o,m.a,before);
    meet_names(o,&m,ra,rb);
    size_t na = m.a->nloans;
    m.pairs = ce_alloc(o->arena,(m.nmet+na+1)*sizeof(*m.pairs));
    for (size_t i = 0; i < na; ++i) {   /* what the caller lends is the same on every path */
        const Loan *l = &m.a->loans[i];
        if (l->live && l->counted && l->parent == SIZE_MAX && !l->family) m.pairs[pair_of(&m,l->id,l->id)].input = true;
    }
    for (size_t i = 0; i < m.nmet; ++i) {
        size_t p = object_of(m.a,m.met[i].a), q = object_of(m.b,m.met[i].b);
        if (p != SIZE_MAX || q != SIZE_MAX) m.met[i].pair = pair_of(&m,p,q);
    }
    if (!share_out(o,site,&m)) return false;
    for (size_t i = 0; i < m.nparted; ++i) {
        unset(m.parted[i].a,m.parted[i].output); unset(m.parted[i].b,m.parted[i].output);
    }
    for (size_t i = 0; i < m.npairs; ++i) m.pairs[i].lender = m.pairs[i].input ? SIZE_MAX : lender_of(&m,i);
    for (size_t i = 0; i < m.npairs; ++i) m.pairs[i].alive = m.pairs[i].input || m.pairs[i].shares || m.pairs[i].lender != SIZE_MAX;
    bool as_a = stands_for_both(&m);
    keep_loans(o,&m,as_a,first.entry && o->plan);
    for (size_t i = 0; o->plan && i < na; ++i) {
        Loan *l = &m.a->loans[i];
        if (l->live && l->counted && (m.keep[i] ? !in_place(m.a,m.b,i) : as_a)) l->displaced = true;
    }
    m.targets = ce_alloc(o->arena,(m.npairs+na+1)*sizeof(*m.targets));
    if (as_a) {
        for (size_t i = 0; i < na; ++i) {
            Loan *l = &m.a->loans[i];
            if (!l->live || !l->counted || m.keep[i] || !first.entry || l->moving) continue;
            l->moving = true;
            if (o->plan && changed) *changed = true;
        }
        for (int again = 0; again < 2; ++again) for (size_t i = 0; i < na; ++i) {
            const Loan *l = &m.a->loans[i];
            if (!l->live || !l->counted || m.keep[i] || l->moving != again) continue;
            m.targets[m.ntargets] = *l;
            m.targets[m.ntargets].moving = false; m.targets[m.ntargets++].displaced = false;
        }
        if (!settle_path(o,site,&m,&second)) return false;
        replace_loans(o,&m,m.b);
        for (size_t i = 0; i < m.b->nloans; ++i) {
            Loan *l = &m.b->loans[i]; const Loan *x = l->live && l->counted ? loan_in(m.a,l->id) : NULL;
            if (x) { l->write = x->write; l->vacant = x->vacant; l->present = x->present; }
        }
        for (size_t i = 0; i < m.nmet; ++i) {
            Reference *x = m.met[i].a, *y = m.met[i].b; bool nullable = x->nullable || y->nullable;
            *y = *x; x->nullable = y->nullable = nullable;
        }
        return true;
    }
    for (size_t i = 0; i < m.npairs; ++i) if (m.pairs[i].alive && !kept(&m,&m.pairs[i])) place_pair(o,&m,i);
    for (size_t i = 0; i < m.nmet; ++i) {
        Met *n = &m.met[i]; const Pair *p = n->pair == SIZE_MAX ? NULL : &m.pairs[n->pair];
        bool null = n->a->null && n->b->null, nullable = n->a->nullable || n->b->nullable || n->a->null || n->b->null;
        if (!p) {   /* no counted object on either path */
            *n->a = *n->b = null ? (Reference){.null=true,.via=SIZE_MAX} : static_reference(nullable);
            continue;
        }
        if (!p->alive) {
            if (!n->va) return ce_own_fail(o,site,"conditional reference needs a common lifetime origin");
            unset(n->va,n->output); unset(n->vb,n->output);
            continue;
        }
        const Loan *l = kept(&m,p) ? loan_in(m.a,p->a != SIZE_MAX ? p->a : p->b) : &m.targets[p->target];
        Reference r = p->a != SIZE_MAX ? *n->a : *n->b;
        r.null = false; r.nullable = nullable; r.via = l->id; r.range = l->range;
        *n->a = *n->b = r;
    }
    if (!settle_path(o,site,&m,&first) || !settle_path(o,site,&m,&second)) return false;
    replace_loans(o,&m,m.b);
    for (size_t i = 0; i < na; ++i) if (m.keep[i]) {
        Loan *x = &m.a->loans[i], *y = loan_in(m.b,x->id);
        x->write = y->write = x->write && y->write;
        x->vacant = y->vacant = x->vacant && y->vacant;
        x->present = y->present = x->present && y->present;
    }
    replace_loans(o,&m,m.a);
    if (!changed) return true;
    /* The caller goes round again from what the paths have in common. That ends
       because every time the first path says less than before. */
    *changed = true; says(o,m.a,after);
    return says_less(after,before) || ce_own_fail(o,site,"the counted objects at this meeting of paths do not settle");
}

/* What the round before left about LOOP, which this round meets now. The
   repeated body of a do statement begins with what its first body has left. */
Head *ce_own_loop_head(Ownership *o, const CeTree *loop) {
    if (!o->heads || !counting(o)) return NULL;
    size_t visit = o->heads->visits++;
    for (Head *h = o->heads->first; h; h = h->next) if (h->loop == loop && h->visit == visit) return h;
    Head *h = ce_alloc(o->arena,sizeof(*h));
    *h = (Head){.loop=loop,.visit=visit,.inner=o->heads->of == loop ? o->heads->first : NULL,.next=o->heads->first};
    return o->heads->first = h;
}
/* Weakens ENTRY to what it has in common with EARLIER, from which the loop
   settled in the round before. It is a start and no more: where the two do not
   fit, the loop is checked from ENTRY as it is. */
bool ce_own_resume_objects(Ownership *o, const CeTree *site, State *entry, const State *earlier) {
    State from = *earlier; CeError error = *o->error; bool changed = false;
    CeDiagnostic said = o->diag ? *o->diag : (CeDiagnostic){0};
    size_t n; Name *all = names(o,&from,&n);
    bool *moving = ce_alloc(o->arena,(n+1)*sizeof(*moving));
    for (size_t i = 0; i < n; ++i) moving[i] = loan_in(&from,all[i].reference->via)->moving;
    if (!ce_own_merge_objects(o,site,(Path){.state=entry,.apart=true},(Path){.state=&from,.apart=true},NULL,NULL,&changed)) {
        *o->error = error;
        if (o->diag) *o->diag = said;
        return false;
    }
    for (size_t i = 0; i < n; ++i) if (moving[i] && names_object(entry,*all[i].reference)) loan_in(entry,all[i].reference->via)->moving = true;
    return true;
}

/* A path that leaves a loop goes on by itself for the check, while the plan
   joins it to the loop's entry; the text returns the entry's loans. */
bool ce_own_restore_objects(Ownership *o, State *entry, State *leaving) {
    bool moved = false;
    if (!o->plan || !counting(o)) return true;
    Merge m = {.a=entry,.b=leaving};
    size_t n = entry->nloans;
    m.keep = ce_alloc(o->arena,(n+1)*sizeof(*m.keep));
    m.extra = ce_alloc(o->arena,(n+1)*sizeof(*m.extra)); m.extras = ce_alloc(o->arena,(n+1)*sizeof(*m.extras));
    m.targets = ce_alloc(o->arena,(n+1)*sizeof(*m.targets));
    for (size_t i = 0; i < n; ++i) {
        Loan *x = &entry->loans[i]; const Loan *y = x->live && x->counted ? loan_in(leaving,x->id) : NULL;
        m.extra[i] = x->nshares; m.extras[i] = x->shares;
        m.keep[i] = y && !x->moving && y->parent == x->parent && y->family == x->family && in_place(entry,leaving,i) &&
            (x->parent == SIZE_MAX || m.keep[index_in(entry,x->parent)]);
        if (!x->live || !x->counted || m.keep[i]) continue;
        moved |= !x->moving; x->moving = true;
        m.targets[m.ntargets++] = *x;
    }
    if (!settled(&m,leaving)) settle(o,&m,leaving,o->plan);
    return !moved;
}

/* TO is the same path as FROM under older names: an object of TO is known to
   be none, or to be alone, where FROM knows that of all its names. */
void ce_own_carry_facts(Ownership *o, State *to, State *from) {
    for (size_t i = 0; i < to->nloans; ++i) {
        Loan *l = &to->loans[i]; bool none = true, alone = true; size_t named = 0;
        for (size_t j = 0; l->live && l->counted && j < o->sema->nentities; ++j) {
            const Variable *x = &to->variables[j], *y = &from->variables[j];
            if (!x->declared || !x->initialized || x->moved || x->reference.via != l->id) continue;
            const Loan *k = y->declared && y->initialized && !y->moved && names_object(from,y->reference) ?
                loan_in(from,y->reference.via) : NULL;
            none &= k && k->vacant; alone &= k && k->write; ++named;
        }
        if (named) { l->vacant |= none; l->write |= alone; }
    }
}

/* TO takes over what FROM knows of counted objects, so that the two paths can
   be compared on everything else. */
void ce_own_graft_objects(Ownership *o, State *to, State *from) {
    if (!counting(o)) return;
    for (size_t i = 0; i < o->sema->nentities; ++i) {
        Variable *x = &to->variables[i]; const Variable *y = &from->variables[i];
        if (!x->declared || !y->declared) continue;
        if (ce_own_counted(o,o->sema->entities[i]->type) || names_object(to,x->reference) || names_object(from,y->reference)) *x = *y;
        else if (names_object(to,x->output) || names_object(from,y->output)) {
            x->output = y->output; x->output_initialized = y->output_initialized;
        }
    }
    for (StoredField *f = to->fields; f; f = f->next) for (const StoredField *g = from->fields; g; g = g->next)
        if (f->active && g->active && f->entity.id == g->entity.id &&
            (names_object(to,f->value.reference) || names_object(from,g->value.reference))) f->value = g->value;
    for (size_t i = 0; i < to->nloans; ++i) if (to->loans[i].counted) to->loans[i].live = false;
    for (size_t i = 0; i < from->nloans; ++i)
        if (from->loans[i].live && from->loans[i].counted) append_loan_to(o,to,from->loans[i]);
}
