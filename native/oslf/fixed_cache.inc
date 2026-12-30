/* Sharing a recursive judgment needs its hypotheses. In a scalar
 * fixed point the only use of a path is to test membership. Two paths
 * through the same points in a different order therefore give the same
 * assumptions. An outer variable resumes its own environment, so inner
 * binders do not belong to that key. */
typedef struct {
    Formula *fix;
    Node *node;
} ActivePoint;

typedef struct Reuse {
    struct Reuse *next;
    Formula *use;
    Node *subject;
    size_t hash, depth, count, claim, visits;
    Truth truth;
    ObligationSite *open;
    ActivePoint active[];
} Reuse;

typedef struct FixCache {
    Reuse **table;
    size_t size, length, points;
} FixCache;

typedef struct {
    Formula *use;
    Env *first, *end;
    Node *subject;
    size_t hash, depth, count, visits;
} FixKey;

enum { FIX_UNSEEN, FIX_LOCAL, FIX_OUTER, FIX_CONTEXTUAL };

/* Only plain state predicates are shared. Object assignments, coupled
 * coordinates, binder openings, spatial splits and their own evidence
 * require additional context. */
static bool state_predicate(Formula *root, Formula *p, bool *closed) {
    if (p->scope || p->block || p->context || p->quantifier) return false;
    if (p->binder) {
        Formula *b=p->binder;
        while (b && b!=root) b=b->parent;
        if (!b) *closed=false;
        return true;
    }
    const char *op=p->op;
    if (same(op,"top") || same(op,"bot") || same(op,"is") || same(op,"isNot") ||
        same(op,"typed") || same(op,"untyped")) return true;
    if (!same(op,"mu") && !same(op,"nu") && !same(op,"or") && !same(op,"and") &&
        !same(op,"not") && !same(op,"everyOf") && !same(op,"someOf") && !modal(op)) return false;
    if (p->label && !same(atom_text(p->label),"any")) return false;
    for (size_t i=0;i<p->n;++i)
        if (!state_predicate(root,p->args[i],closed)) return false;
    return true;
}

static unsigned fix_scope(Formula *f) {
    if (f->memo_scope==FIX_UNSEEN) {
        bool closed=true;
        f->memo_scope=state_predicate(f,f,&closed)?(closed?FIX_LOCAL:FIX_OUTER):FIX_CONTEXTUAL;
    }
    return f->memo_scope;
}

static bool same_hypotheses(const FixKey *key, const Reuse *r) {
    if (r->hash!=key->hash || r->use!=key->use || r->subject!=key->subject ||
        r->depth!=key->depth || r->count!=key->count) return false;
    size_t i=0;
    for (Env *e=key->first;e!=key->end;e=e->outer) {
        size_t first=i;
        for (Visit *p=e->path;p;p=p->prior) {
            if (r->active[i].fix!=e->fix) return false;
            ++i;
        }
        /* fixed() adds a position only if it was not already active. */
        for (Visit *p=e->path;p;p=p->prior) {
            size_t j=first;
            while (j<i && r->active[j].node!=p->node) ++j;
            if (j==i) return false;
        }
    }
    return true;
}

/* Indexing is an accelerator only. An exact set comparison guards
 * every hit. On replay, the very same submitted row must have checked
 * in that environment. An equal conclusion on a new row is insufficient. */
static bool fix_candidate(const Formula *f, const Env *env) {
    return env && (f->binder || same(f->op,"mu") || same(f->op,"nu"));
}

static Reuse *fixed_lookup(Graph *g, Formula *f, Node *n, Env *env, size_t depth,
                           bool checking, size_t claim, FixKey *key) {
    if (!g->remaining || g->failed || g->incomplete || g->selected ||
        g->predicate_sort || g->opened || f->block || g->o->guest.nequations ||
        g->o->guest.laws) return NULL;
    if (f->binder) {
        if (f->binder->block) return NULL;
        while (env && env->fix!=f->binder) env=env->outer;
        if (!env || fix_scope(env->fix)==FIX_CONTEXTUAL) return NULL;
    } else {
        unsigned kind=fix_scope(f);
        if (kind==FIX_CONTEXTUAL) return NULL;
        if (kind==FIX_LOCAL) env=NULL;
    }
    size_t h=((uintptr_t)f>>3)^(n->hash*31+depth), count=0;
    Env *end=env;
    while (end) {
        if (end->fix->block) return NULL;
        size_t group=0;
        for (Visit *p=end->path;p;p=p->prior) {
            if (p->opened || p->coordinate!=end->fix) return NULL;
            if (f->binder && end==env && p->node==n) return NULL;
            group+=p->node->hash;
            ++count;
        }
        h=h*31+group+((uintptr_t)end->fix>>3);
        bool closed=fix_scope(end->fix)==FIX_LOCAL;
        end=end->outer;
        if (closed) break;
    }
    *key=(FixKey){f,env,end,n,h,depth,count,g->visits};
    FixCache *m=g->fixed_cache;
    if (!m) return NULL;
    for (Reuse *r=m->table[h%m->size];r;r=r->next) {
        if (checking && r->claim!=claim) continue;
        if (!same_hypotheses(key,r)) continue;
        /* Reserve space for all remaining single visits. If an
         * unfolded count would overflow, do normal bounded search. */
        if (g->visits>SIZE_MAX-g->remaining ||
            r->visits>SIZE_MAX-g->visits-(g->remaining-1)) return NULL;
        /* One unit for this use. The article still reports the number
         * of logical occurrences in the unfolded derivation. */
        --g->remaining;
        g->visits+=r->visits;
        return r;
    }
    return NULL;
}

static void fixed_remember(Graph *g, const FixKey *key, Truth value, size_t claim) {
    if (!key->use || g->failed || g->incomplete) return;
    /* A depth cut depends on the round bound in the key. An unfinished
     * listing or run, on the other hand, may gain evidence later.
     * Replay can always cite an identical row that already checked. */
    if (value==OPEN && !g->replay_work && g->limits!=LIMIT_ROUNDS) return;
    FixCache *m=g->fixed_cache;
    /* Bound the total number of saved active positions, including on a
     * long path whose subsets never recur. */
    if (key->count>=g->work-(m?m->points:0)) return;
    if (!m) m=g->fixed_cache=ce_alloc(&g->arena,sizeof(*m));
    if (m->size==m->length) {
        if (m->size>SIZE_MAX/2/sizeof(*m->table)) return;
        size_t next=m->size?m->size*2:32;
        Reuse **table=ce_alloc(&g->arena,next*sizeof(*table));
        for (size_t i=0;i<m->size;++i) {
            Reuse *r=m->table[i];
            while (r) {
                Reuse *rest=r->next;
                size_t index=r->hash%next;
                r->next=table[index];
                table[index]=r;
                r=rest;
            }
        }
        m->table=table;
        m->size=next;
    }
    size_t i=key->hash%m->size;
    Reuse *r=ce_alloc(&g->arena,sizeof(*r)+key->count*sizeof(ActivePoint));
    *r=(Reuse){.next=m->table[i],.use=key->use,.subject=key->subject,.hash=key->hash,
               .depth=key->depth,.count=key->count,.claim=claim,.visits=g->visits-key->visits,
               .truth=value,.open=value==OPEN?g->outstanding:NULL};
    size_t j=0;
    for (Env *e=key->first;e!=key->end;e=e->outer)
        for (Visit *p=e->path;p;p=p->prior) r->active[j++]=(ActivePoint){e->fix,p->node};
    m->table[i]=r;
    ++m->length;
    m->points+=1+key->count;
}
