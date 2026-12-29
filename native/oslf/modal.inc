/* Paths in a Transform witness count individual occurrences. The
 * declaration of a collection context ranges over every position.
 * A homogeneous flattening collection also admits an empty remainder:
 * lifting p -> q this way has source {p} = p and target {q} = q. */
static Rule *label_rule(Theory *t, CeAtom *l) {
    if (!l || same(atom_text(l),"any")) return NULL;
    const char *name=atom_text(l->items[1]);
    for (size_t i=0;i<t->nrules;++i)
        if (!t->rules[i].equation && same(t->rules[i].name,name)) return t->rules+i;
    return NULL;
}

static Truth along_path(Graph *g, Node *n, Edge *e, CeAtom *l, size_t pos) {
    Theory *t=&g->o->guest;
    Rule *r=label_rule(t,l);
    if (!r) return YES;
    if (!g->remaining) return suspended(g,LIMIT_WORK);
    --g->remaining;
    bool top=form(l,"rule",1);
    Truth direct=NO;
    if (pos>=e->at->len || !atom_text(e->at->items[pos])) {
        if (same(r->name,e->rule))
            direct=top?YES:r->conditional?OPEN:NO;
    } else if (r->context && r->owner==n->head) {
        size_t index;
        if (!natural(atom_text(e->at->items[pos]),&index) || index>=n->n) return OPEN;
        if (r->owner->each || r->slot==index) {
            if (top) return YES;
            Node *part=n->parts[index];
            size_t next=pos+1;
            if (part->lambda) { part=part->parts[0]; ++next; }
            direct=along_path(g,part,e,l->items[2],next);
        }
    }
    if (direct==YES || !r->context || !r->owner->each || !r->owner->unit ||
        !same(n->sort,r->owner->sort)) return direct;
    Truth lift=top ? YES : along_path(g,n,e,l->items[2],pos);
    if (lift==YES) {
        if (!g->unit_lifts) g->unit_lifts=ce_alloc(&g->arena,t->nrules*sizeof(bool));
        g->unit_lifts[r-t->rules]=true;
    }
    return either(direct,lift);
}

static Truth accepts_edge(Graph *g, Node *source, Edge *e, CeAtom *l, bool backward) {
    Theory *t=&g->o->guest;
    Rule *r=label_rule(t,l);
    if (!r) return YES;
    if (!same(source->sort,backward?r->to:r->from) ||
        !same(e->target->sort,backward?r->from:r->to)) return NO;
    Truth matched=along_path(g,source,e,l,1);
    /* Further presentations can supply other root and premise labels.
     * The unfiltered successors still bound all possible targets. */
    if (matched!=YES && (t->laws || (r->context && r->owner->each &&
        r->owner->unit && form(l,"under",2)))) return OPEN;
    return matched;
}

typedef struct Incoming {
    Node *source, *goal;
    size_t index;
    struct Incoming *next;
} Incoming;

static Truth forwards_to(Graph *g, Node *candidate, Node *goal, CeAtom *label) {
    Listing *forward=steps(g,candidate,false);
    Truth possible=forward->complete?NO:OPEN;
    size_t index=0;
    for (Edge *e=forward->edges;e;e=e->next,++index) {
        if (e->target!=goal) continue;
        possible=either(possible,accepts_edge(g,forward->witness_at,e,label,false));
        if (possible==YES) {
            Incoming *w=ce_alloc(&g->arena,sizeof(*w));
            *w=(Incoming){candidate,goal,index,g->incoming};
            g->incoming=w;
            break;
        }
    }
    return possible;
}

/* Normalizing a boundary can only float restrictions past it. It
 * cannot disappear into the parallel unit. */
static bool boundary_absent(Theory *t, Constructor *c, Node *n) {
    while (t->restriction && n->head==t->restriction) n=n->parts[0]->parts[0];
    return n->head!=c;
}

/* Rigid output positions cannot be changed by captures. Stop at
 * binders, equations that can remove a head, and collection ports.
 * The ambient boundary is also observable through parallel composition. */
static bool incompatible(Theory *t, const RuleView *view, Node *n) {
    if (!view || !view->head) return false;
    Constructor *c=view->head;
    if (c->boundary) return boundary_absent(t,c,n);
    if (c->unit) {
        if (n->head && same(n->head->name,c->unit))
            for (size_t i=0;i<view->arity;++i) {
                RuleView *item=view->parts[i];
                if (item && item->head && item->head->boundary) return true;
            }
        return false;
    }
    if (c==t->restriction || c==t->replicate || c==t->action || c==t->choice ||
        c==t->drop || c->cancel || c->transparent) return false;
    if (!n->head || !same(c->representative,n->head->representative)) return true;
    if (c->element) {
        /* Only explicit members count. A remainder can be empty, and
         * a set can identify all the members. The flattening and unit
         * case above has no such lower bound. */
        size_t least=c->kind==SET && view->arity ? 1 : view->arity;
        return c==n->head && n->n<least;
    }
    if (view->arity!=n->n) return false;
    for (size_t i=0;i<n->n;++i)
        if (!c->args[i].domain && incompatible(t,view->parts[i],n->parts[i])) return true;
    return false;
}

/* A reversed rule can cover its own labelled predecessors even if a
 * different rule erases a variable or consults a relation. */
static bool inverse_covered(Graph *g, Formula *f, Node *n, Listing *l) {
    Theory *t=&g->o->guest;
    Rule *r=label_rule(t,f->label);
    if (!r || !f->backward || !l->enumerated) return false;
    if (!same(r->to,n->sort)) return true;
    for (QueryView *q=r->queries;q;q=q->next)
        if (q->table->supplied && !q->table->count && !q->table->via) return true;
    if (!r->context) return (r->inverse && !t->laws) || incompatible(t,r->output,n);
    if (r->owner->boundary) return boundary_absent(t,r->owner,n);
    return !t->nequations && !r->owner->unit && n->head!=r->owner;
}

/* A binary constructor applied to an identity abstraction and the
 * requested term is a candidate predecessor. Only a real forward
 * derivation from that candidate can contribute evidence. */
static bool identity_predecessor(Graph *g, Node *n, CeAtom *label) {
    Theory *t=&g->o->guest;
    if (t->laws || t->nequations || n->lambda || n->open) return false;
    for (size_t i=0;i<t->nterms;++i) {
        Constructor *lam=&t->terms[i];
        if (lam->arity!=1 || !same(lam->args[0].domain,n->sort) || !same(lam->args[0].sort,n->sort)) continue;
        for (size_t j=0;j<t->nterms;++j) {
            Constructor *app=&t->terms[j];
            if (app->arity!=2 || app->args[0].domain || app->args[1].domain ||
                !same(app->args[0].sort,lam->sort) || !same(app->args[1].sort,n->sort)) continue;
            if (!g->remaining || g->failed) return false;
            --g->remaining;
            Node *x=intern(g,(Node){.text="^0",.bound=true,.open=1,.sort=n->sort});
            Node *id=unary(g,lam,abstraction(g,ce_format(&g->arena,"(%s -> %s)",n->sort,n->sort),x));
            Node *candidate=binary(g,app,id,n);
            if (forwards_to(g,candidate,n,label)==YES) return true;
        }
    }
    return false;
}

#include "predecessors.inc"

static bool plain(Formula *f, const char *op) {
    return !f->binder && same(f->op,op) && !f->label && !f->context;
}

static Truth observe(Graph *g, Formula *f, Node *s, Env *env, size_t depth, size_t stack) {
    if (!f->count) return truth(!f->universal);
    if (f->context) {
        Hole hole={f->hole,s,0};
        s=read_term(g,f->context,NULL,NULL,&hole,false);
        if (!s || hole.uses!=1) {
            fail(g,"a context must have one hole at the subject sort");
            return OPEN;
        }
    }
    if (plain(f->args[0],f->universal?"top":"bot")) return truth(f->universal);
    if (f->count>1 && plain(f->args[0],f->universal?"isNot":"is")) return truth(f->universal);
    if (!depth) {
        if (!f->backward && g->o->guest.simple_effects && s->head && !s->head->redex) {
            g->terminal=s->head->name;
            return truth(f->universal);
        }
        return suspended(g,LIMIT_ROUNDS);
    }
    Listing *l=steps(g,s,f->backward);
    bool complete=l->complete || inverse_covered(g,f,s,l);
    bool ambiguous=false;
    size_t sure=0,possible=0;
    for (Edge *e=l->edges;e;e=e->next) {
        /* One compatible proof suffices for a target. Incompatible
         * proofs cannot erase it, nor can duplicates raise its count. */
        Edge *first=l->edges;
        while (first!=e && first->target!=e->target) first=first->next;
        if (first!=e) continue;
        Truth matches=NO;
        for (Edge *p=e;p && matches!=YES;p=p->next) if (p->target==e->target)
            matches=either(matches,accepts_edge(g,l->witness_at,p,f->label,f->backward));
        if (matches==NO) continue;
        Truth v=evaluate(g,f->args[0],e->target,env,depth-1,stack+1);
        if (f->universal) v=negate(v);
        if (matches==OPEN && v!=NO) ambiguous=true;
        v=both(matches,v);
        sure+=v==YES; possible+=v!=NO;
        if (sure>=f->count) return truth(!f->universal);
    }
    if (complete && possible<f->count) return truth(f->universal);
    if (ambiguous) g->limits|=LIMIT_LABEL;
    if (!complete) {
        if (!l->enumerated) g->limits|=LIMIT_LISTING;
        else if (f->backward) g->limits|=LIMIT_INVERSE;
        else g->limits|=LIMIT_STRUCTURE;
        Rule *wanted=label_rule(&g->o->guest,f->label);
        for (QueryView *q=wanted?wanted->queries:NULL;q;q=q->next)
            if (!q->table->supplied && !q->table->via && !same(g->o->allocate,q->table->name) &&
                !(g->body_program && same(g->o->guest.bodies.relation,q->table->name)))
                g->limits|=LIMIT_RELATION;
    }
    /* Checking a forward instance can witness existence without any
     * claim to have generated the entire inverse relation. */
    if (f->backward && !complete && f->count==1 && !g->failed) {
        if (plain(f->args[0],f->universal?"isNot":"is")) {
            Node *candidate=f->args[0]->targets[0];
            Truth reaches=forwards_to(g,candidate,s,f->label);
            return f->universal?negate(reaches):reaches;
        }
        if (plain(f->args[0],f->universal?"bot":"top")) {
            if (identity_predecessor(g,s,f->label) || instance_predecessor(g,s,f->label))
                return truth(!f->universal);
        }
        if (forwards_to(g,s,s,f->label)==YES) {
            Truth v=evaluate(g,f->args[0],s,env,depth-1,stack+1);
            if (v==truth(!f->universal)) return v;
        }
    }
    return OPEN;
}

static void label_evidence(Graph *g, FILE *out) {
    if (g->incoming) {
        fputs(",\"predecessor_witnesses\":[",out);
        for (Incoming *w=g->incoming;w;w=w->next) {
            if (w!=g->incoming) fputc(',',out);
            fputs("{\"predecessor\":",out); oslf_json(out,w->source->text);
            fputs(",\"target\":",out); oslf_json(out,w->goal->text);
            fprintf(out,",\"forward_edge\":%zu}",w->index);
        }
        fputc(']',out);
    }
    if (!g->unit_lifts) return;
    Theory *t=&g->o->guest;
    fputs(",\"unit_lifts\":[",out);
    bool comma=false;
    for (size_t i=0;i<t->nrules;++i) if (g->unit_lifts[i]) {
        Rule *r=t->rules+i;
        if (comma) fputc(',',out);
        fputs("{\"context\":",out); oslf_json(out,r->name);
        fputs(",\"operator\":",out); oslf_json(out,r->owner->name);
        fputs(",\"unit\":",out); oslf_json(out,r->owner->unit);
        fputc('}',out);
        comma=true;
    }
    fputc(']',out);
}
