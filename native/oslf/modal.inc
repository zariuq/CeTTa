/* Paths in a Transform witness count individual occurrences. The
 * declaration of a collection context ranges over every position.
 * A homogeneous flattening collection also admits an empty remainder:
 * lifting p -> q this way has source {p} = p and target {q} = q. */
static Rule *label_rule(Theory *t, CeAtom *l) {
    if (!l || same(atom_text(l),"any")) return NULL;
    const char *name=atom_text(l->items[1]);
    for (size_t i=0;i<t->nrules;++i)
        if (!t->rules[i].equation && (same(t->rules[i].name,name) || rule_form(t->rules+i,name)))
            return t->rules+i;
    return NULL;
}

/* A null endpoint is an unconstrained sort. Both a complete witness
 * and a partially specified question use the same paired relation. */
static bool fits_label(const Theory *t, const Rule *r, CeAtom *label, const char *from, const char *to) {
    const RuleSorts *selected=rule_form(r,atom_text(label->items[1]));
    if (selected) return (!from || same(from,selected->from)) && (!to || same(to,selected->to));
    if (!from) return !to || rule_returns(t,r,to);
    if (!to) return rule_starts(t,r,from);
    return rule_pair(r,from,to);
}

/* A premise path can only continue where the declaration asks for
 * another step. A freshness or table guard has no child firing. */
static bool possible_path(Theory *t, CeAtom *label) {
    while (form(label,"under",2)) {
        Rule *r=label_rule(t,label);
        if (!r || !r->step_premise) return false;
        label=label->items[2];
    }
    return true;
}

static Truth accepts_trace(Graph *, const StepTrace *, CeAtom *, bool);

/* A child can be a single step, one of the occurrences of a finite
 * collection, or a segment of a path. Empty collections and reflexive
 * paths contain no child firing. Never search inside a step's own
 * premises until a further under label asks for that depth. */
static Truth premise_label(Graph *g, CeAtom *p, CeAtom *label, bool *seen) {
    for (;;) {
        if (form(p,"matched",2)) {
            CeAtom *choice=p->items[1];
            if (!choice->len || !same(atom_text(choice->items[0]),"choose")) return OPEN;
            p=p->items[2];
        } else if (form(p,"scope",2)) {
            CeAtom *sorts=p->items[1];
            if (!sorts->len || !same(atom_text(sorts->items[0]),"sorts")) return OPEN;
            p=p->items[2];
            for (size_t j=1;j<sorts->len;++j) {
                if (!form(p,"lam",1)) return OPEN;
                p=p->items[1];
            }
        } else break;
    }
    const char *head=p->len?atom_text(p->items[0]):NULL;
    if (same(head,"step") || (form(p,"prove",5) && same(atom_text(p->items[3]),"~>"))) {
        *seen=true;
        StepTrace child;
        if ((same(head,"step") && p->len!=5) ||
            !trace_of(g,p->items[1],p->items[2],p->items[p->len-1],&child)) return OPEN;
        return accepts_trace(g,&child,label,false);
    }
    if (form(p,"prove",5) && same(atom_text(p->items[3]),"~>*")) {
        p=p->items[5];
        if (!p->len || !same(atom_text(p->items[0]),"witness")) return OPEN;
        *seen=true;
    } else if (same(head,"each-proof")) *seen=true;
    else if (!same(head,"premises")) return NO;
    Truth found=NO;
    for (size_t i=1;i<p->len && found!=YES;++i)
        found=either(found,premise_label(g,p->items[i],label,seen));
    return found;
}

static Truth in_premises(Graph *g, const StepTrace *trace, CeAtom *label) {
    if (!trace->premises) return OPEN;
    bool seen=false;
    Truth answer=premise_label(g,trace->premises,label,&seen);
    return seen?answer:OPEN;
}

/* A permission on a collection can have both a named and structural
 * reading. Match the actual carrier of the occurrence, including the
 * set address that keeps the selected member in the remainder. */
static const Constructor *frame_at(Theory *t, const Rule *r, const char *sort) {
    if (!r->context) return NULL;
    if (same(r->owner->sort,sort) || !r->owner->kind) return r->owner;
    const Constructor *raw=sort_carrier(t,sort);
    return raw && raw->kind==r->owner->kind && rule_pair(r,sort,sort)?raw:NULL;
}

static Truth along_path(Graph *g, const StepTrace *e, CeAtom *source, const char *sort,
                        CeAtom *l, size_t pos, bool below) {
    Theory *t=&g->o->guest;
    Rule *r=label_rule(t,l);
    if (!r) return YES;
    if (!g->remaining) return suspended(g,LIMIT_WORK);
    --g->remaining;
    bool top=form(l,"rule",1);
    if (below && !fits_label(t,r,l,sort,sort)) return NO;
    const Constructor *owner=frame_at(t,r,sort);
    Truth direct=NO;
    /* A final choose names a match at this position, not another
     * context around the redex. */
    bool choice=pos+1==e->at->len && e->at->items[pos]->len &&
                same(atom_text(e->at->items[pos]->items[0]),"choose");
    if (pos>=e->at->len || choice) {
        if (same(r->name,e->rule))
            direct=top?YES:r->step_premise?in_premises(g,e,l->items[2]):NO;
    } else if (owner && source->len &&
               same(owner->structural?trace_sort(g,source->items[0]):atom_text(source->items[0]),owner->representative)) {
        size_t index;
        CeAtom *address=e->at->items[pos];
        if (owner->kind==SET && form(address,"keep",1)) address=address->items[1];
        if (!natural(atom_text(address),&index) || index>=source->len-1) return OPEN;
        if (owner->each || r->slot==index) {
            if (top) return YES;
            CeAtom *part=source->items[index+1];
            Slot slot=owner->args[owner->each?0:index];
            size_t next=pos+1;
            for (size_t d=0;d<slot.levels;++d) {
                if (!form(part,"lam",1)) return OPEN;
                part=part->items[1];
                ++next;
            }
            const char *child=owner->wrapped?owner->wrapped->sort:slot.sort;
            direct=along_path(g,e,part,child,l->items[2],next,true);
        }
    }
    if (direct==YES || !owner || !owner->each || !owner->flatten || !same(sort,owner->sort)) return direct;
    Truth lift=top ? YES : along_path(g,e,source,sort,l->items[2],pos,true);
    if (lift==YES && owner->unit) {
        if (!g->unit_lifts) g->unit_lifts=ce_alloc(&g->arena,t->nrules*sizeof(bool));
        g->unit_lifts[r-t->rules]=true;
    }
    return either(direct,lift);
}

static Truth accepts_trace(Graph *g, const StepTrace *trace, CeAtom *l, bool backward) {
    Theory *t=&g->o->guest;
    Rule *r=label_rule(t,l);
    if (!r) return YES;
    const char *from=backward?trace->to:trace->from, *to=backward?trace->from:trace->to;
    if (!fits_label(t,r,l,from,to)) return NO;
    CeAtom *original=trace->source;
    size_t position=1;
    if (trace->at->len>1 && form(trace->at->items[1],"in",1)) {
        original=trace->at->items[1]->items[1];
        position=2;
    }
    Truth matched=along_path(g,trace,original,trace->from,l,position,false);
    /* Further presentations can supply other root and premise labels.
     * The unfiltered successors still bound all possible targets. */
    if (matched!=YES && (t->laws || (r->context && r->owner->each &&
        r->owner->flatten && form(l,"under",2)))) return OPEN;
    return matched;
}

typedef struct Incoming {
    Node *source, *goal;
    size_t index;
    struct Incoming *next;
} Incoming;

static Truth forwards_to(Graph *g, Node *candidate, Node *goal, CeAtom *label) {
    Listing *forward=steps(g,candidate,false);
    seek_target(g,candidate,goal);
    Truth possible=forward->complete?NO:OPEN;
    size_t index=0;
    for (Edge *e=forward->edges;e;e=e->next,++index) {
        Truth equal=term_equality(g,e->target,goal);
        if (equal==NO) continue;
        possible=either(possible,both(equal,accepts_trace(g,&e->trace,label,false)));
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
    if (c->unit || c->flatten) {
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
        /* Only the written members give a lower bound. The remainder
         * may be empty. Bags and vectors preserve each occurrence,
         * while a nonempty set may collapse to one member. */
        size_t least=c->kind==SET && view->arity ? 1 : view->arity;
        return c==n->head && n->n<least;
    }
    if (view->arity!=n->n) return false;
    for (size_t i=0;i<n->n;++i)
        if (!c->args[i].levels && incompatible(t,view->parts[i],n->parts[i])) return true;
    return false;
}

static bool predecessors_covered(Graph *g, Node *n);

/* Whether the reversed program lists every predecessor of n by this
 * rule. A step inside a field needs all the rules at that field. */
static bool rule_covered(Graph *g, Rule *r, Node *n) {
    Theory *t=&g->o->guest;
    if (!rule_returns(t,r,n->sort)) return true;
    for (QueryView *q=r->queries;q;q=q->next)
        if ((q->table->closed || q->table->negative) && !q->table->count && !q->table->via) return true;
    if (!r->context) return (r->inverse && !t->laws) || incompatible(t,rule_output_at(r,n->sort),n);
    if (r->owner->boundary) return boundary_absent(t,r->owner,n);
    if (t->nequations || r->owner->unit || r->owner->flatten) return false;
    if (n->head!=frame_at(t,r,n->sort)) return true;
    return r->inverse && !t->laws && !r->owner->element && !r->owner->args[r->slot].levels &&
           predecessors_covered(g,n->parts[r->slot]);
}

static bool predecessors_covered(Graph *g, Node *n) {
    Theory *t=&g->o->guest;
    if (!g->remaining || n->open || n->lambda) return false;
    --g->remaining;
    for (size_t i=0;i<t->nrules;++i) {
        Rule *r=&t->rules[i];
        if (!r->equation && !r->projected && !rule_covered(g,r,n)) return false;
    }
    return true;
}

/* A reversed rule can cover its own labelled predecessors even if a
 * different rule erases a variable or consults a relation. Without a
 * label all the rules have to be covered at this term. */
static bool inverse_covered(Graph *g, Formula *f, Node *n, Listing *l) {
    Theory *t=&g->o->guest;
    if (!f->backward || !l->enumerated || t->explicit_equations) return false;
    if ((!f->label || same(atom_text(f->label),"any")) && !f->context) return predecessors_covered(g,n);
    Rule *r=label_rule(t,f->label);
    return r && rule_covered(g,r,n);
}

/* A binary constructor applied to an identity abstraction and the
 * requested term is a candidate predecessor. Only a real forward
 * derivation from that candidate can contribute evidence. */
static bool identity_predecessor(Graph *g, Node *n, CeAtom *label) {
    Theory *t=&g->o->guest;
    if (t->laws || t->nequations || n->lambda || n->open) return false;
    for (size_t i=0;i<t->nterms;++i) {
        Constructor *lam=&t->terms[i];
        if (lam->arity!=1 || lam->args[0].levels!=1 || lam->args[0].variadic ||
            !same(lam->args[0].domains[0],n->sort) || !same(lam->args[0].sort,n->sort)) continue;
        for (size_t j=0;j<t->nterms;++j) {
            Constructor *app=&t->terms[j];
            if (app->arity!=2 || app->args[0].levels || app->args[1].levels ||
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

/* When every argument fixes one value, a free constructor fixes one
 * value too. Its dual fails on exactly that value. No step is inferred
 * from the syntax of a predicate. A forward instance must still fire. */
static Node *specified(Graph *g, Formula *f, bool want, size_t level) {
    if (level>1024) return NULL;
    while (plain(f,"not")) { f=f->args[0]; want=!want; }
    if (plain(f,want?"is":"isNot")) return instance(g,f->targets[0]);
    if (!plain(f,want?"built":"everyBuilt")) return NULL;
    Theory *t=&g->o->guest;
    if (t->laws || t->nequations) return NULL;
    Constructor *c=constructor(t,f->name);
    if (!c || c->element || c->wrapped || c->arity!=f->n) return NULL;
    Node **args=ce_alloc(&g->arena,f->n*sizeof(*args));
    for (size_t i=0;i<f->n;++i) {
        if (c->args[i].levels) return NULL;
        args[i]=specified(g,f->args[i],want,level+1);
        if (!args[i] || args[i]->open || !same(args[i]->sort,c->args[i].sort)) return NULL;
    }
    return application(g,c,args,f->n);
}

typedef struct Excluded {
    const char *label, *from, *to;
    struct Excluded *next;
} Excluded;

static bool excluded_pair(Graph *g, Formula *f, Node *s) {
    Theory *t=&g->o->guest;
    Rule *r=label_rule(t,f->label);
    const char *other=f->point?f->point->sort:NULL;
    const char *from=f->backward?other:s->sort, *to=f->backward?s->sort:other;
    if (r) {
        if (fits_label(t,r,f->label,from,to)) return false;
    } else {
        /* A context keeps its own sort. In a free signature a change of
         * sort can therefore come only from a declared root transition. */
        if (!other || same(from,to) || t->laws || t->nequations || g->body_program ||
            g->o->allocate || g->o->tables) return false;
        for (size_t i=0;i<t->nrules;++i)
            if (!t->rules[i].equation && rule_pair(t->rules+i,from,to)) return false;
    }
    const char *label=r?atom_text(f->label->items[1]):NULL;
    for (Excluded *e=g->excluded;e;e=e->next)
        if ((e->label==label || same(e->label,label)) && (e->from==from || same(from,e->from)) &&
            (e->to==to || same(to,e->to))) return true;
    Excluded *e=ce_alloc(&g->arena,sizeof(*e));
    *e=(Excluded){label,from,to,g->excluded};
    g->excluded=e;
    return true;
}

static Truth observe(Graph *g, Formula *f, Node *s, Env *env, size_t depth, size_t stack) {
    if (!f->count) return truth(!f->universal);
    if (f->context) {
        Hole hole={f->hole,s,0};
        Quantifier *outer=g->parameters;
        g->parameters=f->scope;
        s=instance(g,read_term(g,f->context,NULL,NULL,&hole,false));
        g->parameters=outer;
        if (!s || hole.uses!=1) {
            fail(g,"a context must have one hole at the subject sort");
            return OPEN;
        }
    }
    if (!possible_path(&g->o->guest,f->label)) return truth(f->universal);
    if (plain(f->args[0],f->universal?"top":"bot")) return truth(f->universal);
    if (!f->checked_point) {
        f->point=specified(g,f->args[0],!f->universal,0);
        f->checked_point=!f->scope;
    }
    if ((f->count>1 && f->point) || excluded_pair(g,f,s)) return truth(f->universal);
    if (!depth) {
        if (!f->backward && g->o->guest.simple_effects && s->head && !s->head->redex) {
            g->terminal=s->head->name;
            return truth(f->universal);
        }
        return suspended(g,LIMIT_ROUNDS);
    }
    Listing *l=steps(g,s,f->backward);
    if (!f->backward && f->count==1 && f->point) seek_target(g,s,f->point);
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
        Edge *witness=NULL;
        for (Edge *p=e;p && matches!=YES;p=p->next) if (p->target==e->target) {
            matches=either(matches,accepts_trace(g,&p->trace,f->label,f->backward));
            if (matches==YES) witness=p;
        }
        if (matches==NO) continue;
        Truth v=evaluate(g,f->args[0],e->target,env,depth-1,stack+1);
        if (f->universal) v=negate(v);
        if (matches==OPEN && v!=NO) ambiguous=true;
        v=both(matches,v);
        if (v==YES) {
            if (f->count==1 || class_covered(g,e->target)) {
                ++sure;
                if (!f->universal) save_step(g,s,f->backward,witness);
            }
            else g->limits|=LIMIT_EQUATION;
        }
        possible+=v!=NO;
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
                waiting_for(g,(ObligationSite){.why=LIMIT_RELATION,.op=f->op,.sort=s->sort,
                                               .term=s->text,.relation=q->table->name});
    }
    /* Checking a forward instance can witness existence without any
     * claim to have generated the entire inverse relation. */
    if (f->backward && !complete && f->count==1 && !g->failed) {
        if (f->point) {
            Truth reaches=forwards_to(g,f->point,s,f->label);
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
    if (g->excluded) {
        fputs(",\"excluded_sorts\":[",out);
        for (Excluded *e=g->excluded;e;e=e->next) {
            if (e!=g->excluded) fputc(',',out);
            fputs("{\"label\":",out);
            if (e->label) oslf_json(out,e->label);
            else fputs("null",out);
            if (e->from) { fputs(",\"source\":",out); oslf_json(out,e->from); }
            if (e->to) { fputs(",\"target\":",out); oslf_json(out,e->to); }
            fputc('}',out);
        }
        fputc(']',out);
    }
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
