/* Finite observations of a possibly infinite free constructor algebra.
 *
 * A state remembers the sort, equalities to the finitely many literal
 * subterms in the question, and the truth of each constructor test.
 * Two trees in the same state are interchangeable as arguments of any
 * constructor here. A recursive call must cross a proper field. A
 * return to the root is a separate Boolean input to the field tests.
 *
 * For count k the search retains up to k distinct trees of each state.
 * Replay checks the proposed basis by formation and a separate closure
 * test. A constructor with an empty input domain contributes no tuples.
 */
typedef struct TreeCase TreeCase;
typedef struct TreeSort TreeSort;
typedef struct TreeExample TreeExample;
typedef struct TreeState TreeState;

struct TreeSort {
    const char *name;
    TreeSort *next;
    TreeExample *examples, *last;
    TreeState *states;
    size_t count;
};

struct TreeCase {
    Constructor *head;
    TreeSort *out, **inputs;
    TreeCase *next;
};

struct TreeState {
    TreeState *next;
    TreeSort *sort;
    Node *literal;
    size_t count, required;
    unsigned char bits[];
};

struct TreeExample {
    TreeExample *next, *peer;
    TreeState *state;
    size_t index;
    Node *term;
};

typedef struct TreeProbe {
    Formula *test;
    Constructor *head;
    struct TreeProbe *next;
} TreeProbe;

typedef struct TreeLiteral {
    Node *term;
    struct TreeLiteral *next;
} TreeLiteral;

typedef struct TreeCall {
    Formula *fix;
    size_t level;
    struct TreeCall *outer;
} TreeCall;

typedef struct TreeBasis {
    const char *sort, *op;
    size_t threshold, states, witnesses, operations;
    Node **found;
    size_t count;
    bool counterexamples;
    struct TreeBasis *prior;
} TreeBasis;

typedef struct {
    Graph *g;
    Quantifier *binding;
    TreeSort *sorts, *root;
    TreeCase *cases;
    TreeProbe *probes;
    TreeLiteral *literals;
    TreeState *scratch;
    size_t bits, stride, valuations, valuation, width, cap, work, tests;
    bool nested;
    TreeExample *first, *last;
    TreeBasis stats;
} Trees;

/* Only the sorts reachable from the question need to be free. In
 * particular a different component may have its own binding syntax. */
static TreeSort *tree_grammar(Trees *p, const char *name, size_t depth) {
    for (TreeSort *s=p->sorts;s;s=s->next) if (same(s->name,name)) return s;
    Graph *g=p->g;
    Theory *t=&g->o->guest;
    if (depth>1024 || !known_sort(t,name) || same(name,t->universe) || binding_sort(t,name) ||
        scalar_kind(t,name) || token_at(t,name) || function_sort(t,name) || sort_carrier(t,name))
        return NULL;
    TreeSort *s=ce_alloc(&g->arena,sizeof(*s));
    s->name=name;
    s->next=p->sorts;
    p->sorts=s;
    for (size_t i=0;i<t->nterms;++i) {
        Constructor *c=t->terms+i;
        if (!same(c->sort,name)) continue;
        if (c->telescope || c->element || c->unit || c->flatten || c->wrapped || c->structural ||
            c->transparent || c->cancel || c->arity>1024 || !same(c->name,c->representative)) return NULL;
        TreeCase *a=ce_alloc(&g->arena,sizeof(*a));
        a->head=c;
        a->out=s;
        a->next=p->cases;
        p->cases=a;
        if (p->width<c->arity) p->width=c->arity;
        a->inputs=ce_alloc(&g->arena,c->arity*sizeof(*a->inputs));
        for (size_t j=0;j<c->arity;++j) {
            Slot arg=c->args[j];
            if (arg.levels || arg.variadic || arg.collection || arg.function) return NULL;
            a->inputs[j]=tree_grammar(p,arg.sort,depth+1);
            if (!a->inputs[j]) return NULL;
        }
    }
    return s;
}

/* Subterm closure makes a literal test on C(t1,...,tn) a function of
 * C and the literal identities of its arguments. The states which do
 * not equal any listed term all carry NULL. */
static bool tree_literal(Trees *p, Node *n, size_t depth) {
    if (!n || !n->head || n->parameter || n->open || depth>1024) return false;
    for (TreeLiteral *l=p->literals;l;l=l->next) if (l->term==n) return true;
    TreeLiteral *l=ce_alloc(&p->g->arena,sizeof(*l));
    *l=(TreeLiteral){n,p->literals};
    p->literals=l;
    ++p->tests;
    for (size_t j=0;j<n->n;++j) if (!tree_literal(p,n->parts[j],depth+1)) return false;
    return true;
}

static bool tree_subject(Trees *p, Node *n) {
    return n && p->binding && n->parameter==p->binding && !n->head && !n->lambda && !n->n;
}

/* Treat a jump to the quantified tree as an input at each occurrence.
 * A recursive call in a field re-enters the whole body there, even
 * when the jump is lexically above the field. Record the response for
 * every valuation. Equal tables give the same Boolean equations at
 * the root and hence the same least or greatest solution. A nested
 * pair of fixed points with returns needs a separate priority argument. */
static bool tree_input(Trees *p, Formula *f) {
    if (p->valuations>p->work/2) return false;
    f->test_index=p->valuations;
    p->valuations*=2;
    return true;
}

/* Collect alternatives before any particular example short-circuits. */
static bool tree_tests(Trees *p, Formula *f, size_t level, TreeCall *scope, size_t depth) {
    if (depth>1024 || f->index || f->block || f->object || f->quantifier) return false;
    ++p->tests;
    if (f->binder) {
        for (TreeCall *b=scope;b;b=b->outer) if (b->fix==f->binder) return level>b->level;
        return false;
    }
    const char *op=f->op;
    if (same(op,"top") || same(op,"bot") || same(op,"typed") || same(op,"untyped")) return true;
    if (same(op,"is") || same(op,"isNot"))
        return tree_subject(p,f->targets[0]) || tree_literal(p,f->targets[0],0);
    if (same(op,"equal")) {
        bool root=false;
        for (unsigned j=0;j<2;++j) {
            Node *x=f->targets[j];
            if (tree_subject(p,x)) root=true;
            else if (!tree_literal(p,x,0)) return false;
        }
        return !root || (!level && !scope) || tree_input(p,f);
    }
    if (same(op,"mu") || same(op,"nu")) {
        if (scope) p->nested=true;
        TreeCall here={f,level,scope};
        return tree_tests(p,f->args[0],level,&here,depth+1);
    }
    if (same(op,"built") || same(op,"everyBuilt")) {
        Constructor *c=constructor(&p->g->o->guest,f->name);
        if (!c || c->arity!=f->n || c->element || c->transparent || c->cancel || c->telescope ||
            !same(c->name,c->representative)) return false;
        TreeProbe *test=ce_alloc(&p->g->arena,sizeof(*test));
        *test=(TreeProbe){f,c,p->probes};
        p->probes=test;
        f->test_index=p->bits++;
        ++level;
    } else if (same(op,"at")) {
        if (!tree_subject(p,f->targets[0])) return false;
        if ((level || scope) && !tree_input(p,f)) return false;
    } else if (!same(op,"and") && !same(op,"or") && !same(op,"not")) return false;
    for (size_t i=0;i<f->n;++i) if (!tree_tests(p,f->args[i],level,scope,depth+1)) return false;
    return true;
}

/* Descent stops at the stored constructor bits, including after a
 * recursion variable unfolds. All operational modalities are excluded
 * by tree_tests. The public proof still checks the original formula
 * on each actual representative used in the answer. */
static bool tree_test(Trees *p, TreeState *s, Formula *f, size_t depth) {
    if (depth>1024 || !p->work) { p->work=0; return false; }
    --p->work;
    if (f->binder) return tree_test(p,s,f->binder->args[0],depth+1);
    const char *op=f->op;
    if (same(op,"top") || same(op,"bot")) return same(op,"top");
    if (same(op,"typed") || same(op,"untyped")) return same(f->name,s->sort->name)==same(op,"typed");
    if (same(op,"not")) return !tree_test(p,s,f->args[0],depth+1);
    if (same(op,"and")) return tree_test(p,s,f->args[0],depth+1) && tree_test(p,s,f->args[1],depth+1);
    if (same(op,"or")) return tree_test(p,s,f->args[0],depth+1) || tree_test(p,s,f->args[1],depth+1);
    if (same(op,"mu") || same(op,"nu")) return tree_test(p,s,f->args[0],depth+1);
    if (same(op,"at")) return (p->valuation&f->test_index)!=0;
    /* This function tests a proper field. A finite free tree cannot
     * equal a strict subtree of itself. */
    if (same(op,"is") || same(op,"isNot"))
        return (s->literal==f->targets[0])==same(op,"is");
    if (same(op,"equal")) {
        Node *a=f->targets[0], *b=f->targets[1];
        if (tree_subject(p,a) || tree_subject(p,b)) return (p->valuation&f->test_index)!=0;
        return a==b;
    }
    return s->bits[p->stride*p->valuation+f->test_index];
}

static bool tree_transition(Trees *p, TreeCase *a, TreeState **args) {
    if (p->work<=p->tests+a->head->arity) { p->work=0; return false; }
    p->work-=1+p->tests+a->head->arity;
    TreeState *s=p->scratch;
    s->sort=a->out;
    s->literal=NULL;
    for (TreeLiteral *l=p->literals;l;l=l->next) {
        Node *n=l->term;
        if (n->head!=a->head || n->n!=a->head->arity) continue;
        size_t j=0;
        while (j<n->n && n->parts[j]==args[j]->literal) ++j;
        if (j==n->n) { s->literal=n; break; }
    }
    for (p->valuation=0;p->valuation<p->valuations;++p->valuation) {
        for (TreeProbe *t=p->probes;t;t=t->next) {
            Formula *f=t->test;
            bool all=same(f->op,"everyBuilt");
            bool holds=all;
            if (t->head==a->head) {
                holds=!all;
                for (size_t j=0;j<f->n;++j) {
                    if (tree_test(p,args[j],f->args[j],0)==all) { holds=all; break; }
                }
            }
            s->bits[p->stride*p->valuation+f->test_index]=holds;
        }
    }
    return p->work!=0;
}

static TreeState *tree_state(Trees *p, bool create) {
    TreeState *s=p->scratch;
    for (TreeState *x=s->sort->states;x;x=x->next)
        if (x->literal==s->literal && !memcmp(x->bits,s->bits,p->bits)) return x;
    if (!create) return NULL;
    TreeState *x=ce_alloc(&p->g->arena,sizeof(*x)+p->bits);
    memcpy(x,s,sizeof(*x)+p->bits);
    x->next=s->sort->states;
    s->sort->states=x;
    ++p->stats.states;
    return x;
}

static TreeExample *tree_add(Trees *p, TreeState *state) {
    TreeExample *e=ce_alloc(&p->g->arena,sizeof(*e));
    TreeSort *s=state->sort;
    e->index=p->stats.witnesses++;
    e->state=state;
    ++state->count;
    if (p->last) p->last->next=e;
    else p->first=e;
    p->last=e;
    if (s->last) s->last->peer=e;
    else s->examples=e;
    s->last=e;
    ++s->count;
    return e;
}

/* Each tuple is visited once, when its newest example is available.
 * Pick its leftmost occurrence to break ties. This also covers repeated
 * positions and mutually recursive sorts without a guessed depth. */
typedef struct {
    Trees *plan;
    ProofNumbers *rows;
    TreeExample *pivot, **examples;
    TreeState **args;
    size_t position;
} TreeSearch;

static bool tree_product(TreeSearch *q, TreeCase *a, size_t i) {
    Trees *p=q->plan;
    if (i==a->head->arity) {
        if (!tree_transition(p,a,q->args)) return false;
        TreeState *s=tree_state(p,true);
        if (s->count<p->cap) {
            tree_add(p,s);
            proof_append(q->rows,(size_t)(a->head-p->g->o->guest.terms));
            for (size_t j=0;j<i;++j) proof_append(q->rows,q->examples[j]->index);
        }
        return true;
    }
    if (i==q->position) {
        q->examples[i]=q->pivot;
        q->args[i]=q->pivot->state;
        return tree_product(q,a,i+1);
    }
    for (TreeExample *x=a->inputs[i]->examples;x;x=x->peer) {
        if (x->index>q->pivot->index || (x==q->pivot && i<q->position)) break;
        q->examples[i]=x;
        q->args[i]=x->state;
        if (!tree_product(q,a,i+1)) return false;
    }
    return true;
}

static bool tree_propose(Trees *p, ProofNumbers *rows) {
    TreeSearch q={.plan=p,.rows=rows};
    q.examples=ce_alloc(&p->g->arena,p->width*sizeof(*q.examples));
    q.args=ce_alloc(&p->g->arena,p->width*sizeof(*q.args));
    for (TreeCase *a=p->cases;a;a=a->next)
        if (!a->head->arity && !tree_product(&q,a,0)) return false;
    for (q.pivot=p->first;q.pivot;q.pivot=q.pivot->next) {
        for (TreeCase *a=p->cases;a;a=a->next) {
            size_t n=a->head->arity;
            for (size_t j=0;j<n;++j) if (a->inputs[j]==q.pivot->state->sort) {
                size_t k=0;
                for (;k<n;++k) {
                    TreeExample *first=a->inputs[k]->examples;
                    if (!first || first->index>q.pivot->index ||
                        (first==q.pivot && k<j)) break;
                }
                q.position=j;
                if (k==n && !tree_product(&q,a,0)) return false;
            }
        }
    }
    return true;
}

/* Check closure from the states, without reconstructing the search
 * order. Each constructor/child-state tuple contributes a disjoint
 * product of distinct trees. Its contribution is counted once. A state
 * must exhibit at least that many trees, up to the query threshold.
 *
 * The weighted transition cost is exactly the cost of the corresponding
 * example tuples in search. Debit it here on both production and replay.
 * No work count from the certificate is trusted. */
static bool tree_closure(Trees *p, TreeCase *a, TreeState **args, size_t i, size_t tuples) {
    if (i==a->head->arity) {
        size_t before=p->work;
        if (!tree_transition(p,a,args)) return false;
        TreeState *s=tree_state(p,false);
        if (!s) return false;
        size_t cost=before-p->work;
        if (tuples>p->work/cost) { p->work=0; return false; }
        p->work-=tuples*cost;
        p->stats.operations+=tuples*cost;
        s->required+=tuples>p->cap-s->required?p->cap-s->required:tuples;
        return true;
    }
    for (TreeState *x=a->inputs[i]->states;x;x=x->next) {
        if (tuples>p->work/x->count) { p->work=0; return false; }
        args[i]=x;
        if (!tree_closure(p,a,args,i+1,tuples*x->count)) return false;
    }
    return true;
}

/* Every row has a constructor index and one earlier row per field.
 * Membership and absence of duplicate terms are checked before any
 * counts are used. Only construct terms within the remaining allowance. */
static bool tree_check(Trees *p, const ProofNumbers *rows, size_t *at, size_t count) {
    Graph *g=p->g;
    if (count>rows->n-*at || count>p->work) return false;
    TreeExample **examples=ce_alloc(&g->arena,count*sizeof(*examples));
    TreeState **args=ce_alloc(&g->arena,p->width*sizeof(*args));
    Node **seen=ce_alloc(&g->arena,(2*count+1)*sizeof(*seen));
    for (size_t i=0;i<count;++i) {
        if (*at==rows->n) return false;
        size_t head=rows->v[(*at)++];
        if (head>=g->o->guest.nterms) return false;
        TreeCase *a=p->cases;
        while (a && a->head!=g->o->guest.terms+head) a=a->next;
        if (!a || a->head->arity>rows->n-*at) return false;
        size_t n=a->head->arity;
        Node **parts=ce_alloc(&g->arena,n*sizeof(*parts));
        for (size_t j=0;j<n;++j) {
            size_t k=rows->v[(*at)++];
            if (k>=i || examples[k]->state->sort!=a->inputs[j]) return false;
            args[j]=examples[k]->state;
            parts[j]=examples[k]->term;
            size_t words=strlen(parts[j]->text)/8;
            if (words>=p->work) { p->work=0; return false; }
            p->work-=words;
        }
        if (!tree_transition(p,a,args)) return false;
        TreeState *s=tree_state(p,true);
        if (s->count>=p->cap) return false;
        Node *term=application(g,a->head,parts,n);
        if (!term || term->head!=a->head || !same(term->sort,a->out->name) || term->open) return false;
        size_t k=term->hash%(2*count+1);
        while (seen[k]) {
            if (seen[k]==term) return false;
            k=(k+1)%(2*count+1);
        }
        seen[k]=term;
        examples[i]=tree_add(p,s);
        examples[i]->term=term;
    }
    for (TreeCase *a=p->cases;a;a=a->next) {
        size_t k=0;
        while (k<a->head->arity && a->inputs[k]->states) ++k;
        if (k==a->head->arity && !tree_closure(p,a,args,0,1)) return false;
    }
    for (TreeSort *s=p->sorts;s;s=s->next)
        for (TreeState *x=s->states;x;x=x->next)
            if (x->count!=x->required) return false;
    return true;
}

static Truth tree_examples(Trees *p, Formula *f, Env *env, size_t depth, size_t stack) {
    Graph *g=p->g;
    bool all=same(f->op,"everyOf") || same(f->op,"forall");
    TreeBasis *basis=g->bases;
    basis->counterexamples=all;
    basis->found=ce_alloc(&g->arena,p->root->count*sizeof(*basis->found));
    size_t sure=0, possible=0;
    for (TreeExample *e=p->root->examples;e;e=e->peer) {
        Quantifier *b=p->binding;
        Node *outer=b?b->value:NULL;
        if (b) b->value=e->term;
        Truth result=evaluate(g,f->args[0],e->term,env,depth,stack+1);
        if (b) b->value=outer;
        if (g->failed) return OPEN;
        if (all) result=negate(result);
        if (result==YES) {
            basis->found[basis->count++]=e->term;
            if (++sure==p->cap) return truth(!all);
        }
        if (result!=NO) ++possible;
    }
    return possible<p->cap?truth(all):OPEN;
}

static Truth tree_basis(Graph *g, Formula *f, const char *sort, Env *env, size_t depth, size_t stack) {
    Theory *t=&g->o->guest;
    if (!g->remaining || g->failed || t->indexed || t->nequations || t->laws || t->explicit_equations ||
        t->nassumptions || f->index) return OPEN;
    Trees plan={.g=g,.binding=f->quantifier,.cap=f->quantifier?f->count:1,.work=g->remaining,.valuations=1};
    Trees *p=&plan;
    if (!p->cap || !tree_tests(p,f->args[0],0,NULL,0)) return OPEN;
    if ((p->valuations>1 && p->nested) || p->bits>p->work/p->valuations) return OPEN;
    p->stride=p->bits;
    p->bits*=p->valuations;
    p->tests+=p->bits;
    p->root=tree_grammar(p,sort,0);
    if (!p->root) return OPEN;
    p->scratch=ce_alloc(&g->arena,sizeof(*p->scratch)+p->bits);

    /* Each basis begins with its size plus one. Zero records an
     * exhausted proposal. It never proves a universal or an absence. */
    ProofNumbers local={0};
    ProofNumbers *rows=g->proof?&g->proof->bases:&local;
    bool reading=g->proof && g->proof->reading;
    size_t start=reading?g->proof->next_basis:rows->n;
    if (!reading) {
        proof_append(rows,0);
        if (!tree_propose(p,rows)) {
            rows->n=start+1;
        } else {
            rows->v[start]=p->stats.witnesses+1;
        }
        /* The same small checker receives the proposal on either path. */
        for (TreeSort *s=p->sorts;s;s=s->next) {
            s->examples=s->last=NULL;
            s->states=NULL;
            s->count=0;
        }
        p->first=p->last=NULL;
        p->stats=(TreeBasis){0};
        p->work=g->remaining;
    }
    if (start>=rows->n) { fail(g,"missing constructor basis"); return OPEN; }
    size_t at=start+1, size=rows->v[start];
    bool complete=size && tree_check(p,rows,&at,size-1);
    free(local.v);
    if (reading) g->proof->next_basis=at;
    if (!complete) {
        if (size && p->work) fail(g,"invalid or incomplete constructor basis");
        g->remaining=0;
        return OPEN;
    }
    g->remaining=p->work;
    TreeBasis *stats=ce_alloc(&g->arena,sizeof(*stats));
    *stats=p->stats;
    stats->sort=sort;
    stats->op=f->op;
    stats->threshold=p->cap;
    stats->prior=g->bases;
    g->bases=stats;
    return tree_examples(p,f,env,depth,stack);
}

static void tree_evidence(Graph *g, FILE *out) {
    if (!g->bases) return;
    fputs(",\"constructor_bases\":[",out);
    for (TreeBasis *x=g->bases;x;x=x->prior) {
        if (x!=g->bases) fputc(',',out);
        fputs("{\"sort\":",out); oslf_json(out,x->sort);
        fputs(",\"operator\":",out); oslf_json(out,x->op);
        fprintf(out,",\"threshold\":%zu,\"states\":%zu,\"witnesses\":%zu,\"planning_work\":%zu",
                x->threshold,x->states,x->witnesses,x->operations);
        if (x->count) {
            fprintf(out,",\"%s\":[",x->counterexamples?"counterexamples":"examples");
            for (size_t j=0;j<x->count;++j) {
                if (j) fputc(',',out);
                oslf_json(out,x->found[j]->text);
            }
            fputc(']',out);
        }
        fputc('}',out);
    }
    fputc(']',out);
}
