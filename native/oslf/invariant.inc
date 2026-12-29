/* Prove a forward invariant in the free constructor part of a presentation.
 * A prefix specifies constructors up to a given height. It observes no
 * binder bodies, computed applications, or reactive arguments. Contextual
 * steps therefore preserve it. Check every possible root rewrite using
 * the observations made while compiling its two typed endpoints. */
typedef struct {
    Node *node;
    size_t height;
} Prefix;

typedef struct {
    Prefix pattern;
    bool *overlap;
} Invariant;

static bool visible(Prefix p) {
    return p.height && p.node && p.node->head;
}

static Prefix below(Prefix p, size_t i) {
    Constructor *c=p.node->head;
    if (c->args[i].levels || c->reactive[i]) return (Prefix){0};
    return (Prefix){p.node->parts[i],p.height-1};
}

static size_t prefix_height(Graph *g, Prefix p) {
    if (!g->remaining || !visible(p)) return 0;
    --g->remaining;
    size_t height=1;
    for (size_t i=0;i<p.node->n;++i) {
        size_t child=prefix_height(g,below(p,i));
        if (height<=child) height=child+1;
    }
    return height;
}

/* A disagreement proves disjointness. A repeated variable can use any
 * known occurrence as an upper bound on the captured value. */
static bool overlaps_input(Graph *g, Prefix p, const RuleView *input, Prefix *ports) {
    if (!g->remaining || !visible(p) || !input) return true;
    --g->remaining;
    if (input->port) {
        ports[input->port]=p;
        return true;
    }
    if (p.node->head!=input->head) return false;
    for (size_t i=0;i<p.node->n;++i)
        if (!overlaps_input(g,below(p,i),input->parts[i],ports)) return false;
    return true;
}

static bool implies_prefix(Graph *g, Prefix known, Prefix required) {
    if (!visible(required)) return true;
    if (!g->remaining || !visible(known) || known.node->head!=required.node->head) return false;
    --g->remaining;
    for (size_t i=0;i<required.node->n;++i)
        if (!implies_prefix(g,below(known,i),below(required,i))) return false;
    return true;
}

static bool preserves_prefix(Graph *g, Prefix p, const RuleView *output, const Prefix *ports) {
    if (!visible(p)) return true;
    if (!g->remaining || !output) return false;
    --g->remaining;
    if (output->port) return implies_prefix(g,ports[output->port],p);
    if (output->head!=p.node->head) return false;
    for (size_t i=0;i<p.node->n;++i)
        if (!preserves_prefix(g,below(p,i),output->parts[i],ports)) return false;
    return true;
}

static bool closed_prefix(Graph *g, Prefix p, Prefix *ports, bool *overlap) {
    Theory *t=&g->o->guest;
    for (size_t i=0;i<t->nrules;++i) {
        const Rule *r=&t->rules[i];
        if (!g->remaining || r->equation || r->conditional) return false;
        --g->remaining;
        if (r->context) continue;
        memset(ports,0,(t->ports+1)*sizeof(*ports));
        overlap[i]=rule_starts(t,r,p.node->sort) && overlaps_input(g,p,rule_input_at(r,p.node->sort),ports);
        if (overlap[i] && !preserves_prefix(g,p,rule_output_at(r,p.node->sort),ports)) return false;
    }
    return g->remaining>0;
}

/* Truth here is uniform over the entire prefix, independently of any
 * valuation outside it. Unknown positions cannot justify equality. */
static Truth prefix_equal(Graph *g, Prefix p, Node *term) {
    if (!visible(p) || !g->remaining) return OPEN;
    --g->remaining;
    if (p.node->head!=term->head) return NO;
    Truth v=YES;
    for (size_t i=0;i<p.node->n && v!=NO;++i)
        v=both(v,prefix_equal(g,below(p,i),term->parts[i]));
    return v;
}

/* For a least fixed point evaluate the body at bottom on the invariant.
 * Uniform falsity gives a pre-fixed bound, and uniform truth is already
 * reached in one iteration. Greatest fixed points use the dual argument.
 * Only the closed root formula enters this analysis. */
static Truth uniform(Graph *g, Prefix p, Formula *f, size_t depth) {
    if (!g->remaining || depth>1024) return OPEN;
    --g->remaining;
    if (f->binder) return truth(same(f->binder->op,"nu"));
    const char *op=f->op;
    if (same(op,"top")) return YES;
    if (same(op,"bot")) return NO;
    if (same(op,"mu") || same(op,"nu")) return uniform(g,p,f->args[0],depth+1);
    if (same(op,"not")) return negate(uniform(g,p,f->args[0],depth+1));
    if (same(op,"and") || same(op,"or")) {
        bool conjunct=same(op,"and");
        Truth left=uniform(g,p,f->args[0],depth+1);
        if (left==truth(!conjunct)) return left;
        Truth right=uniform(g,p,f->args[1],depth+1);
        return conjunct?both(left,right):either(left,right);
    }
    if (same(op,"typed") || same(op,"untyped"))
        return truth(same(f->name,p.node->sort)==same(op,"typed"));
    if (same(op,"is") || same(op,"isNot") || same(op,"reach")) {
        Truth v=NO;
        for (size_t i=0;i<f->n && v!=YES;++i)
            v=either(v,prefix_equal(g,p,f->targets[i]));
        return same(op,"isNot")?negate(v):v;
    }
    if (!modal(op) || f->context || f->backward) return OPEN;
    if (!f->count) return truth(!f->universal);
    Truth body=uniform(g,p,f->args[0],depth+1);
    return body==truth(f->universal) ? body : OPEN;
}

static Truth induction(Graph *g, Node *n, Formula *q, Invariant *proof) {
    Theory *t=&g->o->guest;
    if (!n->head || !t->simple_effects || t->collections || t->nequations || t->laws ||
        !(same(q->op,"mu") || same(q->op,"nu") || same(q->op,"reach"))) return OPEN;
    size_t max=prefix_height(g,(Prefix){n,1024});
    Prefix *ports=ce_alloc(&g->arena,(t->ports+1)*sizeof(*ports));
    bool *overlap=ce_alloc(&g->arena,t->nrules*sizeof(*overlap));
    for (size_t h=1;h<=max && g->remaining;++h) {
        Prefix p={n,h};
        if (!closed_prefix(g,p,ports,overlap)) continue;
        Truth answer=uniform(g,p,q,0);
        if (answer==OPEN || !g->remaining) continue;
        *proof=(Invariant){p,overlap};
        return answer;
    }
    return OPEN;
}

static void print_prefix(FILE *out, Prefix p) {
    if (!visible(p)) { fputs("null",out); return; }
    fputc('[',out);
    oslf_json(out,p.node->head->name);
    for (size_t i=0;i<p.node->n;++i) {
        fputc(',',out);
        print_prefix(out,below(p,i));
    }
    fputc(']',out);
}

static void print_invariant(FILE *out, const Theory *t, Invariant proof) {
    if (!proof.pattern.node) return;
    fputs(",\"inductive_prefix\":{\"pattern\":",out);
    print_prefix(out,proof.pattern);
    fputs(",\"rules\":{",out);
    for (size_t i=0;i<t->nrules;++i) {
        const Rule *r=&t->rules[i];
        if (i) fputc(',',out);
        oslf_json(out,r->name);
        fputc(':',out);
        oslf_json(out,r->context?"reactive":proof.overlap[i]?"preserves":"disjoint");
    }
    fputs("}}",out);
}
