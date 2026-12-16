/* A consumer for local proof steps. It never searches for a proof. Each
 * premise must already have been checked in this declaration and in the
 * precise context in which this use of it occurs. Conversion evidence is
 * consumed at typed endpoints, including conversion of a type to a Pi. */
#include "lean_kernel.h"

static bool typing(const LeanStep *p, LeanTerm ctx, LeanTerm x) {
    return p && p->why <= LT_LITERAL && p->context == ctx && p->a == x;
}

static bool conversion(const LeanStep *p, LeanTerm ctx, LeanTerm x, LeanTerm y) {
    return p && p->why >= LE_REFL && p->context == ctx && p->a == x && p->b == y;
}

static bool formation(const LeanKernel *k, const LeanStep *p, LeanTerm ctx, LeanTerm x) {
    return typing(p, ctx, x) && tag(k, p->b) == L_SORT;
}

/* Which context entries did checking this derivation read? All premises
 * precede their use. Leaving a binder removes its entry and shifts the
 * rest. The last bit covers every deeper index. The answers are
 * derived from checked steps and never supplied by a proof producer. */
static uint64_t leave_binder(uint64_t mask) {
    return (mask >> 1) | (mask & (UINT64_C(1) << 63));
}

static uint64_t reads(LeanKernel *k, LeanProof proof) {
    LeanReads *r = &k->graph.reads;
    if (!proof || proof > k->graph.size ||
        !lean_reserve(k, (void **)&r->masks, &r->capacity, proof, sizeof(*r->masks))) return UINT64_MAX;
    while (r->count < proof) {
        const LeanStep *s = lean_step(k, (LeanProof)r->count+1);
        uint64_t mask = 0;
        if (s->why == LT_VAR || s->why == LE_LOOKUP) {
            uint32_t i = index_of(k, first(k, s->a));
            mask = UINT64_C(1) << (i < 63 ? i : 63);
        }
        for (unsigned j = 0; j < 4 && s->premise[j]; ++j) {
            uint64_t child = r->masks[s->premise[j]-1];
            bool under = (j == 1 && (s->why == LT_PI || s->why == LT_LAM ||
                                     s->why == LE_PI || s->why == LE_LAM)) ||
                         (j == 2 && s->why == LT_LET);
            mask |= under ? leave_binder(child) : child;
        }
        r->masks[r->count++] = mask;
    }
    return r->masks[proof-1];
}

/* A change to an unused assumption leaves every premise valid at the
 * same de Bruijn indices. Keep all local definitions identical because
 * an observation may force a delayed value anywhere in its environment. */
static bool same_inputs(LeanKernel *k, LeanProof proof, LeanTerm a, LeanTerm b) {
    uint64_t used = reads(k, proof);
    if (used == UINT64_MAX) return false;
    while (a != b) {
        if (tag(k, a) != L_SCOPE || tag(k, b) != L_SCOPE || third(k, a) != third(k, b))
            return false;
        if ((used & 1) && second(k, a) != second(k, b)) return false;
        used = leave_binder(used);
        a = first(k, a);
        b = first(k, b);
    }
    return true;
}

/* Beta contracts a typed redex. Going backwards could introduce an
 * ill-typed argument discarded by the body. A conversion that uses
 * such an expansion must therefore supply formation separately. */
static uint8_t directions(const LeanKernel *k, const LeanStep *s) {
    const LeanStep *p = lean_step(k, s->premise[0]), *q = lean_step(k, s->premise[1]);
    if (s->why <= LT_LITERAL) return 0;
    switch (s->why) {
    case LE_REFL: case LE_SORT: case LE_CONST: case LE_IRREL: case LE_ETA: case LE_STRUCT:
        return LE_FORWARD | LE_BACKWARD;
    case LE_SYMM: return ((p->directions & LE_FORWARD) << 1) | (p->directions >> 1);
    case LE_TRANS: case LE_APP: case LE_PI: case LE_LAM:
        return p->directions & q->directions;
    case LE_PROJ: case LE_WEAKEN: return p->directions;
    default: return LE_FORWARD;
    }
}

bool lean_justify(LeanKernel *k, LeanProof proof, LeanTerm g, LeanTerm term, LeanTerm type) {
    const LeanStep *p = lean_step(k, proof);
    return typing(p, g, term) && p->b == type;
}

bool lean_validate(LeanKernel *k, const LeanStep *s) {
    LeanTerm g = s->context, a = s->a, b = s->b;
    size_t extent = tc_terms_extent(k->terms);
    if (!g || !a || !b || a >= extent || b >= extent || g >= extent ||
        (g != k->nil && tag(k, g) != L_SCOPE)) return false;
    const LeanStep *p = lean_step(k, s->premise[0]), *q = lean_step(k, s->premise[1]);
    const LeanStep *r = lean_step(k, s->premise[2]), *t = lean_step(k, s->premise[3]);
    for (unsigned i = 0; i < 4; ++i)
        if (s->premise[i] > k->graph.size || (i && s->premise[i] && !s->premise[i-1])) return false;
    LeanTag op = tag(k, a);
    switch (s->why) {
    case LT_VAR:
        return !p && op == L_VAR && b == lean_lookup(k, g, index_of(k, first(k, a)), false);
    case LT_SORT:
        return !p && op == L_SORT && b == sort(k, succ(k, first(k, a)));
    case LT_CONST: {
        if (p || op != L_CONST) return false;
        const LeanDecl *decl = lean_find(k, first(k, a));
        return decl && b == lean_instantiate(k, decl->type, decl->params, second(k, a));
    }
    case LT_PI:
        return !r && op == L_PI && formation(k, p, g, domain(k, a)) &&
            formation(k, q, extend(k, g, domain(k, a)), body_of(k, a)) &&
            b == sort(k, lean_product_level(k, first(k, p->b), first(k, q->b)));
    case LT_LAM:
        return !r && op == L_LAM && formation(k, p, g, domain(k, a)) &&
            typing(q, extend(k, g, domain(k, a)), body_of(k, a)) &&
            b == pi(k, domain(k, a), q->b);
    case LT_APP:
        return !r && op == L_APP && typing(p, g, first(k, a)) && tag(k, p->b) == L_PI &&
            typing(q, g, second(k, a)) && q->b == domain(k, p->b) &&
            b == lean_open(k, p->b, q->a);
    case LT_CONV:
        return !t && typing(p, g, a) && conversion(q, g, p->b, b) &&
            (r ? formation(k, r, g, b) : (q->directions & LE_FORWARD));
    case LT_LET:
        return !t && op == L_LET && formation(k, p, g, first(k, a)) &&
            typing(q, g, second(k, a)) && q->b == first(k, a) &&
            typing(r, define_local(k, g, q->b, q->a), body_of(k, a)) &&
            b == tc_binder_substitute(k->binder, r->b, q->a);
    case LT_PROJ: {
        if (op != L_PROJ || !typing(p, g, third(k, a)) || !formation(k, q, g, p->b))
            return false;
        bool proof = !lean_level_positive(k, first(k, q->b));
        uint32_t dep = UINT32_MAX;
        LeanTerm expected = lean_field_type(k, p->a, p->b, first(k, a),
            index_of(k, second(k, a)), proof ? &dep : NULL);
        if (expected != b) return false;
        if (!proof) return !r && !t;
        return typing(r, g, b) && r->b == k->prop &&
            (dep == UINT32_MAX ? !t : typing(t, g, projection(k, first(k, a), dep, p->a)));
    }
    case LT_WEAKEN:
        return !q && g != k->nil && typing(p, k->nil, a) && p->b == b &&
            tc_locally_closed(k->terms, a) == TC_DECIDED_ADMITTED &&
            tc_locally_closed(k->terms, b) == TC_DECIDED_ADMITTED;
    case LT_CONTEXT:
        return !q && p && p->why <= LT_LITERAL && p->a == a && p->b == b &&
               same_inputs(k, s->premise[0], p->context, g);
    case LT_LITERAL:
        return !p && (op == L_NAT || op == L_STRING) && b == lean_literal_type(k, a);
    case LE_WEAKEN:
        return !q && g != k->nil && conversion(p, k->nil, a, b) &&
            tc_locally_closed(k->terms, a) == TC_DECIDED_ADMITTED &&
            tc_locally_closed(k->terms, b) == TC_DECIDED_ADMITTED;
    case LE_REFL:
        return !p && a == b;
    case LE_SYMM:
        return !q && conversion(p, g, b, a);
    case LE_TRANS:
        return !t && p && conversion(p, g, a, p->b) && conversion(q, g, p->b, b) &&
            (r ? typing(r, g, p->b) :
             ((p->directions & LE_FORWARD) || (q->directions & LE_BACKWARD)));
    case LE_SORT:
        return !p && op == L_SORT && tag(k, b) == L_SORT && lean_level_eq(k, first(k, a), first(k, b));
    case LE_CONST:
        return !p && op == L_CONST && tag(k, b) == L_CONST && first(k, a) == first(k, b) &&
            lean_levels_eq(k, second(k, a), second(k, b));
    case LE_APP:
        return !r && op == L_APP && tag(k, b) == op &&
            conversion(p, g, first(k, a), first(k, b)) &&
            conversion(q, g, second(k, a), second(k, b));
    case LE_PI: case LE_LAM:
        return !r && op == (s->why == LE_PI ? L_PI : L_LAM) && tag(k, b) == op &&
            conversion(p, g, domain(k, a), domain(k, b)) &&
            conversion(q, extend(k, g, domain(k, a)), body_of(k, a), body_of(k, b));
    case LE_PROJ:
        return !q && op == L_PROJ && tag(k, b) == op &&
            first(k, a) == first(k, b) && second(k, a) == second(k, b) &&
            conversion(p, g, third(k, a), third(k, b));
    case LE_BETA:
        return !p && op == L_APP && tag(k, first(k, a)) == L_LAM &&
            b == lean_open(k, first(k, a), second(k, a));
    case LE_ZETA:
        return !p && op == L_LET && b == lean_open(k, a, second(k, a));
    case LE_LOOKUP:
        return !p && op == L_VAR && b == lean_lookup(k, g, index_of(k, first(k, a)), true);
    case LE_DELTA:
        return !p && lean_unfold(k, a) == b;
    case LE_IRREL:
        return typing(p, g, a) && typing(q, g, b) && conversion(r, g, p->b, q->b) &&
            typing(t, g, p->b) && t->b == k->prop;
    case LE_ETA:
        return !q && typing(p, g, a) && tag(k, p->b) == L_PI &&
            b == lam(k, domain(k, p->b), app(k, lift(k, a, 1), var(k, 0)));
    case LE_FIELD: case LE_IOTA: case LE_QUOT: case LE_COMPUTE: case LE_OFFSET:
        if (!p || !(p->directions & LE_FORWARD) || (q && !(q->directions & LE_FORWARD)))
            return false;
        /* fall through */
    case LE_STRUCT: case LE_LITERAL:
        return !r && b == lean_reduct(k, s->why, g, a, s->premise[0], s->premise[1]);
    case LE_OBSERVE:
        return !p && lean_observe(k, g, a, b);
    case LE_COUNT: break;
    }
    return false;
}

static LeanProof record(LeanKernel *k, LeanStep step) {
    LeanGraph *g = &k->graph;
    step.directions = directions(k, &step);
    if (g->size >= UINT32_MAX-1) {
        lean_fail(k, LEAN_RESOURCE, "proof index");
        return 0;
    }
    if (!lean_reserve(k, (void **)&g->nodes, &g->capacity, g->size+1, sizeof(*g->nodes))) return 0;
    g->nodes[g->size++] = step;
    ++k->proofs;
    return (LeanProof)g->size;
}

LeanProof lean_issue(LeanKernel *k, LeanStep step) {
    if (!lean_tick(k)) return 0;
    if (!lean_validate(k, &step)) {
        lean_fail(k, LEAN_FAULT, "invalid proof step");
        return 0;
    }
    return record(k, step);
}

LeanProof lean_reuse_typing(LeanKernel *k, LeanTerm g, LeanTerm a) {
    LeanProof id = tc_memo_get(&k->graph.reusable, a);
    const LeanStep *old = lean_step(k, id);
    if (!old || old->context == g) return 0;
    LeanStep step = {LT_CONTEXT,0,g,a,old->b,{id}};
    return lean_tick(k) && lean_validate(k, &step) ? record(k, step) : 0;
}

bool lean_remember_typing(LeanKernel *k, LeanTerm g, LeanTerm a, LeanProof p) {
    const LeanStep *step = lean_step(k, p);
    if (!step || !lean_put(k, &k->graph.inferred, lean_key(g, a), p)) return false;
    return g == k->nil || step->why == LT_WEAKEN || step->why == LT_CONTEXT ||
           tag(k, a) == L_VAR || lean_put(k, &k->graph.reusable, a, p);
}

/* A requested observation has no supplied answer to trust. Only a
 * successful check can create a proof. A stuck demand leaves the
 * evaluator free to try a different conversion. */
LeanProof lean_observation(LeanKernel *k, LeanTerm g, LeanTerm a, LeanTerm b) {
    LeanStep step = {LE_OBSERVE, 0, g, a, b, {0}};
    return lean_tick(k) && lean_validate(k, &step) ? record(k, step) : 0;
}

/* A borrowed view lasts until the next graph update. The caller supplies
 * the expected judgment independently. A later declaration cannot be
 * cited even if the spelling and types in a proposed proof agree. */
LeanEvidence lean_evidence(const LeanKernel *k, LeanProof root) {
    return (LeanEvidence){k->terms, k->count, k->parameters, k->graph.nodes, k->graph.size, root};
}

bool lean_replay(LeanKernel *k, const LeanEvidence *e, LeanTerm ctx, LeanTerm source, LeanTerm type) {
    if (!e || !e->nodes || !e->root || e->root > e->count || e->count >= UINT32_MAX ||
        k->terms != e->terms || k->count != e->declarations || k->parameters != e->parameters ||
        k->graph.replay || k->status) return false;
    size_t saved = k->graph.size;
    /* Support for this view must be recomputed, even when node numbers
     * coincide with those of the live graph. */
    k->graph.reads.count = 0;
    k->graph.replay = e->nodes;
    k->graph.size = 0;
    bool ok = true;
    while (k->graph.size < e->count) {
        const LeanStep *s = &e->nodes[k->graph.size];
        if (!lean_tick(k) || !lean_validate(k, s) || s->directions != directions(k, s)) {
            ok = false;
            break;
        }
        ++k->graph.size;
    }
    ok = ok && lean_justify(k, e->root, ctx, source, type);
    k->graph.replay = NULL;
    k->graph.size = saved;
    k->graph.reads.count = 0;
    return ok && !k->status;
}

LeanProof lean_refl(LeanKernel *k, LeanTerm g, LeanTerm a) {
    uint64_t key = lean_key(g, a);
    LeanProof known = tc_memo_get(&k->graph.head, key);
    if (known) return known;
    LeanProof p = lean_issue(k, (LeanStep){LE_REFL,0,g,a,a,{0}});
    if (p) lean_put(k, &k->graph.head, key, p);
    return p;
}

LeanProof lean_symm(LeanKernel *k, LeanProof p) {
    if (!p) return 0;
    LeanStep eq = *lean_step(k, p);
    if (eq.a == eq.b) return p;
    if (eq.why == LE_SYMM) return eq.premise[0];
    return lean_issue(k, (LeanStep){LE_SYMM,0,eq.context,eq.b,eq.a,{p}});
}

LeanProof lean_trans(LeanKernel *k, LeanProof p, LeanProof q) {
    if (!p || !q) return 0;
    LeanStep x = *lean_step(k, p), y = *lean_step(k, q);
    if (x.why < LE_REFL || y.why < LE_REFL || x.context != y.context || x.b != y.a) return 0;
    if (x.a == x.b) return q;
    if (y.a == y.b) return p;
    if ((x.directions & LE_FORWARD) || (y.directions & LE_BACKWARD))
        return lean_issue(k, (LeanStep){LE_TRANS,0,x.context,x.a,y.b,{p,q}});
    LeanProof middle = lean_infer(k, x.context, x.b);
    return middle ? lean_issue(k, (LeanStep){LE_TRANS,0,x.context,x.a,y.b,{p,q,middle}}) : 0;
}
