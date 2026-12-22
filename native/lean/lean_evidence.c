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

/* Every explicit local read names an index. The low 62 bits store a
 * shallow set. The high bit selects a sorted list in the graph arena.
 * An observation can also force delayed definitions indirectly. Its
 * flag follows premises even when a binder removes the last index. */
#define READ_LIST (UINT64_C(1) << 63)
#define READ_OBSERVATION (UINT64_C(1) << 62)

typedef struct {
    uint64_t mask;
    uint32_t at, end;
} ReadCursor;

static ReadCursor cursor(const LeanReads *r, uint64_t mask) {
    if (!(mask & READ_LIST)) return (ReadCursor){.mask=mask & ~READ_OBSERVATION};
    uint32_t i = (uint32_t)mask;
    return (ReadCursor){.at=i+1, .end=i+1+r->indices[i]};
}

static uint32_t next_read(const LeanReads *r, ReadCursor *c) {
    if (c->mask) {
        uint32_t i = (uint32_t)__builtin_ctzll(c->mask);
        c->mask &= c->mask - 1;
        return i;
    }
    return c->at == c->end ? UINT32_MAX : r->indices[c->at++];
}

/* The binders between a step and one of its premises. */
static unsigned under_binders(const LeanStep *s, unsigned j) {
    if (j == 2 && s->why == LE_UNIQUE) return 2;
    return (j == 1 && (s->why == LT_PI || s->why == LT_LAM ||
                       s->why == LE_PI || s->why == LE_LAM)) ||
           (j == 2 && s->why == LT_LET);
}

/* Only LT_SPINE has external inputs. Its length includes the function.
 * During replay only the part of the array already encountered is visible. */
const LeanProof *lean_inputs(const LeanKernel *k, const LeanStep *s, unsigned *limit) {
    if (s->why != LT_SPINE) {
        *limit = LEAN_PREMISES;
        return s->premise;
    }
    const LeanGraph *g = &k->graph;
    const LeanProof *inputs = g->replay ? g->replay_inputs : g->inputs;
    size_t available = g->replay ? g->replay_count : g->input_count;
    size_t start = s->premise[0], count = s->premise[1];
    if (!inputs || count <= LEAN_PREMISES || count > LEAN_SPINE+1 ||
        s->premise[2] || s->premise[3] || start > available || count > available-start) return NULL;
    *limit = (unsigned)count;
    return inputs+start;
}

/* Merge in ascending order, omitting the local that disappears on
 * leaving a binder. Read cursors are offsets, so growing the destination
 * never invalidates a premise. */
static uint64_t deep_reads(LeanKernel *k, const LeanStep *s,
                           const LeanProof *ids, unsigned limit) {
    LeanReads *r = &k->graph.reads;
    ReadCursor input[LEAN_SPINE+1];
    uint32_t next[LEAN_SPINE+1], shift[LEAN_SPINE+1];
    unsigned n = 0;
    uint64_t observation = 0;
    while (n < limit && ids[n]) {
        observation |= r->masks[ids[n]-1] & READ_OBSERVATION;
        input[n] = cursor(r, r->masks[ids[n]-1]);
        shift[n] = under_binders(s, n);
        do next[n] = next_read(r, &input[n]); while (next[n] < shift[n]);
        ++n;
    }
    size_t start = r->used;
    uint64_t mask = 0;
    for (;;) {
        uint32_t index = UINT32_MAX;
        for (unsigned j = 0; j < n; ++j)
            if (next[j] != UINT32_MAX && next[j] - shift[j] < index)
                index = next[j] - shift[j];
        if (index == UINT32_MAX) break;
        for (unsigned j = 0; j < n; ++j)
            if (next[j] != UINT32_MAX && next[j] - shift[j] == index)
                next[j] = next_read(r, &input[j]);
        if (index < 62) mask |= UINT64_C(1) << index;
        else mask = READ_LIST | start;
        if (!lean_reserve(k, (void **)&r->indices, &r->room, r->used+2, sizeof(*r->indices)))
            return UINT64_MAX;
        r->indices[++r->used] = index;
    }
    if (mask & READ_LIST) {
        r->indices[start] = (uint32_t)(r->used - start);
        ++r->used;
    } else r->used = start;
    return mask | observation;
}

static uint64_t reads(LeanKernel *k, LeanProof proof) {
    LeanReads *r = &k->graph.reads;
    if (!proof || proof > k->graph.size ||
        !lean_reserve(k, (void **)&r->masks, &r->capacity, proof, sizeof(*r->masks))) return UINT64_MAX;
    while (r->count < proof) {
        const LeanStep *s = lean_step(k, (LeanProof)r->count+1);
        uint64_t mask = s->why == LE_OBSERVE ? READ_OBSERVATION : 0;
        if (s->why == LT_VAR || s->why == LE_LOOKUP) {
            uint32_t i = index_of(k, first(k, s->a));
            if (i < 62) mask = UINT64_C(1) << i;
            else {
                if (!lean_reserve(k, (void **)&r->indices, &r->room, r->used+2, sizeof(*r->indices)))
                    return UINT64_MAX;
                mask = READ_LIST | r->used;
                r->indices[r->used++] = 1;
                r->indices[r->used++] = i;
            }
        }
        unsigned limit;
        const LeanProof *ids = lean_inputs(k, s, &limit);
        if (!ids) return UINT64_MAX;
        for (unsigned j = 0; j < limit && ids[j]; ++j) {
            uint64_t child = r->masks[ids[j]-1];
            if (child & READ_LIST) {
                /* Transport through an unchanged context slice or
                 * a symmetry can share the entire premise list. */
                mask = !j && !ids[1] ? child : deep_reads(k, s, ids, limit);
                if (mask == UINT64_MAX) return mask;
                break;
            }
            mask |= (child & READ_OBSERVATION) |
                    ((child & ~READ_OBSERVATION) >> under_binders(s, j));
        }
        r->masks[r->count++] = mask;
    }
    return r->masks[proof-1];
}

/* Typing transport keeps the local definitions fixed. A conversion
 * without observations needs only the local entries its proof reads.
 * For either kind of lookup keep both the type and the value. Under
 * binders the corresponding indices have been shifted. */
static bool same_inputs(LeanKernel *k, LeanProof proof, LeanTerm a, LeanTerm b, bool fixed) {
    uint64_t used = reads(k, proof);
    if (used == UINT64_MAX) return false;
    const LeanReads *r = &k->graph.reads;
    fixed |= (used & READ_OBSERVATION) != 0;
    ReadCursor c = cursor(r, used);
    uint32_t next = next_read(r, &c), i = 0;
    while (a != b) {
        /* Weakening at the outer end leaves every index unchanged.
         * Never discard an old binder, or introduce a definition that
         * could be forced by an observation. */
        if (a == k->nil) {
            if (next != UINT32_MAX) return false;
            while (b != k->nil) {
                if (tag(k, b) != L_SCOPE || (fixed && third(k, b))) return false;
                b = first(k, b);
            }
            return true;
        }
        if (tag(k, a) != L_SCOPE || tag(k, b) != L_SCOPE ||
            ((fixed || next == i) && third(k, a) != third(k, b)))
            return false;
        if (next == i) {
            if (second(k, a) != second(k, b)) return false;
            next = next_read(r, &c);
        }
        ++i;
        a = first(k, a);
        b = first(k, b);
    }
    return true;
}

/* Beta contracts a typed redex. Going backwards could introduce an
 * ill-typed argument discarded by the body. A conversion that uses
 * such an expansion must therefore supply formation separately. */
static uint8_t directions(const LeanKernel *k, const LeanStep *s) {
    if (s->why <= LT_LITERAL) return 0;
    const LeanStep *p = lean_step(k, s->premise[0]), *q = lean_step(k, s->premise[1]);
    switch (s->why) {
    case LE_REFL: case LE_SORT: case LE_CONST: case LE_IRREL: case LE_ETA: case LE_STRUCT:
        return LE_FORWARD | LE_BACKWARD;
    case LE_SYMM: return ((p->directions & LE_FORWARD) << 1) | (p->directions >> 1);
    case LE_TRANS: case LE_APP: case LE_PI: case LE_LAM:
        return p->directions & q->directions;
    case LE_PROJ: case LE_WEAKEN: case LE_CONTEXT: return p->directions;
    default: return LE_FORWARD;
    }
}

bool lean_justify(LeanKernel *k, LeanProof proof, LeanTerm g, LeanTerm term, LeanTerm type) {
    const LeanStep *p = lean_step(k, proof);
    return typing(p, g, term) && p->b == type;
}

/* Every premise must precede the application. Only products visible
 * before substitution belong in this prefix. A product exposed by an
 * argument needs a new application step. */
static bool application(LeanKernel *k, const LeanStep *s, const LeanProof *ids, unsigned n) {
    LeanTerm args[LEAN_SPINE], fn = s->a;
    for (unsigned j = n; j; --j) {
        if (tag(k, fn) != L_APP) return false;
        args[j-1] = second(k, fn);
        fn = first(k, fn);
    }
    const LeanStep *p = lean_step(k, ids[0]);
    if (!typing(p, s->context, fn)) return false;
    LeanTerm type = p->b;
    for (unsigned j = 0; j < n; ++j) {
        const LeanStep *arg = lean_step(k, ids[j+1]);
        if (!typing(arg, s->context, args[j]) || tag(k, type) != L_PI ||
            arg->b != tc_binder_instantiate(k->binder, domain(k, type), args, j))
            return false;
        type = body_of(k, type);
    }
    return s->b == tc_binder_instantiate(k->binder, type, args, n);
}

bool lean_validate(LeanKernel *k, const LeanStep *s) {
    LeanTerm g = s->context, a = s->a, b = s->b;
    size_t extent = k->terms->nodes;
    if (!g || !a || !b || a >= extent || b >= extent || g >= extent ||
        (g != k->nil && tag(k, g) != L_SCOPE)) return false;
    if (s->why == LT_SPINE) {
        unsigned count;
        const LeanProof *ids = lean_inputs(k, s, &count);
        return ids && application(k, s, ids, count-1);
    }
    const LeanProof *ids = s->premise;
    const LeanStep *p = NULL, *q = NULL, *r = NULL, *t = NULL;
    if (!ids[0]) {
        if (ids[1] | ids[2] | ids[3]) return false;
    } else {
        const LeanGraph *graph = &k->graph;
        const LeanStep *nodes = graph->replay ? graph->replay : graph->nodes;
        if (ids[0] > graph->size || ids[1] > graph->size || ids[2] > graph->size ||
            ids[3] > graph->size || (ids[2] && !ids[1]) || (ids[3] && !ids[2])) return false;
        p = nodes + (ids[0] - 1);
        if (ids[1]) q = nodes + (ids[1] - 1);
        if (ids[2]) r = nodes + (ids[2] - 1);
        if (ids[3]) t = nodes + (ids[3] - 1);
    }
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
    case LT_APP: return q && application(k, s, s->premise, t ? 3 : r ? 2 : 1);
    case LT_SPINE: return false;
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
        bool proof = lean_gives_proofs_only(k, first(k, q->b));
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
    case LE_CONTEXT:
        return !q && p && (p->why <= LT_LITERAL) == (s->why == LT_CONTEXT) &&
               p->a == a && p->b == b &&
               same_inputs(k, s->premise[0], p->context, g, s->why == LT_CONTEXT);
    case LT_LITERAL:
        return !p && (op == L_NAT || op == L_STRING || op == L_BYTES) && b == lean_literal_type(k, a);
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
        return !p && op == L_APP && b == lean_beta(k, a);
    case LE_ZETA:
        return !p && op == L_LET && b == lean_open(k, a, second(k, a));
    case LE_LOOKUP:
        return !p && op == L_VAR && b == lean_lookup(k, g, index_of(k, first(k, a)), true);
    case LE_DELTA:
        return !p && lean_unfold(k, a) == b;
    case LE_IRREL:
        return typing(p, g, a) && typing(q, g, b) && conversion(r, g, p->b, q->b) &&
            typing(t, g, p->b) && t->b == k->prop;
    case LE_UNIQUE: {
        /* Two variables of the type agree, and so do any two values of it. */
        if (!k->version->extended_eta || !typing(p, g, a) || !typing(q, g, b) || p->b != q->b || t)
            return false;
        bool closed = tc_locally_closed(k->terms, p->b) == TC_DECIDED_ADMITTED;
        LeanTerm ctx = extend_twice(k, closed ? k->nil : g, p->b);
        LeanTerm type = lift(k, p->b, 2);
        return type && lean_lookup(k, ctx, 0, false) == type && lean_lookup(k, ctx, 1, false) == type &&
               conversion(r, ctx, var(k, 1), var(k, 0));
    }
    case LE_ETA:
        return !q && typing(p, g, a) && tag(k, p->b) == L_PI &&
            b == lam(k, domain(k, p->b), app(k, lift(k, a, 1), var(k, 0)));
    case LE_FIELD: case LE_IOTA: case LE_QUOT: case LE_COMPUTE: case LE_OFFSET:
        if (!p || !(p->directions & LE_FORWARD)) return false;
        /* For a UTF-8 projection q compares two independently typed closed
         * byte arrays. It never supplies the type of the second array. */
        if (q && s->why != LE_FIELD && !(q->directions & LE_FORWARD)) return false;
        /* fall through */
    case LE_STRUCT: case LE_LITERAL:
        return !r && b == lean_reduct(k, s->why, g, a, s->premise[0], s->premise[1]);
    case LE_SUSPENDED:
        return !p && a != b && lean_ordinary_path(k, g, a, b);
    case LE_OBSERVE:
        return !p && lean_observe(k, g, a, b);
    case LE_COUNT: break;
    }
    return false;
}

static LeanProof record(LeanKernel *k, LeanStep step) {
    LeanGraph *g = &k->graph;
    uint8_t way = directions(k, &step);
    if (g->size >= UINT32_MAX-1) {
        lean_fail(k, LEAN_RESOURCE, "proof index");
        return 0;
    }
    if (!lean_reserve(k, (void **)&g->nodes, &g->capacity, g->size+1, sizeof(*g->nodes))) return 0;
    g->nodes[g->size] = step;
    g->nodes[g->size++].directions = way;
    ++k->proofs;
    return (LeanProof)g->size;
}

/* This constructor accepts no proposed result. It checks each
 * contraction in a delayed environment and returns the endpoint it
 * proved. An external step must replay ordinary contractions. */
LeanProof lean_suspended_contraction(LeanKernel *k, LeanTerm g, LeanTerm a) {
    if (!g || !a || a >= k->terms->nodes || g >= k->terms->nodes ||
        (g != k->nil && tag(k, g) != L_SCOPE) || !lean_tick(k)) return 0;
    LeanTerm b = lean_suspended_head(k, a);
    if (!b || b == a || b >= k->terms->nodes || k->status) return 0;
    return record(k, (LeanStep){LE_SUSPENDED,0,g,a,b,{0}});
}

LeanProof lean_issue(LeanKernel *k, LeanStep step) {
    if (!lean_tick(k)) return 0;
    if (!lean_validate(k, &step)) {
        lean_fail(k, LEAN_FAULT, "invalid proof step");
        return 0;
    }
    return record(k, step);
}

LeanProof lean_application(LeanKernel *k, LeanTerm ctx, LeanTerm call, LeanTerm type,
                           const LeanProof *ids, unsigned count) {
    if (!ids || count < 2 || count > LEAN_SPINE+1) return 0;
    LeanStep step = {LT_APP,0,ctx,call,type,{0}};
    if (count <= LEAN_PREMISES) {
        for (unsigned j = 0; j < count; ++j) step.premise[j] = ids[j];
        return lean_issue(k, step);
    }
    LeanGraph *g = &k->graph;
    size_t start = g->input_count;
    if (start > UINT32_MAX-count) {
        lean_fail(k, LEAN_RESOURCE, "application inputs");
        return 0;
    }
    if (!lean_reserve(k, (void **)&g->inputs, &g->input_room, start+count, sizeof(*ids))) return 0;
    for (unsigned j = 0; j < count; ++j) g->inputs[start+j] = ids[j];
    g->input_count += count;
    step.why = LT_SPINE;
    step.premise[0] = (uint32_t)start;
    step.premise[1] = count;
    LeanProof id = lean_issue(k, step);
    if (!id) g->input_count = start;
    return id;
}

/* Typing is keyed by its subject. Comparison is keyed by both endpoints,
 * in order, and cannot collide with a typing because a term id is nonzero.
 * The table suggests a premise. The proof checker validates its scope. */
static LeanProof in_context(LeanKernel *k, LeanTerm g, LeanTerm a, LeanTerm b) {
    LeanProof id = tc_memo_get(&k->graph.reusable, b ? lean_key(a, b) : a);
    const LeanStep *old = lean_step(k, id);
    if (!old || old->context == g) return 0;
    LeanStep step = {b ? LE_CONTEXT : LT_CONTEXT,0,g,a,b ? b : old->b,{id}};
    if (!lean_tick(k)) return 0;
    /* Preserve search choices for bounded or separately observed runs.
     * Replay uses the same conversion rule regardless of the producer. */
    if (b && (!k->retain_history || k->trace) && !same_inputs(k, id, old->context, g, true))
        return 0;
    return lean_validate(k, &step) ? record(k, step) : 0;
}

LeanProof lean_reuse_typing(LeanKernel *k, LeanTerm g, LeanTerm a) {
    return in_context(k, g, a, 0);
}

LeanProof lean_reuse_conversion(LeanKernel *k, LeanTerm g, LeanTerm a, LeanTerm b) {
    return b ? in_context(k, g, a, b) : 0;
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
    /* A declaration can acquire a numeric action only after its open
     * equations have been proved. Cite their ordinary reductions, as
     * the action may later demand an argument the definition ignores. */
    if (k->checking_equations && g != k->nil) {
        k->observed = 0;
        return 0;
    }
    LeanStep step = {LE_OBSERVE, 0, g, a, b, {0}};
    return lean_tick(k) && lean_validate(k, &step) ? record(k, step) : 0;
}

/* A borrowed view lasts until the next graph update. The caller supplies
 * the expected judgment independently. A later declaration cannot be
 * cited even if the spelling and types in a proposed proof agree. */
LeanEvidence lean_evidence(const LeanKernel *k, LeanProof root) {
    return (LeanEvidence){k->terms, k->version, k->count, k->parameters, k->graph.nodes,
                           k->graph.size, root, k->graph.inputs, k->graph.input_count};
}

bool lean_replay(LeanKernel *k, const LeanEvidence *e, LeanTerm ctx, LeanTerm source, LeanTerm type) {
    if (!e || !e->nodes || !e->root || e->root > e->count || e->count >= UINT32_MAX ||
        k->terms != e->terms || k->version != e->version ||
        k->count != e->declarations || k->parameters != e->parameters ||
        k->graph.replay || k->status) return false;
    size_t saved = k->graph.size;
    lean_end_evaluation(k);
    /* Support for this view must be recomputed, even when node numbers
     * coincide with those of the live graph. */
    k->graph.reads.count = k->graph.reads.used = 0;
    k->graph.replay = e->nodes;
    k->graph.replay_inputs = e->inputs;
    k->graph.replay_count = 0;
    k->graph.size = 0;
    bool ok = true;
    while (k->graph.size < e->count) {
        const LeanStep *s = &e->nodes[k->graph.size];
        if (s->why == LT_SPINE) {
            if (s->premise[0] != k->graph.replay_count ||
                s->premise[1] > e->input_count - k->graph.replay_count) {
                ok = false;
                break;
            }
            k->graph.replay_count += s->premise[1];
        }
        if (!lean_tick(k) || !lean_validate(k, s) || s->directions != directions(k, s)) {
            ok = false;
            break;
        }
        ++k->graph.size;
    }
    ok = ok && k->graph.replay_count == e->input_count && lean_justify(k, e->root, ctx, source, type);
    k->graph.replay_inputs = NULL;
    k->graph.replay_count = 0;
    k->graph.replay = NULL;
    k->graph.size = saved;
    k->graph.reads.count = k->graph.reads.used = 0;
    lean_end_evaluation(k);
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
