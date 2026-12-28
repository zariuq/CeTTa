/* A consumer for local proof steps. It never searches for a proof. Each
 * premise must already have been checked in this declaration and in the
 * precise context in which this use of it occurs. Conversion evidence is
 * consumed at typed endpoints, including conversion of a type to a Pi. */
#include "lean_kernel.h"
#include "native/tcalc/tcalc_records.h"
#include <string.h>

#define step_in_ctx(k, p, ctx) lean_step_in_ctx((k), (p), (ctx))

static inline bool typing_k(const LeanKernel *k, const LeanStep *p, LeanTerm ctx, LeanTerm x) {
    return p && p->why <= LT_LITERAL && p->a == x && step_in_ctx(k, p, ctx);
}

static inline bool conversion_k(const LeanKernel *k, const LeanStep *p, LeanTerm ctx, LeanTerm x, LeanTerm y) {
    return p && p->why >= LE_REFL && p->a == x && p->b == y && step_in_ctx(k, p, ctx);
}

#define typing(p, ctx, x) typing_k(k, (p), (ctx), (x))
#define conversion(p, ctx, x, y) conversion_k(k, (p), (ctx), (x), (y))

static bool formation(const LeanKernel *k, const LeanStep *p, LeanTerm ctx, LeanTerm x) {
    return typing(p, ctx, x) && tag(k, p->b) == L_SORT;
}

/* Every explicit local read names an index. The low 62 bits store a
 * shallow set. The high bit selects a sorted list in the graph arena.
 * An observation can also force delayed definitions indirectly. Its
 * flag follows premises even when a binder removes the last index. */
#define READ_LIST (UINT64_C(1) << 63)
#define READ_OBSERVATION (UINT64_C(1) << 62)
#define READ_KNOWN (UINT64_C(1) << 61)
#define READ_FLAGS (READ_LIST | READ_OBSERVATION | READ_KNOWN)

typedef struct {
    uint64_t mask;
    uint32_t at, end;
} ReadCursor;

static ReadCursor cursor(const LeanReads *r, uint64_t mask) {
    if (!(mask & READ_LIST)) return (ReadCursor){.mask=mask & ~READ_FLAGS};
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
        if (index < 61) mask |= UINT64_C(1) << index;
        else mask = READ_LIST | start;
        if (!lean_reserve(k, (void **)&r->indices, &r->room, r->used+2, sizeof(*r->indices)))
            return UINT64_MAX;
        r->indices[++r->used] = index;
    }
    if (mask & READ_LIST) {
        r->indices[start] = (uint32_t)(r->used - start);
        ++r->used;
    } else r->used = start;
    return mask | observation | READ_KNOWN;
}

static uint64_t reads(LeanKernel *k, LeanProof proof) {
    LeanReads *r = &k->graph.reads;
    if (!proof || proof > k->graph.size) return UINT64_MAX;
    if (proof > r->count) {
        if (!lean_reserve(k, (void **)&r->masks, &r->capacity, proof, sizeof(*r->masks)))
            return UINT64_MAX;
        memset(r->masks + r->count, 0, (proof - r->count) * sizeof(*r->masks));
        r->count = proof;
    }
    if (r->masks[proof - 1]) return r->masks[proof - 1];
    LeanProof local[64], *stack = local;
    size_t sp = 0, cap = 64;
    stack[sp++] = proof;
    uint64_t out = UINT64_MAX;
    while (sp) {
        LeanProof cur = stack[sp - 1];
        if (r->masks[cur - 1]) { --sp; continue; }
        const LeanStep *s = lean_step(k, cur);
        unsigned limit;
        const LeanProof *ids;
        if (__builtin_expect(s->why != LT_SPINE, 1)) {
            limit = LEAN_PREMISES;
            ids = s->premise;
        } else {
            ids = lean_inputs(k, s, &limit);
            if (!ids) goto fail;
        }
        bool pushed = false;
        for (unsigned j = 0; j < limit && ids[j]; ++j) {
            LeanProof ch = ids[j];
            if (!r->masks[ch - 1]) {
                if (sp == cap) {
                    size_t ncap = cap * 2;
                    LeanProof *ns = stack == local ? malloc(ncap * sizeof(*ns))
                                                   : realloc(stack, ncap * sizeof(*ns));
                    if (!ns) { lean_fail(k, LEAN_RESOURCE, "reads stack"); goto fail; }
                    if (stack == local) memcpy(ns, local, sp * sizeof(*ns));
                    stack = ns;
                    cap = ncap;
                }
                stack[sp++] = ch;
                pushed = true;
            }
        }
        if (pushed) continue;
        --sp;
        uint64_t mask = (s->why == LE_OBSERVE ? READ_OBSERVATION : 0) | READ_KNOWN;
        if (s->why == LT_VAR || s->why == LE_LOOKUP) {
            uint32_t i = index_of(k, first(k, s->a));
            if (i < 61) mask |= UINT64_C(1) << i;
            else {
                if (!lean_reserve(k, (void **)&r->indices, &r->room, r->used + 2, sizeof(*r->indices)))
                    goto fail;
                mask = READ_LIST | READ_KNOWN | r->used;
                r->indices[r->used++] = 1;
                r->indices[r->used++] = i;
            }
        }
        for (unsigned j = 0; j < limit && ids[j]; ++j) {
            uint64_t child = r->masks[ids[j] - 1];
            if (child & READ_LIST) {
                mask = !j && (limit == 1 || !ids[1]) ? child : deep_reads(k, s, ids, limit);
                if (mask == UINT64_MAX) goto fail;
                break;
            }
            mask |= (child & READ_OBSERVATION) |
                    ((child & ~READ_FLAGS) >> under_binders(s, j));
        }
        r->masks[cur - 1] = mask;
    }
    out = r->masks[proof - 1];
fail:
    if (stack != local) free(stack);
    return out;
}

typedef struct { uint32_t entries, definitions; } Extent;

static inline bool scope_node(const LeanKernel *k, LeanTerm g,
                              LeanTerm *parent, LeanTerm *ty, LeanTerm *val) {
    const TcTerms *t = k->terms;
    if (__builtin_expect(!g || g >= tc_total_nodes(t), 0)) return false;
    const TcNode *n = tc_node_fast(t, g);
    if (__builtin_expect(n->kind != TC_EXPRESSION || n->length < 2 ||
                         (n->ground & TC_NODE_NUMBER), 0))
        return false;
    if (__builtin_expect(tc_expression_label(n->value) != k->tags[L_SCOPE], 0))
        return false;
    if (n->head & TC_INLINE_FLAG) {
        *parent = n->start & ~TC_INLINE_HEAD_SYM;
        if (ty) *ty = n->length > 2 ? (n->head & ~TC_INLINE_FLAG) : 0;
        if (val) *val = 0;
        return true;
    }
    const TcTerm *items = tc_owner(t, g)->item + n->start;
    *parent = items[1];
    if (ty) *ty = n->length > 2 ? items[2] : 0;
    if (val) *val = n->length > 3 ? items[3] : 0;
    return true;
}

/* The size of a context is known for every context it extends once it
 * has been asked for. Without room for the records it is counted anew.
 * Contexts with <65536 entries and <65535 definitions pack into a single
 * memo entry `(entries << 16) | (definitions + 1)`. */
static bool extent(LeanKernel *k, LeanTerm g, Extent *size) {
    LeanTerm outer = g;
    *size = (Extent){0};
    while (outer != k->nil) {
        LeanTerm parent, val;
        if (!scope_node(k, outer, &parent, NULL, &val)) return false;
        uint32_t packed = tc_memo_get(&k->extents, outer);
        if (packed) {
            size->entries += packed >> 16;
            size->definitions += (packed & 0xFFFFu) - 1u;
            break;
        }
        ++size->entries;
        size->definitions += val != 0;
        outer = parent;
    }
    Extent rest = *size;
    while (g != outer) {
        LeanTerm parent = 0, val = 0;
        if (!scope_node(k, g, &parent, NULL, &val)) break;
        if (rest.entries < 65536u && rest.definitions < 65535u)
            tc_memo_put(&k->extents, g, (rest.entries << 16) | (rest.definitions + 1u));
        --rest.entries;
        rest.definitions -= val != 0;
        g = parent;
    }
    return true;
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
    bool sized = false;
    while (a != b) {
        /* After the last read only the number of entries matters and, if
         * the definitions are fixed, where they stand. Different numbers
         * of definitions cannot stand at the same places. */
        if (next == UINT32_MAX && !sized) {
            Extent from, to;
            sized = true;
            if (extent(k, a, &from) && extent(k, b, &to)) {
                if (from.entries > to.entries) return false;
                if (!fixed) return true;
                if (from.definitions != to.definitions) return false;
                if (!from.definitions) return true;
            }
        }
        /* Weakening at the outer end leaves every index unchanged.
         * Never discard an old binder, or introduce a definition that
         * could be forced by an observation. */
        if (a == k->nil) {
            if (next != UINT32_MAX) return false;
            while (b != k->nil) {
                LeanTerm bp, bv;
                if (!scope_node(k, b, &bp, NULL, &bv) || (fixed && bv)) return false;
                b = bp;
            }
            return true;
        }
        LeanTerm ap, at, av, bp, bt, bv;
        if (!scope_node(k, a, &ap, &at, &av) || !scope_node(k, b, &bp, &bt, &bv) ||
            ((fixed || next == i) && av != bv))
            return false;
        if (next == i) {
            if (at != bt) return false;
            next = next_read(r, &c);
        }
        ++i;
        a = ap;
        b = bp;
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
    size_t extent = tc_total_nodes(k->terms);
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
    if (g->size >= (UINT32_C(1) << 31) - 1) {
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
LeanProof lean_suspended_contraction_mode(LeanKernel *k, LeanTerm g, LeanTerm a, bool full) {
    size_t extent = tc_total_nodes(k->terms);
    if (!g || !a || a >= extent || g >= extent ||
        (g != k->nil && tag(k, g) != L_SCOPE) || !lean_tick(k)) return 0;
    LeanTerm b = lean_suspended_head(k, a, full);
    if (!b || b == a || b >= tc_total_nodes(k->terms) || k->status) return 0;
    LeanStep step = {LE_SUSPENDED,0,g,a,b,{0}};
#ifdef LEAN_AUDIT_LCF
    {
        uint64_t saved_rem = k->remaining, saved_work = k->work;
        k->remaining = UINT64_MAX;
        bool ok = lean_validate(k, &step);
        k->remaining = saved_rem;
        k->work = saved_work;
        if (!ok) {
            lean_fail(k, LEAN_FAULT, "LE_SUSPENDED replay mismatch");
            return 0;
        }
    }
#endif
    return record(k, step);
}

LeanProof lean_suspended_contraction(LeanKernel *k, LeanTerm g, LeanTerm a) {
    return lean_suspended_contraction_mode(k, g, a, true);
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
    LeanProof id = lean_memo_get(k, &k->graph.reusable, b ? lean_key(a, b) : a);
    const LeanStep *old = lean_step(k, id);
    if (!old || old->context == g) return 0;
    LeanTerm out_b = b ? b : old->b;
    LeanStep step = {b ? LE_CONTEXT : LT_CONTEXT,0,g,a,out_b,{id}};
    if (!lean_tick(k)) return 0;
    size_t ext = tc_total_nodes(k->terms);
    if (!g || !a || !out_b || a >= ext || out_b >= ext || g >= ext ||
        (g != k->nil && tag(k, g) != L_SCOPE)) return 0;
    if ((old->why <= LT_LITERAL) != (b == 0) || old->a != a || old->b != out_b) return 0;
    /* Preserve search choices for bounded or separately observed runs.
     * Replay uses the same conversion rule regardless of the producer. */
    bool fixed = !b || (!k->retain_history || k->trace);
    if (!same_inputs(k, id, old->context, g, fixed)) return 0;
#ifdef LEAN_AUDIT_LCF
    {
        uint64_t saved_rem = k->remaining, saved_work = k->work;
        k->remaining = UINT64_MAX;
        bool ok = lean_validate(k, &step);
        k->remaining = saved_rem;
        k->work = saved_work;
        if (!ok) {
            lean_fail(k, LEAN_FAULT, "in_context LCF audit mismatch");
            return 0;
        }
    }
#endif
    return record(k, step);
}

LeanProof lean_reuse_typing(LeanKernel *k, LeanTerm g, LeanTerm a) {
    return in_context(k, g, a, 0);
}

LeanProof lean_reuse_conversion(LeanKernel *k, LeanTerm g, LeanTerm a, LeanTerm b) {
    return b ? in_context(k, g, a, b) : 0;
}

bool lean_remember_typing(LeanKernel *k, LeanTerm g, LeanTerm a, LeanProof p) {
    const LeanStep *step = lean_step(k, p);
    if (!step || !lean_memo_put(k, &k->graph.inferred, lean_key(g, a), p)) return false;
    return g == k->nil || step->why == LT_WEAKEN || step->why == LT_CONTEXT ||
           tag(k, a) == L_VAR || lean_memo_put(k, &k->graph.reusable, a, p);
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
    const LeanStep *root_step = lean_step(k, e->root);
    ok = ok && k->graph.replay_count == e->input_count &&
         root_step && root_step->context == ctx &&
         lean_justify(k, e->root, ctx, source, type);
    k->graph.replay_inputs = NULL;
    k->graph.replay_count = 0;
    k->graph.replay = NULL;
    k->graph.size = saved;
    k->graph.reads.count = k->graph.reads.used = 0;
    lean_end_evaluation(k);
    return ok && !k->status;
}

static inline bool valid_ctx(const LeanKernel *k, LeanTerm g) {
    return g && g < tc_total_nodes(k->terms) && (g == k->nil || tag(k, g) == L_SCOPE);
}

static inline bool valid_term(const LeanKernel *k, LeanTerm t) {
    return t && t < tc_total_nodes(k->terms);
}

static inline LeanProof record_lcf(LeanKernel *k, LeanStep step) {
    if (!lean_tick(k)) return 0;
#ifdef LEAN_AUDIT_LCF
    {
        uint64_t saved_rem = k->remaining, saved_work = k->work;
        k->remaining = UINT64_MAX;
        bool ok = lean_validate(k, &step);
        k->remaining = saved_rem;
        k->work = saved_work;
        if (!ok) {
            lean_fail(k, LEAN_FAULT, "LCF audit mismatch");
            return 0;
        }
    }
#endif
    return record(k, step);
}

LeanProof lean_mk_var(LeanKernel *k, LeanTerm g, LeanTerm a) {
    if (!valid_ctx(k, g) || !valid_term(k, a) || tag(k, a) != L_VAR) return 0;
    LeanTerm type = lean_lookup(k, g, index_of(k, first(k, a)), false);
    return valid_term(k, type) ? record_lcf(k, (LeanStep){LT_VAR,0,g,a,type,{0}}) : 0;
}

LeanProof lean_mk_sort(LeanKernel *k, LeanTerm g, LeanTerm a) {
    if (!valid_ctx(k, g) || !valid_term(k, a) || tag(k, a) != L_SORT) return 0;
    LeanTerm b = sort(k, succ(k, first(k, a)));
    return valid_term(k, b) ? record_lcf(k, (LeanStep){LT_SORT,0,g,a,b,{0}}) : 0;
}

LeanProof lean_mk_const(LeanKernel *k, LeanTerm g, LeanTerm a) {
    if (!valid_ctx(k, g) || !valid_term(k, a) || tag(k, a) != L_CONST) return 0;
    const LeanDecl *d = lean_reference(k, first(k, a));
    LeanTerm type = d ? lean_instantiate(k, d->type, d->params, second(k, a)) : 0;
    return valid_term(k, type) ? record_lcf(k, (LeanStep){LT_CONST,0,g,a,type,{0}}) : 0;
}

LeanProof lean_mk_literal(LeanKernel *k, LeanTerm g, LeanTerm a) {
    if (!valid_ctx(k, g) || !valid_term(k, a)) return 0;
    LeanTag op = tag(k, a);
    if (op != L_NAT && op != L_STRING && op != L_BYTES) return 0;
    LeanTerm type = lean_literal_type(k, a);
    return valid_term(k, type) ? record_lcf(k, (LeanStep){LT_LITERAL,0,g,a,type,{0}}) : 0;
}

LeanProof lean_mk_pi(LeanKernel *k, LeanTerm g, LeanTerm a, LeanProof dom, LeanProof body) {
    if (!valid_ctx(k, g) || !valid_term(k, a) || tag(k, a) != L_PI) return 0;
    const LeanStep *p = lean_step(k, dom), *q = lean_step(k, body);
    if (!formation(k, p, g, domain(k, a)) ||
        !formation(k, q, extend(k, g, domain(k, a)), body_of(k, a))) return 0;
    LeanTerm level = lean_product_level(k, first(k, p->b), first(k, q->b));
    LeanTerm b = level ? sort(k, level) : 0;
    return valid_term(k, b) ? record_lcf(k, (LeanStep){LT_PI,0,g,a,b,{dom,body}}) : 0;
}

LeanProof lean_mk_lam(LeanKernel *k, LeanTerm g, LeanTerm a, LeanProof dom, LeanProof body) {
    if (!valid_ctx(k, g) || !valid_term(k, a) || tag(k, a) != L_LAM) return 0;
    const LeanStep *p = lean_step(k, dom), *q = lean_step(k, body);
    if (!formation(k, p, g, domain(k, a)) ||
        !typing(q, extend(k, g, domain(k, a)), body_of(k, a))) return 0;
    LeanTerm b = pi(k, domain(k, a), q->b);
    return valid_term(k, b) ? record_lcf(k, (LeanStep){LT_LAM,0,g,a,b,{dom,body}}) : 0;
}

LeanProof lean_mk_let(LeanKernel *k, LeanTerm g, LeanTerm a, LeanProof dom, LeanProof val, LeanProof body) {
    if (!valid_ctx(k, g) || !valid_term(k, a) || tag(k, a) != L_LET) return 0;
    const LeanStep *p = lean_step(k, dom), *q = lean_step(k, val), *r = lean_step(k, body);
    if (!formation(k, p, g, first(k, a)) || !typing(q, g, second(k, a)) || q->b != first(k, a) ||
        !typing(r, define_local(k, g, q->b, q->a), body_of(k, a))) return 0;
    LeanTerm b = lean_term(k, tc_binder_substitute(k->binder, r->b, q->a));
    return valid_term(k, b) ? record_lcf(k, (LeanStep){LT_LET,0,g,a,b,{dom,val,body}}) : 0;
}

LeanProof lean_mk_conv(LeanKernel *k, LeanProof pid, LeanProof eqid, LeanProof fid) {
    const LeanStep *p = lean_step(k, pid), *q = lean_step(k, eqid);
    if (!p || !q || p->why > LT_LITERAL || q->why < LE_REFL || p->b != q->a) return 0;
    LeanTerm ctx = p->context != k->nil ? p->context : q->context;
    if (!step_in_ctx(k, p, ctx) || !step_in_ctx(k, q, ctx)) return 0;
    if (fid) {
        const LeanStep *r = lean_step(k, fid);
        if (!formation(k, r, ctx, q->b)) return 0;
    } else if (!(q->directions & LE_FORWARD)) {
        return 0;
    }
    return record_lcf(k, (LeanStep){LT_CONV,0,ctx,p->a,q->b,{pid,eqid,fid}});
}

LeanProof lean_mk_weaken(LeanKernel *k, LeanTerm g, LeanProof root, bool is_conv) {
    if (!valid_ctx(k, g) || g == k->nil) return 0;
    const LeanStep *p = lean_step(k, root);
    if (!p || p->context != k->nil || (p->why <= LT_LITERAL) == is_conv) return 0;
    if (!lean_is_closed(k, p->a) || !lean_is_closed(k, p->b)) return 0;
    return record_lcf(k, (LeanStep){is_conv ? LE_WEAKEN : LT_WEAKEN,0,g,p->a,p->b,{root}});
}

LeanProof lean_mk_sort_eq(LeanKernel *k, LeanTerm g, LeanTerm a, LeanTerm b) {
    if (!valid_ctx(k, g) || !valid_term(k, a) || !valid_term(k, b) ||
        tag(k, a) != L_SORT || tag(k, b) != L_SORT ||
        !lean_level_eq(k, first(k, a), first(k, b))) return 0;
    return record_lcf(k, (LeanStep){LE_SORT,0,g,a,b,{0}});
}

LeanProof lean_mk_const_eq(LeanKernel *k, LeanTerm g, LeanTerm a, LeanTerm b) {
    if (!valid_ctx(k, g) || !valid_term(k, a) || !valid_term(k, b) ||
        tag(k, a) != L_CONST || tag(k, b) != L_CONST ||
        first(k, a) != first(k, b) || !lean_levels_eq(k, second(k, a), second(k, b))) return 0;
    return record_lcf(k, (LeanStep){LE_CONST,0,g,a,b,{0}});
}

LeanProof lean_mk_app_eq(LeanKernel *k, LeanTerm g, LeanTerm a, LeanTerm b, LeanProof pid, LeanProof qid) {
    if (!valid_ctx(k, g) || !valid_term(k, a) || !valid_term(k, b) ||
        tag(k, a) != L_APP || tag(k, b) != L_APP) return 0;
    const LeanStep *p = lean_step(k, pid), *q = lean_step(k, qid);
    if (!conversion(p, g, first(k, a), first(k, b)) ||
        !conversion(q, g, second(k, a), second(k, b))) return 0;
    return record_lcf(k, (LeanStep){LE_APP,0,g,a,b,{pid,qid}});
}

LeanProof lean_mk_binder_eq(LeanKernel *k, LeanJustification why, LeanTerm g, LeanTerm a, LeanTerm b,
                            LeanProof pid, LeanProof qid) {
    LeanTag op = why == LE_PI ? L_PI : L_LAM;
    if ((why != LE_PI && why != LE_LAM) || !valid_ctx(k, g) || !valid_term(k, a) || !valid_term(k, b) ||
        tag(k, a) != op || tag(k, b) != op) return 0;
    const LeanStep *p = lean_step(k, pid), *q = lean_step(k, qid);
    if (!conversion(p, g, domain(k, a), domain(k, b)) ||
        !conversion(q, extend(k, g, domain(k, a)), body_of(k, a), body_of(k, b))) return 0;
    return record_lcf(k, (LeanStep){why,0,g,a,b,{pid,qid}});
}

LeanProof lean_mk_proj_eq(LeanKernel *k, LeanTerm g, LeanTerm a, LeanTerm b, LeanProof obj) {
    if (!valid_ctx(k, g) || !valid_term(k, a) || !valid_term(k, b) ||
        tag(k, a) != L_PROJ || tag(k, b) != L_PROJ ||
        first(k, a) != first(k, b) || second(k, a) != second(k, b)) return 0;
    const LeanStep *p = lean_step(k, obj);
    if (!conversion(p, g, third(k, a), third(k, b))) return 0;
    return record_lcf(k, (LeanStep){LE_PROJ,0,g,a,b,{obj}});
}

LeanProof lean_mk_beta(LeanKernel *k, LeanTerm g, LeanTerm a) {
    if (!valid_ctx(k, g) || !valid_term(k, a) || tag(k, a) != L_APP) return 0;
    LeanTerm b = lean_beta(k, a);
    return valid_term(k, b) ? record_lcf(k, (LeanStep){LE_BETA,0,g,a,b,{0}}) : 0;
}

LeanProof lean_mk_zeta(LeanKernel *k, LeanTerm g, LeanTerm a) {
    if (!valid_ctx(k, g) || !valid_term(k, a) || tag(k, a) != L_LET) return 0;
    LeanTerm b = lean_open(k, a, second(k, a));
    return valid_term(k, b) ? record_lcf(k, (LeanStep){LE_ZETA,0,g,a,b,{0}}) : 0;
}

LeanProof lean_mk_delta(LeanKernel *k, LeanTerm g, LeanTerm a) {
    if (!valid_ctx(k, g) || !valid_term(k, a)) return 0;
    LeanTerm b = lean_unfold(k, a);
    return valid_term(k, b) && b != a ? record_lcf(k, (LeanStep){LE_DELTA,0,g,a,b,{0}}) : 0;
}

LeanProof lean_mk_lookup(LeanKernel *k, LeanTerm g, LeanTerm a) {
    if (!valid_ctx(k, g) || !valid_term(k, a) || tag(k, a) != L_VAR) return 0;
    LeanTerm b = lean_lookup(k, g, index_of(k, first(k, a)), true);
    return valid_term(k, b) ? record_lcf(k, (LeanStep){LE_LOOKUP,0,g,a,b,{0}}) : 0;
}

LeanProof lean_mk_irrel(LeanKernel *k, LeanTerm g, LeanTerm a, LeanTerm b,
                        LeanProof pid, LeanProof qid, LeanProof eqid, LeanProof propid) {
    if (!valid_ctx(k, g) || !valid_term(k, a) || !valid_term(k, b)) return 0;
    const LeanStep *p = lean_step(k, pid), *q = lean_step(k, qid),
                   *r = lean_step(k, eqid), *t = lean_step(k, propid);
    if (!typing(p, g, a) || !typing(q, g, b) || !conversion(r, g, p->b, q->b) ||
        !typing(t, g, p->b) || t->b != k->prop) return 0;
    return record_lcf(k, (LeanStep){LE_IRREL,0,g,a,b,{pid,qid,eqid,propid}});
}

LeanProof lean_mk_computation(LeanKernel *k, LeanJustification step, LeanTerm g, LeanTerm a,
                              LeanProof pid, LeanProof qid) {
    if (!valid_ctx(k, g) || !valid_term(k, a)) return 0;
    if (step == LE_FIELD || step == LE_IOTA || step == LE_QUOT || step == LE_COMPUTE || step == LE_OFFSET) {
        const LeanStep *p = lean_step(k, pid), *q = lean_step(k, qid);
        if (!p || !(p->directions & LE_FORWARD)) return 0;
        if (qid && (!q || (step != LE_FIELD && !(q->directions & LE_FORWARD)))) return 0;
    } else if (step != LE_STRUCT && step != LE_LITERAL) {
        return 0;
    }
    LeanTerm b = lean_reduct(k, step, g, a, pid, qid);
    return valid_term(k, b) && b != a ? record_lcf(k, (LeanStep){step,0,g,a,b,{pid,qid}}) : 0;
}

static inline LeanTerm fast_instantiate(LeanKernel *k, LeanTerm body,
                                        const LeanTerm *args, unsigned count) {
    if (!count) return body;
    const TcNode *node = tc_node_fast(k->terms, body);
    unsigned fl = node->binder_flags;
    if ((fl & (8u | 4u)) == 8u && !node->loose) return body; /* INFO_KNOWN && !RANGE_HIGH && closed */
    if ((fl & 224u) == 64u && node->length == 2u) { /* EDIT_INDEX */
        TcTerm digit = (node->head & TC_INLINE_FLAG)
            ? (node->start & ~TC_INLINE_HEAD_SYM)
            : tc_owner(k->terms, body)->item[node->start + 1];
        uint64_t ix = (uint64_t)tc_node_fast(k->terms, digit)->value;
        if (ix < count) return args[count - 1u - (uint32_t)ix];
    }
    return lean_term(k, tc_binder_instantiate(k->binder, body, args, count));
}

LeanProof lean_build_application(LeanKernel *k, LeanTerm g, const LeanTerm *spine, unsigned *n_io,
                                 LeanProof f,
                                 LeanProof (*check_arg)(LeanKernel *, LeanTerm, LeanTerm, LeanTerm),
                                 void (*on_fail)(LeanKernel *, LeanTerm, LeanTerm, unsigned)) {
    unsigned n = *n_io;
    if (!valid_ctx(k, g) || !n) return 0;
    const LeanStep *pf = lean_step(k, f);
    if (!pf || pf->why > LT_LITERAL || !step_in_ctx(k, pf, g) || tag(k, pf->b) != L_PI) return 0;
    LeanTerm type = pf->b, args[LEAN_SPINE], call = pf->a;
    LeanProof inputs[LEAN_SPINE + 1];
    inputs[0] = f;
    unsigned count = 0;
    do {
        LeanTerm term = spine[--n];
        if (!valid_term(k, term) || tag(k, term) != L_APP || first(k, term) != call) return 0;
        LeanTerm arg = second(k, term);
        LeanTerm expected = fast_instantiate(k, domain(k, type), args, count);
        if (!expected) return 0;
        LeanProof q = 0;
        const LeanStep *pq = NULL;
        if (__builtin_expect(check_arg == lean_check, 1)) {
            LeanTerm arg_g = (g != k->nil && lean_fuse_closed_weaken(k) && lean_is_closed(k, arg)) ? k->nil : g;
            q = lean_memo_get(k, &k->graph.inferred, lean_key(arg_g, arg));
            pq = q ? lean_step(k, q) : NULL;
            if (!pq || pq->b != expected || !typing(pq, g, arg) || !lean_tick(k)) {
                q = 0;
                pq = NULL;
            }
        }
        if (!q) {
            q = check_arg(k, g, arg, expected);
            pq = q ? lean_step(k, q) : NULL;
            if (!pq || !typing(pq, g, arg) || pq->b != expected) {
                if (on_fail) on_fail(k, g, term, count);
                return 0;
            }
        }
        args[count++] = arg;
        call = term;
        inputs[count] = q;
        type = body_of(k, type);
    } while (n && tag(k, type) == L_PI);
    *n_io = n;
    LeanTerm out = fast_instantiate(k, type, args, count);
    if (!valid_term(k, out)) return 0;
    unsigned total = count + 1;
    LeanStep step = {LT_APP,0,g,call,out,{0}};
    if (total <= LEAN_PREMISES) {
        for (unsigned j = 0; j < total; ++j) step.premise[j] = inputs[j];
        return record_lcf(k, step);
    }
    LeanGraph *gr = &k->graph;
    size_t start = gr->input_count;
    if (start > UINT32_MAX - total) {
        lean_fail(k, LEAN_RESOURCE, "application inputs");
        return 0;
    }
    if (!lean_reserve(k, (void **)&gr->inputs, &gr->input_room, start + total, sizeof(*inputs)))
        return 0;
    for (unsigned j = 0; j < total; ++j) gr->inputs[start + j] = inputs[j];
    gr->input_count += total;
    step.why = LT_SPINE;
    step.premise[0] = (uint32_t)start;
    step.premise[1] = total;
    LeanProof id = record_lcf(k, step);
    if (!id) gr->input_count = start;
    return id;
}

LeanProof lean_refl(LeanKernel *k, LeanTerm g, LeanTerm a) {
    uint64_t key = lean_key(g, a);
    LeanProof known = tc_memo_get(&k->graph.head, key);
    if (known) return known;
    if (!valid_ctx(k, g) || !valid_term(k, a)) return 0;
    LeanProof p = record_lcf(k, (LeanStep){LE_REFL,0,g,a,a,{0}});
    if (p) lean_put(k, &k->graph.head, key, p);
    return p;
}

LeanProof lean_symm(LeanKernel *k, LeanProof p) {
    if (!p) return 0;
    const LeanStep *sp = lean_step(k, p);
    if (!sp || sp->why < LE_REFL) return 0;
    LeanStep eq = *sp;
    if (eq.a == eq.b) return p;
    if (eq.why == LE_SYMM) return eq.premise[0];
    return record_lcf(k, (LeanStep){LE_SYMM,0,eq.context,eq.b,eq.a,{p}});
}

LeanProof lean_trans(LeanKernel *k, LeanProof p, LeanProof q) {
    if (!p || !q) return 0;
    const LeanStep *sp = lean_step(k, p), *sq = lean_step(k, q);
    if (!sp || !sq) return 0;
    LeanStep x = *sp, y = *sq;
    if (x.why < LE_REFL || y.why < LE_REFL || x.b != y.a) return 0;
    LeanTerm ctx = x.context != k->nil ? x.context : y.context;
    if (!step_in_ctx(k, sp, ctx) || !step_in_ctx(k, sq, ctx)) return 0;
    if (x.a == x.b && y.context == ctx) return q;
    if (y.a == y.b && x.context == ctx) return p;
    if ((x.directions & LE_FORWARD) || (y.directions & LE_BACKWARD))
        return record_lcf(k, (LeanStep){LE_TRANS,0,ctx,x.a,y.b,{p,q}});
    LeanProof middle = lean_infer(k, ctx, x.b);
    const LeanStep *sm = middle ? lean_step(k, middle) : NULL;
    if (!typing(sm, ctx, x.b)) return 0;
    return record_lcf(k, (LeanStep){LE_TRANS,0,ctx,x.a,y.b,{p,q,middle}});
}
