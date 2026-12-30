/* A consumer for local proof steps. It never searches for a proof. Each
 * premise must already have been checked in this declaration and in the
 * precise context in which this use of it occurs. Conversion evidence is
 * consumed at typed endpoints, including conversion of a type to a Pi. */
#include "lean_operations.h"
#include "native/mam/cetta_mam_context_strengthen.h"
#include "native/mam/cetta_mam_place_support.h"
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

/* Every explicit local read names an index. The low 61 bits store a
 * shallow set. The high bit selects a list of blocks in the graph arena.
 * An observation can also force delayed definitions indirectly. Its
 * flag follows premises even when a binder removes the last index. */
#define READ_LIST (UINT64_C(1) << 63)
#define READ_OBSERVATION (UINT64_C(1) << 62)
enum { READ_WIDTH = 61 };
#define READ_KNOWN (UINT64_C(1) << READ_WIDTH)
#define READ_FLAGS (READ_LIST | READ_OBSERVATION | READ_KNOWN)

/* Store a deep set in nonempty blocks of 32 consecutive indices,
 * ordered by their first index. A list descriptor gives the offset in
 * the low word and the number of blocks above it. At most 2^27 blocks
 * fit in a 32-bit index space, leaving room for all three flags. A cursor holds
 * no pointer into the arena whose entries a later union may move. */
typedef struct {
    uint32_t base, bits, upper, at, end;
} ReadCursor;

static inline void advance_reads(const LeanReads *r, ReadCursor *c) {
    if (c->upper) {
        c->base = 32;
        c->bits = c->upper;
        c->upper = 0;
    } else if (c->at < c->end) {
        c->base = r->indices[c->at++];
        c->bits = r->indices[c->at++];
    } else {
        c->base = UINT32_MAX;
        c->bits = 0;
    }
}

static inline ReadCursor cursor(const LeanReads *r, uint64_t mask) {
    ReadCursor c = {0};
    uint64_t payload = mask & ~READ_FLAGS;
    if (mask & READ_LIST) {
        c.at = (uint32_t)payload;
        c.end = c.at + 2u * (uint32_t)(payload >> 32);
    } else {
        c.bits = (uint32_t)payload;
        c.upper = (uint32_t)(payload >> 32);
    }
    if (!c.bits) advance_reads(r, &c);
    return c;
}

/* An admitted index has a distinct context cell on its finite
 * ancestor chain. All live term identifiers lie below TC_HALF.
 * Discharge can only decrease an index, so UINT32_MAX means end. */
static uint32_t next_read(const LeanReads *r, ReadCursor *c) {
    if (!c->bits) return UINT32_MAX;
    uint32_t i = c->base + (uint32_t)__builtin_ctz(c->bits);
    c->bits &= c->bits - 1;
    if (!c->bits) advance_reads(r, c);
    return i;
}

/* Both the first offset and the exclusive end are 32-bit words. */
static bool reserve_read(LeanKernel *k, LeanReads *r) {
    if (r->used > UINT32_MAX - 2u)
        return lean_fail(k, LEAN_RESOURCE, "proof read support");
    return lean_reserve(k, (void **)&r->indices, &r->room, r->used+2, sizeof(*r->indices));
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
    if (s->premise[1] == UINT32_MAX) { *limit = 0; return NULL; }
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

/* An answer-only row has no replayable premises. Its last two words
 * hold the exact local support. UINT32_MAX is outside the proof ID
 * space and ensures an accidental evidence consumer rejects the row.
 * Symmetry retains its inverse so that two reversals still cancel. */
typedef struct {
    LeanProof inverse;
    uint32_t marker;
    uint64_t support;
} LeanFactInfo;
_Static_assert(sizeof(LeanFactInfo) == sizeof(((LeanStep *)0)->premise), "conclusion payload");

static inline uint64_t fact_support(const LeanStep *s) {
    LeanFactInfo info;
    memcpy(&info, s->premise, sizeof info);
    return info.support;
}

static inline uint64_t premise_support(const LeanGraph *g, LeanProof p) {
    return g->support_only ? fact_support(g->nodes+p-1) : g->reads.masks[p-1];
}

static inline uint64_t listed_reads(size_t start, size_t end) {
    return READ_LIST | ((uint64_t)((end - start) / 2) << 32) | start;
}

static inline bool append_reads(LeanKernel *k, LeanReads *r, uint32_t base, uint32_t bits) {
    if (!bits) return true;
    if (!reserve_read(k, r)) return false;
    r->indices[r->used++] = base;
    r->indices[r->used++] = bits;
    return true;
}

/* Discharge each premise along its own edge. A block can contribute
 * to its own position and the immediately preceding one. Keep that
 * predecessor pending until the next block supplies any carry. */
static uint64_t deep_reads(LeanKernel *k, const LeanStep *s,
                           const LeanProof *ids, unsigned limit) {
    LeanReads *r = &k->graph.reads;
    ReadCursor input[LEAN_SPINE+1];
    unsigned shift[LEAN_SPINE+1], n = 0;
    uint64_t flags = READ_KNOWN;
    for (unsigned j = 0; j < limit && ids[j]; ++j) {
        uint64_t child = premise_support(&k->graph, ids[j]);
        flags |= child & READ_OBSERVATION;
        if (!(child & ~READ_FLAGS)) continue;
        input[n] = cursor(r, child);
        shift[n++] = under_binders(s, j);
    }
    size_t start = r->used;
    CettaMamSupportBlock pending = {0};
    for (;;) {
        uint32_t base = UINT32_MAX;
        for (unsigned j = 0; j < n; ++j)
            if (input[j].base < base) base = input[j].base;
        if (base == UINT32_MAX) break;
        uint64_t pair = 0;
        for (unsigned j = 0; j < n; ++j) {
            if (input[j].base != base) continue;
            pair |= cetta_mam_support_discharge(input[j].bits, shift[j]);
            advance_reads(r, &input[j]);
        }
        CettaMamSupportBlock out[2];
        unsigned count = cetta_mam_support_join(&pending, base, pair, out);
        for (unsigned j = 0; j < count; ++j)
            if (!append_reads(k, r, out[j].base, out[j].bits)) return UINT64_MAX;
    }
    if (!append_reads(k, r, pending.base, pending.bits)) return UINT64_MAX;
    if (r->used == start) return flags;
    uint32_t last = r->indices[r->used - 2];
    if (last >= 64 || (((uint64_t)r->indices[r->used - 1] << last) & READ_FLAGS))
        return flags | listed_reads(start, r->used);
    uint64_t mask = 0;
    for (size_t j = start; j < r->used; j += 2)
        mask |= (uint64_t)r->indices[j+1] << r->indices[j];
    r->used = start;
    return flags | mask;
}

/* A local lookup is a leaf. Preserve even a read beyond the width
 * of the shallow bit set, leaving space for the exclusive end. */
static inline uint64_t one_read(LeanKernel *k, const LeanStep *s) {
    uint32_t i = index_of(k, first(k, s->a));
    if (i < READ_WIDTH) return READ_KNOWN | (UINT64_C(1) << i);
    LeanReads *r = &k->graph.reads;
    if (!reserve_read(k, r)) return UINT64_MAX;
    size_t start = r->used;
    r->indices[r->used++] = i & ~UINT32_C(31);
    r->indices[r->used++] = UINT32_C(1) << (i & 31);
    return READ_KNOWN | listed_reads(start, r->used);
}

/* Fold the same support as reads() while all the premises are live.
 * A binder lowers indices on its own edge only. The observation flag
 * survives every binder and every transport. */
static inline __attribute__((always_inline)) uint64_t combine_reads(LeanKernel *k, const LeanStep *s,
                                     const LeanProof *ids, unsigned limit) {
    if (s->why == LT_VAR || s->why == LE_LOOKUP) return one_read(k, s);
    if (s->why == LE_OBSERVE) return READ_KNOWN | READ_OBSERVATION;
    if (!limit || !ids[0]) return READ_KNOWN;
    const LeanStep *nodes = k->graph.nodes;
    uint64_t bits = fact_support(nodes + ids[0] - 1);
    for (unsigned j = 1; j < limit && ids[j]; ++j) {
        uint64_t child = fact_support(nodes + ids[j] - 1);
        if ((bits | child) & READ_LIST) return deep_reads(k, s, ids, limit);
        bits |= (child & READ_FLAGS) | ((child & ~READ_FLAGS) >> under_binders(s, j));
    }
    return bits;
}

static uint64_t reads(LeanKernel *k, LeanProof proof) {
    LeanReads *r = &k->graph.reads;
    if (!proof || proof > k->graph.size) return UINT64_MAX;
    if (k->graph.support_only) return fact_support(k->graph.nodes + proof - 1);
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
            mask = one_read(k, s);
            if (mask == UINT64_MAX) goto fail;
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

static inline LeanProof publish(LeanKernel *k, LeanStep step, uint8_t way) {
    LeanGraph *g = &k->graph;
    if (g->size >= (UINT32_C(1) << 31) - 1) {
        lean_fail(k, LEAN_RESOURCE, "proof index");
        return 0;
    }
    if (g->size == g->capacity &&
        !lean_reserve(k, (void **)&g->nodes, &g->capacity, g->size+1, sizeof(*g->nodes))) return 0;
    step.directions = way;
    g->nodes[g->size++] = step;
    ++k->proofs;
    return (LeanProof)g->size;
}

static inline LeanProof publish_fact(LeanKernel *k, LeanStep step, uint8_t way, uint64_t mask) {
    if (mask == UINT64_MAX) return 0;
    LeanFactInfo info = {step.why == LE_SYMM ? step.premise[0] : 0, UINT32_MAX, mask};
    memcpy(step.premise, &info, sizeof info);
    return publish(k, step, way);
}

static inline __attribute__((always_inline)) LeanProof record(LeanKernel *k, LeanStep step) {
    uint8_t way = directions(k, &step);
    if (!k->graph.support_only) return publish(k, step, way);
    const LeanProof *ids = step.premise;
    unsigned n = LEAN_PREMISES;
    if (step.why == LT_SPINE) {
        ids = lean_inputs(k, &step, &n);
        if (!ids) return 0;
    }
    return publish_fact(k, step, way, combine_reads(k, &step, ids, n));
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

LeanProof lean_reuse_conversion(LeanKernel *k, LeanTerm g, LeanTerm a, LeanTerm b) {
    return b ? in_context(k, g, a, b) : 0;
}

bool lean_remember_typing(LeanKernel *k, LeanTerm g, LeanTerm a, LeanProof p) {
    const LeanStep *step = lean_step(k, p);
    if (!step || !lean_memo_put(k, &k->graph.inferred, lean_key(g, a), p)) return false;
    return g == k->nil || (step->why == LT_WEAKEN && !k->graph.support_only) || step->why == LT_CONTEXT ||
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
    if (k->graph.support_only) return (LeanEvidence){0};
    return (LeanEvidence){k->terms, k->version, k->count, k->parameters, k->graph.nodes,
                           k->graph.size, root, k->graph.inputs, k->graph.input_count};
}

bool lean_replay(LeanKernel *k, const LeanEvidence *e, LeanTerm ctx, LeanTerm source, LeanTerm type) {
    if (!e || !e->nodes || !e->root || e->root > e->count || e->count >= UINT32_MAX ||
        k->terms != e->terms || k->version != e->version ||
        k->count != e->declarations || k->parameters != e->parameters ||
        k->graph.support_only || k->graph.replay || k->status) return false;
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

static inline __attribute__((always_inline)) LeanProof record_lcf(LeanKernel *k, LeanStep step) {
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
    TcLeadingItems pi_type = tc_leading_items(k->terms, a);
    if (!valid_ctx(k, g) || pi_type.label != k->tags[L_PI]) return 0;
    const LeanStep *p = lean_step(k, dom), *q = lean_step(k, body);
    if (!formation(k, p, g, pi_type.first) ||
        !formation(k, q, extend(k, g, pi_type.first), first(k, pi_type.second))) return 0;
    LeanTerm level = lean_product_level(k, first(k, p->b), first(k, q->b));
    LeanTerm b = level ? sort(k, level) : 0;
    return valid_term(k, b) ? record_lcf(k, (LeanStep){LT_PI,0,g,a,b,{dom,body}}) : 0;
}

LeanProof lean_mk_lam(LeanKernel *k, LeanTerm g, LeanTerm a, LeanProof dom, LeanProof body) {
    return lean_mk_lam_at(k, g, a, dom, body, 0);
}

LeanProof lean_mk_lam_at(LeanKernel *k, LeanTerm g, LeanTerm a, LeanProof dom, LeanProof body,
                         LeanTerm expected) {
    TcLeadingItems lambda = tc_leading_items(k->terms, a);
    if (!valid_ctx(k, g) || lambda.label != k->tags[L_LAM]) return 0;
    const LeanStep *p = lean_step(k, dom), *q = lean_step(k, body);
    if (!formation(k, p, g, lambda.first) ||
        !typing(q, extend(k, g, lambda.first), first(k, lambda.second))) return 0;
    /* A checked product can be lent by its caller. Match the entire
     * binder and its label, including the distinction between the
     * binding tag and an ordinary integer with the same value. */
    LeanTerm b = expected;
    if (expected) {
        TcLeadingItems product = tc_leading_items(k->terms, expected);
        if (product.label != k->tags[L_PI] || product.width != 3 || product.first != lambda.first) return 0;
        TcLeadingItems bind = tc_leading_items(k->terms, product.second);
        if (bind.width != 2 || bind.first != q->b || !valid_term(k, bind.label)) return 0;
        const TcNode *label = tc_node_fast(k->terms, bind.label);
        if (label->kind != TC_BINDING || label->value != TC_BINDER_LAMBDA) return 0;
    } else b = pi(k, lambda.first, q->b);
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

/* Both typing and congruence consume complete curried edges. No
 * address into the term store survives the call. */
static inline bool app_fields(LeanKernel *k, LeanTerm call, LeanTerm *fn, LeanTerm *arg) {
    TcLeadingItems fields = tc_leading_items(k->terms, call);
    if (fields.width != 3 || fields.label != k->tags[L_APP]) return false;
    *fn = fields.first;
    *arg = fields.second;
    return true;
}

#ifdef LEAN_AUDIT_LCF
/* Reconstruct one ordinary application rule per supplied argument,
 * starting at the common prefix. This audit never consumes the
 * grouped conclusion as a premise. */
static bool audit_spine_eq(LeanKernel *k, const LeanStep *goal, uint8_t way, LeanProof prefix,
                           const LeanComparedEdge *edges, unsigned n) {
    LeanTerm head = first(k, edges[n-1].left);
    LeanStep prior = prefix ? *lean_step(k, prefix) :
        (LeanStep){LE_REFL, LE_FORWARD|LE_BACKWARD, goal->context, head, head,{0}};
    if (!prefix && !lean_validate(k, &prior)) return false;
    while (n) {
        const LeanComparedEdge *edge = edges + --n;
        LeanTerm x = second(k, edge->left);
        LeanStep arg = edge->proof ? *lean_step(k, edge->proof) :
            (LeanStep){LE_REFL, LE_FORWARD|LE_BACKWARD, goal->context, x, x,{0}};
        if (!edge->proof && !lean_validate(k, &arg)) return false;
        LeanStep pair[2] = {prior, arg};
        LeanStep step = {LE_APP,0,goal->context,edge->left,edge->right,{1,2}};
        size_t saved = k->graph.size;
        k->graph.replay = pair;
        k->graph.size = 2;
        bool ok = lean_validate(k, &step);
        step.directions = directions(k, &step);
        k->graph.replay = NULL;
        k->graph.size = saved;
        if (!ok) return false;
        prior = step;
    }
    return prior.a == goal->a && prior.b == goal->b && prior.directions == way;
}
#endif

/* A sequence of LE_APP steps with no other consumer of the partial
 * applications. The caller lends a complete spine. Check that each
 * edge continues the preceding pair and that every proposed judgment
 * proves the exact pair of arguments. Only identical terms admit an
 * implicit reflexivity premise. */
LeanProof lean_mk_spine_eq(LeanKernel *k, LeanTerm g, LeanSpineScope scope, LeanProof prefix,
                           const LeanComparedEdge *edges, unsigned n) {
    const LeanPositiveHistory *h = k->graph.history;
    if (!n || n > LEAN_SPINE || !edges || !valid_ctx(k, g) || !k->graph.support_only ||
        k->status || k->graph.replay || !h || !h->active || k->checking_equations ||
        k->expanding || k->trace || scope.owner != k || scope.stamp != k->graph.stamp ||
        scope.collection != k->terms->collections || scope.parameters != k->parameters ||
        h->owner != k || h->terms != k->terms || h->collection != scope.collection ||
        h->version != k->version || h->policy != k->policy || h->parameters != k->parameters)
        return 0;
    LeanTerm a = edges[0].left, b = edges[0].right;
    LeanStep step = {LE_APP,0,g,a,b,{0}};
    LeanProof ids[LEAN_SPINE+1];
    unsigned used = 0;
    uint8_t way = LE_FORWARD | LE_BACKWARD;
    uint64_t support = READ_KNOWN;
    for (unsigned j = 0; j <= n; ++j) {
        LeanTerm x = a, y = b;
        LeanProof proof = prefix;
        if (j < n) {
            const LeanComparedEdge *e = edges + j;
            if (e->open || a != e->left || b != e->right ||
                !app_fields(k, a, &a, &x) || !app_fields(k, b, &b, &y) || !lean_tick(k)) return 0;
            proof = e->proof;
        }
        if (!proof) {
            if (x != y || !valid_term(k, x)) return 0;
            continue;
        }
        const LeanStep *premise = lean_step(k, proof);
        if (!conversion(premise, g, x, y)) return 0;
        way &= premise->directions;
        support |= fact_support(premise);
        ids[used++] = proof;
    }
#ifdef LEAN_AUDIT_LCF
    if (!audit_spine_eq(k, &step, way, prefix, edges, n)) {
        lean_fail(k, LEAN_FAULT, "application congruence audit mismatch");
        return 0;
    }
#endif
    if (support & READ_LIST) support = deep_reads(k, &step, ids, used);
    return publish_fact(k, step, way, support);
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

static inline LeanTerm fast_instantiate_candidate(LeanKernel *k, LeanTerm body,
                                                  const LeanTerm *args, unsigned count,
                                                  LeanTerm candidate) {
    if (!count) return body;
    const TcNode *node = tc_node_fast(k->terms, body);
    unsigned fl = node->binder_flags;
    if ((fl & (TC_INFO_KNOWN | TC_INFO_RANGE_HIGH)) == TC_INFO_KNOWN && !node->loose)
        return body;
    if ((fl & (TC_INFO_KNOWN | TC_INFO_EDIT_MASK)) == (TC_INFO_KNOWN | TC_INFO_EDIT_INDEX)) {
        /* An index has an exact loose bound of index + 1. Subtraction
         * in the low word also recovers UINT32_MAX from its high bit. */
        uint32_t ix = node->loose - 1u;
        if (ix < count) return args[count - 1u - ix];
    }
    return lean_term(k, candidate
        ? tc_binder_readback(k->binder, (TcBinderInstance){body, args, count}, candidate)
        : tc_binder_instantiate(k->binder, body, args, count));
}

static inline LeanTerm fast_instantiate(LeanKernel *k, LeanTerm body,
                                        const LeanTerm *args, unsigned count) {
    return fast_instantiate_candidate(k, body, args, count, 0);
}

/* Only the application rule can supply one of these. At entry to its
 * next argument it has checked every preceding premise at the exact
 * instantiated domain. All fields are values from that live frame. */
struct LeanFilling {
    LeanTerm context, type, raw, expected;
    unsigned count;
    uint64_t support;
    LeanTypingLookup lookup;
};

LeanTypingLookup lean_filling_lookup(const LeanFilling *filling) {
    return filling->lookup;
}

/* Check the unspecialized domain under all preceding binders. The
 * source type has already acquired its universe vector. Its syntactic
 * closedness lets the source telescope be weakened above any context.
 * The supplied arguments discharge the outer prefix. The binders
 * within the domain remain in the result. */
static bool domain_template(LeanKernel *k, LeanTerm root, unsigned count, unsigned depth,
                            LeanDomainFormation *formed) {
    LeanTerm current = root, ctx = k->nil;
    uint64_t support = READ_KNOWN;
    for (unsigned j = 0; j <= count + depth; ++j) {
        if (j == count) {
            if (tag(k, current) != L_PI) return false;
            current = domain(k, current);
        }
        bool last = j == count + depth;
        if (!last && tag(k, current) != L_PI) return false;
        LeanTerm raw = last ? current : domain(k, current);
        LeanProof id = lean_expose(k, lean_infer(k, ctx, raw), L_SORT);
        const LeanStep *pf = lean_step(k, id);
        if (!formation(k, pf, ctx, raw) || k->status) return false;
        uint64_t refs = fact_support(pf);
        if ((refs & READ_LIST) || (refs & ~READ_FLAGS) >> j) return false;
        support |= refs & READ_OBSERVATION;
        if (j > count) {
            unsigned inner = j - count;
            support |= (refs & ((UINT64_C(1) << inner) - 1)) << (depth - inner);
        }
        if (last) {
            *formed = (LeanDomainFormation){k->graph.stamp, root, id, count, depth, k->hidden, support};
            return true;
        }
        ctx = extend(k, ctx, raw);
        if (!ctx) return false;
        current = first(k, second(k, current));
    }
    return false;
}

#ifdef LEAN_AUDIT_LCF
/* Reconstruct the lifted subject or the specialized target by ordinary
 * inference in its own proof graph. When a conversion is supplied, use
 * the reconstructed formation as the third premise of LT_CONV. */
static bool audit_derived(LeanKernel *k, LeanTerm ctx, LeanStep p, const LeanStep *eq) {
    LeanGraph previous = k->graph;
    struct LeanEvaluation *evaluation = k->evaluation;
    uint64_t saved_rem = k->remaining, saved_work = k->work, proofs = k->proofs;
    unsigned saved_attempts = k->attempts;
    LeanVerdict saved_status = k->status;
    LeanLimit saved_limit = k->limit;
    const char *saved_reason = k->reason;
    bool hidden = k->hidden;
    LeanTerm observed = k->observed;
    k->graph = (LeanGraph){0};
    k->evaluation = NULL;
    k->remaining = UINT64_MAX;
    k->attempts = 0;
    k->status = LEAN_ACCEPT;
    k->limit = LEAN_NO_LIMIT;
    k->reason = NULL;
    LeanProof id = lean_infer(k, ctx, eq ? eq->b : p.a);
    if (eq) id = lean_expose(k, id, L_SORT);
    bool ok = false;
    if (!eq) ok = !k->status && lean_justify(k, id, ctx, p.a, p.b);
    else if (id && !k->status) {
        LeanStep premises[3] = {p, *eq, *lean_step(k, id)};
        k->graph.replay = premises;
        k->graph.size = 3;
        ok = lean_validate(k, &(LeanStep){LT_CONV,0,ctx,p.a,eq->b,{1,2,3}});
        k->graph.replay = NULL;
    }
    lean_end_evaluation(k);
    lean_graph_free(&k->graph);
    k->graph = previous;
    k->evaluation = evaluation;
    k->remaining = saved_rem;
    k->work = saved_work;
    k->proofs = proofs;
    k->attempts = saved_attempts;
    k->status = saved_status;
    k->limit = saved_limit;
    k->reason = saved_reason;
    k->hidden = hidden;
    k->observed = observed;
    return ok || lean_fail(k, LEAN_FAULT, eq ? "specialized domain replay mismatch" :
                                             "weakened typing replay mismatch");
}

static bool audit_derived_conv(LeanKernel *k, LeanTerm ctx, LeanTerm a, LeanTerm b, uint8_t way) {
    LeanGraph previous = k->graph;
    struct LeanEvaluation *evaluation = k->evaluation;
    uint64_t saved_rem = k->remaining, saved_work = k->work, proofs = k->proofs;
    unsigned saved_attempts = k->attempts;
    LeanVerdict saved_status = k->status;
    LeanLimit saved_limit = k->limit;
    const char *saved_reason = k->reason;
    bool hidden = k->hidden;
    LeanTerm observed = k->observed;
    k->graph = (LeanGraph){0};
    k->evaluation = NULL;
    k->remaining = UINT64_MAX;
    k->attempts = 0;
    k->status = LEAN_ACCEPT;
    k->limit = LEAN_NO_LIMIT;
    k->reason = NULL;
    LeanProof id = lean_compare(k, ctx, a, b);
    const LeanStep *sp = id ? lean_step(k, id) : NULL;
    bool ok = sp && !k->status && conversion(sp, ctx, a, b) &&
              ((sp->directions & way) == way || (way & ~(LE_FORWARD | LE_BACKWARD)) == 0);
    lean_end_evaluation(k);
    lean_graph_free(&k->graph);
    k->graph = previous;
    k->evaluation = evaluation;
    k->remaining = saved_rem;
    k->work = saved_work;
    k->proofs = proofs;
    k->attempts = saved_attempts;
    k->status = saved_status;
    k->limit = saved_limit;
    k->reason = saved_reason;
    k->hidden = hidden;
    k->observed = observed;
    return ok || lean_fail(k, LEAN_FAULT, "weakened conversion replay mismatch");
}
#endif

bool lean_can_strengthen(const LeanKernel *k) {
    const LeanPositiveHistory *h = k->graph.history;
    return k->graph.support_only && h && h->active && !h->forming_domain && !k->graph.replay &&
           !k->status && !k->expanding && !k->checking_equations && !k->trace &&
           h->owner == k && h->terms == k->terms && h->collection == k->terms->collections &&
           h->version == k->version && h->policy == k->policy && h->parameters == k->parameters;
}

static inline bool ensure_loose_indices(LeanKernel *k, LeanTerm t, uint32_t *range, uint32_t *slots) {
    if (tc_loose_indices(k->terms, t, range, slots)) return true;
    tc_locally_closed(k->terms, t);
    return tc_loose_indices(k->terms, t, range, slots);
}

uint32_t lean_unused_prefix_1(LeanKernel *k, LeanTerm a) {
    uint32_t r = 0, s = 0;
    if (!ensure_loose_indices(k, a, &r, &s) || !r) return 0;
    return cetta_mam_unused_binders_1(r, s, UINT32_MAX);
}

uint32_t lean_unused_prefix_2(LeanKernel *k, LeanTerm a, LeanTerm b) {
    uint32_t ra = 0, sa = 0, rb = 0, sb = 0;
    if (!ensure_loose_indices(k, a, &ra, &sa) || !ensure_loose_indices(k, b, &rb, &sb)) return 0;
    if (!ra && !rb) return 0;
    return cetta_mam_unused_binders_2(ra, sa, rb, sb, UINT32_MAX);
}

LeanTerm lean_ancestor_ctx(const LeanKernel *k, LeanTerm g, uint32_t d) {
    if (!d || d >= READ_WIDTH) return 0;
    LeanTerm ancestor = g;
    for (uint32_t j = 0; j < d; ++j) {
        LeanTerm next, type, value;
        if (!scope_node(k, ancestor, &next, &type, &value) || !valid_term(k, type) ||
            width(k, ancestor) != (value ? 4u : 3u) || (value && !valid_term(k, value)))
            return 0;
        ancestor = next;
    }
    return (ancestor && ancestor != k->nil && valid_ctx(k, ancestor)) ? ancestor : 0;
}

static LeanTerm unshift_sub(LeanKernel *k, LeanTerm t, uint32_t d, uint32_t cutoff,
                            TcTermMemo *local_memo, unsigned depth) {
    if (!t || depth > 512) return 0;
    uint32_t r = 0, s = 0;
    if (ensure_loose_indices(k, t, &r, &s) && r <= cutoff) return t;
    if (cutoff == 0) {
        if (k->graph.unshifted.used) {
            LeanTerm hit = tc_memo_get(&k->graph.unshifted, lean_key(t, d));
            if (hit) return hit;
        }
    } else {
        if (local_memo->used) {
            LeanTerm hit = tc_memo_get(local_memo, lean_key(t, cutoff));
            if (hit) return hit;
        }
    }
    if (!lean_tick(k)) return 0;
    LeanTag op = tag(k, t);
    LeanTerm out = 0;
    switch (op) {
    case L_VAR: {
        uint32_t ix = index_of(k, first(k, t));
        if (ix < cutoff) out = t;
        else if (ix < cutoff + d) return 0;
        else out = var(k, ix - d);
        break;
    }
    case L_SORT: case L_CONST: case L_NAT: case L_STRING: case L_BYTES:
        out = t;
        break;
    case L_APP: {
        LeanTerm f = first(k, t), x = second(k, t);
        LeanTerm uf = unshift_sub(k, f, d, cutoff, local_memo, depth + 1);
        if (!uf) return 0;
        LeanTerm ux = unshift_sub(k, x, d, cutoff, local_memo, depth + 1);
        if (!ux) return 0;
        out = (uf == f && ux == x) ? t : app(k, uf, ux);
        break;
    }
    case L_PI: case L_LAM: {
        LeanTerm dom = first(k, t), body = body_of(k, t);
        LeanTerm ud = unshift_sub(k, dom, d, cutoff, local_memo, depth + 1);
        if (!ud) return 0;
        LeanTerm ub = unshift_sub(k, body, d, cutoff + 1, local_memo, depth + 1);
        if (!ub) return 0;
        out = (ud == dom && ub == body) ? t : (op == L_PI ? pi(k, ud, ub) : lam(k, ud, ub));
        break;
    }
    case L_LET: {
        LeanTerm dom = first(k, t), val = second(k, t), body = body_of(k, t);
        LeanTerm ud = unshift_sub(k, dom, d, cutoff, local_memo, depth + 1);
        if (!ud) return 0;
        LeanTerm uv = unshift_sub(k, val, d, cutoff, local_memo, depth + 1);
        if (!uv) return 0;
        LeanTerm ub = unshift_sub(k, body, d, cutoff + 1, local_memo, depth + 1);
        if (!ub) return 0;
        if (ud == dom && uv == val && ub == body) out = t;
        else {
            LeanTerm b = bind_term(k, ub);
            out = b ? LEAN_NODE(k, L_LET, ud, uv, b) : 0;
        }
        break;
    }
    case L_PROJ: {
        LeanTerm obj = third(k, t);
        LeanTerm uo = unshift_sub(k, obj, d, cutoff, local_memo, depth + 1);
        if (!uo) return 0;
        out = (uo == obj) ? t : projection(k, first(k, t), index_of(k, second(k, t)), uo);
        break;
    }
    default:
        return 0;
    }
    if (!out || k->status) return 0;
    if (cutoff == 0) tc_memo_put(&k->graph.unshifted, lean_key(t, d), out);
    else tc_memo_put(local_memo, lean_key(t, cutoff), out);
    return out;
}

/* Pure read-only O(1) candidate lookup for an already-existing unshifted
 * representative. Sets *verified = true when the relation lift(out, d) == t
 * is already guaranteed without calling lift(); sets *verified = false when
 * out comes from the direct-mapped shift_origin hint and must be verified
 * via lift(out, d) == t ONLY on an actual cache hit. */
LeanTerm lean_unshift_hint(LeanKernel *k, LeanTerm t, uint32_t d, bool *verified) {
    *verified = true;
    if (!t || !d) return t;
    if (lean_is_closed(k, t)) return t;
    if (tag(k, t) == L_VAR) {
        uint32_t ix = index_of(k, first(k, t));
        return ix >= d ? var(k, ix - d) : 0;
    }
    if (k->graph.unshifted.used) {
        LeanTerm hit = tc_memo_get(&k->graph.unshifted, lean_key(t, d));
        if (hit) return hit;
    }
    uint32_t od = 0;
    LeanTerm orig = tc_binder_shift_origin(k->binder, k->terms, t, &od);
    if (orig && od == d) {
        *verified = false;
        return orig;
    }
    return 0;
}

LeanTerm lean_unshift(LeanKernel *k, LeanTerm t, uint32_t d) {
    bool verified = false;
    LeanTerm fast = lean_unshift_hint(k, t, d, &verified);
    if (fast) {
        if (verified) return fast;
        if (lift(k, fast, d) == t) {
            tc_memo_put(&k->graph.unshifted, lean_key(t, d), fast);
            return fast;
        }
    }
    if (!t || !d || tag(k, t) == L_VAR) return 0;
    TcTermMemo local_memo = {0};
    LeanTerm out = unshift_sub(k, t, d, 0, &local_memo, 0);
    free(local_memo.slots);
#ifdef LEAN_AUDIT_LCF
    if (out && !k->status && lift(k, out, d) != t) {
        lean_fail(k, LEAN_FAULT, "unshift round-trip mismatch");
        return 0;
    }
#endif
    return out;
}

static uint64_t shift_support_up(LeanKernel *k, uint64_t refs, uint32_t d) {
    uint64_t flags = refs & (READ_KNOWN | READ_OBSERVATION);
    if (!(refs & ~READ_FLAGS)) return flags;
    if (!(refs & READ_LIST) && d < READ_WIDTH) {
        uint64_t slots = refs & ~READ_FLAGS;
        if (!(slots >> (READ_WIDTH - d))) return flags | (slots << d);
    }
    LeanReads *r = &k->graph.reads;
    ReadCursor c = cursor(r, refs);
    size_t start = r->used;
    CettaMamSupportBlock pending = {0}, out[2];
    while (c.bits) {
        unsigned n = cetta_mam_support_shift_up(&pending, c.base, c.bits, d, out);
        if (n == UINT32_MAX) { r->used = start; return UINT64_MAX; }
        for (unsigned j = 0; j < n; ++j)
            if (!append_reads(k, r, out[j].base, out[j].bits)) { r->used = start; return UINT64_MAX; }
        advance_reads(r, &c);
    }
    if (pending.bits && !append_reads(k, r, pending.base, pending.bits)) { r->used = start; return UINT64_MAX; }
    if (r->used == start) return flags;
    return flags | listed_reads(start, r->used);
}

static uint64_t full_ctx_support(LeanKernel *k, LeanTerm g) {
    uint32_t depth = 0;
    for (LeanTerm c = g; tag(k, c) == L_SCOPE; c = first(k, c)) ++depth;
    if (!depth) return READ_KNOWN | READ_OBSERVATION;
    if (depth <= READ_WIDTH) {
        uint64_t bits = (UINT64_C(1) << depth) - 1u;
        return READ_KNOWN | READ_OBSERVATION | bits;
    }
    LeanReads *r = &k->graph.reads;
    size_t start = r->used;
    for (uint32_t base = 0; base < depth; base += 32u) {
        uint32_t rem = depth - base;
        uint32_t bits = rem >= 32u ? UINT32_MAX : ((UINT32_C(1) << rem) - 1u);
        if (!append_reads(k, r, base, bits)) { r->used = start; return UINT64_MAX; }
    }
    return READ_KNOWN | READ_OBSERVATION | listed_reads(start, r->used);
}

LeanProof lean_weaken_typing_n(LeanKernel *k, LeanTerm g, LeanTerm a, LeanProof p0, uint32_t d) {
    const LeanStep *p = lean_step(k, p0);
    if (!p || p->why > LT_LITERAL || !d || !lean_tick(k)) return 0;
    uint64_t sup = shift_support_up(k, fact_support(p), d);
    if (sup == UINT64_MAX) return 0;
    LeanTerm b = lift(k, p->b, d);
    if (!valid_term(k, b) || k->status) return 0;
    LeanStep step = {LT_WEAKEN, 0, g, a, b, {0}};
#ifdef LEAN_AUDIT_LCF
    if (!audit_derived(k, g, step, NULL)) return 0;
#endif
    return publish_fact(k, step, 0, sup);
}

LeanProof lean_weaken_conv_n(LeanKernel *k, LeanTerm g, LeanTerm a, LeanTerm b, LeanProof eq0, uint32_t d) {
    const LeanStep *p = lean_step(k, eq0);
    if (!p || p->why < LE_REFL || !d || !lean_tick(k)) return 0;
    uint64_t sup = shift_support_up(k, fact_support(p), d);
    if (sup == UINT64_MAX) return 0;
    LeanStep step = {LE_WEAKEN, 0, g, a, b, {0}};
#ifdef LEAN_AUDIT_LCF
    if (!audit_derived_conv(k, g, a, b, p->directions)) return 0;
#endif
    return publish_fact(k, step, p->directions, sup);
}

LeanProof lean_mk_spine_prop_irrel(LeanKernel *k, LeanTerm g, LeanTerm lx, LeanTerm rx,
                                   LeanTerm prefix_term, LeanProof prefix_proof,
                                   const LeanComparedEdge *edges, unsigned count) {
    if (!valid_ctx(k, g) || !valid_term(k, lx) || !valid_term(k, rx) ||
        !lean_can_strengthen(k) || !lean_tick(k))
        return 0;
    uint32_t ra = 0, sa = 0, rb = 0, sb = 0, rp = 0, sp = 0;
    bool shallow = ensure_loose_indices(k, lx, &ra, &sa) &&
                   ensure_loose_indices(k, rx, &rb, &sb) &&
                   (!prefix_term || ensure_loose_indices(k, prefix_term, &rp, &sp));
    uint32_t mr = ra > rb ? ra : rb;
    if (rp > mr) mr = rp;
    if (mr >= READ_WIDTH) shallow = false;
    uint64_t sup = 0;
    if (shallow) {
        sup = READ_KNOWN | READ_OBSERVATION | (mr ? ((UINT64_C(1) << mr) - 1u) : 0);
        if (prefix_proof) {
            const LeanStep *pp = lean_step(k, prefix_proof);
            if (!pp) return 0;
            uint64_t ps = fact_support(pp);
            if (ps & READ_LIST) shallow = false;
            else sup |= ps & ~READ_FLAGS;
        }
        for (unsigned i = 0; shallow && i < count; ++i) {
            if (!edges[i].proof) continue;
            const LeanStep *ep = lean_step(k, edges[i].proof);
            if (!ep) return 0;
            uint64_t es = fact_support(ep);
            if (es & READ_LIST) shallow = false;
            else sup |= es & ~READ_FLAGS;
        }
    }
    if (!shallow) {
        sup = full_ctx_support(k, g);
        if (sup == UINT64_MAX) return 0;
    }
    LeanStep step = {LE_IRREL, 0, g, lx, rx, {0}};
#ifdef LEAN_AUDIT_LCF
    if (!audit_derived_conv(k, g, lx, rx, LE_FORWARD | LE_BACKWARD)) return 0;
#endif
    return publish_fact(k, step, LE_FORWARD | LE_BACKWARD, sup);
}

LeanProof lean_mk_place_irrel(LeanKernel *k, LeanTerm g, LeanTerm a, LeanTerm b) {
    if (!valid_ctx(k, g) || !valid_term(k, a) || !valid_term(k, b) ||
        !k->verdict_only || !k->graph.support_only || !lean_tick(k))
        return 0;
    uint64_t sup = (g == k->nil) ? (READ_KNOWN | READ_OBSERVATION) : full_ctx_support(k, g);
    if (sup == UINT64_MAX) return 0;
    return publish_fact(k, (LeanStep){LE_IRREL, 0, g, a, b, {0}}, LE_FORWARD | LE_BACKWARD, sup);
}

/* TypedDefEq.weakN, with the original context as the exact suffix.
 * The inverse lift cache supplies a candidate only. Match the forward
 * image of the subject and compute the image of the type at the same
 * cutoff. Every old local read moves by the full prefix length. */
static LeanProof lifted_typing(LeanKernel *k, LeanTerm g, LeanTerm a) {
    const LeanPositiveHistory *h = k->graph.history;
    if (!k->graph.support_only || !h || !h->active || h->forming_domain || k->graph.replay ||
        k->status || k->expanding || k->checking_equations || k->trace || k->attempts ||
        h->owner != k || h->terms != k->terms || h->collection != k->terms->collections ||
        h->version != k->version || h->policy != k->policy || h->parameters != k->parameters)
        return 0;
    uint32_t d;
    LeanTerm source = tc_binder_shift_origin(k->binder, k->terms, a, &d);
    if (!source || !d || d >= READ_WIDTH) return 0;
    LeanTerm ancestor = g;
    for (uint32_t j = 0; j < d; ++j) {
        LeanTerm next, type, value;
        if (!scope_node(k, ancestor, &next, &type, &value) || !valid_term(k, type) ||
            width(k, ancestor) != (value ? 4u : 3u) || (value && !valid_term(k, value))) return 0;
        ancestor = next;
    }
    if (ancestor == k->nil || !valid_ctx(k, ancestor)) return 0;
    LeanProof prior = lean_memo_get(k, &k->graph.inferred, lean_key(ancestor, source));
    if (!prior) {
        prior = in_context(k, ancestor, source, 0);
        if (prior && !lean_remember_typing(k, ancestor, source, prior)) return 0;
    }
    const LeanStep *p = lean_step(k, prior);
    if (!p || p->why > LT_LITERAL || p->context != ancestor || p->a != source) return 0;
    uint64_t refs = fact_support(p), slots = refs & ~READ_FLAGS;
    if ((refs & READ_FLAGS) != READ_KNOWN || (slots >> (READ_WIDTH-d)) || !lean_tick(k)) return 0;
    if (tc_binder_shift(k->binder, source, d) != a) return 0;
    LeanTerm b = lift(k, p->b, d);
    if (!valid_term(k, b) || k->status) return 0;
    LeanStep step = {LT_WEAKEN,0,g,a,b,{0}};
#ifdef LEAN_AUDIT_LCF
    if (!audit_derived(k, g, step, NULL)) return 0;
#endif
    return publish_fact(k, step, 0, READ_KNOWN | (slots << d));
}

LeanProof lean_reuse_typing(LeanKernel *k, LeanTerm g, LeanTerm a) {
    LeanProof p = in_context(k, g, a, 0);
    if (!p) p = lifted_typing(k, g, a);
    return p;
}

/* GeneralFilling.substitute with an unconsumed local prefix. Every
 * argument is typed in the caller's context at its own specialized
 * domain. Compare the instantiated residual products, including all
 * local domains, before using that formation in a conversion. */
LeanProof lean_filled_cast(LeanKernel *k, LeanTerm g, LeanProof p, LeanProof eq,
                           const LeanFilling *filling, unsigned depth) {
    LeanPositiveHistory *h = k->graph.history;
    if (!k->graph.support_only || !h || !h->active || h->forming_domain || k->graph.replay ||
        k->status || k->expanding || k->checking_equations || k->trace || k->attempts ||
        h->owner != k || h->terms != k->terms || h->collection != k->terms->collections ||
        h->version != k->version || h->policy != k->policy || h->parameters != k->parameters ||
        !filling || depth > LEAN_SPINE || !filling->count || filling->count >= LEAN_SPINE ||
        !valid_ctx(k, g) || !valid_ctx(k, filling->context))
        return 0;
    unsigned n = filling->count;
    const LeanStep *sub = lean_step(k, p), *change = lean_step(k, eq);
    LeanTerm ctx = filling->context;
    if (!lean_is_closed(k, filling->type) ||
        !sub || !typing(sub, g, sub->a) || !change || !conversion(change, g, sub->b, change->b) ||
        (sub->context != k->nil ? sub->context : change->context) != g) return 0;
    LeanTerm term = sub->a, target = change->b, root = filling->type;
    uint64_t support = fact_support(sub) | fact_support(change);
    uint64_t prefix = filling->support;
    if ((support | prefix) & READ_LIST) return 0;
    if (lean_is_closed(k, target) || lean_memo_get(k, &k->graph.inferred, lean_key(g, target)))
        return 0;
    if ((prefix & ~READ_FLAGS) >> (READ_WIDTH - depth)) return 0;
    LeanTerm actual = filling->expected, current = filling->raw;
    for (unsigned j = 0; j < depth; ++j) {
        if (tag(k, actual) != L_PI || tag(k, current) != L_PI) return 0;
        ctx = extend(k, ctx, domain(k, actual));
        if (!ctx) return 0;
        actual = first(k, second(k, actual));
        current = first(k, second(k, current));
    }
    if (ctx != g || actual != target || k->status) return 0;
    unsigned slot = (root ^ (n * 0x85ebca6bu) ^ (depth * 0x27d4eb2du)) & (LEAN_DOMAIN_SLOTS-1);
    LeanDomainFormation *row = h->formed + slot;
    if (row->stamp != k->graph.stamp || row->type != root || row->count != n ||
        row->depth != depth || (row->hidden && !k->hidden)) {
        /* Form the source independently of this substitution rule. */
        h->forming_domain = true;
        bool ok = domain_template(k, root, n, depth, row);
        h->forming_domain = false;
        if (!ok) return 0;
    }
    const LeanStep *raw = lean_step(k, row->source);
    if (!raw || raw->a != current || tag(k, raw->b) != L_SORT || !lean_tick(k)) return 0;
    /* Each supplied argument retains its own context. Its reads
     * cross all the binders left open inside this domain. */
    support |= row->support | (prefix & READ_OBSERVATION) | ((prefix & ~READ_FLAGS) << depth);
#ifdef LEAN_AUDIT_LCF
    if (!audit_derived(k, g, *lean_step(k, p), lean_step(k, eq))) return 0;
#endif
    return publish_fact(k, (LeanStep){LT_CONV,0,g,term,target,{0}}, 0, support);
}

static inline LeanProof record_group(LeanKernel *k, LeanTerm g, LeanTerm call, LeanTerm out,
                                     const LeanProof *inputs, unsigned count, uint64_t support) {
    if (!valid_term(k, out)) return 0;
    unsigned total = count + 1;
    LeanStep step = {LT_APP,0,g,call,out,{0}};
    if (k->graph.support_only) {
        if (!lean_tick(k)) return 0;
        if (total > LEAN_PREMISES) step.why = LT_SPINE;
#ifdef LEAN_AUDIT_LCF
        uint64_t saved_rem = k->remaining, saved_work = k->work;
        k->remaining = UINT64_MAX;
        bool ok = application(k, &step, inputs, count);
        k->remaining = saved_rem;
        k->work = saved_work;
        if (!ok) {
            lean_fail(k, LEAN_FAULT, "application LCF audit mismatch");
            return 0;
        }
#endif
        if (support & READ_LIST) support = deep_reads(k, &step, inputs, total);
        return publish_fact(k, step, 0, support);
    }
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

/* Capture the original application edges exactly once. The spine
 * holds term IDs, so no pointer into the node or proof arrays survives
 * a recursive check. A product exposed only by a substitution starts
 * another group and must have a checked function premise of its own. */
LeanProof lean_build_application(LeanKernel *k, LeanTerm g, LeanTerm a, unsigned limit,
                                 LeanProof (*check_arg)(LeanKernel *, LeanTerm, LeanTerm, LeanTerm),
                                 void (*on_fail)(LeanKernel *, LeanTerm, LeanTerm, unsigned)) {
    if (!check_arg || !limit || limit > LEAN_SPINE || !valid_ctx(k, g)) return 0;
    LeanTerm calls[LEAN_SPINE], values[LEAN_SPINE], head = a;
    unsigned at = LEAN_SPINE;
    LeanProof p = 0;
    TcLeadingItems edge = tc_binary_items(k->terms, head);
    for (;;) {
        if (edge.width != 3 || edge.label != k->tags[L_APP]) return 0;
        calls[--at] = head;
        values[at] = edge.second;
        head = edge.first;
        if (at == LEAN_SPINE - limit) break;
        edge = tc_binary_items(k->terms, head);
        if (edge.label != k->tags[L_APP] || (g != k->nil && lean_is_closed(k, head))) break;
        p = lean_memo_get(k, &k->graph.inferred, lean_key(g, head));
        if (p) break;
    }
    if (p) {
        if (!lean_tick(k)) return 0;
    } else p = lean_infer(k, g, head);
    while (p && at < LEAN_SPINE) {
        LeanProof inputs[LEAN_SPINE + 1];
        inputs[0] = lean_expose(k, p, L_PI);
        const LeanStep *pf = lean_step(k, inputs[0]);
        if (!typing(pf, g, head)) return 0;
        TcLeadingItems binder = tc_binary_items(k->terms, pf->b);
        if (binder.label != k->tags[L_PI]) return 0;
        /* Every argument is checked at the function's context. Fold
         * shallow support while the corresponding conclusion is live. */
        bool summaries = k->graph.support_only;
        uint64_t support = summaries ? fact_support(pf) : 0;
        LeanTerm root = pf->b, type = root;
        const LeanTerm *args = values + at;
        unsigned count = 0;
        do {
            LeanTerm arg = values[at], term = calls[at];
            LeanTerm raw = binder.first;
            LeanTerm expected = fast_instantiate(k, raw, args, count);
            if (!expected) return 0;
            LeanProof q = 0;
            const LeanStep *pq = NULL;
            LeanTypingLookup lookup = {0};
            if (__builtin_expect(check_arg == lean_check, 1)) {
                lookup = lean_lookup_typing(k, g, arg);
                q = lookup.answer;
                pq = q ? lean_step(k, q) : NULL;
                if (!pq || pq->b != expected || !typing(pq, g, arg) || !lean_tick(k)) {
                    q = 0;
                    pq = NULL;
                }
            }
            if (!q) {
                if (summaries && check_arg == lean_check) {
                    LeanFilling f = {g, root, raw, expected, count, support, lookup};
                    q = lean_check_domain(k, g, arg, expected, &f, 0);
                } else q = check_arg(k, g, arg, expected);
                pq = q ? lean_step(k, q) : NULL;
                if (!pq || !typing(pq, g, arg) || pq->b != expected) {
                    if (on_fail) on_fail(k, g, term, count);
                    return 0;
                }
            }
            if (summaries) support |= fact_support(pq);
            head = term;
            inputs[++count] = q;
            type = first(k, binder.second);
            if (++at == LEAN_SPINE) break;
            binder = tc_binary_items(k->terms, type);
        } while (binder.label == k->tags[L_PI]);
        LeanTerm out = fast_instantiate(k, type, args, count);
        p = record_group(k, g, head, out, inputs, count, support);
        if (at < LEAN_SPINE && p && !lean_remember_typing(k, g, head, p)) return 0;
    }
    return p;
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
