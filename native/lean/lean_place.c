/* Place-based bidirectional Lean 4 type checker over CeTTa's shared
 * TcTerms, TcBinderPlace, and MAM context-strengthening algebra.
 *
 * Used strictly in verdict-only mode (no proof-step export, no receipts,
 * no explanations, no trace, no LCF audit). Keeps local contexts on a
 * flat De Bruijn frame stack with content-addressed scope IDs and
 * canonical unused-binder strengthening (cetta_mam_unused_binders_1), so
 * identical or sibling scopes share subterm typings in O(1) across
 * match/dite/casesOn arms and between d->type and d->value. Compares
 * expected and synthesized types as delayed TcBinderPlace closures via
 * tc_binder_places_agree, delegating genuine conversions to lean_compare
 * and lean_whnf. Any failure with k->status == LEAN_ACCEPT falls back to
 * the full LCF checker for exact diagnosis. */
#include "lean_operations.h"
#include "native/mam/cetta_mam_context_strengthen.h"
#include <stdlib.h>
#include <string.h>

enum {
    PLACE_L1_SLOTS = 8192u,
    PLACE_L1_MASK = PLACE_L1_SLOTS - 1u,
    PLACE_SCOPE_SLOTS = 8192u,
    PLACE_SCOPE_MASK = PLACE_SCOPE_SLOTS - 1u,
    PLACE_SEEN_SLOTS = 4096u,
    PLACE_SEEN_MASK = PLACE_SEEN_SLOTS - 1u,
    /* Sentinel in env_l1 (never spilled to env_ov or place_closed) for an open
     * term that has already passed full place_check once without storing a
     * materialized type yet. Term ID 1 is tags[L_VAR], never a Lean type. */
    PLACE_SEEN_MARK = 1u
};

typedef struct {
    LeanTerm term;
    uint32_t stamp; /* (seen_gen << 1) | (hidden ? 1u : 0u) */
} LeanSeenClosedEntry;

typedef struct {
    LeanTerm dom;
    LeanTerm val;
    LeanTerm scope;
    uint32_t id;
} LeanPlaceFrame;

typedef struct {
    uint32_t anc;
    uint32_t drop;
    LeanTerm term;
    uint32_t gen;
    LeanTerm val;
} LeanPlaceL1Entry;

typedef struct {
    uint32_t parent;
    LeanTerm dom;
    LeanTerm val;
    uint32_t id;
    uint32_t gen;
} LeanScopeEntry;

typedef struct LeanPlaceCtx LeanPlaceCtx;

struct LeanPlaceState {
    uint32_t gen;
    uint32_t next_scope_id;
    uint32_t seen_gen;
    uint64_t last_graph_stamp;
    uint64_t last_collection;
    LeanPlaceCtx *active;
    uint32_t active_depth;
    LeanSeenClosedEntry seen_closed[PLACE_SEEN_SLOTS];
    LeanPlaceL1Entry env_l1[PLACE_L1_SLOTS];
    LeanScopeEntry scope_l1[PLACE_SCOPE_SLOTS];
    TcTripleMemo env_ov;
    TcTripleMemo scope_ov;
};

struct LeanPlaceCtx {
    LeanKernel *k;
    struct LeanPlaceState *st;
    LeanPlaceFrame local_frames[64];
    LeanPlaceFrame *frames;
    uint32_t cap;
    uint32_t gen;
};

static inline __attribute__((always_inline)) uint32_t
place_l1_slot(uint32_t anc, uint32_t drop, LeanTerm term) {
    uint64_t h = ((uint64_t)anc * UINT64_C(0x9e3779b97f4a7c15)) ^
                 ((uint64_t)drop * UINT64_C(0xbf58476d1ce4e5b9)) ^
                 ((uint64_t)term * UINT64_C(0x94d049bb133111eb));
    return (uint32_t)((h ^ (h >> 32)) & PLACE_L1_MASK);
}

static inline __attribute__((always_inline)) uint32_t
place_scope_slot(uint32_t parent, LeanTerm dom, LeanTerm val) {
    uint64_t h = ((uint64_t)parent * UINT64_C(0x9e3779b97f4a7c15)) ^
                 ((uint64_t)dom * UINT64_C(0xbf58476d1ce4e5b9)) ^
                 ((uint64_t)val * UINT64_C(0x94d049bb133111eb));
    return (uint32_t)((h ^ (h >> 32)) & PLACE_SCOPE_MASK);
}

static void clear_triple_ov(TcTripleMemo *m) {
    if (!m->used) return;
    if (m->capacity > 4096u) {
        free(m->slots);
        *m = (TcTripleMemo){0};
    } else {
        memset(m->slots, 0, m->capacity * sizeof(*m->slots));
        m->used = 0;
    }
}

void lean_place_free(LeanKernel *k) {
    if (!k || !k->place_state) return;
    free(k->place_state->env_ov.slots);
    free(k->place_state->scope_ov.slots);
    free(k->place_state);
    k->place_state = NULL;
}

static inline TcBinderPlace place_term(LeanTerm t) {
    return (TcBinderPlace){t, NULL, 0, 0, 0};
}

static inline __attribute__((always_inline)) TcBinderPlace
place_norm(const LeanKernel *k, TcBinderPlace p) {
    for (;;) {
        const TcNode *n = tc_node_fast(k->terms, p.body);
        unsigned fl = n->binder_flags;
        if ((fl & (TC_INFO_KNOWN | TC_INFO_RANGE_HIGH)) == TC_INFO_KNOWN &&
            n->loose <= p.cut) {
            p.arguments = NULL;
            p.count = 0u;
            p.cut = 0u;
            p.lift = 0u;
            return p;
        }
        if (p.count && !p.cut &&
            ((fl & (TC_INFO_KNOWN | TC_INFO_EDIT_MASK)) == (TC_INFO_KNOWN | TC_INFO_EDIT_INDEX) ||
             tag(k, p.body) == L_VAR)) {
            uint32_t ix = (fl & TC_INFO_KNOWN) ? (n->loose - 1u) : index_of(k, first(k, p.body));
            if (ix < p.count) {
                p = (TcBinderPlace){p.arguments[p.count - 1u - ix], NULL, 0u, 0u, p.lift};
                continue;
            }
        }
        return p;
    }
}

/* Inline exact equivalent of tc_loose_indices + cetta_mam_unused_binders_1. */
static inline __attribute__((always_inline)) uint32_t
place_unused_binders(const LeanKernel *k, LeanTerm t, uint32_t max_depth) {
    if (!max_depth || !t || t >= tc_total_nodes(k->terms)) return 0u;
    const TcNode *node = tc_node_fast(k->terms, t);
    unsigned fl = node->binder_flags;
    if (!node->ground || !(fl & TC_INFO_KNOWN) ||
        (fl & (TC_INFO_RANGE_HIGH | TC_INFO_HAS_BUILDER)))
        return 0u;
    uint32_t range = node->loose;
    if (!range) return max_depth;
    uint32_t slots = (fl & TC_INFO_EDIT_MASK) ? node->hash : UINT32_MAX;
    return cetta_mam_unused_binders_1(range, slots, max_depth);
}

static inline __attribute__((always_inline)) void
place_open_key(const LeanPlaceCtx *pc, uint32_t depth, LeanTerm t,
               uint32_t *anc_out, uint32_t *drop_out) {
    uint32_t drop = place_unused_binders(pc->k, t, depth);
    *drop_out = drop;
    *anc_out = (depth > drop) ? pc->frames[depth - drop - 1u].id : 0u;
}

static bool place_push(LeanPlaceCtx *pc, uint32_t depth, LeanTerm dom, LeanTerm val) {
    if (depth == pc->cap) {
        uint32_t ncap = pc->cap * 2u;
        if (ncap < pc->cap || SIZE_MAX / ncap < sizeof(*pc->frames))
            return lean_fail(pc->k, LEAN_RESOURCE, "place context");
        LeanPlaceFrame *nf = pc->frames == pc->local_frames
            ? malloc((size_t)ncap * sizeof(*nf))
            : realloc(pc->frames, (size_t)ncap * sizeof(*nf));
        if (!nf) return lean_fail(pc->k, LEAN_RESOURCE, "place context");
        if (pc->frames == pc->local_frames)
            memcpy(nf, pc->local_frames, (size_t)depth * sizeof(*nf));
        pc->frames = nf;
        pc->cap = ncap;
    }
    uint32_t parent = depth ? pc->frames[depth - 1u].id : 0u;
    struct LeanPlaceState *st = pc->st;
    uint32_t slot = place_scope_slot(parent, dom, val);
    LeanScopeEntry *se = &st->scope_l1[slot];
    uint32_t id = 0u;
    if (se->gen == pc->gen && se->parent == parent && se->dom == dom && se->val == val) {
        id = se->id;
    } else if (se->gen == pc->gen && st->scope_ov.used &&
               (id = tc_triple_get(&st->scope_ov, parent, dom, val)) != 0u) {
        /* Lossless overflow hit for large lambda graphs (> 8192 scopes). */
    } else {
        id = ++st->next_scope_id;
        if (!id) {
            clear_triple_ov(&st->env_ov);
            clear_triple_ov(&st->scope_ov);
            if (!++st->gen) {
                memset(st->env_l1, 0, sizeof(st->env_l1));
                memset(st->scope_l1, 0, sizeof(st->scope_l1));
                ++st->gen;
            }
            pc->gen = st->gen;
            id = ++st->next_scope_id;
            for (uint32_t j = 0; j < depth; ++j) pc->frames[j].id = ++st->next_scope_id;
            parent = depth ? pc->frames[depth - 1u].id : 0u;
            slot = place_scope_slot(parent, dom, val);
            se = &st->scope_l1[slot];
        }
        if (se->gen != pc->gen) {
            *se = (LeanScopeEntry){parent, dom, val, id, pc->gen};
        } else {
            (void)tc_triple_put(&st->scope_ov, parent, dom, val, id);
        }
    }
    pc->frames[depth] = (LeanPlaceFrame){dom, val, 0, id};
    return true;
}

static LeanTerm place_scope(LeanPlaceCtx *pc, uint32_t depth) {
    LeanKernel *k = pc->k;
    if (!depth) return k->nil;
    if (pc->frames[depth - 1u].scope) return pc->frames[depth - 1u].scope;
    uint32_t i = depth;
    while (i > 0u && !pc->frames[i - 1u].scope) --i;
    LeanTerm g = i ? pc->frames[i - 1u].scope : k->nil;
    for (; i < depth; ++i) {
        LeanPlaceFrame *f = &pc->frames[i];
        g = f->val ? define_local(k, g, f->dom, f->val) : extend(k, g, f->dom);
        if (!g) return 0;
        f->scope = g;
    }
    return g;
}

static inline __attribute__((always_inline)) uint32_t
place_seen_slot(LeanTerm term) {
    uint64_t h = (uint64_t)term * UINT64_C(0x9e3779b97f4a7c15);
    return (uint32_t)((h ^ (h >> 32)) & PLACE_SEEN_MASK);
}

static inline LeanTerm place_closed_get(const LeanKernel *k, const struct LeanPlaceState *st,
                                        LeanTerm e, bool *seen_out) {
    uint32_t v = tc_memo_get(&k->graph.place_closed, e);
    if (v) {
        if ((v & LEAN_MEMO_HIDDEN) && !k->hidden) return 0;
        return v & ~LEAN_MEMO_HIDDEN;
    }
    if (seen_out && st) {
        const LeanSeenClosedEntry *se = &st->seen_closed[place_seen_slot(e)];
        if (se->term == e && (se->stamp >> 1) == st->seen_gen &&
            (!(se->stamp & 1u) || k->hidden))
            *seen_out = true;
    }
    return 0;
}

static inline void place_closed_put(LeanKernel *k, LeanTerm e, LeanTerm ty) {
    if (!ty || ty == PLACE_SEEN_MARK || k->status) return;
    (void)lean_put(k, &k->graph.place_closed, e, ty | (k->hidden ? LEAN_MEMO_HIDDEN : 0u));
}

static inline void place_closed_mark_seen(const LeanKernel *k, struct LeanPlaceState *st,
                                          LeanTerm e) {
    if (k->status || !st) return;
    LeanSeenClosedEntry *se = &st->seen_closed[place_seen_slot(e)];
    uint32_t stamp = (st->seen_gen << 1) | (k->hidden ? 1u : 0u);
    if (se->term == e && (se->stamp >> 1) == st->seen_gen && !(se->stamp & 1u))
        return; /* Keep stronger non-hidden proof-of-well-typedness. */
    *se = (LeanSeenClosedEntry){e, stamp};
}

static inline LeanTerm place_env_lookup_raw(const LeanPlaceCtx *pc,
                                            uint32_t anc, uint32_t drop, LeanTerm e) {
    const LeanPlaceL1Entry *slot = &pc->st->env_l1[place_l1_slot(anc, drop, e)];
    if (slot->gen == pc->gen) {
        if (slot->anc == anc && slot->drop == drop && slot->term == e) return slot->val;
        if (pc->st->env_ov.used) return tc_triple_get(&pc->st->env_ov, anc, drop, e);
    }
    return 0;
}

static inline void place_env_store_raw(LeanPlaceCtx *pc, uint32_t anc, uint32_t drop,
                                       LeanTerm e, LeanTerm val) {
    if (!val || pc->k->status) return;
    LeanPlaceL1Entry *slot = &pc->st->env_l1[place_l1_slot(anc, drop, e)];
    if (slot->gen != pc->gen ||
        (slot->anc == anc && slot->drop == drop && slot->term == e)) {
        *slot = (LeanPlaceL1Entry){anc, drop, e, pc->gen, val};
    } else {
        (void)tc_triple_put(&pc->st->env_ov, anc, drop, e, val);
    }
}

/* Mark an open term as seen-once strictly in L1 without evicting a real type
 * or spilling into env_ov (keeps env_ov small and L1/L2-resident). */
static inline void place_open_mark_seen(LeanPlaceCtx *pc, uint32_t anc, uint32_t drop,
                                        LeanTerm e) {
    if (pc->k->status) return;
    LeanPlaceL1Entry *slot = &pc->st->env_l1[place_l1_slot(anc, drop, e)];
    if (slot->gen != pc->gen)
        *slot = (LeanPlaceL1Entry){anc, drop, e, pc->gen, PLACE_SEEN_MARK};
}

/* Store a synthesized open typing under (anc, drop, e): because e is free of
 * Var 0..drop-1, its synthesized type is guaranteed by structural induction
 * to be free of Var 0..drop-1 as well, so it overwrites PLACE_SEEN_MARK at
 * (anc, drop, e) directly for all sibling scopes. */
static inline void place_open_put_synth(LeanPlaceCtx *pc, uint32_t anc, uint32_t drop,
                                        LeanTerm e, LeanTerm ty) {
    if (!ty || ty == PLACE_SEEN_MARK || pc->k->status) return;
    place_env_store_raw(pc, anc, drop, e, ty);
}

/* Store a checked (caller-supplied) expected type for open term e: verify ty
 * is also free of Var 0..drop-1 (computing INFO_KNOWN once if needed) before
 * publishing under (anc, drop, e). Never store a type mentioning inner binders
 * outside e's own support, preserving the strengthening invariant for all
 * enclosing place_infer calls. */
static inline void place_open_put_checked(LeanPlaceCtx *pc,
                                          uint32_t anc, uint32_t drop,
                                          LeanTerm e, LeanTerm ty) {
    LeanKernel *k = pc->k;
    if (!ty || ty == PLACE_SEEN_MARK || k->status) return;
    if (drop) {
        const TcNode *tn = tc_node_fast(k->terms, ty);
        if (!(tn->binder_flags & TC_INFO_KNOWN))
            (void)tc_locally_closed(k->terms, ty);
        if (place_unused_binders(k, ty, drop) < drop) return;
    }
    place_env_store_raw(pc, anc, drop, e, ty);
}

static inline LeanTerm place_open_probe(const LeanPlaceCtx *pc, uint32_t depth, LeanTerm e,
                                        bool *seen_out, uint32_t *anc_out, uint32_t *drop_out) {
    uint32_t anc = 0u, drop = 0u;
    place_open_key(pc, depth, e, &anc, &drop);
    if (anc_out) *anc_out = anc;
    if (drop_out) *drop_out = drop;
    LeanTerm v = place_env_lookup_raw(pc, anc, drop, e);
    if (v == PLACE_SEEN_MARK) {
        if (seen_out) *seen_out = true;
        return 0;
    }
    return v;
}

static inline LeanTerm place_instantiate_fast(LeanKernel *k, LeanTerm body,
                                              const LeanTerm *args, uint32_t count) {
    if (!count) return body;
    const TcNode *node = tc_node_fast(k->terms, body);
    unsigned fl = node->binder_flags;
    if ((fl & (TC_INFO_KNOWN | TC_INFO_RANGE_HIGH)) == TC_INFO_KNOWN && !node->loose)
        return body;
    if ((fl & (TC_INFO_KNOWN | TC_INFO_EDIT_MASK)) == (TC_INFO_KNOWN | TC_INFO_EDIT_INDEX)) {
        uint32_t ix = node->loose - 1u;
        if (ix < count) return args[count - 1u - ix];
    }
    return lean_term(k, tc_binder_instantiate(k->binder, body, args, count));
}

static LeanTerm place_infer(LeanPlaceCtx *pc, uint32_t depth, LeanTerm e);
static LeanTerm place_infer_only(LeanPlaceCtx *pc, uint32_t depth, LeanTerm e);
static bool place_form_only(LeanPlaceCtx *pc, uint32_t depth, LeanTerm type, LeanTerm *level_out);
static bool place_check(LeanPlaceCtx *pc, uint32_t depth, LeanTerm e, TcBinderPlace exp);

static bool place_eq(LeanPlaceCtx *pc, uint32_t depth, TcBinderPlace got, TcBinderPlace exp,
                     LeanTerm *got_mat_out) {
    LeanKernel *k = pc->k;
    got = place_norm(k, got);
    exp = place_norm(k, exp);
    if (!got.count && !got.lift) {
        if (got_mat_out) *got_mat_out = got.body;
        if (!exp.count && !exp.lift) {
            if (got.body == exp.body) return true;
            if (tag(k, got.body) == L_SORT && tag(k, exp.body) == L_SORT)
                return lean_level_eq(k, first(k, got.body), first(k, exp.body));
        }
    }
    if (tc_binder_places_agree(k->binder, got, exp)) return true;
    LeanTerm gt = tc_binder_materialize_place(k->binder, got);
    if (!gt) return lean_fail(k, LEAN_RESOURCE, "place materialize");
    if (got_mat_out) *got_mat_out = gt;
    LeanTerm et = tc_binder_materialize_place(k->binder, exp);
    if (!et) return lean_fail(k, LEAN_RESOURCE, "place materialize");
    if (gt == et) return true;
    if (tag(k, gt) == L_SORT && tag(k, et) == L_SORT)
        return lean_level_eq(k, first(k, gt), first(k, et));
    LeanTerm g = place_scope(pc, depth);
    if (!g) return false;
    LeanPlaceCtx *prev_active = pc->st->active;
    uint32_t prev_depth = pc->st->active_depth;
    pc->st->active = pc;
    pc->st->active_depth = depth;
    LeanProof eq = lean_compare(k, g, gt, et);
    pc->st->active = prev_active;
    pc->st->active_depth = prev_depth;
    return eq != 0;
}

static bool place_form_only(LeanPlaceCtx *pc, uint32_t depth, LeanTerm type, LeanTerm *level_out) {
    LeanKernel *k = pc->k;
    LeanTerm s = place_infer_only(pc, depth, type);
    if (!s) return false;
    if (tag(k, s) != L_SORT) {
        LeanTerm g = place_scope(pc, depth);
        if (!g) return false;
        LeanPlaceCtx *prev_active = pc->st->active;
        uint32_t prev_depth = pc->st->active_depth;
        pc->st->active = pc;
        pc->st->active_depth = depth;
        LeanProof wp = lean_whnf(k, g, s);
        pc->st->active = prev_active;
        pc->st->active_depth = prev_depth;
        s = result(k, wp);
        if (!s || tag(k, s) != L_SORT) return false;
    }
    if (level_out) *level_out = first(k, s);
    return true;
}

static LeanTerm place_infer_only_app(LeanPlaceCtx *pc, uint32_t depth, LeanTerm e) {
    LeanKernel *k = pc->k;
    LeanTerm local_args[64], *args = local_args;
    uint32_t cap = 64u, n = 0u;
    LeanTerm cur = e;
    for (;;) {
        TcLeadingItems edge = tc_binary_items(k->terms, cur);
        if (edge.width != 3u || edge.label != k->tags[L_APP]) break;
        if (n == cap) {
            uint32_t ncap = cap * 2u;
            if (ncap < cap || SIZE_MAX / ncap < sizeof(*args)) {
                if (args != local_args) free(args);
                lean_fail(k, LEAN_RESOURCE, "application spine");
                return 0;
            }
            LeanTerm *na = args == local_args
                ? malloc((size_t)ncap * sizeof(*na))
                : realloc(args, (size_t)ncap * sizeof(*na));
            if (!na) {
                if (args != local_args) free(args);
                lean_fail(k, LEAN_RESOURCE, "application spine");
                return 0;
            }
            if (args == local_args) memcpy(na, local_args, (size_t)n * sizeof(*na));
            args = na;
            cap = ncap;
        }
        args[n++] = edge.second;
        cur = edge.first;
        if (tag(k, cur) != L_APP) break;
        bool cclosed = lean_is_closed(k, cur);
        if (cclosed ? place_closed_get(k, pc->st, cur, NULL)
                    : place_open_probe(pc, depth, cur, NULL, NULL, NULL)) break;
    }
    for (uint32_t l = 0, r = n - 1u; l < r; ++l, --r) {
        LeanTerm tmp = args[l];
        args[l] = args[r];
        args[r] = tmp;
    }
    LeanTerm fty = 0;
    if (tag(k, cur) == L_CONST) {
        const LeanDecl *d = lean_reference(k, first(k, cur));
        fty = d ? lean_instantiate(k, d->type, d->params, second(k, cur)) : 0;
    } else {
        fty = place_infer_only(pc, depth, cur);
    }
    uint32_t pos = 0u;
    while (fty && pos < n) {
        if (tag(k, fty) != L_PI) {
            LeanTerm g = place_scope(pc, depth);
            if (!g) { fty = 0; break; }
            LeanPlaceCtx *prev_active = pc->st->active;
            uint32_t prev_depth = pc->st->active_depth;
            pc->st->active = pc;
            pc->st->active_depth = depth;
            fty = result(k, lean_whnf(k, g, fty));
            pc->st->active = prev_active;
            pc->st->active_depth = prev_depth;
            if (!fty || tag(k, fty) != L_PI) { fty = 0; break; }
        }
        uint32_t start = pos;
        LeanTerm cur_pi = fty;
        while (pos < n && tag(k, cur_pi) == L_PI) {
            cur_pi = first(k, second(k, cur_pi));
            ++pos;
        }
        fty = place_instantiate_fast(k, cur_pi, args + start, pos - start);
    }
    if (args != local_args) free(args);
    return fty;
}

/* Trusted type synthesis for terms ALREADY proven well-typed (regularity). */
static LeanTerm place_infer_only(LeanPlaceCtx *pc, uint32_t depth, LeanTerm e) {
    LeanKernel *k = pc->k;
    if (!e || !lean_tick(k)) return 0;
    LeanTag op = tag(k, e);
    switch (op) {
    case L_VAR: {
        uint32_t ix = index_of(k, first(k, e));
        if (ix >= depth) return 0;
        return lift(k, pc->frames[depth - 1u - ix].dom, ix + 1u);
    }
    case L_SORT:
        return sort(k, succ(k, first(k, e)));
    case L_CONST: {
        const LeanDecl *d = lean_reference(k, first(k, e));
        return d ? lean_instantiate(k, d->type, d->params, second(k, e)) : 0;
    }
    case L_NAT: case L_STRING: case L_BYTES:
        return lean_literal_type(k, e);
    default:
        break;
    }
    bool closed = lean_is_closed(k, e);
    uint32_t anc = 0u, drop = 0u;
    LeanTerm cached = closed ? place_closed_get(k, pc->st, e, NULL)
                             : place_open_probe(pc, depth, e, NULL, &anc, &drop);
    if (cached) return cached;

    LeanTerm out = 0;
    switch (op) {
    case L_APP:
        out = place_infer_only_app(pc, depth, e);
        break;
    case L_PI: {
        LeanTerm dom = domain(k, e), body = body_of(k, e);
        LeanTerm u = 0, v = 0;
        if (!place_form_only(pc, depth, dom, &u)) return 0;
        if (!place_push(pc, depth, dom, 0)) return 0;
        if (!place_form_only(pc, depth + 1u, body, &v)) return 0;
        LeanTerm w = lean_product_level(k, u, v);
        out = w ? sort(k, w) : 0;
        break;
    }
    case L_LAM: {
        LeanTerm dom = domain(k, e), body = body_of(k, e);
        if (!place_push(pc, depth, dom, 0)) return 0;
        LeanTerm bty = place_infer_only(pc, depth + 1u, body);
        out = bty ? pi(k, dom, bty) : 0;
        break;
    }
    case L_LET: {
        LeanTerm dom = first(k, e), val = second(k, e), body = body_of(k, e);
        if (!place_push(pc, depth, dom, val)) return 0;
        LeanTerm bty = place_infer_only(pc, depth + 1u, body);
        out = bty ? lean_term(k, tc_binder_substitute(k->binder, bty, val)) : 0;
        break;
    }
    case L_PROJ: {
        LeanTerm family = first(k, e), obj = third(k, e);
        uint32_t idx = index_of(k, second(k, e));
        LeanTerm obj_ty = place_infer_only(pc, depth, obj);
        if (!obj_ty) return 0;
        const LeanDecl *rd = lean_root_decl(k, obj_ty);
        if (!rd || rd->kind != LD_FAMILY || rd->name != family) {
            LeanTerm g = place_scope(pc, depth);
            if (!g) return 0;
            LeanPlaceCtx *prev_active = pc->st->active;
            uint32_t prev_depth = pc->st->active_depth;
            pc->st->active = pc;
            pc->st->active_depth = depth;
            obj_ty = result(k, lean_whnf(k, g, obj_ty));
            pc->st->active = prev_active;
            pc->st->active_depth = prev_depth;
            if (!obj_ty) return 0;
        }
        out = lean_field_type(k, obj, obj_ty, family, idx, NULL);
        break;
    }
    default:
        return 0;
    }
    if (out && !k->status) {
        if (closed) {
            if (lean_is_closed(k, out)) place_closed_put(k, e, out);
        } else {
            place_open_put_synth(pc, anc, drop, e, out);
        }
    }
    return out;
}

static bool place_form(LeanPlaceCtx *pc, uint32_t depth, LeanTerm type, LeanTerm *level_out) {
    LeanKernel *k = pc->k;
    LeanTerm s = place_infer(pc, depth, type);
    if (!s) return false;
    if (tag(k, s) != L_SORT) {
        LeanTerm g = place_scope(pc, depth);
        if (!g) return false;
        LeanPlaceCtx *prev_active = pc->st->active;
        uint32_t prev_depth = pc->st->active_depth;
        pc->st->active = pc;
        pc->st->active_depth = depth;
        LeanProof wp = lean_whnf(k, g, s);
        pc->st->active = prev_active;
        pc->st->active_depth = prev_depth;
        s = result(k, wp);
        if (!s || tag(k, s) != L_SORT) return false;
    }
    if (level_out) *level_out = first(k, s);
    return true;
}

static LeanTerm place_infer_app(LeanPlaceCtx *pc, uint32_t depth, LeanTerm e) {
    LeanKernel *k = pc->k;
    LeanTerm local_args[64], *args = local_args;
    LeanTerm local_nodes[64], *nodes = local_nodes;
    uint32_t cap = 64u, n = 0u;
    LeanTerm cur = e;
    bool cur_seen = false;
    for (;;) {
        TcLeadingItems edge = tc_binary_items(k->terms, cur);
        if (edge.width != 3u || edge.label != k->tags[L_APP]) break;
        if (n == cap) {
            uint32_t ncap = cap * 2u;
            if (ncap < cap || SIZE_MAX / ncap < sizeof(*args)) {
                if (args != local_args) { free(args); free(nodes); }
                lean_fail(k, LEAN_RESOURCE, "application spine");
                return 0;
            }
            LeanTerm *na = args == local_args
                ? malloc((size_t)ncap * sizeof(*na))
                : realloc(args, (size_t)ncap * sizeof(*na));
            LeanTerm *nn = nodes == local_nodes
                ? malloc((size_t)ncap * sizeof(*nn))
                : realloc(nodes, (size_t)ncap * sizeof(*nn));
            if (!na || !nn) {
                if (na && na != local_args) free(na);
                else if (args != local_args) free(args);
                if (nn && nn != local_nodes) free(nn);
                else if (nodes != local_nodes) free(nodes);
                lean_fail(k, LEAN_RESOURCE, "application spine");
                return 0;
            }
            if (args == local_args) memcpy(na, local_args, (size_t)n * sizeof(*na));
            if (nodes == local_nodes) memcpy(nn, local_nodes, (size_t)n * sizeof(*nn));
            args = na;
            nodes = nn;
            cap = ncap;
        }
        nodes[n] = cur;
        args[n++] = edge.second;
        cur = edge.first;
        if (tag(k, cur) != L_APP) break;
        bool cclosed = lean_is_closed(k, cur);
        bool cseen = false;
        if (cclosed ? (place_closed_get(k, pc->st, cur, &cseen) || cseen)
                    : (place_open_probe(pc, depth, cur, &cseen, NULL, NULL) || cseen)) {
            cur_seen = cseen;
            break;
        }
    }
    for (uint32_t l = 0, r = n - 1u; l < r; ++l, --r) {
        LeanTerm tmp = args[l]; args[l] = args[r]; args[r] = tmp;
        tmp = nodes[l]; nodes[l] = nodes[r]; nodes[r] = tmp;
    }
    LeanTerm fty = 0;
    if (tag(k, cur) == L_CONST) {
        const LeanDecl *d = lean_reference(k, first(k, cur));
        fty = d ? lean_instantiate(k, d->type, d->params, second(k, cur)) : 0;
    } else if (cur_seen) {
        fty = place_infer_only(pc, depth, cur);
    } else {
        fty = place_infer(pc, depth, cur);
    }
    uint32_t pos = 0u;
    while (fty && pos < n) {
        if (tag(k, fty) != L_PI) {
            LeanTerm g = place_scope(pc, depth);
            if (!g) { fty = 0; break; }
            LeanPlaceCtx *prev_active = pc->st->active;
            uint32_t prev_depth = pc->st->active_depth;
            pc->st->active = pc;
            pc->st->active_depth = depth;
            fty = result(k, lean_whnf(k, g, fty));
            pc->st->active = prev_active;
            pc->st->active_depth = prev_depth;
            if (!fty || tag(k, fty) != L_PI) { fty = 0; break; }
        }
        uint32_t start = pos;
        LeanTerm cur_pi = fty;
        while (pos < n && tag(k, cur_pi) == L_PI) {
            TcLeadingItems pi_items = tc_binary_items(k->terms, cur_pi);
            TcBinderPlace dom_place = pos == start
                ? place_term(pi_items.first)
                : place_norm(k, (TcBinderPlace){
                      pi_items.first, args + start, pos - start, 0u, 0u
                  });
            if (!place_check(pc, depth, args[pos], dom_place)) { fty = 0; break; }
            if (pos + 1u < n && !k->status) {
                LeanTerm pnode = nodes[pos];
                if (lean_is_closed(k, pnode)) {
                    place_closed_mark_seen(k, pc->st, pnode);
                } else {
                    uint32_t panc = 0u, pdrop = 0u;
                    place_open_key(pc, depth, pnode, &panc, &pdrop);
                    place_open_mark_seen(pc, panc, pdrop, pnode);
                }
            }
            cur_pi = first(k, pi_items.second);
            ++pos;
        }
        if (!fty) break;
        fty = place_instantiate_fast(k, cur_pi, args + start, pos - start);
    }
    if (args != local_args) { free(args); free(nodes); }
    return fty;
}

static bool place_check_app(LeanPlaceCtx *pc, uint32_t depth, LeanTerm e,
                            bool eclosed, uint32_t eanc, uint32_t edrop,
                            TcBinderPlace exp, bool *stored_out) {
    LeanKernel *k = pc->k;
    LeanTerm local_args[64], *args = local_args;
    LeanTerm local_nodes[64], *nodes = local_nodes;
    uint32_t cap = 64u, n = 0u;
    LeanTerm cur = e;
    bool cur_seen = false;
    for (;;) {
        TcLeadingItems edge = tc_binary_items(k->terms, cur);
        if (edge.width != 3u || edge.label != k->tags[L_APP]) break;
        if (n == cap) {
            uint32_t ncap = cap * 2u;
            if (ncap < cap || SIZE_MAX / ncap < sizeof(*args)) {
                if (args != local_args) { free(args); free(nodes); }
                return lean_fail(k, LEAN_RESOURCE, "application spine");
            }
            LeanTerm *na = args == local_args
                ? malloc((size_t)ncap * sizeof(*na))
                : realloc(args, (size_t)ncap * sizeof(*na));
            LeanTerm *nn = nodes == local_nodes
                ? malloc((size_t)ncap * sizeof(*nn))
                : realloc(nodes, (size_t)ncap * sizeof(*nn));
            if (!na || !nn) {
                if (na && na != local_args) free(na);
                else if (args != local_args) free(args);
                if (nn && nn != local_nodes) free(nn);
                else if (nodes != local_nodes) free(nodes);
                return lean_fail(k, LEAN_RESOURCE, "application spine");
            }
            if (args == local_args) memcpy(na, local_args, (size_t)n * sizeof(*na));
            if (nodes == local_nodes) memcpy(nn, local_nodes, (size_t)n * sizeof(*nn));
            args = na;
            nodes = nn;
            cap = ncap;
        }
        nodes[n] = cur;
        args[n++] = edge.second;
        cur = edge.first;
        if (tag(k, cur) != L_APP) break;
        bool cclosed = lean_is_closed(k, cur);
        bool cseen = false;
        if (cclosed ? (place_closed_get(k, pc->st, cur, &cseen) || cseen)
                    : (place_open_probe(pc, depth, cur, &cseen, NULL, NULL) || cseen)) {
            cur_seen = cseen;
            break;
        }
    }
    for (uint32_t l = 0, r = n - 1u; l < r; ++l, --r) {
        LeanTerm tmp = args[l]; args[l] = args[r]; args[r] = tmp;
        tmp = nodes[l]; nodes[l] = nodes[r]; nodes[r] = tmp;
    }
    LeanTerm fty = 0;
    if (tag(k, cur) == L_CONST) {
        const LeanDecl *d = lean_reference(k, first(k, cur));
        fty = d ? lean_instantiate(k, d->type, d->params, second(k, cur)) : 0;
    } else if (cur_seen) {
        fty = place_infer_only(pc, depth, cur);
    } else {
        fty = place_infer(pc, depth, cur);
    }
    uint32_t pos = 0u;
    bool ok = false;
    while (fty && pos < n) {
        if (tag(k, fty) != L_PI) {
            LeanTerm g = place_scope(pc, depth);
            if (!g) { fty = 0; break; }
            LeanPlaceCtx *prev_active = pc->st->active;
            uint32_t prev_depth = pc->st->active_depth;
            pc->st->active = pc;
            pc->st->active_depth = depth;
            fty = result(k, lean_whnf(k, g, fty));
            pc->st->active = prev_active;
            pc->st->active_depth = prev_depth;
            if (!fty || tag(k, fty) != L_PI) { fty = 0; break; }
        }
        uint32_t start = pos;
        LeanTerm cur_pi = fty;
        while (pos < n && tag(k, cur_pi) == L_PI) {
            TcLeadingItems pi_items = tc_binary_items(k->terms, cur_pi);
            TcBinderPlace dom_place = pos == start
                ? place_term(pi_items.first)
                : place_norm(k, (TcBinderPlace){
                      pi_items.first, args + start, pos - start, 0u, 0u
                  });
            if (!place_check(pc, depth, args[pos], dom_place)) { fty = 0; break; }
            if (pos + 1u < n && !k->status) {
                LeanTerm pnode = nodes[pos];
                if (lean_is_closed(k, pnode)) {
                    place_closed_mark_seen(k, pc->st, pnode);
                } else {
                    uint32_t panc = 0u, pdrop = 0u;
                    place_open_key(pc, depth, pnode, &panc, &pdrop);
                    place_open_mark_seen(pc, panc, pdrop, pnode);
                }
            }
            cur_pi = first(k, pi_items.second);
            ++pos;
        }
        if (!fty) break;
        if (pos == n) {
            TcBinderPlace ret_place = place_norm(k, (TcBinderPlace){
                cur_pi, args + start, pos - start, 0u, 0u
            });
            LeanTerm got_mat = 0;
            ok = place_eq(pc, depth, ret_place, exp, &got_mat);
            if (ok && got_mat && !k->status) {
                if (eclosed) {
                    if (lean_is_closed(k, got_mat)) {
                        place_closed_put(k, e, got_mat);
                        *stored_out = true;
                    }
                } else {
                    place_open_put_synth(pc, eanc, edrop, e, got_mat);
                    *stored_out = true;
                }
            }
            break;
        }
        fty = place_instantiate_fast(k, cur_pi, args + start, pos - start);
    }
    if (args != local_args) { free(args); free(nodes); }
    return ok;
}

static LeanTerm place_infer_proj(LeanPlaceCtx *pc, uint32_t depth, LeanTerm e) {
    LeanKernel *k = pc->k;
    LeanTerm family = first(k, e), obj = third(k, e);
    uint32_t idx = index_of(k, second(k, e));
    LeanTerm obj_ty = place_infer(pc, depth, obj);
    if (!obj_ty) return 0;
    const LeanDecl *rd = lean_root_decl(k, obj_ty);
    if (!rd || rd->kind != LD_FAMILY || rd->name != family) {
        LeanTerm g = place_scope(pc, depth);
        if (!g) return 0;
        LeanPlaceCtx *prev_active = pc->st->active;
        uint32_t prev_depth = pc->st->active_depth;
        pc->st->active = pc;
        pc->st->active_depth = depth;
        obj_ty = result(k, lean_whnf(k, g, obj_ty));
        pc->st->active = prev_active;
        pc->st->active_depth = prev_depth;
        if (!obj_ty) return 0;
    }
    LeanTerm obj_level = 0;
    if (!place_form_only(pc, depth, obj_ty, &obj_level)) return 0;
    bool proof = lean_gives_proofs_only(k, obj_level);
    uint32_t dep = UINT32_MAX;
    LeanTerm field = lean_field_type(k, obj, obj_ty, family, idx, proof ? &dep : NULL);
    if (!field) return 0;
    if (proof) {
        if (dep != UINT32_MAX) {
            LeanTerm prev = projection(k, family, dep, obj);
            if (!prev || !place_infer(pc, depth, prev)) return 0;
        }
        LeanTerm flevel = 0;
        if (!place_form_only(pc, depth, field, &flevel) || !lean_level_eq(k, flevel, k->zero))
            return 0;
    }
    return field;
}

static LeanTerm place_infer(LeanPlaceCtx *pc, uint32_t depth, LeanTerm e) {
    LeanKernel *k = pc->k;
    if (!e || !lean_tick(k)) return 0;
    LeanTag op = tag(k, e);
    switch (op) {
    case L_VAR: {
        uint32_t ix = index_of(k, first(k, e));
        if (ix >= depth) return 0;
        return lift(k, pc->frames[depth - 1u - ix].dom, ix + 1u);
    }
    case L_SORT:
        return sort(k, succ(k, first(k, e)));
    case L_CONST: {
        const LeanDecl *d = lean_reference(k, first(k, e));
        return d ? lean_instantiate(k, d->type, d->params, second(k, e)) : 0;
    }
    case L_NAT: case L_STRING: case L_BYTES:
        return lean_literal_type(k, e);
    default:
        break;
    }
    bool closed = lean_is_closed(k, e);
    uint32_t anc = 0u, drop = 0u;
    LeanTerm cached = closed ? place_closed_get(k, pc->st, e, NULL)
                             : place_open_probe(pc, depth, e, NULL, &anc, &drop);
    if (cached) return cached;

    LeanTerm out = 0;
    switch (op) {
    case L_APP:
        out = place_infer_app(pc, depth, e);
        break;
    case L_PI: {
        LeanTerm dom = domain(k, e), body = body_of(k, e);
        LeanTerm u = 0, v = 0;
        if (!place_form(pc, depth, dom, &u)) return 0;
        if (!place_push(pc, depth, dom, 0)) return 0;
        if (!place_form(pc, depth + 1u, body, &v)) return 0;
        LeanTerm w = lean_product_level(k, u, v);
        out = w ? sort(k, w) : 0;
        break;
    }
    case L_LAM: {
        LeanTerm dom = domain(k, e), body = body_of(k, e);
        if (!place_form(pc, depth, dom, NULL)) return 0;
        if (!place_push(pc, depth, dom, 0)) return 0;
        LeanTerm bty = place_infer(pc, depth + 1u, body);
        out = bty ? pi(k, dom, bty) : 0;
        break;
    }
    case L_LET: {
        LeanTerm dom = first(k, e), val = second(k, e), body = body_of(k, e);
        if (!place_form(pc, depth, dom, NULL)) return 0;
        if (!place_check(pc, depth, val, place_term(dom))) return 0;
        if (!place_push(pc, depth, dom, val)) return 0;
        LeanTerm bty = place_infer(pc, depth + 1u, body);
        out = bty ? lean_term(k, tc_binder_substitute(k->binder, bty, val)) : 0;
        break;
    }
    case L_PROJ:
        out = place_infer_proj(pc, depth, e);
        break;
    default:
        return 0;
    }
    if (out && !k->status) {
        if (closed) {
            if (lean_is_closed(k, out)) place_closed_put(k, e, out);
        } else {
            place_open_put_synth(pc, anc, drop, e, out);
        }
    }
    return out;
}

static bool place_check(LeanPlaceCtx *pc, uint32_t depth, LeanTerm e, TcBinderPlace exp) {
    LeanKernel *k = pc->k;
    if (!e || !lean_tick(k)) return false;
    LeanTag op = tag(k, e);
    switch (op) {
    case L_VAR: {
        uint32_t ix = index_of(k, first(k, e));
        if (ix >= depth) return false;
        TcBinderPlace vty = place_norm(k, (TcBinderPlace){
            pc->frames[depth - 1u - ix].dom, NULL, 0u, 0u, ix + 1u
        });
        return place_eq(pc, depth, vty, exp, NULL);
    }
    case L_SORT: {
        LeanTerm u = first(k, e);
        if (!exp.count && !exp.lift && tag(k, exp.body) == L_SORT) {
            LeanTerm eu = first(k, exp.body);
            if (tag(k, eu) == L_SUCC && first(k, eu) == u) return true;
        }
        LeanTerm s = sort(k, succ(k, u));
        return s && place_eq(pc, depth, place_term(s), exp, NULL);
    }
    case L_CONST: {
        const LeanDecl *d = lean_reference(k, first(k, e));
        LeanTerm ty = d ? lean_instantiate(k, d->type, d->params, second(k, e)) : 0;
        return ty && place_eq(pc, depth, place_term(ty), exp, NULL);
    }
    case L_NAT: case L_STRING: case L_BYTES: {
        LeanTerm ty = lean_literal_type(k, e);
        return ty && place_eq(pc, depth, place_term(ty), exp, NULL);
    }
    default:
        break;
    }

    bool closed = lean_is_closed(k, e);
    bool seen = false;
    uint32_t anc = 0u, drop = 0u;
    LeanTerm cached = closed ? place_closed_get(k, pc->st, e, &seen)
                             : place_open_probe(pc, depth, e, &seen, &anc, &drop);
    if (cached)
        return place_eq(pc, depth, place_term(cached), exp, NULL);

    if (seen) {
        /* Visit 1 already succeeded and proved e well-typed at (anc, drop). */
        LeanTerm ty = place_infer_only(pc, depth, e);
        return ty && place_eq(pc, depth, place_term(ty), exp, NULL);
    }

    bool ok = false;
    bool stored = false;
    switch (op) {
    case L_APP:
        ok = place_check_app(pc, depth, e, closed, anc, drop, exp, &stored);
        break;
    case L_LAM: {
        exp = place_norm(k, exp);
        if (tag(k, exp.body) != L_PI) {
            LeanTerm et = tc_binder_materialize_place(k->binder, exp);
            if (!et) return lean_fail(k, LEAN_RESOURCE, "place materialize");
            if (tag(k, et) != L_PI) {
                LeanTerm g = place_scope(pc, depth);
                if (!g) return false;
                LeanPlaceCtx *prev_active = pc->st->active;
                uint32_t prev_depth = pc->st->active_depth;
                pc->st->active = pc;
                pc->st->active_depth = depth;
                et = result(k, lean_whnf(k, g, et));
                pc->st->active = prev_active;
                pc->st->active_depth = prev_depth;
                if (!et || tag(k, et) != L_PI) return false;
            }
            exp = place_term(et);
        }
        TcLeadingItems pi_items = tc_binary_items(k->terms, exp.body);
        TcLeadingItems lam_items = tc_binary_items(k->terms, e);
        LeanTerm ldom = lam_items.first, lbody = first(k, lam_items.second);
        TcBinderPlace pdom_place = place_norm(k, (TcBinderPlace){
            pi_items.first, exp.arguments, exp.count, exp.cut, exp.lift
        });
        bool dom_same = (!pdom_place.count && !pdom_place.lift && ldom == pdom_place.body) ||
                        tc_binder_places_agree(k->binder, place_term(ldom), pdom_place);
        if (!dom_same) {
            if (!place_form(pc, depth, ldom, NULL)) return false;
            if (!place_eq(pc, depth, place_term(ldom), pdom_place, NULL)) return false;
        }
        if (exp.cut == UINT32_MAX) return lean_fail(k, LEAN_RESOURCE, "binder depth");
        if (!place_push(pc, depth, ldom, 0)) return false;
        TcBinderPlace pbody_place = place_norm(k, (TcBinderPlace){
            first(k, pi_items.second), exp.arguments, exp.count, exp.cut + 1u, exp.lift
        });
        ok = place_check(pc, depth + 1u, lbody, pbody_place);
        break;
    }
    case L_LET: {
        LeanTerm dom = first(k, e), val = second(k, e), body = body_of(k, e);
        if (!place_form(pc, depth, dom, NULL)) return false;
        if (!place_check(pc, depth, val, place_term(dom))) return false;
        TcBinderPlace under;
        if (!exp.cut) {
            if (exp.lift == UINT32_MAX) return lean_fail(k, LEAN_RESOURCE, "binder lift");
            under = place_norm(k, (TcBinderPlace){
                exp.body, exp.arguments, exp.count, 0u, exp.lift + 1u
            });
        } else {
            LeanTerm et = tc_binder_materialize_place(k->binder, exp);
            if (!et) return lean_fail(k, LEAN_RESOURCE, "place materialize");
            under = place_norm(k, (TcBinderPlace){et, NULL, 0u, 0u, 1u});
        }
        if (!place_push(pc, depth, dom, val)) return false;
        ok = place_check(pc, depth + 1u, body, under);
        break;
    }
    case L_PI: case L_PROJ: {
        LeanTerm ty = place_infer(pc, depth, e);
        ok = ty && place_eq(pc, depth, place_term(ty), exp, NULL);
        return ok;
    }
    default:
        return false;
    }
    if (ok && !k->status) {
        if (!stored && !exp.count && !exp.lift) {
            if (closed) {
                if (lean_is_closed(k, exp.body)) {
                    place_closed_put(k, e, exp.body);
                    stored = true;
                }
            } else {
                place_open_put_checked(pc, anc, drop, e, exp.body);
                stored = true;
            }
        }
        if (!stored) {
            if (closed) {
                place_closed_mark_seen(k, pc->st, e);
            } else {
                place_open_mark_seen(pc, anc, drop, e);
            }
        }
    }
    return ok;
}

static bool place_ctx_init(LeanPlaceCtx *pc, LeanKernel *k, bool new_decl) {
    struct LeanPlaceState *st = k->place_state;
    if (!st) {
        st = calloc(1u, sizeof(*st));
        if (!st) return lean_fail(k, LEAN_RESOURCE, "place state");
        k->place_state = st;
    }
    if (st->last_graph_stamp != k->graph.stamp ||
        st->last_collection != k->terms->collections || !st->seen_gen) {
        if (++st->seen_gen >= (UINT32_C(1) << 30)) {
            memset(st->seen_closed, 0, sizeof(st->seen_closed));
            st->seen_gen = 1u;
        }
        st->last_graph_stamp = k->graph.stamp;
        st->last_collection = k->terms->collections;
    }
    if (new_decl || !st->gen) {
        if (!++st->gen) {
            memset(st->env_l1, 0, sizeof(st->env_l1));
            memset(st->scope_l1, 0, sizeof(st->scope_l1));
            ++st->gen;
        }
        st->next_scope_id = 0u;
        clear_triple_ov(&st->env_ov);
        clear_triple_ov(&st->scope_ov);
    }
    pc->k = k;
    pc->st = st;
    pc->frames = pc->local_frames;
    pc->cap = (uint32_t)(sizeof(pc->local_frames) / sizeof(pc->local_frames[0]));
    pc->gen = st->gen;
    return true;
}

static void place_ctx_fini(LeanPlaceCtx *pc) {
    if (pc->frames != pc->local_frames) free(pc->frames);
}

/* Populate a LeanPlaceCtx matching an L_SCOPE chain g. If the currently
 * active LeanPlaceCtx already matches g (or is a prefix of g), extend it
 * in place; otherwise materialize frames from g in outermost-first order. */
static bool place_load_scope(LeanPlaceCtx *pc, LeanTerm g, uint32_t *depth_out) {
    LeanKernel *k = pc->k;
    if (g == k->nil) { *depth_out = 0u; return true; }
    LeanTerm local_sc[64], *sc = local_sc;
    uint32_t cap = 64u, n = 0u;
    LeanTerm cur = g;
    while (cur != k->nil) {
        if (tag(k, cur) != L_SCOPE) {
            if (sc != local_sc) free(sc);
            return false;
        }
        if (n == cap) {
            uint32_t ncap = cap * 2u;
            if (ncap < cap || SIZE_MAX / ncap < sizeof(*sc)) {
                if (sc != local_sc) free(sc);
                return lean_fail(k, LEAN_RESOURCE, "place scope");
            }
            LeanTerm *ns = sc == local_sc
                ? malloc((size_t)ncap * sizeof(*ns))
                : realloc(sc, (size_t)ncap * sizeof(*ns));
            if (!ns) {
                if (sc != local_sc) free(sc);
                return lean_fail(k, LEAN_RESOURCE, "place scope");
            }
            if (sc == local_sc) memcpy(ns, local_sc, (size_t)n * sizeof(*ns));
            sc = ns;
            cap = ncap;
        }
        sc[n++] = cur;
        cur = first(k, cur);
    }
    bool ok = true;
    for (uint32_t i = 0u; ok && i < n; ++i) {
        LeanTerm cell = sc[n - 1u - i];
        LeanTerm dom = second(k, cell);
        LeanTerm val = width(k, cell) > 3u ? third(k, cell) : 0u;
        ok = place_push(pc, i, dom, val);
        if (ok) pc->frames[i].scope = cell;
    }
    if (sc != local_sc) free(sc);
    if (ok) *depth_out = n;
    return ok;
}

bool lean_place_active(const LeanKernel *k) {
    const struct LeanPlaceState *st = k ? k->place_state : NULL;
    return st && st->active && st->active->gen == st->gen;
}

/* Called from lean_proof_equality only when an active place_check/place_form
 * guarantees both comparison endpoints are already well-typed. */
LeanTerm lean_place_infer_in_scope(LeanKernel *k, LeanTerm g, LeanTerm term) {
    if (!term) return 0;
    struct LeanPlaceState *st = k->place_state;
    if (!st || !st->active || st->active->gen != st->gen) return 0;
    bool closed = lean_is_closed(k, term);
    if (closed) {
        LeanTerm hit = place_closed_get(k, st, term, NULL);
        if (hit) return hit;
    } else {
        LeanPlaceCtx *ac = st->active;
        uint32_t ad = st->active_depth;
        if (ad && ac->frames[ad - 1u].scope == g)
            return place_infer_only(ac, ad, term);
    }
    LeanPlaceCtx pc;
    if (!place_ctx_init(&pc, k, false)) return 0;
    uint32_t depth = 0u;
    LeanTerm out = 0;
    if (closed || g == k->nil) {
        out = place_infer_only(&pc, 0u, term);
    } else if (place_load_scope(&pc, g, &depth)) {
        out = place_infer_only(&pc, depth, term);
    }
    place_ctx_fini(&pc);
    return out;
}

bool lean_place_form_in_scope(LeanKernel *k, LeanTerm g, LeanTerm type, LeanTerm *level_out) {
    if (!type) return false;
    struct LeanPlaceState *st = k->place_state;
    if (!st || !st->active || st->active->gen != st->gen) return false;
    bool closed = lean_is_closed(k, type);
    if (!closed) {
        LeanPlaceCtx *ac = st->active;
        uint32_t ad = st->active_depth;
        if (ad && ac->frames[ad - 1u].scope == g)
            return place_form_only(ac, ad, type, level_out);
    }
    LeanPlaceCtx pc;
    if (!place_ctx_init(&pc, k, false)) return false;
    uint32_t depth = 0u;
    bool ok = false;
    if (closed || g == k->nil) {
        ok = place_form_only(&pc, 0u, type, level_out);
    } else if (place_load_scope(&pc, g, &depth)) {
        ok = place_form_only(&pc, depth, type, level_out);
    }
    place_ctx_fini(&pc);
    return ok;
}

LeanTerm lean_place_known_type(const LeanKernel *k, LeanTerm g, LeanTerm term) {
    if (!term) return 0;
    const struct LeanPlaceState *st = k->place_state;
    if (lean_is_closed(k, term)) return place_closed_get(k, st, term, NULL);
    if (st && st->active && st->active->gen == st->gen) {
        const LeanPlaceCtx *ac = st->active;
        uint32_t ad = st->active_depth;
        if (ad && ac->frames[ad - 1u].scope == g)
            return place_open_probe(ac, ad, term, NULL, NULL, NULL);
    }
    return 0;
}

bool lean_place_formation(LeanKernel *k, LeanTerm type, LeanTerm *level_out) {
    LeanPlaceCtx pc;
    if (!place_ctx_init(&pc, k, true)) return false;
    bool ok = place_form(&pc, 0u, type, level_out) && k->status == LEAN_ACCEPT;
    place_ctx_fini(&pc);
    return ok;
}

bool lean_place_check(LeanKernel *k, LeanTerm term, LeanTerm expected) {
    LeanPlaceCtx pc;
    if (!place_ctx_init(&pc, k, false)) return false;
    bool ok = place_check(&pc, 0u, term, place_term(expected)) && k->status == LEAN_ACCEPT;
    place_ctx_fini(&pc);
    return ok;
}
