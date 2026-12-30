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
#include "lean_conv_pred.h"
#include "native/mam/cetta_mam_context_strengthen.h"
#include "native/mam/cetta_mam_irrelevant_args.h"
#include <stdlib.h>
#include <string.h>

enum {
    PLACE_L1_SLOTS = 65536u,
    PLACE_L1_MASK = PLACE_L1_SLOTS - 1u,
    PLACE_SCOPE_SLOTS = 16384u,
    PLACE_SCOPE_MASK = PLACE_SCOPE_SLOTS - 1u,
    PLACE_PERS_SLOTS = 32768u,
    PLACE_PERS_MASK = PLACE_PERS_SLOTS - 1u,
    PLACE_BASE_SLOTS = 16384u,
    PLACE_BASE_MASK = PLACE_BASE_SLOTS - 1u,
    PLACE_BLOOM_WORDS = 1024u,
    PLACE_BLOOM_MASK = PLACE_BLOOM_WORDS * 64u - 1u,
    /* Sentinel in env_l1 / pers_closed (never spilled to env_ov or place_closed)
     * for a term that has already passed full place_check once without storing a
     * materialized type yet. Term ID 1 is tags[L_VAR], never a Lean type. */
    PLACE_SEEN_MARK = 1u,
    LN_MAX_DEPTH = 2048u,
    LN_MAX_OPEN_NODES = 131072u,
    PLACE_GEN_LIMIT = 1u << 27,
    PLACE_FVARS = 1u << 20, /* so many variables before their names are given anew */
    PLACE_HIDDEN = 1u << 31
};

/* HOW LONG A RESULT ABOUT AN OPEN TERM IS KEPT. A free variable is known by its type and its value, and by how many
 * variables of the same type and value stand before it. The type can mention other variables, which are known in the
 * same way. So an open term says everything about the variables that a judgment on it can depend on, wherever it occurs:
 * under another binder, beside other variables, or in another declaration. A type, a head normal form and an equality
 * that has been established hold in every context with these variables, and in every larger library. They are kept
 * until the term numbers change (GEN). That two terms were not found equal holds for the declaration at hand (DECL). */

typedef struct {
    LeanTerm dom;
    LeanTerm val;
    LeanTerm fvar;
    uint32_t gen;
} LeanFvarDef;

typedef struct {
    LeanTerm term;
    LeanTerm params;
    LeanTerm ty;
    uint32_t min_count;
    uint32_t stamp; /* (base_gen << 1) | (hidden ? 1u : 0u) */
} LeanBaseClosedEntry;

typedef struct {
    LeanTerm term;
    LeanTerm params;
    LeanTerm ty;
    uint32_t stamp; /* (pers_gen << 1) | (hidden ? 1u : 0u) */
} LeanPersClosedEntry;

typedef struct {
    LeanTerm dom;
    LeanTerm val;
    LeanTerm scope;
    uint32_t id;
    LeanTerm fvar;
} LeanPlaceFrame;

typedef struct {
    uint32_t anc;
    uint32_t drop;
    LeanTerm term;
    uint32_t gen;
    LeanTerm val;
    uint32_t decl; /* that used it last, and PLACE_HIDDEN if it rests on something hidden */
} LeanPlaceL1Entry;

typedef struct {
    uint32_t parent; /* the scope outside, or the number of the same variables before it */
    LeanTerm dom;
    LeanTerm val;
    uint32_t id;
    uint32_t gen;
    uint32_t decl;
} LeanScopeEntry;

typedef struct LeanPlaceCtx LeanPlaceCtx;
#ifndef LEAN_AUDIT_LCF
typedef struct PlaceConvTables PlaceConvTables;
#endif

struct LeanPlaceState {
    uint32_t gen;
    uint32_t gen_pers;
    uint32_t decl;
    uint32_t next_scope_id;
    bool gen_ln_mode;
    uint64_t fvar_tag_collection;
    LeanTerm fvar_tag;
    LeanFvarDef *fvar_defs;
    uint32_t fvar_cap;
    uint32_t pers_gen;
    uint32_t base_gen;
    uint64_t pers_rollback_gen;
    uint64_t pers_collection;
    const LeanVersion *pers_version;
    CettaLeanProfile pers_policy;
    unsigned pers_skipped;
    uint8_t pers_quot;
    size_t pers_last_count;
    uint64_t last_graph_stamp;
    uint64_t last_collection;
    uint64_t base_rollback_gen;
    const LeanVersion *base_version;
    CettaLeanProfile base_policy;
    unsigned base_skipped;
    uint8_t base_quot;
    bool closed_bloom_valid;
    bool closed_bloom_dirty;
    bool base_bloom_dirty;
    LeanPlaceCtx *active;
    uint32_t active_depth;
    uint64_t closed_bloom[PLACE_BLOOM_WORDS];
    uint64_t base_bloom[PLACE_BLOOM_WORDS];
    LeanPersClosedEntry *pers_closed;
    LeanBaseClosedEntry *base_closed;
#ifndef LEAN_AUDIT_LCF
    PlaceConvTables *conv;
#endif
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
    uint32_t decl;
    bool ln_mode;
    bool ln_bailed;
    uint32_t ln_open_nodes;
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

#ifndef LEAN_AUDIT_LCF
static void place_conv_free(struct LeanPlaceState *st);
static void place_conv_invalidate_base(struct LeanPlaceState *st, bool rollover);
static void place_conv_on_pers_rollover(struct LeanPlaceState *st);
static void place_conv_on_gen_rollover(struct LeanPlaceState *st);
#endif

void lean_place_invalidate_base(LeanKernel *k) {
    if (!k || !k->place_state) return;
    struct LeanPlaceState *st = k->place_state;
    bool rollover = ++st->base_gen >= (UINT32_C(1) << 27);
    if (rollover) {
        if (st->base_closed) memset(st->base_closed, 0, PLACE_BASE_SLOTS * sizeof(*st->base_closed));
        st->base_gen = 1u;
    }
    if (st->base_bloom_dirty) {
        memset(st->base_bloom, 0, sizeof(st->base_bloom));
        st->base_bloom_dirty = false;
    }
#ifndef LEAN_AUDIT_LCF
    place_conv_invalidate_base(st, rollover);
#endif
}

void lean_place_free(LeanKernel *k) {
    if (!k || !k->place_state) return;
#ifndef LEAN_AUDIT_LCF
    place_conv_free(k->place_state);
#endif
    free(k->place_state->fvar_defs);
    free(k->place_state->pers_closed);
    free(k->place_state->base_closed);
    free(k->place_state->env_ov.slots);
    free(k->place_state->scope_ov.slots);
    free(k->place_state);
    k->place_state = NULL;
}

static inline TcBinderPlace place_term(LeanTerm t) {
    return (TcBinderPlace){t, NULL, 0u, 0u, 0u};
}

/* Strictly closed wrt BOTH De Bruijn indices and locally-nameless TC_BINDER_NAME
 * free variables (plus builder marks), safe for cross-declaration/cross-wave caching. */
static inline __attribute__((always_inline)) bool
place_is_closed(const LeanKernel *k, LeanTerm x) {
    if (__builtin_expect(!x || x >= tc_total_nodes(k->terms), 0)) return false;
    const TcNode *n = tc_node_fast(k->terms, x);
    if (__builtin_expect(!(n->binder_flags & TC_INFO_KNOWN), 0)) {
        if (tc_locally_closed(k->terms, x) != TC_DECIDED_ADMITTED) return false;
        n = tc_node_fast(k->terms, x);
        if (!(n->binder_flags & TC_INFO_KNOWN)) return false;
    }
    return !(n->binder_flags & (TC_INFO_RANGE_HIGH | TC_INFO_HAS_LOCAL_NAME | TC_INFO_HAS_BUILDER)) &&
           n->loose == 0;
}

static inline __attribute__((always_inline)) bool
place_has_fvars(const LeanKernel *k, LeanTerm x) {
    if (!x || x >= tc_total_nodes(k->terms)) return false;
    const TcNode *n = tc_node_fast(k->terms, x);
    if (!(n->binder_flags & TC_INFO_KNOWN)) {
        (void)tc_locally_closed(k->terms, x);
        n = tc_node_fast(k->terms, x);
    }
    return (n->binder_flags & TC_INFO_HAS_LOCAL_NAME) != 0;
}

static inline __attribute__((always_inline)) bool
place_is_fvar(const LeanPlaceCtx *pc, LeanTerm x) {
    const LeanKernel *k = pc->k;
    if (!x || x >= tc_total_nodes(k->terms) || !pc->st->fvar_tag) return false;
    const TcNode *n = tc_node_fast(k->terms, x);
    return n->kind == TC_EXPRESSION && n->length == 2u &&
           tc_expression_label(n->value) == pc->st->fvar_tag;
}

static inline __attribute__((always_inline)) uint32_t
place_fvar_id(const LeanKernel *k, LeanTerm fv) {
    return index_of(k, first(k, fv));
}

static inline __attribute__((always_inline)) LeanTerm
place_fvar_dom(const LeanPlaceCtx *pc, LeanTerm fv) {
    uint32_t id = place_fvar_id(pc->k, fv);
    const struct LeanPlaceState *st = pc->st;
    return (id && id < st->fvar_cap && st->fvar_defs[id].gen == pc->gen) ? st->fvar_defs[id].dom : 0;
}

static inline __attribute__((always_inline)) LeanTerm
place_fvar_val(const LeanPlaceCtx *pc, LeanTerm fv) {
    uint32_t id = place_fvar_id(pc->k, fv);
    const struct LeanPlaceState *st = pc->st;
    return (id && id < st->fvar_cap && st->fvar_defs[id].gen == pc->gen) ? st->fvar_defs[id].val : 0;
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
        if (p.count &&
            ((fl & (TC_INFO_KNOWN | TC_INFO_EDIT_MASK)) == (TC_INFO_KNOWN | TC_INFO_EDIT_INDEX) ||
             tag(k, p.body) == L_VAR)) {
            uint32_t ix = (fl & TC_INFO_KNOWN) ? (n->loose - 1u) : index_of(k, first(k, p.body));
            if (ix < p.cut) {
                p.arguments = NULL;
                p.count = 0u;
                p.cut = 0u;
                p.lift = 0u;
                return p;
            }
            uint32_t slot = ix - p.cut;
            if (slot < p.count && p.cut <= UINT32_MAX - p.lift) {
                p = (TcBinderPlace){p.arguments[p.count - 1u - slot], NULL, 0u, 0u, p.cut + p.lift};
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
    if (pc->ln_mode) {
        *anc_out = 1u;
        *drop_out = 0u;
        return;
    }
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
        se->decl = pc->decl;
    } else if (se->gen == pc->gen && st->scope_ov.used &&
               (id = tc_triple_get(&st->scope_ov, parent, dom, val)) != 0u) {
        /* Lossless overflow hit for large lambda graphs (> 8192 scopes). */
    } else {
        id = ++st->next_scope_id;
        if (!id) {
            clear_triple_ov(&st->env_ov);
            clear_triple_ov(&st->scope_ov);
            if (++st->gen >= (UINT32_C(1) << 27)) {
                memset(st->env_l1, 0, sizeof(st->env_l1));
                memset(st->scope_l1, 0, sizeof(st->scope_l1));
#ifndef LEAN_AUDIT_LCF
                place_conv_on_gen_rollover(st);
#endif
                st->gen = 1u;
            }
            pc->gen = st->gen;
            id = ++st->next_scope_id;
            for (uint32_t j = 0; j < depth; ++j) pc->frames[j].id = ++st->next_scope_id;
            parent = depth ? pc->frames[depth - 1u].id : 0u;
            slot = place_scope_slot(parent, dom, val);
            se = &st->scope_l1[slot];
        }
        if (se->gen != pc->gen || se->decl != pc->decl) {
            *se = (LeanScopeEntry){parent, dom, val, id, pc->gen, pc->decl};
        } else {
            (void)tc_triple_put(&st->scope_ov, parent, dom, val, id);
        }
    }
    pc->frames[depth] = (LeanPlaceFrame){dom, val, 0, id, 0};
    return true;
}

static bool place_push_ln(LeanPlaceCtx *pc, uint32_t depth, LeanTerm dom, LeanTerm val) {
    if (depth >= LN_MAX_DEPTH) {
        if (pc->k->attempts) return lean_give_up(pc->k, LEAN_SPENT, "work");
        pc->ln_bailed = true;
        return false;
    }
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
    uint32_t parent = 0u;
    for (uint32_t j = 0u; j < depth; ++j)
        parent += pc->frames[j].dom == dom && pc->frames[j].val == val;
    struct LeanPlaceState *st = pc->st;
    uint32_t slot = place_scope_slot(parent, dom, val);
    LeanScopeEntry *se = &st->scope_l1[slot];
    uint32_t id = 0u;
    if (se->gen == pc->gen && se->parent == parent && se->dom == dom && se->val == val) {
        id = se->id;
        se->decl = pc->decl;
    } else if (se->gen == pc->gen && st->scope_ov.used &&
               (id = tc_triple_get(&st->scope_ov, parent, dom, val)) != 0u) {
        /* Lossless overflow hit. */
    } else {
        id = ++st->next_scope_id;
        if (!id || id > (UINT32_C(1) << 24)) {
            if (pc->k->attempts) return lean_give_up(pc->k, LEAN_SPENT, "work");
            pc->ln_bailed = true;
            return false;
        }
        if (se->gen != pc->gen || se->decl != pc->decl) {
            *se = (LeanScopeEntry){parent, dom, val, id, pc->gen, pc->decl};
        } else {
            (void)tc_triple_put(&st->scope_ov, parent, dom, val, id);
        }
    }
    if (id >= st->fvar_cap) {
        uint32_t ncap = st->fvar_cap ? st->fvar_cap * 2u : 256u;
        while (ncap <= id) {
            if (ncap > (UINT32_C(1) << 24)) {
                if (pc->k->attempts) return lean_give_up(pc->k, LEAN_SPENT, "work");
                pc->ln_bailed = true;
                return false;
            }
            ncap *= 2u;
        }
        LeanFvarDef *nd = realloc(st->fvar_defs, (size_t)ncap * sizeof(*nd));
        if (!nd) return lean_fail(pc->k, LEAN_RESOURCE, "fvar defs");
        memset(nd + st->fvar_cap, 0, (size_t)(ncap - st->fvar_cap) * sizeof(*nd));
        st->fvar_defs = nd;
        st->fvar_cap = ncap;
    }
    LeanFvarDef *def = &st->fvar_defs[id];
    LeanTerm fv;
    if (def->gen == pc->gen && def->fvar) {
        fv = def->fvar;
    } else {
        LeanKernel *k = pc->k;
        LeanTerm id_term = small(k, id);
        if (!id_term) return false;
        TcTerm items[2] = {st->fvar_tag, id_term};
        fv = lean_term(k, tc_expression(k->terms, items, 2u));
        if (!fv) return false;
        *def = (LeanFvarDef){dom, val, fv, pc->gen};
    }
    pc->frames[depth] = (LeanPlaceFrame){dom, val, 0, id, fv};
    return true;
}

static inline LeanTerm ln_open_term(LeanPlaceCtx *pc, LeanTerm body,
                                    const LeanTerm *fvs, uint32_t count) {
    if (!count) return body;
    LeanKernel *k = pc->k;
    const TcNode *node = tc_node_fast(k->terms, body);
    unsigned fl = node->binder_flags;
    if ((fl & (TC_INFO_KNOWN | TC_INFO_RANGE_HIGH)) == TC_INFO_KNOWN && !node->loose)
        return body;
    if ((fl & (TC_INFO_KNOWN | TC_INFO_EDIT_MASK)) == (TC_INFO_KNOWN | TC_INFO_EDIT_INDEX)) {
        uint32_t ix = node->loose - 1u;
        if (ix < count) return fvs[count - 1u - ix];
    }
    size_t before = tc_total_nodes(k->terms);
    LeanTerm out = lean_term(k, tc_binder_instantiate_live(k->binder, body, fvs, count));
    size_t after = tc_total_nodes(k->terms);
    if (after > before) {
        size_t diff = after - before;
        if (diff > LN_MAX_OPEN_NODES || pc->ln_open_nodes > LN_MAX_OPEN_NODES - (uint32_t)diff) {
            if (k->attempts) {
                lean_give_up(k, LEAN_SPENT, "work");
                return 0;
            }
            pc->ln_open_nodes = LN_MAX_OPEN_NODES + 1u;
            pc->ln_bailed = true;
            return 0;
        }
        pc->ln_open_nodes += (uint32_t)diff;
    }
    return out;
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

static inline __attribute__((always_inline)) LeanTerm
place_eff_params_1(const LeanKernel *k, LeanTerm t) {
    return (t && t < tc_total_nodes(k->terms) && tc_node_param_mask_fast(k->terms, t))
        ? k->parameters : 0u;
}

static inline __attribute__((always_inline)) uint32_t
place_bloom_bit(LeanTerm term) {
    uint64_t h = (uint64_t)term * UINT64_C(0x9e3779b97f4a7c15);
    return (uint32_t)((h ^ (h >> 32)) & PLACE_BLOOM_MASK);
}

static inline __attribute__((always_inline)) uint32_t
place_pers_pair(LeanTerm term, LeanTerm params) {
    uint64_t h = ((uint64_t)term * UINT64_C(0x9e3779b97f4a7c15)) ^
                 ((uint64_t)params * UINT64_C(0xbf58476d1ce4e5b9));
    return (uint32_t)((h ^ (h >> 32)) & (PLACE_PERS_MASK & ~1u));
}

static inline __attribute__((always_inline)) uint32_t
place_base_slot(LeanTerm term, LeanTerm params) {
    uint64_t h = ((uint64_t)term * UINT64_C(0x9e3779b97f4a7c15)) ^
                 ((uint64_t)params * UINT64_C(0xbf58476d1ce4e5b9));
    return (uint32_t)((h ^ (h >> 32)) & PLACE_BASE_MASK);
}

static inline LeanTerm place_closed_get(const LeanKernel *k, const struct LeanPlaceState *st,
                                        LeanTerm e, bool *seen_out) {
    LeanTerm ep = place_eff_params_1(k, e);
    if (st && st->pers_closed) {
        uint32_t ps = place_pers_pair(e, ep);
        const LeanPersClosedEntry *p0 = &st->pers_closed[ps];
        if (p0->term == e && p0->params == ep && (p0->stamp >> 1) == st->pers_gen &&
            (!(p0->stamp & 1u) || k->hidden)) {
            if (p0->ty == PLACE_SEEN_MARK) {
                if (seen_out) *seen_out = true;
            } else {
                return p0->ty;
            }
        }
        const LeanPersClosedEntry *p1 = &st->pers_closed[ps | 1u];
        if (p1->term == e && p1->params == ep && (p1->stamp >> 1) == st->pers_gen &&
            (!(p1->stamp & 1u) || k->hidden)) {
            if (p1->ty == PLACE_SEEN_MARK) {
                if (seen_out) *seen_out = true;
            } else {
                return p1->ty;
            }
        }
    }
    if (k->graph.place_closed.used) {
        uint32_t b = place_bloom_bit(e);
        uint64_t mask = UINT64_C(1) << (b & 63u);
        if (!st || !st->closed_bloom_valid || (st->closed_bloom[b >> 6] & mask) != 0) {
            uint32_t v = tc_memo_get(&k->graph.place_closed, e);
            if (v) {
                if ((v & LEAN_MEMO_HIDDEN) && !k->hidden) return 0;
                return v & ~LEAN_MEMO_HIDDEN;
            }
        }
    }
    if (k->wave_worker && st && st->base_closed && st->base_bloom_dirty &&
        e < k->terms->base_nodes) {
        uint32_t b = place_bloom_bit(e);
        uint64_t mask = UINT64_C(1) << (b & 63u);
        if (st->base_bloom[b >> 6] & mask) {
            const LeanBaseClosedEntry *be = &st->base_closed[place_base_slot(e, ep)];
            if (be->term == e && be->params == ep &&
                (be->stamp >> 1) == st->base_gen && be->min_count <= k->count &&
                (!(be->stamp & 1u) || k->hidden)) {
                if (be->ty == PLACE_SEEN_MARK) {
                    if (seen_out) *seen_out = true;
                } else {
                    return be->ty;
                }
            }
        }
    }
    return 0;
}

static inline void place_closed_put(LeanKernel *k, LeanTerm e, LeanTerm ty) {
    if (!ty || ty == PLACE_SEEN_MARK || k->status) return;
    struct LeanPlaceState *st = k->place_state;
    if (!st) {
        (void)lean_put(k, &k->graph.place_closed, e, ty | (k->hidden ? LEAN_MEMO_HIDDEN : 0u));
        return;
    }
    LeanTerm ep = place_eff_params_1(k, e);
    if (!st->pers_closed)
        st->pers_closed = calloc(PLACE_PERS_SLOTS, sizeof(*st->pers_closed));
    if (st->pers_closed) {
        uint32_t ps = place_pers_pair(e, ep);
        uint32_t stamp = (st->pers_gen << 1) | (k->hidden ? 1u : 0u);
        LeanPersClosedEntry *p0 = &st->pers_closed[ps];
        LeanPersClosedEntry *p1 = &st->pers_closed[ps | 1u];
        if (p0->term == e && p0->params == ep && (p0->stamp >> 1) == st->pers_gen) {
            if (p0->ty == PLACE_SEEN_MARK || (p0->stamp & 1u) || !k->hidden)
                *p0 = (LeanPersClosedEntry){e, ep, ty, stamp};
        } else if (p1->term == e && p1->params == ep && (p1->stamp >> 1) == st->pers_gen) {
            if (p1->ty == PLACE_SEEN_MARK || (p1->stamp & 1u) || !k->hidden)
                *p1 = (LeanPersClosedEntry){e, ep, ty, stamp};
        } else {
            if ((p0->stamp >> 1) == st->pers_gen && p0->ty != PLACE_SEEN_MARK) {
                if ((p1->stamp >> 1) == st->pers_gen && p1->ty != PLACE_SEEN_MARK &&
                    (!p1->params || p1->params == k->parameters)) {
                    (void)lean_put(k, &k->graph.place_closed, p1->term,
                                   p1->ty | ((p1->stamp & 1u) ? LEAN_MEMO_HIDDEN : 0u));
                    uint32_t eb = place_bloom_bit(p1->term);
                    st->closed_bloom[eb >> 6] |= UINT64_C(1) << (eb & 63u);
                    st->closed_bloom_dirty = true;
                }
                *p1 = *p0;
            }
            *p0 = (LeanPersClosedEntry){e, ep, ty, stamp};
        }
    } else {
        (void)lean_put(k, &k->graph.place_closed, e, ty | (k->hidden ? LEAN_MEMO_HIDDEN : 0u));
        uint32_t b = place_bloom_bit(e);
        st->closed_bloom[b >> 6] |= UINT64_C(1) << (b & 63u);
        st->closed_bloom_dirty = true;
    }
    if (k->wave_worker && k->count <= UINT32_MAX &&
        e < k->terms->base_nodes && ty < k->terms->base_nodes &&
        ep < k->terms->base_nodes) {
        if (!st->base_closed) {
            st->base_closed = calloc(PLACE_BASE_SLOTS, sizeof(*st->base_closed));
            if (st->base_closed && !st->base_gen) st->base_gen = 1u;
        }
        if (st->base_closed) {
            LeanBaseClosedEntry *be = &st->base_closed[place_base_slot(e, ep)];
            uint32_t stamp = (st->base_gen << 1) | (k->hidden ? 1u : 0u);
            if (be->term == e && be->params == ep &&
                (be->stamp >> 1) == st->base_gen && be->ty != PLACE_SEEN_MARK &&
                !(be->stamp & 1u) && k->hidden)
                return; /* Retain stronger non-hidden cross-wave entry. */
            *be = (LeanBaseClosedEntry){e, ep, ty, (uint32_t)k->count, stamp};
            uint32_t b = place_bloom_bit(e);
            st->base_bloom[b >> 6] |= UINT64_C(1) << (b & 63u);
            st->base_bloom_dirty = true;
        }
    }
}

static inline void place_closed_mark_seen(const LeanKernel *k, struct LeanPlaceState *st,
                                          LeanTerm e) {
    if (k->status || !st) return;
    LeanTerm ep = place_eff_params_1(k, e);
    if (!st->pers_closed)
        st->pers_closed = calloc(PLACE_PERS_SLOTS, sizeof(*st->pers_closed));
    if (st->pers_closed) {
        uint32_t ps = place_pers_pair(e, ep);
        uint32_t stamp = (st->pers_gen << 1) | (k->hidden ? 1u : 0u);
        LeanPersClosedEntry *p0 = &st->pers_closed[ps];
        LeanPersClosedEntry *p1 = &st->pers_closed[ps | 1u];
        if ((p0->term == e && p0->params == ep && (p0->stamp >> 1) == st->pers_gen &&
             (p0->ty != PLACE_SEEN_MARK || !(p0->stamp & 1u))) ||
            (p1->term == e && p1->params == ep && (p1->stamp >> 1) == st->pers_gen &&
             (p1->ty != PLACE_SEEN_MARK || !(p1->stamp & 1u)))) {
            /* Already cached with a real type or non-hidden seen mark. */
        } else if ((p0->stamp >> 1) != st->pers_gen || p0->ty == PLACE_SEEN_MARK) {
            *p0 = (LeanPersClosedEntry){e, ep, PLACE_SEEN_MARK, stamp};
        } else if ((p1->stamp >> 1) != st->pers_gen || p1->ty == PLACE_SEEN_MARK) {
            *p1 = (LeanPersClosedEntry){e, ep, PLACE_SEEN_MARK, stamp};
        }
    }
    if (k->wave_worker && st->base_closed && k->count <= UINT32_MAX &&
        e < k->terms->base_nodes && ep < k->terms->base_nodes) {
        LeanBaseClosedEntry *be = &st->base_closed[place_base_slot(e, ep)];
        if ((be->stamp >> 1) != st->base_gen) {
            uint32_t b = place_bloom_bit(e);
            uint32_t bstamp = (st->base_gen << 1) | (k->hidden ? 1u : 0u);
            *be = (LeanBaseClosedEntry){e, ep, PLACE_SEEN_MARK, (uint32_t)k->count, bstamp};
            st->base_bloom[b >> 6] |= UINT64_C(1) << (b & 63u);
            st->base_bloom_dirty = true;
        }
    }
}

static inline LeanTerm place_env_lookup_raw(const LeanPlaceCtx *pc,
                                            uint32_t anc, uint32_t drop, LeanTerm e) {
    LeanPlaceL1Entry *slot = &pc->st->env_l1[place_l1_slot(anc, drop, e)];
    if (slot->gen == pc->gen) {
        if (slot->anc == anc && slot->drop == drop && slot->term == e) {
            if ((slot->decl & PLACE_HIDDEN) && !pc->k->hidden) return 0;
            slot->decl = pc->decl | (slot->decl & PLACE_HIDDEN);
            return slot->val;
        }
        if (pc->st->env_ov.used) return tc_triple_get(&pc->st->env_ov, anc, drop, e);
    }
    return 0;
}

static inline void place_env_store_raw(LeanPlaceCtx *pc, uint32_t anc, uint32_t drop,
                                       LeanTerm e, LeanTerm val) {
    if (!val || pc->k->status) return;
    LeanPlaceL1Entry *slot = &pc->st->env_l1[place_l1_slot(anc, drop, e)];
    if (slot->gen != pc->gen || (slot->decl & ~PLACE_HIDDEN) != pc->decl ||
        (slot->anc == anc && slot->drop == drop && slot->term == e)) {
        *slot = (LeanPlaceL1Entry){anc, drop, e, pc->gen, val, pc->decl | (pc->k->hidden ? PLACE_HIDDEN : 0u)};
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
    if (slot->gen != pc->gen || ((slot->decl & ~PLACE_HIDDEN) != pc->decl &&
                                 (slot->anc != anc || slot->drop != drop || slot->term != e)))
        *slot = (LeanPlaceL1Entry){anc, drop, e, pc->gen, PLACE_SEEN_MARK,
                                   pc->decl | (pc->k->hidden ? PLACE_HIDDEN : 0u)};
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
static inline bool place_open_put_checked(LeanPlaceCtx *pc,
                                          uint32_t anc, uint32_t drop,
                                          LeanTerm e, LeanTerm ty) {
    LeanKernel *k = pc->k;
    if (!ty || ty == PLACE_SEEN_MARK || k->status) return false;
    if (pc->ln_mode) {
        if (place_has_fvars(k, ty)) return false;
    } else if (drop) {
        const TcNode *tn = tc_node_fast(k->terms, ty);
        if (!(tn->binder_flags & TC_INFO_KNOWN))
            (void)tc_locally_closed(k->terms, ty);
        if (place_unused_binders(k, ty, drop) < drop) return false;
    }
    place_env_store_raw(pc, anc, drop, e, ty);
    return true;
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
    return lean_term(k, tc_binder_instantiate_live(k->binder, body, args, count));
}

static LeanTerm place_infer(LeanPlaceCtx *pc, uint32_t depth, LeanTerm e);
static LeanTerm place_infer_only(LeanPlaceCtx *pc, uint32_t depth, LeanTerm e);
static bool place_form_only(LeanPlaceCtx *pc, uint32_t depth, LeanTerm type, LeanTerm *level_out);
static bool place_check(LeanPlaceCtx *pc, uint32_t depth, LeanTerm e, TcBinderPlace exp);

#ifndef LEAN_AUDIT_LCF
static LeanTerm place_scope_ln(LeanPlaceCtx *pc, uint32_t depth, const LeanTerm *fvs) {
    LeanKernel *k = pc->k;
    if (!depth) return k->nil;
    if (pc->frames[depth - 1u].scope) return pc->frames[depth - 1u].scope;
    uint32_t i = depth;
    while (i > 0u && !pc->frames[i - 1u].scope) --i;
    LeanTerm g = i ? pc->frames[i - 1u].scope : k->nil;
    for (; i < depth; ++i) {
        LeanPlaceFrame *f = &pc->frames[i];
        LeanTerm v = f->val;
        if (v) {
            if (i && place_has_fvars(k, v)) {
                if (!tc_binder_capture_prefixes(k->terms, fvs, i, NULL, &v) ||
                    place_has_fvars(k, v))
                    return 0;
            }
            g = define_local(k, g, k->prop, v);
        } else {
            g = extend(k, g, k->prop);
        }
        if (!g) return 0;
        f->scope = g;
    }
    return g;
}

static bool place_observe_ctx(LeanPlaceCtx *pc, uint32_t depth, LeanTerm expr,
                              LeanTerm *g_out, LeanTerm *expr_out) {
    LeanKernel *k = pc->k;
    if (!pc->ln_mode) {
        LeanTerm g = place_scope(pc, depth);
        if (!g) return false;
        *g_out = g;
        *expr_out = expr;
        return true;
    }
    if (!place_has_fvars(k, expr)) {
        *g_out = k->nil;
        *expr_out = expr;
        return true;
    }
    if (!depth) return false;
    LeanTerm local_fvs[64], *fvs = local_fvs;
    if (depth > 64u) {
        fvs = malloc((size_t)depth * sizeof(*fvs));
        if (!fvs) return false;
    }
    for (uint32_t i = 0u; i < depth; ++i) fvs[i] = pc->frames[i].fvar;
    LeanTerm g = place_scope_ln(pc, depth, fvs);
    LeanTerm e_db = expr;
    bool ok = g && tc_binder_capture_prefixes(k->terms, fvs, depth, NULL, &e_db) &&
              !place_has_fvars(k, e_db);
    if (fvs != local_fvs) free(fvs);
    if (!ok) return false;
    *g_out = g;
    *expr_out = e_db;
    return true;
}

#include "lean_place_whnf.inc"
#endif

static inline LeanTerm place_whnf_ctx(LeanPlaceCtx *pc, uint32_t depth, LeanTerm t) {
#ifndef LEAN_AUDIT_LCF
    return place_whnf(pc, depth, t);
#else
    LeanKernel *k = pc->k;
    LeanTerm g = place_scope(pc, depth);
    if (!g) return 0;
    LeanPlaceCtx *prev_active = pc->st->active;
    uint32_t prev_depth = pc->st->active_depth;
    pc->st->active = pc;
    pc->st->active_depth = depth;
    LeanTerm out = result(k, lean_whnf(k, g, t));
    pc->st->active = prev_active;
    pc->st->active_depth = prev_depth;
    return out;
#endif
}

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
            if (tag(k, got.body) == L_CONST && tag(k, exp.body) == L_CONST &&
                first(k, got.body) == first(k, exp.body) &&
                lean_levels_eq(k, second(k, got.body), second(k, exp.body)))
                return true;
        }
    }
    if (tc_binder_places_agree_live(k->binder, got, exp)) return true;
    LeanTerm gt = tc_binder_materialize_place(k->binder, got);
    if (!gt) return lean_fail(k, LEAN_RESOURCE, "place materialize");
    if (got_mat_out) *got_mat_out = gt;
    LeanTerm et = tc_binder_materialize_place(k->binder, exp);
    if (!et) return lean_fail(k, LEAN_RESOURCE, "place materialize");
    if (gt == et) return true;
    if (tag(k, gt) == L_SORT && tag(k, et) == L_SORT)
        return lean_level_eq(k, first(k, gt), first(k, et));
    if (tag(k, gt) == L_CONST && tag(k, et) == L_CONST &&
        first(k, gt) == first(k, et) &&
        lean_levels_eq(k, second(k, gt), second(k, et)))
        return true;
#ifndef LEAN_AUDIT_LCF
    return place_defeq(pc, depth, gt, et);
#else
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
#endif
}

static bool place_form_only(LeanPlaceCtx *pc, uint32_t depth, LeanTerm type, LeanTerm *level_out) {
    LeanKernel *k = pc->k;
    LeanTerm s = place_infer_only(pc, depth, type);
    if (!s) return false;
    if (tag(k, s) != L_SORT) {
        s = place_whnf_ctx(pc, depth, s);
        if (!s || tag(k, s) != L_SORT) return false;
    }
    if (level_out) *level_out = first(k, s);
    return true;
}

static LeanTerm place_infer_only_app(LeanPlaceCtx *pc, uint32_t depth, LeanTerm e, bool eclosed) {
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
        bool cclosed = eclosed || place_is_closed(k, cur);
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
            fty = place_whnf_ctx(pc, depth, fty);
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

typedef struct {
    LeanPlaceCtx *pc;
    uint32_t depth;
    LeanTerm e;
    LeanTerm out;
} PlaceInferOnlyHop;

static void place_infer_only_hop_run(void *ctx) {
    PlaceInferOnlyHop *h = (PlaceInferOnlyHop *)ctx;
    h->out = place_infer_only(h->pc, h->depth, h->e);
}

/* Trusted type synthesis for terms ALREADY proven well-typed (regularity). */
static LeanTerm place_infer_only(LeanPlaceCtx *pc, uint32_t depth, LeanTerm e) {
    LeanKernel *k = pc->k;
    if (!e || pc->ln_bailed || !lean_tick(k)) return 0;
    if (lean_stack_low(k)) {
        PlaceInferOnlyHop hop = {pc, depth, e, 0};
        return lean_stack_hop(k, place_infer_only_hop_run, &hop) ? hop.out : 0;
    }
    if (pc->ln_mode && place_is_fvar(pc, e))
        return place_fvar_dom(pc, e);
    LeanTag op = tag(k, e);
    switch (op) {
    case L_VAR: {
        if (pc->ln_mode) return 0;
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
    bool closed = place_is_closed(k, e);
    uint32_t anc = 0u, drop = 0u;
    LeanTerm cached = closed ? place_closed_get(k, pc->st, e, NULL)
                             : place_open_probe(pc, depth, e, NULL, &anc, &drop);
    if (cached) return cached;

    LeanTerm out = 0;
    switch (op) {
    case L_APP:
        out = place_infer_only_app(pc, depth, e, closed);
        break;
    case L_PI: {
        if (pc->ln_mode) {
            LeanTerm fvs[64], us[64];
            uint32_t cnt = 0u, d = depth;
            LeanTerm cur = e;
            while (tag(k, cur) == L_PI && cnt < 64u) {
                LeanTerm dom = domain(k, cur);
                if (cnt && !(dom = ln_open_term(pc, dom, fvs, cnt))) return 0;
                if (!place_form_only(pc, d, dom, &us[cnt])) return 0;
                if (!place_push_ln(pc, d, dom, 0)) return 0;
                fvs[cnt++] = pc->frames[d++].fvar;
                cur = body_of(k, cur);
            }
            if (!(cur = ln_open_term(pc, cur, fvs, cnt))) return 0;
            LeanTerm v = 0;
            if (!place_form_only(pc, d, cur, &v)) return 0;
            for (uint32_t i = cnt; i-- > 0u && v; )
                v = lean_product_level(k, us[i], v);
            out = v ? sort(k, v) : 0;
            break;
        }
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
        if (pc->ln_mode) {
            LeanTerm fvs[64], doms[64];
            uint32_t cnt = 0u, d = depth;
            LeanTerm cur = e;
            bool any_dom_fvar = false;
            while (tag(k, cur) == L_LAM && cnt < 64u) {
                LeanTerm dom = domain(k, cur);
                if (cnt && !(dom = ln_open_term(pc, dom, fvs, cnt))) return 0;
                if (cnt && place_has_fvars(k, dom)) any_dom_fvar = true;
                if (!place_push_ln(pc, d, dom, 0)) return 0;
                doms[cnt] = dom;
                fvs[cnt++] = pc->frames[d++].fvar;
                cur = body_of(k, cur);
            }
            if (!(cur = ln_open_term(pc, cur, fvs, cnt))) return 0;
            LeanTerm bty = place_infer_only(pc, d, cur);
            if (!bty) return 0;
            if (any_dom_fvar || place_has_fvars(k, bty)) {
                if (!tc_binder_capture_prefixes(k->terms, fvs, cnt, any_dom_fvar ? doms : NULL, &bty))
                    return 0;
            }
            out = bty;
            for (uint32_t i = cnt; i-- > 0u && out; )
                out = pi(k, doms[i], out);
            break;
        }
        LeanTerm dom = domain(k, e), body = body_of(k, e);
        if (!place_push(pc, depth, dom, 0)) return 0;
        LeanTerm bty = place_infer_only(pc, depth + 1u, body);
        out = bty ? pi(k, dom, bty) : 0;
        break;
    }
    case L_LET: {
        if (pc->ln_mode) {
            LeanTerm fvs[64], vals[64];
            uint32_t cnt = 0u, d = depth;
            LeanTerm cur = e;
            while (tag(k, cur) == L_LET && cnt < 64u) {
                LeanTerm dom = first(k, cur), val = second(k, cur);
                if (cnt) {
                    if (!(dom = ln_open_term(pc, dom, fvs, cnt))) return 0;
                    if (!(val = ln_open_term(pc, val, fvs, cnt))) return 0;
                }
                if (!place_push_ln(pc, d, dom, val)) return 0;
                vals[cnt] = val;
                fvs[cnt++] = pc->frames[d++].fvar;
                cur = body_of(k, cur);
            }
            if (!(cur = ln_open_term(pc, cur, fvs, cnt))) return 0;
            LeanTerm bty = place_infer_only(pc, d, cur);
            if (!bty) return 0;
            for (uint32_t i = cnt; i-- > 0u && bty && place_has_fvars(k, bty); ) {
                LeanTerm cap = bty;
                if (!tc_binder_capture_prefixes(k->terms, &fvs[i], 1u, NULL, &cap)) return 0;
                bty = (cap == bty) ? bty : lean_term(k, tc_binder_substitute(k->binder, cap, vals[i]));
            }
            out = bty;
            break;
        }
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
            obj_ty = place_whnf_ctx(pc, depth, obj_ty);
            if (!obj_ty) return 0;
        }
        out = lean_field_type(k, obj, obj_ty, family, idx, NULL);
        break;
    }
    default:
        return 0;
    }
    if (out && !k->status && !pc->ln_bailed) {
        if (closed) {
            if (place_is_closed(k, out)) place_closed_put(k, e, out);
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
        s = place_whnf_ctx(pc, depth, s);
        if (!s || tag(k, s) != L_SORT) return false;
    }
    if (level_out) *level_out = first(k, s);
    return true;
}

static LeanTerm place_infer_app(LeanPlaceCtx *pc, uint32_t depth, LeanTerm e, bool eclosed) {
    LeanKernel *k = pc->k;
    LeanTerm local_args[64], *args = local_args;
    LeanTerm local_nodes[64], *nodes = local_nodes;
    uint32_t cap = 64u, n = 0u;
    LeanTerm cur = e;
    bool cur_seen_only = false;
    LeanTerm cur_cached = 0;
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
        bool cclosed = eclosed || place_is_closed(k, cur);
        bool cseen = false;
        LeanTerm chit = cclosed ? place_closed_get(k, pc->st, cur, &cseen)
                                : place_open_probe(pc, depth, cur, &cseen, NULL, NULL);
        if (chit) {
            cur_cached = chit;
            break;
        }
        if (cseen) {
            cur_seen_only = true;
            break;
        }
    }
    for (uint32_t l = 0, r = n - 1u; l < r; ++l, --r) {
        LeanTerm tmp = args[l]; args[l] = args[r]; args[r] = tmp;
        tmp = nodes[l]; nodes[l] = nodes[r]; nodes[r] = tmp;
    }
    LeanTerm fty = 0;
    if (cur_cached) {
        fty = cur_cached;
    } else if (cur_seen_only) {
        fty = place_infer_only(pc, depth, cur);
    } else if (tag(k, cur) == L_CONST) {
        const LeanDecl *d = lean_reference(k, first(k, cur));
        fty = d ? lean_instantiate(k, d->type, d->params, second(k, cur)) : 0;
    } else {
        fty = place_infer(pc, depth, cur);
    }
    uint32_t pos = 0u;
    while (fty && pos < n) {
        if (tag(k, fty) != L_PI) {
            fty = place_whnf_ctx(pc, depth, fty);
            if (!fty || tag(k, fty) != L_PI) { fty = 0; break; }
        }
        uint32_t start = pos;
        LeanTerm cur_pi = fty;
        while (pos < n && tag(k, cur_pi) == L_PI) {
            TcLeadingItems pi_items = tc_binary_items(k->terms, cur_pi);
            TcBinderPlace dom_place = (pos == start)
                ? place_term(pi_items.first)
                : place_norm(k, (TcBinderPlace){
                      pi_items.first, args + start, pos - start, 0u, 0u
                  });
            if (!place_check(pc, depth, args[pos], dom_place)) { fty = 0; break; }
            if (pos + 1u < n && !k->status) {
                LeanTerm pnode = nodes[pos];
                if (eclosed || place_is_closed(k, pnode)) {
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
    bool cur_seen_only = false;
    LeanTerm cur_cached = 0;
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
        bool cclosed = eclosed || place_is_closed(k, cur);
        bool cseen = false;
        LeanTerm chit = cclosed ? place_closed_get(k, pc->st, cur, &cseen)
                                : place_open_probe(pc, depth, cur, &cseen, NULL, NULL);
        if (chit) {
            cur_cached = chit;
            break;
        }
        if (cseen) {
            cur_seen_only = true;
            break;
        }
    }
    for (uint32_t l = 0, r = n - 1u; l < r; ++l, --r) {
        LeanTerm tmp = args[l]; args[l] = args[r]; args[r] = tmp;
        tmp = nodes[l]; nodes[l] = nodes[r]; nodes[r] = tmp;
    }
    LeanTerm fty = 0;
    if (cur_cached) {
        fty = cur_cached;
    } else if (cur_seen_only) {
        fty = place_infer_only(pc, depth, cur);
    } else if (tag(k, cur) == L_CONST) {
        const LeanDecl *d = lean_reference(k, first(k, cur));
        fty = d ? lean_instantiate(k, d->type, d->params, second(k, cur)) : 0;
    } else {
        fty = place_infer(pc, depth, cur);
    }
    uint32_t pos = 0u;
    bool ok = false;
    while (fty && pos < n) {
        if (tag(k, fty) != L_PI) {
            fty = place_whnf_ctx(pc, depth, fty);
            if (!fty || tag(k, fty) != L_PI) { fty = 0; break; }
        }
        uint32_t start = pos;
        LeanTerm cur_pi = fty;
        while (pos < n && tag(k, cur_pi) == L_PI) {
            TcLeadingItems pi_items = tc_binary_items(k->terms, cur_pi);
            TcBinderPlace dom_place = (pos == start)
                ? place_term(pi_items.first)
                : place_norm(k, (TcBinderPlace){
                      pi_items.first, args + start, pos - start, 0u, 0u
                  });
            if (!place_check(pc, depth, args[pos], dom_place)) { fty = 0; break; }
            if (pos + 1u < n && !k->status) {
                LeanTerm pnode = nodes[pos];
                if (eclosed || place_is_closed(k, pnode)) {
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
                    if (place_is_closed(k, got_mat)) {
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
        obj_ty = place_whnf_ctx(pc, depth, obj_ty);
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

typedef struct {
    LeanPlaceCtx *pc;
    uint32_t depth;
    LeanTerm e;
    LeanTerm out;
} PlaceInferHop;

static void place_infer_hop_run(void *ctx) {
    PlaceInferHop *h = (PlaceInferHop *)ctx;
    h->out = place_infer(h->pc, h->depth, h->e);
}

static LeanTerm place_infer(LeanPlaceCtx *pc, uint32_t depth, LeanTerm e) {
    LeanKernel *k = pc->k;
    if (!e || pc->ln_bailed || !lean_tick(k)) return 0;
    if (lean_stack_low(k)) {
        PlaceInferHop hop = {pc, depth, e, 0};
        return lean_stack_hop(k, place_infer_hop_run, &hop) ? hop.out : 0;
    }
    if (pc->ln_mode && place_is_fvar(pc, e))
        return place_fvar_dom(pc, e);
    LeanTag op = tag(k, e);
    switch (op) {
    case L_VAR: {
        if (pc->ln_mode) return 0;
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
    bool closed = place_is_closed(k, e);
    uint32_t anc = 0u, drop = 0u;
    LeanTerm cached = closed ? place_closed_get(k, pc->st, e, NULL)
                             : place_open_probe(pc, depth, e, NULL, &anc, &drop);
    if (cached) return cached;

    LeanTerm out = 0;
    switch (op) {
    case L_APP:
        out = place_infer_app(pc, depth, e, closed);
        break;
    case L_PI: {
        if (pc->ln_mode) {
            LeanTerm fvs[64], us[64];
            uint32_t cnt = 0u, d = depth;
            LeanTerm cur = e;
            while (tag(k, cur) == L_PI && cnt < 64u) {
                LeanTerm dom = domain(k, cur);
                if (cnt && !(dom = ln_open_term(pc, dom, fvs, cnt))) return 0;
                if (!place_form(pc, d, dom, &us[cnt])) return 0;
                if (!place_push_ln(pc, d, dom, 0)) return 0;
                fvs[cnt++] = pc->frames[d++].fvar;
                cur = body_of(k, cur);
            }
            if (!(cur = ln_open_term(pc, cur, fvs, cnt))) return 0;
            LeanTerm v = 0;
            if (!place_form(pc, d, cur, &v)) return 0;
            for (uint32_t i = cnt; i-- > 0u && v; )
                v = lean_product_level(k, us[i], v);
            out = v ? sort(k, v) : 0;
            break;
        }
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
        if (pc->ln_mode) {
            LeanTerm fvs[64], doms[64];
            uint32_t cnt = 0u, d = depth;
            LeanTerm cur = e;
            bool any_dom_fvar = false;
            while (tag(k, cur) == L_LAM && cnt < 64u) {
                LeanTerm dom = domain(k, cur);
                if (cnt && !(dom = ln_open_term(pc, dom, fvs, cnt))) return 0;
                if (!place_form(pc, d, dom, NULL)) return 0;
                if (cnt && place_has_fvars(k, dom)) any_dom_fvar = true;
                if (!place_push_ln(pc, d, dom, 0)) return 0;
                doms[cnt] = dom;
                fvs[cnt++] = pc->frames[d++].fvar;
                cur = body_of(k, cur);
            }
            if (!(cur = ln_open_term(pc, cur, fvs, cnt))) return 0;
            LeanTerm bty = place_infer(pc, d, cur);
            if (!bty) return 0;
            if (any_dom_fvar || place_has_fvars(k, bty)) {
                if (!tc_binder_capture_prefixes(k->terms, fvs, cnt, any_dom_fvar ? doms : NULL, &bty))
                    return 0;
            }
            out = bty;
            for (uint32_t i = cnt; i-- > 0u && out; )
                out = pi(k, doms[i], out);
            break;
        }
        LeanTerm dom = domain(k, e), body = body_of(k, e);
        if (!place_form(pc, depth, dom, NULL)) return 0;
        if (!place_push(pc, depth, dom, 0)) return 0;
        LeanTerm bty = place_infer(pc, depth + 1u, body);
        out = bty ? pi(k, dom, bty) : 0;
        break;
    }
    case L_LET: {
        if (pc->ln_mode) {
            LeanTerm fvs[64], vals[64];
            uint32_t cnt = 0u, d = depth;
            LeanTerm cur = e;
            while (tag(k, cur) == L_LET && cnt < 64u) {
                LeanTerm dom = first(k, cur), val = second(k, cur);
                if (cnt) {
                    if (!(dom = ln_open_term(pc, dom, fvs, cnt))) return 0;
                    if (!(val = ln_open_term(pc, val, fvs, cnt))) return 0;
                }
                if (!place_form(pc, d, dom, NULL)) return 0;
                if (!place_check(pc, d, val, place_term(dom))) return 0;
                if (!place_push_ln(pc, d, dom, val)) return 0;
                vals[cnt] = val;
                fvs[cnt++] = pc->frames[d++].fvar;
                cur = body_of(k, cur);
            }
            if (!(cur = ln_open_term(pc, cur, fvs, cnt))) return 0;
            LeanTerm bty = place_infer(pc, d, cur);
            if (!bty) return 0;
            for (uint32_t i = cnt; i-- > 0u && bty && place_has_fvars(k, bty); ) {
                LeanTerm cap = bty;
                if (!tc_binder_capture_prefixes(k->terms, &fvs[i], 1u, NULL, &cap)) return 0;
                bty = (cap == bty) ? bty : lean_term(k, tc_binder_substitute(k->binder, cap, vals[i]));
            }
            out = bty;
            break;
        }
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
    if (out && !k->status && !pc->ln_bailed) {
        if (closed) {
            if (place_is_closed(k, out)) place_closed_put(k, e, out);
        } else {
            place_open_put_synth(pc, anc, drop, e, out);
        }
    }
    return out;
}

static bool place_check_ln_binders(LeanPlaceCtx *pc, uint32_t depth, LeanTerm e,
                                   TcBinderPlace exp) {
    LeanKernel *k = pc->k;
    exp = place_norm(k, exp);
    if (exp.cut || exp.lift || exp.count > 64u) {
        LeanTerm et = tc_binder_materialize_place(k->binder, exp);
        if (!et) return lean_fail(k, LEAN_RESOURCE, "place materialize");
        exp = place_term(et);
    }
    LeanTerm val_fvs[64], exp_args[64];
    uint32_t vcount = 0u, ecount = exp.count, d = depth;
    if (ecount) memcpy(exp_args, exp.arguments, (size_t)ecount * sizeof(*exp_args));
    LeanTerm cur_e = e, exp_body = exp.body;
    for (;;) {
        LeanTag op = tag(k, cur_e);
        if (op != L_LAM && op != L_LET) break;
        if (vcount == 64u) {
            cur_e = ln_open_term(pc, cur_e, val_fvs, vcount);
            if (!cur_e) return false;
            vcount = 0u;
        }
        if (op == L_LAM) {
            TcBinderPlace ce = place_norm(k, (TcBinderPlace){
                exp_body, ecount ? exp_args : NULL, ecount, 0u, 0u
            });
            if (tag(k, ce.body) != L_PI) {
                LeanTerm et = tc_binder_materialize_place(k->binder, ce);
                if (!et) return lean_fail(k, LEAN_RESOURCE, "place materialize");
                if (tag(k, et) != L_PI) {
                    et = place_whnf_ctx(pc, d, et);
                    if (!et || tag(k, et) != L_PI) return false;
                }
                exp_body = et;
                ecount = 0u;
            } else {
                exp_body = ce.body;
                if (!ce.count) ecount = 0u;
            }
            if (ecount == 64u) {
                LeanTerm et = tc_binder_materialize_place(k->binder, (TcBinderPlace){
                    exp_body, exp_args, ecount, 0u, 0u
                });
                if (!et || tag(k, et) != L_PI) return false;
                exp_body = et;
                ecount = 0u;
            }
            TcLeadingItems pi_items = tc_binary_items(k->terms, exp_body);
            TcLeadingItems lam_items = tc_binary_items(k->terms, cur_e);
            LeanTerm ldom = lam_items.first;
            if (vcount && !(ldom = ln_open_term(pc, ldom, val_fvs, vcount))) return false;
            TcBinderPlace pdom_place = place_norm(k, (TcBinderPlace){
                pi_items.first, ecount ? exp_args : NULL, ecount, 0u, 0u
            });
            bool dom_same = (!pdom_place.count && !pdom_place.lift && ldom == pdom_place.body) ||
                            tc_binder_places_agree_live(k->binder, place_term(ldom), pdom_place);
            if (!dom_same) {
                if (!place_form(pc, d, ldom, NULL)) return false;
                if (!place_eq(pc, d, place_term(ldom), pdom_place, NULL)) return false;
            }
            if (!place_push_ln(pc, d, ldom, 0)) return false;
            LeanTerm fv = pc->frames[d++].fvar;
            val_fvs[vcount++] = fv;
            exp_args[ecount++] = fv;
            exp_body = first(k, pi_items.second);
            cur_e = first(k, lam_items.second);
        } else {
            LeanTerm dom = first(k, cur_e), val = second(k, cur_e), body = body_of(k, cur_e);
            if (vcount) {
                if (!(dom = ln_open_term(pc, dom, val_fvs, vcount))) return false;
                if (!(val = ln_open_term(pc, val, val_fvs, vcount))) return false;
            }
            if (!place_form(pc, d, dom, NULL)) return false;
            if (!place_check(pc, d, val, place_term(dom))) return false;
            if (!place_push_ln(pc, d, dom, val)) return false;
            val_fvs[vcount++] = pc->frames[d++].fvar;
            cur_e = body;
        }
    }
    if (vcount && !(cur_e = ln_open_term(pc, cur_e, val_fvs, vcount))) return false;
    TcBinderPlace final_exp = place_norm(k, (TcBinderPlace){
        exp_body, ecount ? exp_args : NULL, ecount, 0u, 0u
    });
    return place_check(pc, d, cur_e, final_exp);
}

typedef struct {
    LeanPlaceCtx *pc;
    uint32_t depth;
    LeanTerm e;
    TcBinderPlace exp;
    bool out;
} PlaceCheckHop;

static void place_check_hop_run(void *ctx) {
    PlaceCheckHop *h = (PlaceCheckHop *)ctx;
    h->out = place_check(h->pc, h->depth, h->e, h->exp);
}

static bool place_check(LeanPlaceCtx *pc, uint32_t depth, LeanTerm e, TcBinderPlace exp) {
    LeanKernel *k = pc->k;
    if (!e || pc->ln_bailed || !lean_tick(k)) return false;
    if (lean_stack_low(k)) {
        PlaceCheckHop hop = {pc, depth, e, exp, false};
        return lean_stack_hop(k, place_check_hop_run, &hop) && hop.out;
    }
    if (pc->ln_mode && place_is_fvar(pc, e)) {
        LeanTerm fdom = place_fvar_dom(pc, e);
        return fdom && place_eq(pc, depth, place_term(fdom), exp, NULL);
    }
    LeanTag op = tag(k, e);
    switch (op) {
    case L_VAR: {
        if (pc->ln_mode) return false;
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

    bool closed = place_is_closed(k, e);
    bool seen = false;
    uint32_t anc = 0u, drop = 0u;
    LeanTerm cached = closed ? place_closed_get(k, pc->st, e, &seen)
                             : place_open_probe(pc, depth, e, &seen, &anc, &drop);
    if (cached)
        return place_eq(pc, depth, place_term(cached), exp, NULL);

    if (seen) {
        /* Visit 1 already succeeded and proved e well-typed at (anc, drop);
         * synthesize e's type directly on Visit 2 and cache it for Visits 3+. */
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
        if (pc->ln_mode) {
            ok = place_check_ln_binders(pc, depth, e, exp);
            break;
        }
        exp = place_norm(k, exp);
        if (tag(k, exp.body) != L_PI) {
            LeanTerm et = tc_binder_materialize_place(k->binder, exp);
            if (!et) return lean_fail(k, LEAN_RESOURCE, "place materialize");
            if (tag(k, et) != L_PI) {
                et = place_whnf_ctx(pc, depth, et);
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
                        tc_binder_places_agree_live(k->binder, place_term(ldom), pdom_place);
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
        if (pc->ln_mode) {
            ok = place_check_ln_binders(pc, depth, e, exp);
            break;
        }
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
    if (ok && !k->status && !pc->ln_bailed) {
        if (!stored && !exp.count && !exp.lift) {
            if (closed) {
                if (place_is_closed(k, exp.body)) {
                    place_closed_put(k, e, exp.body);
                    stored = true;
                }
            } else {
                stored = place_open_put_checked(pc, anc, drop, e, exp.body);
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

static bool place_ctx_init(LeanPlaceCtx *pc, LeanKernel *k, bool new_decl, bool want_ln) {
    struct LeanPlaceState *st = k->place_state;
    if (!st) {
        st = calloc(1u, sizeof(*st));
        if (!st) return lean_fail(k, LEAN_RESOURCE, "place state");
        k->place_state = st;
    }
    if (st->last_graph_stamp != k->graph.stamp ||
        st->last_collection != k->terms->collections) {
        if (st->closed_bloom_dirty) {
            memset(st->closed_bloom, 0, sizeof(st->closed_bloom));
            st->closed_bloom_dirty = false;
        }
        st->closed_bloom_valid = (k->graph.place_closed.used == 0);
        st->last_graph_stamp = k->graph.stamp;
        st->last_collection = k->terms->collections;
    }
    if (!st->pers_gen ||
        st->pers_rollback_gen != k->rollback_gen ||
        st->pers_collection != k->terms->collections ||
        st->pers_version != k->version ||
        st->pers_policy != k->policy ||
        st->pers_skipped != k->skipped_literals ||
        st->pers_quot != k->quot_seen ||
        k->count < st->pers_last_count) {
        if (++st->pers_gen >= (UINT32_C(1) << 27)) {
            if (st->pers_closed)
                memset(st->pers_closed, 0, PLACE_PERS_SLOTS * sizeof(*st->pers_closed));
#ifndef LEAN_AUDIT_LCF
            place_conv_on_pers_rollover(st);
#endif
            st->pers_gen = 1u;
        }
        st->pers_rollback_gen = k->rollback_gen;
        st->pers_collection = k->terms->collections;
        st->pers_version = k->version;
        st->pers_policy = k->policy;
        st->pers_skipped = k->skipped_literals;
        st->pers_quot = k->quot_seen;
    }
    st->pers_last_count = k->count;
    if (k->wave_worker &&
        (st->base_rollback_gen != k->rollback_gen ||
         st->base_version != k->version || st->base_policy != k->policy ||
         st->base_skipped != k->skipped_literals || st->base_quot != k->quot_seen ||
         !st->base_gen)) {
        lean_place_invalidate_base(k);
        st->base_rollback_gen = k->rollback_gen;
        st->base_version = k->version;
        st->base_policy = k->policy;
        st->base_skipped = k->skipped_literals;
        st->base_quot = k->quot_seen;
    }
    bool col_changed = want_ln && (!st->fvar_tag || st->fvar_tag_collection != k->terms->collections);
    if (new_decl) {
        clear_triple_ov(&st->env_ov);
        clear_triple_ov(&st->scope_ov);
        if (++st->decl == PLACE_GEN_LIMIT) {
            st->decl = 1u;
            st->gen = PLACE_GEN_LIMIT - 1u; /* all tables are emptied below */
        }
    } else if (!st->decl) {
        st->decl = 1u;
    }
    /* The names of the variables last as long as the term numbers do. Only the walk with indices begins anew. */
    bool stale = !want_ln || st->gen_pers != st->pers_gen || st->next_scope_id >= PLACE_FVARS ||
                 st->gen == PLACE_GEN_LIMIT - 1u;
    if ((new_decl && stale) || !st->gen || st->gen_ln_mode != want_ln || col_changed) {
        st->gen_pers = st->pers_gen;
        if (++st->gen >= PLACE_GEN_LIMIT) {
            memset(st->env_l1, 0, sizeof(st->env_l1));
            memset(st->scope_l1, 0, sizeof(st->scope_l1));
            if (st->fvar_defs) memset(st->fvar_defs, 0, (size_t)st->fvar_cap * sizeof(*st->fvar_defs));
#ifndef LEAN_AUDIT_LCF
            place_conv_on_gen_rollover(st);
#endif
            st->gen = 1u;
        }
        st->next_scope_id = 0u;
        st->gen_ln_mode = want_ln;
        clear_triple_ov(&st->env_ov);
        clear_triple_ov(&st->scope_ov);
        if (st->fvar_cap > 4096u) {
            free(st->fvar_defs);
            st->fvar_defs = NULL;
            st->fvar_cap = 0u;
        }
    }
    if (col_changed) {
        st->fvar_tag = lean_term(k, tc_binding(k->terms, TC_BINDER_NAME));
        if (!st->fvar_tag) return false;
        st->fvar_tag_collection = k->terms->collections;
    }
    pc->k = k;
    pc->st = st;
    pc->frames = pc->local_frames;
    pc->cap = (uint32_t)(sizeof(pc->local_frames) / sizeof(pc->local_frames[0]));
    pc->gen = st->gen;
    pc->decl = st->decl;
    pc->ln_mode = want_ln;
    pc->ln_bailed = false;
    pc->ln_open_nodes = 0u;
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
    return st && st->active && !st->active->ln_mode && st->active->gen == st->gen;
}

/* Called from lean_proof_equality only when an active DB place_check/place_form
 * guarantees both comparison endpoints are already well-typed. */
LeanTerm lean_place_infer_in_scope(LeanKernel *k, LeanTerm g, LeanTerm term) {
    if (!term) return 0;
    struct LeanPlaceState *st = k->place_state;
    if (!st || !st->active || st->active->ln_mode || st->active->gen != st->gen) return 0;
    bool closed = place_is_closed(k, term);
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
    if (!place_ctx_init(&pc, k, false, false)) return 0;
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
    if (!st || !st->active || st->active->ln_mode || st->active->gen != st->gen) return false;
    bool closed = place_is_closed(k, type);
    if (!closed) {
        LeanPlaceCtx *ac = st->active;
        uint32_t ad = st->active_depth;
        if (ad && ac->frames[ad - 1u].scope == g)
            return place_form_only(ac, ad, type, level_out);
    }
    LeanPlaceCtx pc;
    if (!place_ctx_init(&pc, k, false, false)) return false;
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
    if (place_is_closed(k, term)) return place_closed_get(k, st, term, NULL);
    if (st && st->active && !st->active->ln_mode && st->active->gen == st->gen) {
        const LeanPlaceCtx *ac = st->active;
        uint32_t ad = st->active_depth;
        if (ad && ac->frames[ad - 1u].scope == g)
            return place_open_probe(ac, ad, term, NULL, NULL, NULL);
    }
    return 0;
}

bool lean_place_formation(LeanKernel *k, LeanTerm type, LeanTerm *level_out) {
    LeanPlaceCtx pc;
#ifndef LEAN_AUDIT_LCF
    bool want_ln = place_is_closed(k, type);
#else
    bool want_ln = false;
#endif
    if (!place_ctx_init(&pc, k, true, want_ln)) return false;
    bool ok = place_form(&pc, 0u, type, level_out) && k->status == LEAN_ACCEPT;
    bool bailed = !ok && pc.ln_bailed && k->status == LEAN_ACCEPT;
    if (!ok) {
        k->observed = 0;
        (void)lean_take_observation_request(k);
    }
    place_ctx_fini(&pc);
    if (bailed) {
        if (!place_ctx_init(&pc, k, true, false)) return false;
        ok = place_form(&pc, 0u, type, level_out) && k->status == LEAN_ACCEPT;
        if (!ok) {
            k->observed = 0;
            (void)lean_take_observation_request(k);
        }
        place_ctx_fini(&pc);
    }
    return ok;
}

bool lean_place_check(LeanKernel *k, LeanTerm term, LeanTerm expected) {
    LeanPlaceCtx pc;
#ifndef LEAN_AUDIT_LCF
    bool want_ln = place_is_closed(k, term) && place_is_closed(k, expected);
#else
    bool want_ln = false;
#endif
    if (!place_ctx_init(&pc, k, false, want_ln)) return false;
    bool ok = place_check(&pc, 0u, term, place_term(expected)) && k->status == LEAN_ACCEPT;
    bool bailed = !ok && pc.ln_bailed && k->status == LEAN_ACCEPT;
    if (!ok) {
        k->observed = 0;
        (void)lean_take_observation_request(k);
    }
    place_ctx_fini(&pc);
    if (bailed) {
        if (!place_ctx_init(&pc, k, true, false)) return false;
        ok = place_check(&pc, 0u, term, place_term(expected)) && k->status == LEAN_ACCEPT;
        if (!ok) {
            k->observed = 0;
            (void)lean_take_observation_request(k);
        }
        place_ctx_fini(&pc);
    }
    return ok;
}
