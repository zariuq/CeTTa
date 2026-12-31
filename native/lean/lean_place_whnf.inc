/* Verdict-only place-native WHNF and DefEq engine over CeTTa's shared
 * TcTerms, TcBinder, LeanPlaceCtx, CettaMamPlaceHead, and MAM context
 * strengthening / irrelevant-argument algebra.
 *
 * Included by lean_place.c strictly under #ifndef LEAN_AUDIT_LCF when
 * place_mode is active. Produces zero LeanStep allocations, zero L_SCOPE
 * linked-list builds (materializing place_scope lazily only for ground
 * lean_observe reflection), and zero unshift_sub allocations (keying
 * 2-way epoch-stamped L2 caches directly by canonical (anc, drop)).
 * Closed base-only entries persist across parallel waves via base_gen. */

typedef struct {
    uint32_t anc, drop;
    LeanTerm term, val;
    uint32_t stamp; /* (gen << 1) | hidden */
} PlaceWhnfEntry;

typedef struct {
    uint32_t anc, drop;
    LeanTerm a, b;
    uint32_t stamp; /* (gen << 3) | (hidden << 2) | res (1=EQ, 2=NEQ) */
} PlaceDefEqEntry;

typedef struct {
    LeanTerm term, val;
    uint32_t stamp; /* (gen << 1) | hidden */
} PlaceUnfoldEntry;

typedef struct {
    uint32_t anc, drop;
    LeanTerm a, b;
    uint32_t gen, spent;
} PlaceUnfinEntry;

typedef struct {
    uint32_t anc, drop;
    LeanTerm ty;
    uint32_t stamp; /* (gen << 3) | (hidden << 2) | res (1=UNIT, 2=NONUNIT) */
} PlaceUnitEntry;

typedef struct {
    LeanTerm term, params, val;
    uint32_t min_count;
    uint32_t stamp; /* (base_gen << 1) | hidden */
} PlaceBaseWhnfEntry;

typedef struct {
    LeanTerm a, b, params;
    uint32_t min_count;
    uint32_t stamp; /* (base_gen << 1) | hidden (EQ only) */
} PlaceBaseDefEqEntry;

typedef struct {
    uint32_t anc, drop;
    LeanTerm term, val;
    uint32_t stamp; /* (gen << 3) | (mode << 1) | hidden; val == term means irreducible */
} PlaceHeadEntry;

typedef struct {
    LeanTerm term, params, val;
    uint32_t min_count;
    uint32_t stamp; /* (base_gen << 3) | (mode << 1) | hidden */
} PlaceBaseHeadEntry;

typedef struct {
    LeanTerm term, val;
    uint32_t min_count;
    uint32_t stamp; /* (base_gen << 1) | hidden */
} PlaceBaseUnfoldEntry;

typedef struct PlaceExpansion {
    uint32_t depth;
    LeanTerm left, right;
    struct PlaceExpansion *parent;
} PlaceExpansion;

enum {
    PLACE_WHNF_SLOTS = 32768u,
    PLACE_WHNF_MASK = PLACE_WHNF_SLOTS - 1u,
    PLACE_DEFEQ_SLOTS = 32768u,
    PLACE_DEFEQ_MASK = PLACE_DEFEQ_SLOTS - 1u,
    PLACE_HEAD_SLOTS = 32768u,
    PLACE_HEAD_MASK = PLACE_HEAD_SLOTS - 1u,
    PLACE_UNFOLD_SLOTS = 16384u,
    PLACE_UNFOLD_MASK = PLACE_UNFOLD_SLOTS - 1u,
    PLACE_UNFIN_SLOTS = 8192u,
    PLACE_UNFIN_MASK = PLACE_UNFIN_SLOTS - 1u,
    PLACE_UNIT_SLOTS = 1024u,
    PLACE_UNIT_MASK = PLACE_UNIT_SLOTS - 1u,
    PLACE_BASE_WHNF_SLOTS = 16384u,
    PLACE_BASE_WHNF_MASK = PLACE_BASE_WHNF_SLOTS - 1u,
    PLACE_BASE_DEFEQ_SLOTS = 16384u,
    PLACE_BASE_DEFEQ_MASK = PLACE_BASE_DEFEQ_SLOTS - 1u,
    PLACE_BASE_HEAD_SLOTS = 16384u,
    PLACE_BASE_HEAD_MASK = PLACE_BASE_HEAD_SLOTS - 1u,
    PLACE_BASE_UNFOLD_SLOTS = 8192u,
    PLACE_BASE_UNFOLD_MASK = PLACE_BASE_UNFOLD_SLOTS - 1u
};

typedef struct PlaceConvTables {
    PlaceWhnfEntry whnf_l1[PLACE_WHNF_SLOTS];
    PlaceDefEqEntry defeq_l1[PLACE_DEFEQ_SLOTS];
    PlaceHeadEntry head_l1[PLACE_HEAD_SLOTS];
    PlaceUnfoldEntry unfold_l1[PLACE_UNFOLD_SLOTS];
    PlaceUnfinEntry unfin_l1[PLACE_UNFIN_SLOTS];
    PlaceUnitEntry unit_l1[PLACE_UNIT_SLOTS];
    PlaceBaseWhnfEntry *base_whnf;
    PlaceBaseDefEqEntry *base_defeq;
    PlaceBaseHeadEntry *base_head;
    PlaceBaseUnfoldEntry *base_unfold;
    PlaceDefEqEntry *neg_ov;
    uint32_t neg_ov_cap;
    uint32_t neg_ov_used;
    uint32_t neg_ov_gen;
    uint32_t exp_gen;
    PlaceExpansion *expanding;
} PlaceConvTables;

static inline uint32_t place_next_exp_gen(PlaceConvTables *cv) {
    uint32_t next = (cv->exp_gen + 1u) & ((UINT32_C(1) << 27) - 1u);
    if (!next) {
        memset(cv->whnf_l1, 0, sizeof(cv->whnf_l1));
        memset(cv->defeq_l1, 0, sizeof(cv->defeq_l1));
        memset(cv->head_l1, 0, sizeof(cv->head_l1));
        next = 1u;
    }
    cv->exp_gen = next;
    return (UINT32_C(1) << 27) | next;
}

static void place_conv_free(struct LeanPlaceState *st) {
    if (!st || !st->conv) return;
    free(st->conv->base_whnf);
    free(st->conv->base_defeq);
    free(st->conv->base_head);
    free(st->conv->base_unfold);
    free(st->conv->neg_ov);
    free(st->conv);
    st->conv = NULL;
}

static void place_conv_invalidate_base(struct LeanPlaceState *st, bool rollover) {
    if (!st || !st->conv || !rollover) return;
    if (st->conv->base_whnf)
        memset(st->conv->base_whnf, 0, PLACE_BASE_WHNF_SLOTS * sizeof(*st->conv->base_whnf));
    if (st->conv->base_defeq)
        memset(st->conv->base_defeq, 0, PLACE_BASE_DEFEQ_SLOTS * sizeof(*st->conv->base_defeq));
    if (st->conv->base_head)
        memset(st->conv->base_head, 0, PLACE_BASE_HEAD_SLOTS * sizeof(*st->conv->base_head));
    if (st->conv->base_unfold)
        memset(st->conv->base_unfold, 0, PLACE_BASE_UNFOLD_SLOTS * sizeof(*st->conv->base_unfold));
}

static bool place_conv_ensure(LeanKernel *k, struct LeanPlaceState *st) {
    if (st->conv) return true;
    st->conv = calloc(1u, sizeof(*st->conv));
    if (!st->conv) return lean_fail(k, LEAN_RESOURCE, "place conversion tables");
    return true;
}

static void place_conv_on_pers_rollover(struct LeanPlaceState *st) {
    if (!st || !st->conv) return;
    memset(st->conv->whnf_l1, 0, sizeof(st->conv->whnf_l1));
    memset(st->conv->defeq_l1, 0, sizeof(st->conv->defeq_l1));
    memset(st->conv->head_l1, 0, sizeof(st->conv->head_l1));
    memset(st->conv->unfold_l1, 0, sizeof(st->conv->unfold_l1));
    memset(st->conv->unit_l1, 0, sizeof(st->conv->unit_l1));
}

static void place_conv_on_gen_rollover(struct LeanPlaceState *st) {
    if (!st || !st->conv) return;
    memset(st->conv->whnf_l1, 0, sizeof(st->conv->whnf_l1));
    memset(st->conv->defeq_l1, 0, sizeof(st->conv->defeq_l1));
    memset(st->conv->head_l1, 0, sizeof(st->conv->head_l1));
    memset(st->conv->unfold_l1, 0, sizeof(st->conv->unfold_l1));
    memset(st->conv->unfin_l1, 0, sizeof(st->conv->unfin_l1));
    memset(st->conv->unit_l1, 0, sizeof(st->conv->unit_l1));
    free(st->conv->neg_ov);
    st->conv->neg_ov = NULL;
    st->conv->neg_ov_cap = 0u;
    st->conv->neg_ov_used = 0u;
    st->conv->neg_ov_gen = 0u;
}

/* ---- Canonical MAM Context-Strengthening Keys (Zero Unshift!) -----------
 * When anc != 0 (open term), (anc, drop) is the canonical MAM strengthening key.
 * When anc == 0 (closed term), drop holds effective universe parameters
 * (0 for monomorphic terms, k->parameters for polymorphic terms), allowing
 * persistent cross-declaration sharing across parameter switches. */

static inline __attribute__((always_inline)) void
place_key_1(const LeanPlaceCtx *pc, uint32_t depth, LeanTerm t,
            uint32_t *anc_out, uint32_t *drop_out) {
    LeanKernel *k = pc->k;
    if (pc->ln_mode) {
        if (!place_is_closed(k, t)) { *anc_out = 1u; *drop_out = 0u; return; }
        *anc_out = 0u;
        *drop_out = place_eff_params_1(k, t);
        return;
    }
    if (!depth) { *anc_out = 0u; *drop_out = place_eff_params_1(k, t); return; }
    if (t && t < tc_total_nodes(k->terms) &&
        !(tc_node_fast(k->terms, t)->binder_flags & TC_INFO_KNOWN))
        (void)tc_locally_closed(k->terms, t);
    uint32_t drop = place_unused_binders(k, t, depth);
    if (drop >= depth) { *anc_out = 0u; *drop_out = place_eff_params_1(k, t); return; }
    *drop_out = drop;
    *anc_out = pc->frames[depth - drop - 1u].id;
}

static inline __attribute__((always_inline)) void
place_key_2(const LeanPlaceCtx *pc, uint32_t depth, LeanTerm a, LeanTerm b,
            uint32_t *anc_out, uint32_t *drop_out) {
    LeanKernel *k = pc->k;
    TcTerms *terms = k->terms;
    size_t total = tc_total_nodes(terms);
    if (pc->ln_mode) {
        if (!place_is_closed(k, a) || !place_is_closed(k, b)) {
            *anc_out = 1u;
            *drop_out = 0u;
            return;
        }
        *anc_out = 0u;
        bool poly = (a && a < total && tc_node_param_mask_fast(terms, a)) ||
                    (b && b < total && tc_node_param_mask_fast(terms, b));
        *drop_out = poly ? k->parameters : 0u;
        return;
    }
    if (!depth) {
        *anc_out = 0u;
        bool poly = (a && a < total && tc_node_param_mask_fast(terms, a)) ||
                    (b && b < total && tc_node_param_mask_fast(terms, b));
        *drop_out = poly ? k->parameters : 0u;
        return;
    }
    if (!a || !b || a >= total || b >= total) {
        *anc_out = pc->frames[depth - 1u].id;
        *drop_out = 0u;
        return;
    }
    const TcNode *na = tc_node_fast(terms, a);
    if (!(na->binder_flags & TC_INFO_KNOWN)) {
        (void)tc_locally_closed(terms, a);
        na = tc_node_fast(terms, a);
    }
    const TcNode *nb = tc_node_fast(terms, b);
    if (!(nb->binder_flags & TC_INFO_KNOWN)) {
        (void)tc_locally_closed(terms, b);
        nb = tc_node_fast(terms, b);
    }
    unsigned fa = na->binder_flags, fb = nb->binder_flags;
    if (!na->ground || !nb->ground ||
        !(fa & TC_INFO_KNOWN) || !(fb & TC_INFO_KNOWN) ||
        ((fa | fb) & (TC_INFO_RANGE_HIGH | TC_INFO_HAS_BUILDER))) {
        *anc_out = pc->frames[depth - 1u].id;
        *drop_out = 0u;
        return;
    }
    uint32_t ra = na->loose, rb = nb->loose;
    if (!ra && !rb) {
        *anc_out = 0u;
        *drop_out = (tc_node_param_mask_fast(terms, a) || tc_node_param_mask_fast(terms, b))
            ? k->parameters : 0u;
        return;
    }
    uint32_t sa = ra ? ((fa & TC_INFO_EDIT_MASK) ? na->hash : UINT32_MAX) : 0u;
    uint32_t sb = rb ? ((fb & TC_INFO_EDIT_MASK) ? nb->hash : UINT32_MAX) : 0u;
    uint32_t drop = cetta_mam_unused_binders_2(ra, sa, rb, sb, depth);
    if (drop >= depth) {
        *anc_out = 0u;
        *drop_out = (tc_node_param_mask_fast(terms, a) || tc_node_param_mask_fast(terms, b))
            ? k->parameters : 0u;
        return;
    }
    *drop_out = drop;
    *anc_out = pc->frames[depth - drop - 1u].id;
}

static inline __attribute__((always_inline)) uint32_t
place_hash3(uint32_t a, uint32_t b, uint32_t c) {
    uint64_t h = ((uint64_t)a * UINT64_C(0x9e3779b97f4a7c15)) ^
                 ((uint64_t)b * UINT64_C(0xbf58476d1ce4e5b9)) ^
                 ((uint64_t)c * UINT64_C(0x94d049bb133111eb));
    return (uint32_t)(h ^ (h >> 32));
}

static inline __attribute__((always_inline)) uint32_t
place_hash4(uint32_t a, uint32_t b, uint32_t c, uint32_t d) {
    uint64_t h = (((uint64_t)a << 32) | b) * UINT64_C(0x9e3779b97f4a7c15);
    h ^= (((uint64_t)c << 32) | d) * UINT64_C(0xbf58476d1ce4e5b9);
    h ^= h >> 30;
    h *= UINT64_C(0x94d049bb133111eb);
    return (uint32_t)(h ^ (h >> 32));
}

/* ---- 2-Way Epoch-Stamped + Cross-Wave Base Caches ----------------------- */

static inline LeanTerm place_whnf_cache_get(const LeanPlaceCtx *pc, uint32_t anc,
                                            uint32_t drop, LeanTerm t) {
    const LeanKernel *k = pc->k;
    const struct LeanPlaceState *st = pc->st;
    const PlaceConvTables *cv = st->conv;
    if (!cv) return 0;
    uint32_t g = anc ? pc->gen : st->pers_gen;
    uint32_t g_exp = cv->expanding ? ((UINT32_C(1) << 27) | cv->exp_gen) : g;
    uint32_t s = place_hash3(anc, drop, t) & (PLACE_WHNF_MASK & ~1u);
    const PlaceWhnfEntry *e0 = &cv->whnf_l1[s];
    uint32_t e0g = e0->stamp >> 1;
    if ((e0g == g || e0g == g_exp) && e0->anc == anc && e0->drop == drop && e0->term == t &&
        (!(e0->stamp & 1u) || k->hidden))
        return e0->val;
    const PlaceWhnfEntry *e1 = &cv->whnf_l1[s | 1u];
    uint32_t e1g = e1->stamp >> 1;
    if ((e1g == g || e1g == g_exp) && e1->anc == anc && e1->drop == drop && e1->term == t &&
        (!(e1->stamp & 1u) || k->hidden))
        return e1->val;
    if (!anc && k->wave_worker && cv->base_whnf && t < k->terms->base_nodes) {
        uint32_t bs = place_hash3(t, drop, 1u) & PLACE_BASE_WHNF_MASK;
        const PlaceBaseWhnfEntry *be = &cv->base_whnf[bs];
        if (be->term == t && be->params == drop &&
            (be->stamp >> 1) == st->base_gen && be->min_count <= k->count &&
            (!(be->stamp & 1u) || k->hidden))
            return be->val;
    }
    return 0;
}

static inline void place_whnf_cache_put(LeanPlaceCtx *pc, uint32_t anc,
                                        uint32_t drop, LeanTerm t, LeanTerm val) {
    LeanKernel *k = pc->k;
    struct LeanPlaceState *st = pc->st;
    PlaceConvTables *cv = st->conv;
    if (!cv || !val || k->status) return;
    uint32_t g = cv->expanding ? ((UINT32_C(1) << 27) | cv->exp_gen)
                               : (anc ? pc->gen : st->pers_gen);
    uint32_t stamp = (g << 1) | (k->hidden ? 1u : 0u);
    uint32_t s = place_hash3(anc, drop, t) & (PLACE_WHNF_MASK & ~1u);
    PlaceWhnfEntry *e0 = &cv->whnf_l1[s];
    uint32_t e0g = e0->stamp >> 1;
    if ((e0g == g || e0g == (e0->anc ? pc->gen : st->pers_gen)) &&
        (e0->anc != anc || e0->drop != drop || e0->term != t))
        cv->whnf_l1[s | 1u] = *e0;
    *e0 = (PlaceWhnfEntry){anc, drop, t, val, stamp};
    if (!cv->expanding && !anc && k->wave_worker && k->count <= UINT32_MAX &&
        t < k->terms->base_nodes && val < k->terms->base_nodes &&
        drop < k->terms->base_nodes) {
        if (!cv->base_whnf)
            cv->base_whnf = calloc(PLACE_BASE_WHNF_SLOTS, sizeof(*cv->base_whnf));
        if (cv->base_whnf) {
            uint32_t bs = place_hash3(t, drop, 1u) & PLACE_BASE_WHNF_MASK;
            PlaceBaseWhnfEntry *be = &cv->base_whnf[bs];
            if (be->term == t && be->params == drop &&
                (be->stamp >> 1) == st->base_gen && !(be->stamp & 1u) && k->hidden)
                return;
            *be = (PlaceBaseWhnfEntry){
                t, drop, val, (uint32_t)k->count,
                (st->base_gen << 1) | (k->hidden ? 1u : 0u)
            };
        }
    }
}

/* Lossless per-declaration overflow for evicted NEQ entries on large proofs. */
static bool place_neg_ov_has(const PlaceConvTables *cv, uint32_t gen,
                             uint32_t anc, uint32_t drop, LeanTerm ca, LeanTerm cb) {
    if (!cv->neg_ov || !cv->neg_ov_used || cv->neg_ov_gen != gen) return false;
    uint32_t mask = cv->neg_ov_cap - 1u;
    uint32_t idx = place_hash4(anc, drop, ca, cb) & mask;
    for (uint32_t step = 0u; step < cv->neg_ov_cap; ++step, idx = (idx + 1u) & mask) {
        const PlaceDefEqEntry *e = &cv->neg_ov[idx];
        if (e->stamp != gen) return false;
        if (e->a == ca && e->b == cb && e->anc == anc && e->drop == drop) return true;
    }
    return false;
}

static void place_neg_ov_put(PlaceConvTables *cv, uint32_t gen,
                             uint32_t anc, uint32_t drop, LeanTerm ca, LeanTerm cb) {
    if (cv->neg_ov_gen != gen) {
        if (cv->neg_ov && cv->neg_ov_cap > 4096u) {
            free(cv->neg_ov);
            cv->neg_ov = NULL;
            cv->neg_ov_cap = 0u;
        }
        cv->neg_ov_used = 0u;
        cv->neg_ov_gen = gen;
    }
    if (!cv->neg_ov || (uint64_t)(cv->neg_ov_used + 1u) * 10u >= (uint64_t)cv->neg_ov_cap * 7u) {
        uint32_t ncap = cv->neg_ov_cap ? cv->neg_ov_cap * 2u : 1024u;
        if (ncap < cv->neg_ov_cap || ncap > (1u << 22)) return;
        PlaceDefEqEntry *nt = calloc(ncap, sizeof(*nt));
        if (!nt) return;
        uint32_t nmask = ncap - 1u;
        if (cv->neg_ov && cv->neg_ov_used) {
            for (uint32_t i = 0u; i < cv->neg_ov_cap; ++i) {
                if (cv->neg_ov[i].stamp != gen) continue;
                uint32_t j = place_hash4(cv->neg_ov[i].anc, cv->neg_ov[i].drop,
                                         cv->neg_ov[i].a, cv->neg_ov[i].b) & nmask;
                while (nt[j].stamp == gen) j = (j + 1u) & nmask;
                nt[j] = cv->neg_ov[i];
            }
        }
        free(cv->neg_ov);
        cv->neg_ov = nt;
        cv->neg_ov_cap = ncap;
    }
    uint32_t mask = cv->neg_ov_cap - 1u;
    uint32_t idx = place_hash4(anc, drop, ca, cb) & mask;
    for (uint32_t step = 0u; step < cv->neg_ov_cap; ++step, idx = (idx + 1u) & mask) {
        PlaceDefEqEntry *e = &cv->neg_ov[idx];
        if (e->stamp != gen) {
            *e = (PlaceDefEqEntry){anc, drop, ca, cb, gen};
            ++cv->neg_ov_used;
            return;
        }
        if (e->a == ca && e->b == cb && e->anc == anc && e->drop == drop) return;
    }
}

/* Returns 0 = miss, 1 = EQ, 2 = NEQ. */
static inline unsigned place_defeq_cache_get(const LeanPlaceCtx *pc, uint32_t anc,
                                             uint32_t drop, LeanTerm ca, LeanTerm cb) {
    const LeanKernel *k = pc->k;
    const struct LeanPlaceState *st = pc->st;
    const PlaceConvTables *cv = st->conv;
    if (!cv) return 0u;
    uint32_t g_pos = anc ? pc->gen : st->pers_gen;
    uint32_t g_neg = pc->decl;
    uint32_t g_exp = cv->expanding ? ((UINT32_C(1) << 27) | cv->exp_gen) : g_pos;
    uint32_t s = place_hash4(anc, drop, ca, cb) & (PLACE_DEFEQ_MASK & ~1u);
    for (unsigned w = 0; w < 2u; ++w) {
        const PlaceDefEqEntry *e = &cv->defeq_l1[s | w];
        if (e->a != ca || e->b != cb || e->anc != anc || e->drop != drop) continue;
        unsigned res = e->stamp & 3u;
        uint32_t eg = e->stamp >> 3;
        if (res == 1u && (eg == g_pos || eg == g_exp) && (!((e->stamp >> 2) & 1u) || k->hidden)) return 1u;
        if (res == 2u && (eg == g_neg || (cv->expanding && eg == g_exp))) return 2u;
    }
    if (cv->neg_ov_used && cv->neg_ov_gen == g_neg &&
        place_neg_ov_has(cv, g_neg, anc, drop, ca, cb))
        return 2u;
    if (!anc && k->wave_worker && cv->base_defeq &&
        ca < k->terms->base_nodes && cb < k->terms->base_nodes) {
        uint32_t bs = place_hash3(ca, cb, drop) & PLACE_BASE_DEFEQ_MASK;
        const PlaceBaseDefEqEntry *be = &cv->base_defeq[bs];
        if (be->a == ca && be->b == cb && be->params == drop &&
            (be->stamp >> 1) == st->base_gen && be->min_count <= k->count &&
            (!(be->stamp & 1u) || k->hidden))
            return 1u;
    }
    return 0u;
}

static inline void place_defeq_cache_put(LeanPlaceCtx *pc, uint32_t anc,
                                         uint32_t drop, LeanTerm ca, LeanTerm cb,
                                         bool eq) {
    LeanKernel *k = pc->k;
    struct LeanPlaceState *st = pc->st;
    PlaceConvTables *cv = st->conv;
    if (!cv || k->status) return;
    /* Inside place_by_parts (expanding != NULL), positive equalities are sound
     * globally, while negative results must stay scoped to this expansion epoch
     * so cycle cutoffs never leak out. */
    uint32_t g = (!eq && cv->expanding) ? ((UINT32_C(1) << 27) | cv->exp_gen)
               : !eq ? pc->decl : !anc ? st->pers_gen : pc->gen;
    uint32_t stamp = (g << 3) | ((eq && k->hidden) ? 4u : 0u) | (eq ? 1u : 2u);
    uint32_t s = place_hash4(anc, drop, ca, cb) & (PLACE_DEFEQ_MASK & ~1u);
    PlaceDefEqEntry *e0 = &cv->defeq_l1[s];
    PlaceDefEqEntry *e1 = &cv->defeq_l1[s | 1u];
    unsigned e0_res = e0->stamp & 3u;
    uint32_t e0_g = e0->stamp >> 3;
    bool e0_live = (e0_res == 1u && e0_g == (e0->anc ? pc->gen : st->pers_gen)) ||
                   (e0_res == 2u && e0_g == pc->decl);
    if (e0_live && (e0->a != ca || e0->b != cb || e0->anc != anc || e0->drop != drop)) {
        if ((e1->stamp & 3u) == 2u && (e1->stamp >> 3) == pc->decl)
            place_neg_ov_put(cv, pc->decl, e1->anc, e1->drop, e1->a, e1->b);
        *e1 = *e0;
    }
    *e0 = (PlaceDefEqEntry){anc, drop, ca, cb, stamp};
    if (eq && !anc && k->wave_worker && k->count <= UINT32_MAX &&
        ca < k->terms->base_nodes && cb < k->terms->base_nodes &&
        drop < k->terms->base_nodes) {
        if (!cv->base_defeq)
            cv->base_defeq = calloc(PLACE_BASE_DEFEQ_SLOTS, sizeof(*cv->base_defeq));
        if (cv->base_defeq) {
            uint32_t bs = place_hash3(ca, cb, drop) & PLACE_BASE_DEFEQ_MASK;
            PlaceBaseDefEqEntry *be = &cv->base_defeq[bs];
            if (be->a == ca && be->b == cb && be->params == drop &&
                (be->stamp >> 1) == st->base_gen && !(be->stamp & 1u) && k->hidden)
                return;
            *be = (PlaceBaseDefEqEntry){
                ca, cb, drop, (uint32_t)k->count,
                (st->base_gen << 1) | (k->hidden ? 1u : 0u)
            };
        }
    }
}

static inline LeanTerm place_unfold_cache_get(const LeanPlaceCtx *pc, LeanTerm t) {
    const LeanKernel *k = pc->k;
    const struct LeanPlaceState *st = pc->st;
    const PlaceConvTables *cv = st->conv;
    if (!cv) return 0;
    uint32_t g = st->pers_gen;
    uint32_t s = place_hash3(t, 0u, 7u) & (PLACE_UNFOLD_MASK & ~1u);
    const PlaceUnfoldEntry *e0 = &cv->unfold_l1[s];
    if ((e0->stamp >> 1) == g && e0->term == t && (!(e0->stamp & 1u) || k->hidden))
        return e0->val;
    const PlaceUnfoldEntry *e1 = &cv->unfold_l1[s | 1u];
    if ((e1->stamp >> 1) == g && e1->term == t && (!(e1->stamp & 1u) || k->hidden))
        return e1->val;
    if (k->wave_worker && cv->base_unfold && t < k->terms->base_nodes) {
        uint32_t bs = place_hash3(t, 0u, 11u) & PLACE_BASE_UNFOLD_MASK;
        const PlaceBaseUnfoldEntry *be = &cv->base_unfold[bs];
        if (be->term == t && (be->stamp >> 1) == st->base_gen &&
            be->min_count <= k->count && (!(be->stamp & 1u) || k->hidden))
            return be->val;
    }
    return 0;
}

static inline void place_unfold_cache_put(LeanPlaceCtx *pc, LeanTerm t, LeanTerm val) {
    LeanKernel *k = pc->k;
    struct LeanPlaceState *st = pc->st;
    PlaceConvTables *cv = st->conv;
    if (!cv || !val || k->status) return;
    uint32_t g = st->pers_gen;
    uint32_t stamp = (g << 1) | (k->hidden ? 1u : 0u);
    uint32_t s = place_hash3(t, 0u, 7u) & (PLACE_UNFOLD_MASK & ~1u);
    PlaceUnfoldEntry *e0 = &cv->unfold_l1[s];
    if ((e0->stamp >> 1) == g && e0->term != t) cv->unfold_l1[s | 1u] = *e0;
    *e0 = (PlaceUnfoldEntry){t, val, stamp};
    if (k->wave_worker && k->count <= UINT32_MAX &&
        t < k->terms->base_nodes && val < k->terms->base_nodes) {
        if (!cv->base_unfold)
            cv->base_unfold = calloc(PLACE_BASE_UNFOLD_SLOTS, sizeof(*cv->base_unfold));
        if (cv->base_unfold) {
            uint32_t bs = place_hash3(t, 0u, 11u) & PLACE_BASE_UNFOLD_MASK;
            PlaceBaseUnfoldEntry *be = &cv->base_unfold[bs];
            if (be->term == t && (be->stamp >> 1) == st->base_gen &&
                !(be->stamp & 1u) && k->hidden)
                return;
            *be = (PlaceBaseUnfoldEntry){
                t, val, (uint32_t)k->count,
                (st->base_gen << 1) | (k->hidden ? 1u : 0u)
            };
        }
    }
}

/* ---- Forward Declarations ----------------------------------------------- */

static LeanTerm place_whnf(LeanPlaceCtx *pc, uint32_t depth, LeanTerm a);
static LeanTerm place_head_step(LeanPlaceCtx *pc, uint32_t depth, LeanTerm a,
                                bool unfold, bool forcing);
static bool place_defeq(LeanPlaceCtx *pc, uint32_t depth, LeanTerm a, LeanTerm b);

/* ---- Place-Native Helpers ----------------------------------------------- */

static inline LeanTerm place_lookup_val(const LeanPlaceCtx *pc, uint32_t depth, uint32_t ix) {
    if (ix >= depth) return 0;
    LeanTerm v = pc->frames[depth - 1u - ix].val;
    return v ? lift(pc->k, v, ix + 1u) : 0;
}

static inline bool place_has_local_val(const LeanPlaceCtx *pc, uint32_t depth, uint32_t ix) {
    return ix < depth && pc->frames[depth - 1u - ix].val != 0;
}

static LeanTerm place_unfold_once(LeanPlaceCtx *pc, LeanTerm a) {
    LeanKernel *k = pc->k;
    LeanTerm cached = place_unfold_cache_get(pc, a);
    if (cached) return cached;
    uint32_t n = 0;
    LeanTerm h = lean_spine(k, a, &n);
    if (tag(k, h) != L_CONST) return 0;
    const LeanDecl *d = lean_find(k, first(k, h));
    if (!d || d->kind != LD_DEF) return 0;
    if (d->hidden) k->hidden = true;
    LeanTerm out = lean_unfold(k, a);
    if (out && !k->status) place_unfold_cache_put(pc, a, out);
    return out;
}

static bool place_proof_eq(LeanPlaceCtx *pc, uint32_t depth, LeanTerm a, LeanTerm b,
                           bool *a_is_proof_out) {
    LeanKernel *k = pc->k;
    LeanTerm ta = place_infer_only(pc, depth, a);
    if (!ta || tag(k, ta) == L_SORT) return false;
    LeanTerm level = 0;
    if (!place_form_only(pc, depth, ta, &level) || !lean_level_eq(k, level, k->zero))
        return false;
    if (a_is_proof_out) *a_is_proof_out = true;
    LeanTerm tb = place_infer_only(pc, depth, b);
    if (!tb) return false;
    return ta == tb || place_defeq(pc, depth, ta, tb);
}

/* ---- Verdict-Only Adapter for lean_red_core.inc ------------------------- */

typedef struct {
    LeanTerm src[4];
    LeanTerm val[4];
    uint8_t next;
} PlRedRecent;

typedef struct {
    LeanKernel *k;
    LeanPlaceCtx *pc;
    uint32_t depth;
    PlRedRecent *recent;
} PlRedCtx;

static LeanTerm place_head_step_ex(LeanPlaceCtx *pc, uint32_t depth, LeanTerm a,
                                   bool unfold, bool forcing, LeanTerm *force,
                                   PlRedRecent *recent);

static inline bool pl_is_whnf_terminal(const LeanPlaceCtx *pc, uint32_t depth, LeanTerm t) {
    LeanKernel *k = pc->k;
    LeanTag op = tag(k, t);
    if (op == L_SORT || op == L_PI || op == L_LAM ||
        op == L_NAT || op == L_STRING || op == L_BYTES)
        return true;
    return pc->ln_mode
         ? (place_is_fvar(pc, t) && !place_fvar_val(pc, t))
         : (op == L_VAR && !place_has_local_val(pc, depth, index_of(k, first(k, t))));
}

static LeanTerm pl_red_demand_head(PlRedCtx ctx, LeanTerm t, LeanTerm *force) {
    if (!t || pl_is_whnf_terminal(ctx.pc, ctx.depth, t)) return t;
    if (ctx.recent) {
        for (unsigned i = 0u; i < 4u; ++i)
            if (ctx.recent->src[i] == t) return ctx.recent->val[i];
    }
    uint32_t anc = 0u, drop = 0u;
    place_key_1(ctx.pc, ctx.depth, t, &anc, &drop);
    LeanTerm cached = place_whnf_cache_get(ctx.pc, anc, drop, t);
    if (cached) return cached;
    if (!force) return place_whnf(ctx.pc, ctx.depth, t);
    if (!*force) *force = t;
    return 0;
}

static inline LeanTerm pl_red_observed_nat(PlRedCtx ctx, LeanTerm v) {
    LeanTerm g = 0, v_obs = 0;
    if (!place_observe_ctx(ctx.pc, ctx.depth, v, &g, &v_obs)) return 0;
    return lean_observed_number(ctx.k, g, v_obs);
}

static inline LeanTerm pl_red_compute_nat(PlRedCtx ctx, LeanTerm a, LeanTerm x,
                                          LeanTerm y, uint32_t n) {
    LeanKernel *k = ctx.k;
    uint32_t arity = n;
    LeanTerm h = lean_spine(k, a, &arity);
    LeanTerm args = (n == 2) ? app2(k, h, x, y) : app(k, h, x);
    return args ? lean_natural_reduce(k, args, false) : 0;
}

static inline LeanTerm pl_red_infer_whnf(PlRedCtx ctx, LeanTerm a) {
    LeanTerm ty = place_infer_only(ctx.pc, ctx.depth, a);
    return ty ? place_whnf(ctx.pc, ctx.depth, ty) : 0;
}

static inline LeanTerm pl_red_struct_eta(PlRedCtx ctx, LeanTerm major) {
    LeanTerm ty = pl_red_infer_whnf(ctx, major);
    return ty ? lean_structure_eta(ctx.k, major, ty) : 0;
}

static inline bool pl_red_try_fvar(PlRedCtx ctx, LeanTerm a, LeanTerm *out) {
    if (ctx.pc->ln_mode && place_is_fvar(ctx.pc, a)) {
        *out = place_fvar_val(ctx.pc, a);
        return true;
    }
    return false;
}

/* Batch consecutive L_LET bindings into one tc_binder_instantiate_live call. */
static LeanTerm pl_red_zeta(PlRedCtx ctx, LeanTerm a) {
    LeanKernel *k = ctx.k;
    LeanTerm cur = a;
    LeanTerm lvals[32], *vals = lvals;
    uint32_t cap = 32u, n = 0u;
    while (tag(k, cur) == L_LET) {
        if (n == cap) {
            uint32_t ncap = cap * 2u;
            LeanTerm *nv = vals == lvals
                ? malloc((size_t)ncap * sizeof(*nv))
                : realloc(vals, (size_t)ncap * sizeof(*nv));
            if (!nv) {
                if (vals != lvals) free(vals);
                lean_fail(k, LEAN_RESOURCE, "let chain");
                return 0;
            }
            if (vals == lvals) memcpy(nv, lvals, (size_t)n * sizeof(*nv));
            vals = nv;
            cap = ncap;
        }
        LeanTerm v = second(k, cur);
        vals[n] = n ? lean_term(k, tc_binder_instantiate_live(k->binder, v, vals, n)) : v;
        if (!vals[n]) { if (vals != lvals) free(vals); return 0; }
        ++n;
        cur = body_of(k, cur);
    }
    LeanTerm out = lean_term(k, tc_binder_instantiate_live(k->binder, cur, vals, n));
    if (vals != lvals) free(vals);
    return out;
}

static inline bool pl_red_whnf_cached(PlRedCtx ctx, LeanTerm t) {
    uint32_t anc = 0u, drop = 0u;
    place_key_1(ctx.pc, ctx.depth, t, &anc, &drop);
    return place_whnf_cache_get(ctx.pc, anc, drop, t) != 0;
}

static LeanTerm pl_red_proj_literal(PlRedCtx ctx, LeanTerm a, LeanTerm ov) {
    LeanKernel *k = ctx.k;
    LeanTerm fam_name = first(k, a);
    const LeanDecl *fam = lean_find(k, fam_name);
    if (!fam || fam->kind != LD_FAMILY || !(fam->features & LEAN_PROJECTIONS)) return 0;
    if (index_of(k, second(k, a))) return 0;
    if (tag(k, ov) == L_STRING) {
        LeanTerm from = 0, to = 0;
        if (fam_name == k->string && lean_encoding_check(k, ov, &from, &to) &&
            place_defeq(ctx.pc, ctx.depth, from, to))
            return lean_literal_payload(k, ov);
        return 0;
    }
    return fam_name == k->byte_array ? lean_literal_payload(k, ov) : 0;
}

static inline LeanTerm pl_red_proj_cong(PlRedCtx ctx, LeanTerm a, LeanTerm ov) {
    LeanKernel *k = ctx.k;
    return LEAN_NODE(k, L_PROJ, first(k, a), second(k, a), ov);
}

static LeanTerm pl_red_proj_field(PlRedCtx ctx, LeanTerm a, LeanTerm ov) {
    LeanKernel *k = ctx.k;
    const LeanDecl *fam = lean_find(k, first(k, a));
    if (fam && fam->kind == LD_FAMILY && (fam->features & LEAN_PROJECTIONS)) {
        LeanTerm field = lean_field_raw(k, a, ov);
        if (field) return field;
    }
    return ov != third(k, a) ? pl_red_proj_cong(ctx, a, ov) : 0;
}

static LeanTerm pl_red_under_app(PlRedCtx ctx, LeanTerm a, bool unfold, LeanTerm *force,
                                 bool forcing, uint32_t n, uint32_t arity) {
    LeanKernel *k = ctx.k;
    if (n <= arity) return 0;
    uint32_t pending = n - arity;
    LeanTerm local[16], *sp = pending <= 16 ? local : malloc(pending * sizeof(*sp));
    if (!sp) { lean_fail(k, LEAN_RESOURCE, "app spine"); return 0; }
    LeanTerm cur = a;
    for (uint32_t j = pending; j; --j) { sp[j - 1u] = second(k, cur); cur = first(k, cur); }
    LeanTerm step = place_head_step_ex(ctx.pc, ctx.depth, cur, unfold, forcing, force, ctx.recent);
    LeanTerm out = (step && step != cur) ? lean_apply(k, step, sp, pending) : 0;
    if (sp != local) free(sp);
    return out;
}

static inline LeanTerm pl_red_whnf_tail_get(PlRedCtx ctx, LeanTerm t) {
    uint32_t anc = 0u, drop = 0u;
    place_key_1(ctx.pc, ctx.depth, t, &anc, &drop);
    return place_whnf_cache_get(ctx.pc, anc, drop, t);
}

static inline bool pl_red_whnf_cache_put(PlRedCtx ctx, LeanTerm src, LeanTerm val) {
    uint32_t anc = 0u, drop = 0u;
    place_key_1(ctx.pc, ctx.depth, src, &anc, &drop);
    place_whnf_cache_put(ctx.pc, anc, drop, src, val);
    return true;
}

#define RED_CTX                         PlRedCtx
#define RED_RECENT                      PlRedRecent
#define RED_STEP                        LeanTerm
#define RED_FN(name)                    pl_red_##name
#define RED_OK(s)                       ((s) != 0)
#define RED_ALIVE(c)                    (!(c).pc->ln_bailed)
#define RED_TERM(k, s)                  ((void)(k), (s))
#define RED_REFL(c, t)                  ((void)(c), (t))
#define RED_TRANS(c, p, q)              ((void)(c), (void)(p), (q))
#define RED_DEMAND_HEAD(c, t, f)        pl_red_demand_head((c), (t), (f))
#define RED_WHNF(c, t)                  place_whnf((c).pc, (c).depth, (t))
#define RED_UNFOLD_LITERAL(c, lit)      lean_natural_reduce((c).k, (lit), true)
#define RED_OBSERVED_NAT(c, v)          pl_red_observed_nat((c), (v))
#define RED_COMPUTE_NAT(c, a, x, y, n)  pl_red_compute_nat((c), (a), (x), (y), (n))
#define RED_OFFSET(c, a, y)             lean_offset_raw((c).k, (a), (y))
#define RED_IS_VAR_NODE(c, t)           (tag((c).k, (t)) == L_VAR || \
                                         ((c).pc->ln_mode && place_is_fvar((c).pc, (t))))
#define RED_PROOF_EQ(c, a, b)           (place_proof_eq((c).pc, (c).depth, (a), (b), NULL) ? (b) : 0)
#define RED_INFER_WHNF(c, a)            pl_red_infer_whnf((c), (a))
#define RED_RECURSOR_APPLY(c, q, d, ls, a, n, p) \
    ((q) ? lean_quot_raw((c).k, (d), (a), (n), (p)) \
         : lean_iota_raw((c).k, (d), (ls), (a), (n), (p)))
#define RED_STRUCT_ETA(c, m)            pl_red_struct_eta((c), (m))
#define RED_TRY_FVAR(c, a, out)         pl_red_try_fvar((c), (a), (out))
#define RED_LOOKUP_VAR(c, a)            ((c).pc->ln_mode ? 0 : place_lookup_val((c).pc, (c).depth, index_of((c).k, first((c).k, (a)))))
#define RED_ZETA(c, a)                  pl_red_zeta((c), (a))
#define RED_DELTA(c, a)                 place_unfold_once((c).pc, (a))
#define RED_BETA(c, a)                  lean_beta((c).k, (a))
#define RED_WHNF_CACHED(c, t)           pl_red_whnf_cached((c), (t))
/* Reading one field never needs the whole record. */
#define RED_PROJ_DELAYED_OK(c, obj, u)  ((void)(u), tag((c).k, (obj)) != L_CONST && !pl_red_whnf_cached((c), (obj)))
#define RED_DELAYED(c, a, full)         lean_suspended_head_ex((c).k, (a), (full), false)
#define RED_PROJ_LITERAL(c, a, p)       pl_red_proj_literal((c), (a), (p))
#define RED_PROJ_CONG(c, a, p)          pl_red_proj_cong((c), (a), (p))
#define RED_PROJ_FIELD(c, a, p)         pl_red_proj_field((c), (a), (p))
#define RED_UNDER_APP(c, a, u, f, fc, n, ar) \
    pl_red_under_app((c), (a), (u), (f), (fc), (n), (ar))
#define RED_HEAD_STEP_FORCING(c, t, f)  place_head_step_ex((c).pc, (c).depth, (t), true, true, (f), (c).recent)
#define RED_CLOSED_DEMAND_SHORTCUT(c, n) ((void)(c), (void)(n), false)
#define RED_IS_WHNF_TERMINAL(c, t)      pl_is_whnf_terminal((c).pc, (c).depth, (t))
#define RED_WHNF_TAIL_GET(c, t)         pl_red_whnf_tail_get((c), (t))
#define RED_WHNF_CACHE_PUT(c, s, p)     pl_red_whnf_cache_put((c), (s), (p))

#include "lean_red_core.inc"

static LeanTerm place_head_step_uncached(LeanPlaceCtx *pc, uint32_t depth, LeanTerm a,
                                         bool unfold, bool forcing, LeanTerm *force,
                                         PlRedRecent *recent) {
    bool try_delayed = !(pc->st->conv && pc->st->conv->expanding);
    return pl_red_head_step((PlRedCtx){pc->k, pc, depth, recent}, a, unfold, force,
                            forcing, try_delayed, NULL);
}

static LeanTerm place_head_step_ex(LeanPlaceCtx *pc, uint32_t depth, LeanTerm a,
                                   bool unfold, bool forcing, LeanTerm *force,
                                   PlRedRecent *recent) {
    LeanKernel *k = pc->k;
    if (!a || pc->ln_bailed || !lean_tick(k)) return 0;
    PlaceConvTables *cv = pc->st->conv;
    if (!cv)
        return place_head_step_uncached(pc, depth, a, unfold, forcing, force, recent);
    uint32_t mode = (unfold ? 1u : 0u) | (forcing ? 2u : 0u);
    uint32_t anc = 0u, drop = 0u;
    place_key_1(pc, depth, a, &anc, &drop);
    uint32_t g_pos = anc ? pc->gen : pc->st->pers_gen;
    uint32_t g_exp = cv->expanding ? ((UINT32_C(1) << 27) | cv->exp_gen) : g_pos;
    uint32_t s = place_hash4(anc, drop, a, mode) & (PLACE_HEAD_MASK & ~1u);
    for (unsigned w = 0u; w < 2u; ++w) {
        const PlaceHeadEntry *e = &cv->head_l1[s | w];
        if (e->term != a || e->anc != anc || e->drop != drop) continue;
        if (((e->stamp >> 1) & 3u) != mode) continue;
        uint32_t eg = e->stamp >> 3;
        if (e->val == a) {
            if (eg == pc->decl || (cv->expanding && eg == g_exp)) return 0;
        } else if ((eg == g_pos || eg == g_exp) && (!(e->stamp & 1u) || k->hidden)) {
            return e->val;
        }
    }
    if (!anc && k->wave_worker && cv->base_head && a < k->terms->base_nodes) {
        uint32_t bs = place_hash4(a, drop, mode, 13u) & PLACE_BASE_HEAD_MASK;
        const PlaceBaseHeadEntry *be = &cv->base_head[bs];
        if (be->term == a && be->params == drop &&
            ((be->stamp >> 1) & 3u) == mode &&
            (be->stamp >> 3) == pc->st->base_gen &&
            be->min_count <= k->count && (!(be->stamp & 1u) || k->hidden))
            return be->val;
    }
    uint64_t trunc0 = k->attempt_truncations;
    LeanTerm out = place_head_step_uncached(pc, depth, a, unfold, forcing, force, recent);
    if (!k->status && !pc->ln_bailed && (!force || !*force)) {
        LeanTerm store_val = (out && out != a) ? out : a;
        if (store_val != a || !k->attempts || k->attempt_truncations == trunc0) {
            uint32_t g = cv->expanding ? ((UINT32_C(1) << 27) | cv->exp_gen)
                       : store_val == a ? pc->decl : !anc ? pc->st->pers_gen : pc->gen;
            uint32_t stamp = (g << 3) | (mode << 1) | ((store_val != a && k->hidden) ? 1u : 0u);
            PlaceHeadEntry *e0 = &cv->head_l1[s];
            uint32_t e0_g = e0->stamp >> 3;
            bool e0_live = (e0->val == e0->term) ? (e0_g == pc->decl)
                                                 : (e0_g == (e0->anc ? pc->gen : pc->st->pers_gen));
            if (e0_live && (e0->term != a || e0->anc != anc || e0->drop != drop ||
                            ((e0->stamp >> 1) & 3u) != mode))
                cv->head_l1[s | 1u] = *e0;
            *e0 = (PlaceHeadEntry){anc, drop, a, store_val, stamp};
        }
        if (!cv->expanding && store_val != a && !anc && k->wave_worker &&
            k->count <= UINT32_MAX && a < k->terms->base_nodes &&
            store_val < k->terms->base_nodes && drop < k->terms->base_nodes &&
            pc->st->base_gen < (UINT32_C(1) << 27)) {
            if (!cv->base_head)
                cv->base_head = calloc(PLACE_BASE_HEAD_SLOTS, sizeof(*cv->base_head));
            if (cv->base_head) {
                uint32_t bs = place_hash4(a, drop, mode, 13u) & PLACE_BASE_HEAD_MASK;
                PlaceBaseHeadEntry *be = &cv->base_head[bs];
                if (!(be->term == a && be->params == drop &&
                      ((be->stamp >> 1) & 3u) == mode &&
                      (be->stamp >> 3) == pc->st->base_gen &&
                      !(be->stamp & 1u) && k->hidden)) {
                    *be = (PlaceBaseHeadEntry){
                        a, drop, store_val, (uint32_t)k->count,
                        (pc->st->base_gen << 3) | (mode << 1) | (k->hidden ? 1u : 0u)
                    };
                }
            }
        }
    }
    return out;
}

static LeanTerm place_head_step(LeanPlaceCtx *pc, uint32_t depth, LeanTerm a,
                                bool unfold, bool forcing) {
    return place_head_step_ex(pc, depth, a, unfold, forcing, NULL, NULL);
}

static LeanTerm place_whnf(LeanPlaceCtx *pc, uint32_t depth, LeanTerm a) {
    LeanKernel *k = pc->k;
    if (!a || pc->ln_bailed || !lean_tick(k)) return 0;
    if (pl_is_whnf_terminal(pc, depth, a)) return a;
    if (!place_conv_ensure(k, pc->st)) return 0;
    uint32_t anc = 0u, drop = 0u;
    place_key_1(pc, depth, a, &anc, &drop);
    LeanTerm cached = place_whnf_cache_get(pc, anc, drop, a);
    if (cached) return cached;
    uint64_t trunc0 = k->attempt_truncations;
    LeanTerm cur = pl_red_head_closure((PlRedCtx){k, pc, depth, NULL}, a);
    if (cur && !k->status && !pc->ln_bailed && (!k->attempts || k->attempt_truncations == trunc0))
        place_whnf_cache_put(pc, anc, drop, a, cur);
    return cur;
}

/* ---- Verdict-Only Adapter for lean_conv_core.inc ------------------------
 *
 * Equivalence contract for every operation answered without a LeanStep:
 * - pl_refl / pl_symm / pl_trans: reflexivity/symmetry/transitivity hold for
 *   every valid sub-conversion; k->status propagates resource failures.
 * - pl_sort_eq / pl_const_eq / pl_var_eq: exact same level/name checks as
 *   lean_mk_sort_eq / lean_mk_const_eq / lean_refl.
 * - pl_spine_finish: compute_prop_args marks bit i only when arg i has a Prop
 *   domain depending only on prior non-Prop args; once head + non-Prop args
 *   agree, proof irrelevance equates all Prop args identically to Pass 2.
 * - pl_binder_eq: iterative opening of matching L_PI/L_LAM prefixes matches
 *   nested LE_PI/LE_LAM congruence; ca == cb under equal domains is reflexivity.
 * - pl_mid_cache: place_key_2 computes the canonical minimal ancestor (anc, drop)
 *   carrying every live variable; positive hits respect pers_gen/base_gen and
 *   hidden monotonicity, and negative hits stay declaration-local and scoped
 *   during expanding != NULL.
 * - pl_proj_abbrev_hit: lean_proj_abbrev_check verifies syntactically that
 *   unfolding both sides yields identical L_PROJ terms (sets hidden if needed).
 * - pl_unfold_once: epoch-stamped cache over lean_unfold(k, a).
 * - pl_observe: translates via place_observe_ctx and invokes the exact same
 *   lean_observe(k, g, expr, val) evaluator (and lean_observe_image on bytes).
 * - pl_proof_eq / pl_is_known_proof: infers a : ta : Prop and b : tb and checks
 *   ta == tb, identical to lean_proof_equality.
 * - pl_blocked_case: identical BEQ/Bool.rec check calling lean_decides_bool.
 * - pl_offset: computes the exact same Nat.add x 0 / Nat.add x (succ n) steps
 *   as LE_OFFSET in lean_evidence.c.
 * - pl_unit_check: unit_l1 memoizes defeq(extend_twice(ta), v1, v0) keyed by
 *   (uanc, udrop) and bypassed during expanding, then checks b : ta. */

typedef struct {
    LeanKernel *k;
    LeanPlaceCtx *pc;
    uint32_t depth;
} PlConvCtx;

typedef struct {
    LeanTerm left, right;
    bool open;
} PlaceCallEdge;

static bool place_is_expanding(const LeanPlaceCtx *pc, uint32_t depth, LeanTerm a, LeanTerm b) {
    LeanKernel *k = pc->k;
    const PlaceConvTables *cv = pc->st->conv;
    if (!cv) return false;
    for (const PlaceExpansion *e = cv->expanding; e; e = e->parent) {
        if (depth < e->depth) continue;
        if (tag(k, a) != tag(k, e->left) && tag(k, a) != tag(k, e->right)) continue;
        uint32_t d = depth - e->depth;
        LeanTerm l = d ? lift(k, e->left, d) : e->left;
        LeanTerm r = d ? lift(k, e->right, d) : e->right;
        if ((a == l && b == r) || (a == r && b == l)) return true;
    }
    return false;
}

static LeanTerm place_known_type_fast(const LeanPlaceCtx *pc, uint32_t depth, LeanTerm e) {
    if (!e) return 0;
    if (place_is_closed(pc->k, e)) return place_closed_get(pc->k, pc->st, e, NULL);
    return place_open_probe(pc, depth, e, NULL, NULL, NULL);
}

static bool place_is_known_proof(LeanPlaceCtx *pc, uint32_t depth, LeanTerm a) {
    LeanKernel *k = pc->k;
    LeanTerm type = place_known_type_fast(pc, depth, a);
    if (!type) return false;
    LeanTerm srt = place_known_type_fast(pc, depth, type);
    if (srt && tag(k, srt) != L_SORT) srt = place_whnf(pc, depth, srt);
    if (srt && tag(k, srt) == L_SORT && lean_level_eq(k, first(k, srt), k->zero)) return true;
    return !srt && lean_head_visibly_prop(k, type);
}

static bool place_call_read(void *view, uint64_t key, CettaMamApplication *out) {
    LeanKernel *k = (LeanKernel *)view;
    TcLeadingItems edge = tc_binary_items(k->terms, (LeanTerm)key);
    if (edge.width != 3u || edge.label != k->tags[L_APP]) return false;
    *out = (CettaMamApplication){edge.first, edge.second};
    return true;
}

static void place_call_save(void *edges, unsigned i, uint64_t a, uint64_t b, bool different) {
    ((PlaceCallEdge *)edges)[i] = (PlaceCallEdge){(LeanTerm)a, (LeanTerm)b, different};
}

static inline LeanTerm pl_var_domain(PlConvCtx ctx, LeanTerm raw) {
    LeanPlaceCtx *pc = ctx.pc;
    if (pc->ln_mode && place_is_fvar(pc, raw)) return place_fvar_dom(pc, raw);
    if (!pc->ln_mode && tag(ctx.k, raw) == L_VAR) {
        uint32_t ix = index_of(ctx.k, first(ctx.k, raw));
        if (ix < ctx.depth) return pc->frames[ctx.depth - 1u - ix].dom;
    }
    return 0;
}

static inline bool pl_is_immutable_local(PlConvCtx ctx, LeanTerm h) {
    LeanPlaceCtx *pc = ctx.pc;
    return pc->ln_mode
         ? (place_is_fvar(pc, h) && !place_fvar_val(pc, h))
         : (tag(ctx.k, h) == L_VAR && !place_has_local_val(pc, ctx.depth, index_of(ctx.k, first(ctx.k, h))));
}

static inline bool pl_untyped_redex(PlConvCtx ctx, const LeanEndpoint *ep) {
    if (ep->op != L_LET && (ep->op != L_LAM || !ep->arity)) return false;
    return place_known_type_fast(ctx.pc, ctx.depth, ep->term) == 0;
}

static inline int pl_single_valued_local(PlConvCtx ctx, LeanTerm head, uint32_t extra) {
    LeanPlaceCtx *pc = ctx.pc;
    if (pc->ln_mode && place_is_fvar(pc, head))
        return place_fvar_val(pc, head) != 0 ? 1 : 0;
    if (tag(ctx.k, head) == L_VAR) {
        if (pc->ln_mode) return 0;
        uint32_t ix = index_of(ctx.k, first(ctx.k, head));
        if (ix < extra) return 0;
        return place_has_local_val(pc, ctx.depth, ix - extra) ? 1 : 0;
    }
    return -1;
}

static inline bool pl_is_unit_self(PlConvCtx ctx, LeanTerm a, LeanTerm b, LeanTerm type) {
    LeanPlaceCtx *pc = ctx.pc;
    uint32_t depth = ctx.depth;
    if (depth < 2u || pc->frames[depth - 1u].val || pc->frames[depth - 2u].val)
        return false;
    if (pc->ln_mode) {
        return a == pc->frames[depth - 2u].fvar && b == pc->frames[depth - 1u].fvar &&
               pc->frames[depth - 1u].dom == pc->frames[depth - 2u].dom &&
               type == pc->frames[depth - 2u].dom;
    }
    return a == var(ctx.k, 1u) && b == var(ctx.k, 0u) &&
           pc->frames[depth - 1u].dom == lift(ctx.k, pc->frames[depth - 2u].dom, 1u) &&
           type == lift(ctx.k, pc->frames[depth - 2u].dom, 2u);
}

static inline bool pl_mid_cache(PlConvCtx ctx, LeanTerm l, LeanTerm r,
                                LeanTerm a, LeanTerm b, bool *res_out, LeanTerm *residual) {
    (void)l; (void)r; (void)residual;
    uint32_t anc = 0u, drop = 0u;
    place_key_2(ctx.pc, ctx.depth, a, b, &anc, &drop);
    LeanTerm ca = a < b ? a : b, cb = a < b ? b : a;
    unsigned hit = place_defeq_cache_get(ctx.pc, anc, drop, ca, cb);
    if (hit == 1u) { *res_out = true; return true; }
    if (hit == 2u) { *res_out = false; return true; }
    return false;
}

static bool pl_neutral_chain(PlConvCtx ctx, LeanTerm a, LeanTerm b) {
    LeanKernel *k = ctx.k;
    LeanTerm fn = first(k, a);
    while (a != b) {
        LeanTerm x = second(k, a), y = second(k, b);
        LeanTerm u = place_whnf(ctx.pc, ctx.depth, x);
        LeanTerm v = place_whnf(ctx.pc, ctx.depth, y);
        if (!u || !v) return false;
        if (u != v && (tag(k, u) != L_APP || tag(k, v) != L_APP ||
                       first(k, u) != fn || first(k, v) != fn))
            return place_defeq(ctx.pc, ctx.depth, x, y);
        a = u;
        b = v;
    }
    return true;
}

static bool pl_binder_eq(PlConvCtx ctx, LeanTag op, LeanTerm a, LeanTerm b) {
    LeanKernel *k = ctx.k;
    LeanPlaceCtx *pc = ctx.pc;
    LeanTerm ca = a, cb = b;
    uint32_t d = ctx.depth;
    if (pc->ln_mode) {
        LeanTerm fvs[64];
        uint32_t cnt = 0u;
        while (tag(k, ca) == op && tag(k, cb) == op) {
            if (cnt == 64u) {
                ca = ln_open_term(pc, ca, fvs, cnt);
                cb = ca ? ln_open_term(pc, cb, fvs, cnt) : 0;
                if (!ca || !cb) return false;
                cnt = 0u;
                if (ca == cb) return true;
            }
            LeanTerm da = domain(k, ca), db = domain(k, cb);
            if (cnt) {
                da = ln_open_term(pc, da, fvs, cnt);
                db = da ? ln_open_term(pc, db, fvs, cnt) : 0;
                if (!da || !db) return false;
            }
            if (!place_defeq(pc, d, da, db)) return false;
            if (!place_push_ln(pc, d, da, 0)) return false;
            fvs[cnt++] = pc->frames[d].fvar;
            ++d;
            ca = body_of(k, ca);
            cb = body_of(k, cb);
            if (ca == cb) return true;
        }
        if (cnt) {
            ca = ln_open_term(pc, ca, fvs, cnt);
            cb = ca ? ln_open_term(pc, cb, fvs, cnt) : 0;
            if (!ca || !cb) return false;
        }
        return place_defeq(pc, d, ca, cb);
    }
    while (tag(k, ca) == op && tag(k, cb) == op) {
        LeanTerm da = domain(k, ca), db = domain(k, cb);
        if (!place_defeq(pc, d, da, db)) return false;
        if (!place_push(pc, d, da, 0)) return false;
        ++d;
        ca = body_of(k, ca);
        cb = body_of(k, cb);
        if (ca == cb) return true;
    }
    return place_defeq(pc, d, ca, cb);
}

static inline void pl_spine_begin(PlConvCtx ctx, uint32_t m, LeanTerm a, LeanTerm b,
                                  bool *head_res, int *scope, bool *grouped, bool *ready) {
    (void)ctx; (void)m; *scope = 0; *grouped = false;
    if (a == b) *head_res = true;
    *ready = *head_res;
}

static inline bool pl_spine_finish(PlConvCtx ctx, int scope, bool grouped, uint64_t pmask,
                                   LeanTerm a, bool head_res, PlaceCallEdge *spine,
                                   uint32_t m, bool ready) {
    (void)ctx; (void)scope; (void)grouped; (void)pmask;
    (void)a; (void)head_res; (void)spine; (void)m;
    return ready;
}

static bool pl_common_chain(PlConvCtx ctx, LeanTerm a, LeanTerm b, LeanTerm la, LeanTerm rb) {
    (void)a; (void)b;
    LeanKernel *k = ctx.k;
    LeanAttempt att = lean_begin_attempt(k, k->attempt);
    LeanTerm x = la, y = rb;
    bool hit = false;
    while (x && y && lean_tick(k)) {
        const LeanDecl *nx = lean_root_decl(k, x);
        if (!lean_is_def(nx) || nx != lean_root_decl(k, y)) break;
        x = place_unfold_once(ctx.pc, x);
        y = place_unfold_once(ctx.pc, y);
        if (x && x == y) { hit = true; break; }
    }
    return !lean_end_attempt(k, att) && hit;
}

static inline LeanTerm pl_local_value(PlConvCtx ctx, LeanTerm x) {
    LeanKernel *k = ctx.k;
    if (tag(k, x) == L_VAR || tag(k, x) == L_LET ||
        (ctx.pc->ln_mode && place_is_fvar(ctx.pc, x)))
        return place_head_step(ctx.pc, ctx.depth, x, false, false);
    return 0;
}

static inline LeanTerm pl_step_endpoint(PlConvCtx ctx, const LeanEndpoint *ep, bool unfold) {
    if (!unfold && ep->op == L_CONST &&
        (!ep->decl || (ep->decl->kind != LD_REC && ep->decl->kind != LD_QUOT)))
        return 0;
    return place_head_step(ctx.pc, ctx.depth, ep->term, unfold, false);
}

static inline bool pl_observe(PlConvCtx ctx, LeanTerm call, LeanTerm val, bool *obs_root) {
    LeanKernel *k = ctx.k;
    LeanTerm g = 0, call_obs = 0;
    *obs_root = false;
    k->observed = 0;
    lean_take_observation_request(k);
    if (!place_observe_ctx(ctx.pc, ctx.depth, call, &g, &call_obs)) return false;
    *obs_root = (g == k->nil);
    return lean_observe(k, g, call_obs, val);
}

static inline bool pl_observe_image(PlConvCtx ctx, LeanTerm call, LeanTerm val, LeanTerm target) {
    LeanPlaceCtx *pc = ctx.pc;
    LeanPlaceCtx *prev = pc->st->active;
    uint32_t prev_d = pc->st->active_depth;
    pc->st->active = pc;
    pc->st->active_depth = ctx.depth;
    bool ok = lean_observe_image(ctx.k, call, val, target);
    pc->st->active = prev;
    pc->st->active_depth = prev_d;
    return ok;
}

static LeanTerm pl_offset(PlConvCtx ctx, LeanTerm a, LeanTerm b) {
    LeanKernel *k = ctx.k;
    if (!lean_is_addition(k, a) || lean_same_offset(k, a, b)) return 0;
    if (lean_arg(k, a, 1) != b && !(lean_is_addition(k, b) && first(k, a) != first(k, b))) {
        const LeanDecl *h = lean_root_decl(k, b);
        if (!h || h->name != k->nat_succ) return 0;
    }
    LeanTerm y = place_whnf(ctx.pc, ctx.depth, second(k, a));
    return y ? lean_offset_raw(k, a, y) : 0;
}

static bool pl_blocked_case(PlConvCtx ctx, const LeanDecl *f, LeanTerm a,
                            const LeanDecl *h, LeanTerm b) {
    LeanKernel *k = ctx.k;
    LeanPlaceCtx *pc = ctx.pc;
    if (!f || f->arithmetic != BEQ || !h || h->kind != LD_REC || h->family != k->boolean ||
        tag(k, a) != L_APP)
        return false;
    LeanTerm arg_a = second(k, a);
    if (pc->ln_mode) {
        if (!place_is_fvar(pc, arg_a) || place_fvar_val(pc, arg_a)) return false;
    } else {
        if (tag(k, arg_a) != L_VAR || place_has_local_val(pc, ctx.depth, index_of(k, first(k, arg_a))))
            return false;
    }
    uint32_t n = 0;
    lean_spine(k, b, &n);
    if (!lean_saturated(h, n)) return false;
    LeanTerm g = 0, arg_obs = 0;
    if (!place_observe_ctx(pc, ctx.depth, second(k, b), &g, &arg_obs)) return false;
    return !lean_decides_bool(k, g, arg_obs);
}

static LeanTerm pl_expand_term(PlConvCtx ctx, LeanTerm a, bool is_lit, bool is_eta) {
    LeanKernel *k = ctx.k;
    if (is_lit) return lean_natural_reduce(k, a, true);
    LeanTerm ty = place_infer_only(ctx.pc, ctx.depth, a);
    if (ty) ty = place_whnf(ctx.pc, ctx.depth, ty);
    if (!ty) return 0;
    if (is_eta) {
        return tag(k, ty) == L_PI
             ? lam(k, domain(k, ty), app(k, lift(k, a, 1u), var(k, 0u))) : 0;
    }
    return lean_structure_eta(k, a, ty);
}

static inline void pl_expand_push(PlConvCtx ctx, PlaceExpansion *frame, LeanTerm a, LeanTerm b) {
    PlaceConvTables *cv = ctx.pc->st->conv;
    (void)place_next_exp_gen(cv);
    *frame = (PlaceExpansion){ctx.depth, a, b, cv->expanding};
    cv->expanding = frame;
}

static inline void pl_expand_pop(PlConvCtx ctx, PlaceExpansion *frame) {
    PlaceConvTables *cv = ctx.pc->st->conv;
    cv->expanding = frame->parent;
    (void)place_next_exp_gen(cv);
}

static inline LeanTerm pl_infer_whnf(PlConvCtx ctx, LeanTerm a) {
    LeanTerm ty = place_infer_only(ctx.pc, ctx.depth, a);
    return ty ? place_whnf(ctx.pc, ctx.depth, ty) : 0;
}

static bool pl_unit_check(PlConvCtx ctx, LeanTerm a, LeanTerm b, LeanTerm ta) {
    (void)a;
    LeanKernel *k = ctx.k;
    LeanPlaceCtx *pc = ctx.pc;
    uint32_t depth = ctx.depth;
    PlaceConvTables *cv = pc->st->conv;
    uint32_t uanc = 0u, udrop = 0u;
    place_key_1(pc, depth, ta, &uanc, &udrop);
    uint32_t uslot = place_hash3(uanc, udrop, ta) & PLACE_UNIT_MASK;
    uint32_t ug_pos = uanc ? pc->gen : pc->st->pers_gen;
    unsigned cached_unit = 0u;
    if (!cv->expanding) {
        const PlaceUnitEntry *ue = &cv->unit_l1[uslot];
        if (ue->anc == uanc && ue->drop == udrop && ue->ty == ta) {
            unsigned res = ue->stamp & 3u;
            uint32_t eg = ue->stamp >> 3;
            if (res == 1u && eg == ug_pos && (!((ue->stamp >> 2) & 1u) || k->hidden))
                cached_unit = 1u;
            else if (res == 2u && eg == pc->decl)
                cached_unit = 2u;
        }
    }
    if (cached_unit == 2u) return false;
    bool is_unit = (cached_unit == 1u);
    if (!is_unit) {
        uint64_t trunc0 = k->attempt_truncations;
        if (pc->ln_mode) {
            if (depth && place_is_closed(k, ta)) {
                LeanPlaceCtx tmp = {0};
                tmp.k = k;
                tmp.st = pc->st;
                tmp.frames = tmp.local_frames;
                tmp.cap = (uint32_t)(sizeof(tmp.local_frames) / sizeof(tmp.local_frames[0]));
                tmp.gen = pc->gen;
                tmp.decl = pc->decl;
                tmp.ln_mode = true;
                tmp.ln_open_nodes = pc->ln_open_nodes;
                if (place_push_ln(&tmp, 0u, ta, 0) && place_push_ln(&tmp, 1u, ta, 0))
                    is_unit = place_defeq(&tmp, 2u, tmp.frames[0].fvar, tmp.frames[1].fvar);
                pc->ln_open_nodes = tmp.ln_open_nodes;
                if (tmp.ln_bailed) pc->ln_bailed = true;
                if (tmp.frames != tmp.local_frames) free(tmp.frames);
            } else {
                if (!place_push_ln(pc, depth, ta, 0)) return false;
                if (!place_push_ln(pc, depth + 1u, ta, 0)) return false;
                is_unit = place_defeq(pc, depth + 2u, pc->frames[depth].fvar, pc->frames[depth + 1u].fvar);
            }
        } else {
            LeanTerm ta1 = lift(k, ta, 1u);
            if (!ta1) return false;
            if (depth && place_is_closed(k, ta)) {
                LeanPlaceCtx tmp = {0};
                tmp.k = k;
                tmp.st = pc->st;
                tmp.frames = tmp.local_frames;
                tmp.cap = (uint32_t)(sizeof(tmp.local_frames) / sizeof(tmp.local_frames[0]));
                tmp.gen = pc->gen;
                tmp.decl = pc->decl;
                if (place_push(&tmp, 0u, ta, 0) && place_push(&tmp, 1u, ta1, 0))
                    is_unit = place_defeq(&tmp, 2u, var(k, 1u), var(k, 0u));
                if (tmp.frames != tmp.local_frames) free(tmp.frames);
            } else {
                if (!place_push(pc, depth, ta, 0)) return false;
                if (!place_push(pc, depth + 1u, ta1, 0)) return false;
                is_unit = place_defeq(pc, depth + 2u, var(k, 1u), var(k, 0u));
            }
        }
        if (!k->status && !pc->ln_bailed && !cv->expanding &&
            (is_unit || !k->attempts || k->attempt_truncations == trunc0)) {
            uint32_t g = !is_unit ? pc->decl : !uanc ? pc->st->pers_gen : pc->gen;
            uint32_t stamp = (g << 3) | ((is_unit && k->hidden) ? 4u : 0u) | (is_unit ? 1u : 2u);
            cv->unit_l1[uslot] = (PlaceUnitEntry){uanc, udrop, ta, stamp};
        }
    }
    if (!is_unit) return false;
    LeanTerm tb = place_infer_only(pc, depth, b);
    return tb && (tb == ta || place_defeq(pc, depth, tb, ta));
}

static inline bool pl_proj_abbrev_hit(PlConvCtx ctx, LeanTerm a, LeanTerm b, const LeanDecl *fa) {
    (void)a; (void)b;
    if (fa->hidden) ctx.k->hidden = true;
    return true;
}

#define CONV_CTX                      PlConvCtx
#define CONV_RES                      bool
#define CONV_STEP                     LeanTerm
#define CONV_EDGE                     PlaceCallEdge
#define CONV_SCOPE                    int
#define CONV_EXP_FRAME                PlaceExpansion
#define CONV_TYPE_RES                 LeanTerm
#define CONV_FN(name)                 pl_##name
#define CONV_OK(r)                    (r)
#define CONV_FAIL                     false
#define CONV_STEP_OK(s)               ((s) != 0)
#define CONV_STEP_TERM(k, s)          ((void)(k), (s))
#define CONV_TYPE_OK(t)               ((t) != 0)
#define CONV_TYPE_TERM(k, t)          ((void)(k), (t))
#define CONV_ALIVE(ctx)               (!(ctx).pc->ln_bailed)
#define CONV_AT_ROOT(ctx)             ((ctx).depth == 0u)
#define CONV_EXPANDING(ctx)           ((ctx).pc->st->conv->expanding != NULL)
#define CONV_USE_PMASK(ctx)           ((void)(ctx), true)
#define CONV_IS_IMMUTABLE_LOCAL(c, h) pl_is_immutable_local((c), (h))
#define CONV_VAR_DOMAIN(c, raw)       pl_var_domain((c), (raw))
#define CONV_UNTYPED_REDEX(c, ep)     pl_untyped_redex((c), (ep))
#define CONV_SINGLE_VALUED_LOCAL(c, h, ex) pl_single_valued_local((c), (h), (ex))
#define CONV_IS_UNIT_SELF(c, a, b, t) pl_is_unit_self((c), (a), (b), (t))
#define CONV_COMPARE(c, a, b)         place_defeq((c).pc, (c).depth, (a), (b))
#define CONV_RECORD_MISMATCH(c, a, b) ((void)(c), (void)(a), (void)(b), false)
#define CONV_NEED_BLOCKED(c)          ((void)(c), false)
#define CONV_REFL(c, a)               ((void)(c), (void)(a), true)
#define CONV_SYMM(c, r)               ((void)(c), (r))
#define CONV_TRANS_STEP(c, s, r)      ((void)(c), (void)(s), (r))
#define CONV_STEP_TO_RES(c, s)        ((void)(c), (s) != 0)
#define CONV_FINISH(c, l, m, r)       ((void)(c), (void)(l), (void)(r), (m))
#define CONV_EXTEND(c, p, s)          ((void)(c), (void)(p), (s))
#define CONV_MEET_EQUAL(c, l, r, a)   ((void)(c), (void)(l), (void)(r), (void)(a), true)
#define CONV_MID_CACHE(c, l, r, a, b, o, res) pl_mid_cache((c), (l), (r), (a), (b), (o), (res))
#define CONV_SORT_EQ(c, a, b)         lean_level_eq((c).k, first((c).k, (a)), first((c).k, (b)))
#define CONV_CONST_EQ(c, a, b)        (first((c).k, (a)) == first((c).k, (b)) && \
                                       lean_levels_eq((c).k, second((c).k, (a)), second((c).k, (b))))
#define CONV_VAR_EQ(c, a, b)          (first((c).k, (a)) == first((c).k, (b)))
#define CONV_APP_EQ(c, a, b, f, x)    ((void)(c), (void)(a), (void)(b), (f) && (x))
#define CONV_PROJ_EQ(c, a, b, o)      ((void)(c), (void)(a), (void)(b), (o))
#define CONV_BINDER_EQ(c, op, a, b)   pl_binder_eq((c), (op), (a), (b))
#define CONV_NEUTRAL_CHAIN(c, a, b)   pl_neutral_chain((c), (a), (b))
#define CONV_CALL_READ                place_call_read
#define CONV_CALL_SAVE                place_call_save
#define CONV_SPINE_BEGIN(c, m, a, b, hr, sc, gr, rd) \
    pl_spine_begin((c), (m), (a), (b), (hr), (sc), (gr), (rd))
#define CONV_EDGE_SET(edge, q)        ((void)(edge), (void)(q))
#define CONV_SPINE_FINISH(c, sc, gr, pm, a, hr, sp, m, rd) \
    pl_spine_finish((c), (sc), (gr), (pm), (a), (hr), (sp), (m), (rd))
#define CONV_UNFOLD_TERM(c, a)        place_unfold_once((c).pc, (a))
#define CONV_DELTA_STEP(c, a)         place_unfold_once((c).pc, (a))
#define CONV_DELTA_RES(c, a)          ((void)(c), (void)(a), true)
#define CONV_DELTA_MEET(c, a, b)      ((void)(c), (void)(a), (void)(b), true)
#define CONV_DELTA_LEFT(c, a, p)      ((void)(c), (void)(a), (p))
#define CONV_DELTA_RIGHT(c, b, p)     ((void)(c), (void)(b), (p))
#define CONV_PROJ_ABBREV_HIT(c, a, b, fa) pl_proj_abbrev_hit((c), (a), (b), (fa))
#define CONV_COMMON_CHAIN(c, a, b, la, rb) pl_common_chain((c), (a), (b), (la), (rb))
#define CONV_LOCAL_VALUE(c, x)        pl_local_value((c), (x))
#define CONV_STEP_ENDPOINT(c, ep, u)  pl_step_endpoint((c), (ep), (u))
#define CONV_HEAD_STEP(c, a, u)       place_head_step((c).pc, (c).depth, (a), (u), false)
#define CONV_WHNF(c, a)               place_whnf((c).pc, (c).depth, (a))
#define CONV_OBSERVE(c, cl, v, rt)    pl_observe((c), (cl), (v), (rt))
#define CONV_OBSERVE_IMAGE(c, cl, v, t) pl_observe_image((c), (cl), (v), (t))
#define CONV_PROOF_EQ(c, a, b, ap)    place_proof_eq((c).pc, (c).depth, (a), (b), (ap))
#define CONV_PROOF_CONFLICT(c, a, b, cf) ((void)(c), (void)(a), (void)(b), (void)(cf))
#define CONV_IS_KNOWN_PROOF(c, a, b, cf) ((void)(b), (void)(cf), place_is_known_proof((c).pc, (c).depth, (a)))
#define CONV_OFFSET(c, a, b)          pl_offset((c), (a), (b))
#define CONV_BLOCKED_CASE(c, f, a, h, b) pl_blocked_case((c), (f), (a), (h), (b))
#define CONV_EXPAND_TERM(c, a, lit, eta) pl_expand_term((c), (a), (lit), (eta))
#define CONV_EXPAND_PUSH(c, fr, a, b) pl_expand_push((c), (fr), (a), (b))
#define CONV_EXPAND_POP(c, fr)        pl_expand_pop((c), (fr))
#define CONV_INFER_WHNF(c, a)         pl_infer_whnf((c), (a))
#define CONV_UNIT_CHECK(c, a, b, tr)  pl_unit_check((c), (a), (b), (tr))
#define CONV_SET_RESIDUAL(k, res, cf, mv, a, b) \
    ((void)(k), (void)(res), (void)(cf), (void)(mv), (void)(a), (void)(b))

#include "lean_conv_core.inc"

typedef struct {
    LeanPlaceCtx *pc;
    uint32_t depth;
    LeanTerm a, b;
    bool out;
} PlaceDefeqHop;

static void place_defeq_hop_run(void *ctx) {
    PlaceDefeqHop *h = (PlaceDefeqHop *)ctx;
    h->out = place_defeq(h->pc, h->depth, h->a, h->b);
}

static bool place_defeq(LeanPlaceCtx *pc, uint32_t depth, LeanTerm a, LeanTerm b) {
    LeanKernel *k = pc->k;
    if (!a || !b || pc->ln_bailed || !lean_tick(k)) return false;
    if (lean_stack_low(k)) {
        PlaceDefeqHop hop = {pc, depth, a, b, false};
        return lean_stack_hop(k, place_defeq_hop_run, &hop) && hop.out;
    }
    if (a == b) return true;
    if (!place_conv_ensure(k, pc->st)) return false;
    PlaceConvTables *cv = pc->st->conv;
    if (cv->expanding && place_is_expanding(pc, depth, a, b)) return false;
    uint32_t anc = 0u, drop = 0u;
    place_key_2(pc, depth, a, b, &anc, &drop);
    LeanTerm ca = a < b ? a : b, cb = a < b ? b : a;
    {
        unsigned hit = place_defeq_cache_get(pc, anc, drop, ca, cb);
        if (hit == 1u) return true;
        if (hit == 2u) return false;
    }
    uint32_t uslot = place_hash4(anc, drop, ca, cb) & PLACE_UNFIN_MASK;
    PlaceUnfinEntry *ue = &cv->unfin_l1[uslot];
    uint64_t spent = (ue->gen == pc->decl && ue->anc == anc && ue->drop == drop &&
                      ue->a == ca && ue->b == cb) ? ue->spent : 0u;
    uint64_t start = k->work;
    if (spent && !k->attempts && !depth &&
        (lean_factor_candidate(k, a) || lean_factor_candidate(k, b)) &&
        lean_factor_conflict(k, a, b))
        return false;
    if (k->attempts && spent > k->remaining / 2u) {
        lean_give_up(k, LEAN_SPENT, "work");
        return false;
    }
    uint64_t trunc0 = k->attempt_truncations;
    PlConvCtx ctx = {k, pc, depth};
    bool eq = pl_search_loop(ctx, a, b, NULL);
    if (!k->status && !pc->ln_bailed) {
        if (eq || !k->attempts || k->attempt_truncations == trunc0)
            place_defeq_cache_put(pc, anc, drop, ca, cb, eq);
    } else if (k->limit == LEAN_SPENT && k->work - start > spent &&
               k->work - start < UINT32_MAX) {
        *ue = (PlaceUnfinEntry){anc, drop, ca, cb, pc->decl, (uint32_t)(k->work - start)};
    }
    return eq;
}
