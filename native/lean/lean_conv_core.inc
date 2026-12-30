/* Single-source conversion search engine for CeTTa's native Lean 4 kernel.
 *
 * Included twice with compile-time specialization (zero indirect calls,
 * zero runtime mode branches):
 *   1. native/lean/lean_search.c (evidence mode: De Bruijn L_SCOPE contexts,
 *      returns LeanProof steps checked by lean_evidence.c / exported to MM0).
 *   2. native/lean/lean_place.c via lean_place_whnf.inc (verdict-only mode:
 *      LeanPlaceCtx frames + epoch-stamped caches, returns bool with zero
 *      LeanStep allocations).
 *
 * Both instantiations execute the exact same algorithm, rule order, and
 * search strategy. All syntax predicates live in lean_conv_pred.h. */

static CONV_RES CONV_FN(structural)(CONV_CTX ctx, LeanTerm a, LeanTerm b);

/* Inferring both proof terms can force large arguments. Decline this trial
 * when the result type has a visible positive sort. Ordinary conversion
 * rules still decide the two terms. */
static bool CONV_FN(proof_candidate)(CONV_CTX ctx, const LeanEndpoint *e) {
    LeanKernel *k = ctx.k;
    LeanTerm raw = e->head;
    uint32_t n = e->arity;
    const LeanDecl *head = e->decl;
    if (!n && (e->op == L_PI || e->op == L_SORT || e->op == L_NAT ||
               e->op == L_STRING || e->op == L_BYTES))
        return false;
    if (head) return !(head->visible_data && n <= head->pi_arity);
    LeanTerm vdom = CONV_VAR_DOMAIN(ctx, raw);
    if (vdom) return !lean_data_result(k, vdom, n);
    if (tag(k, raw) == L_PROJ) {
        const LeanDecl *family = lean_find(k, first(k, raw));
        uint32_t slot = index_of(k, second(k, raw));
        if (family && family->kind == LD_FAMILY && width(k, family->ctors) == 1u) {
            const LeanDecl *ctor = lean_find(k, part(k, family->ctors, 0));
            if (ctor && ctor->kind == LD_CTOR && ctor->family == family->name &&
                slot < ctor->fields) {
                if (!n && ctor->fields && !ctor->field_levels) {
                    if (k->wave_worker) k->wave_field_level_miss = true;
                } else if (!n && tag(k, part(k, ctor->field_levels, slot)) == L_SUCC) {
                    return false;
                }
                LeanTerm t = ctor->type;
                for (uint32_t j = 0; j < ctor->num_params + slot; ++j) t = body_of(k, t);
                if (tag(k, t) == L_PI) return !lean_data_result(k, domain(k, t), n);
            }
        }
    }
    return true;
}

/* Congruence of two calls with n arguments each, given a result that the
 * functions agree. Never compare partial calls by themselves: unfolding
 * them could force branches that the full call discards. */
static CONV_RES CONV_FN(same_call)(CONV_CTX ctx, LeanTerm a, LeanTerm b, uint32_t n,
                                   CONV_RES head_res, const LeanDecl *head_decl) {
    LeanKernel *k = ctx.k;
    CONV_EDGE local[32];
    CONV_EDGE *spine = n <= 32u ? local : malloc((size_t)n * sizeof(*spine));
    if (!spine) { lean_fail(k, LEAN_RESOURCE, "congruence spine"); return CONV_FAIL; }
    CettaMamCallSpan match = cetta_mam_align_calls(k, a, b, n, CONV_CALL_READ, NULL,
                                                   spine, CONV_CALL_SAVE);
    uint32_t m = match.count;
    a = (LeanTerm)match.left;
    b = (LeanTerm)match.right;
    CONV_SCOPE scope;
    bool grouped = false, ready = false;
    CONV_SPINE_BEGIN(ctx, m, a, b, &head_res, &scope, &grouped, &ready);
    uint64_t pmask = (head_decl && CONV_USE_PMASK(ctx)) ? head_decl->prop_args : 0u;
    uint32_t start_j = 0u;
    /* When two eliminators are stuck, compare non-Prop scrutinees first
     * before searching for equalities between their branches. */
    if (ready && head_decl && head_decl->kind == LD_REC &&
        lean_saturated(head_decl, n) && m > 0u) {
        if (spine[0].open && !cetta_mam_arg_is_irrelevant(pmask, n - 1u)) {
            CONV_RES q = CONV_COMPARE(ctx, second(k, spine[0].left), second(k, spine[0].right));
            if (!CONV_OK(q)) ready = false;
            else {
                CONV_EDGE_SET(spine[0], q);
                spine[0].open = false;
            }
        }
        start_j = 1u;
    }
    uint32_t non_prop_open = 0u;
    if (ready) {
        for (uint32_t j = m; j > start_j; --j) {
            uint32_t idx = j - 1u;
            uint32_t arg_idx = n - j;
            if (spine[idx].open && !cetta_mam_arg_is_irrelevant(pmask, arg_idx))
                ++non_prop_open;
        }
    }
    /* One fast bounded pass catches quick mismatches across all differing
     * non-Prop arguments without nested iterative deepening blowups. During
     * an initial short congruence probe (remaining <= 4 * k->attempt), allow
     * one bounded pass so a slow first argument cannot hide a cheap mismatch
     * on a later argument; during wider dovetail rounds, commit to Pass 1. */
    if (ready && non_prop_open > 1u &&
        (!k->attempts || (k->attempts == 1u && k->remaining <= k->attempt * 16u && k->remaining >= 1024u))) {
        uint64_t size = !k->attempts ? k->attempt : k->remaining / (non_prop_open + 1u);
        if (size > k->attempt) size = k->attempt;
        for (uint32_t j = m; ready && j > start_j; --j) {
            uint32_t idx = j - 1u;
            uint32_t arg_idx = n - j;
            if (!spine[idx].open || cetta_mam_arg_is_irrelevant(pmask, arg_idx)) continue;
            LeanAttempt att = lean_begin_attempt(k, size);
            CONV_RES q = CONV_COMPARE(ctx, second(k, spine[idx].left), second(k, spine[idx].right));
            if (lean_end_attempt(k, att)) {
                if (att.limited) continue;
                break;
            }
            if (!CONV_OK(q)) {
                if (!k->status) {
                    q = CONV_RECORD_MISMATCH(ctx, second(k, spine[idx].left), second(k, spine[idx].right));
                    if (CONV_OK(q)) {
                        CONV_EDGE_SET(spine[idx], q);
                        spine[idx].open = false;
                        --non_prop_open;
                        continue;
                    }
                }
                ready = false;
                break;
            }
            CONV_EDGE_SET(spine[idx], q);
            spine[idx].open = false;
            --non_prop_open;
        }
    }
    /* Pass 1: settle every remaining non-Prop argument. */
    if (ready) {
        for (uint32_t j = m; ready && j > start_j; --j) {
            uint32_t idx = j - 1u;
            uint32_t arg_idx = n - j;
            if (!spine[idx].open || cetta_mam_arg_is_irrelevant(pmask, arg_idx)) continue;
            CONV_RES q = CONV_COMPARE(ctx, second(k, spine[idx].left), second(k, spine[idx].right));
            if (!CONV_OK(q)) { ready = false; break; }
            CONV_EDGE_SET(spine[idx], q);
            spine[idx].open = false;
        }
    }
    /* Pass 2 (evidence mode discharges Prop args + builds spine proof;
     * verdict mode returns ready directly since non-Prop args agree). */
    CONV_RES out = CONV_SPINE_FINISH(ctx, scope, grouped, pmask, a, head_res, spine, m, ready);
    if (spine != local) free(spine);
    return out;
}

static CONV_RES CONV_FN(structural)(CONV_CTX ctx, LeanTerm a, LeanTerm b) {
    LeanKernel *k = ctx.k;
    if (a == b) return CONV_REFL(ctx, a);
    LeanTag op = tag(k, a);
    if (op != tag(k, b)) return CONV_FAIL;
    switch (op) {
    case L_CONST:
        return CONV_CONST_EQ(ctx, a, b);
    case L_SORT:
        return CONV_SORT_EQ(ctx, a, b);
    case L_VAR:
        return CONV_VAR_EQ(ctx, a, b);
    case L_APP: {
        uint32_t m = 0, n = 0;
        LeanTerm ha = lean_spine(k, a, &m), hb = lean_spine(k, b, &n);
        if (first(k, a) == first(k, b) && CONV_IS_IMMUTABLE_LOCAL(ctx, ha))
            return CONV_NEUTRAL_CHAIN(ctx, a, b);
        if (m == n) {
            const LeanDecl *da = tag(k, ha) == L_CONST ? lean_find(k, first(k, ha)) : NULL;
            const LeanDecl *db = tag(k, hb) == L_CONST ? lean_find(k, first(k, hb)) : NULL;
            if (ha == hb) {
                const LeanDecl *pd = (da && width(k, second(k, ha)) == width(k, da->params)) ? da : NULL;
                return CONV_FN(same_call)(ctx, a, b, n, CONV_FAIL, pd);
            }
            if (da && da == db) {
                CONV_RES hres = CONV_CONST_EQ(ctx, ha, hb);
                if (!CONV_OK(hres)) return CONV_FAIL;
                const LeanDecl *pd = (width(k, second(k, ha)) == width(k, da->params) &&
                                      width(k, second(k, hb)) == width(k, da->params)) ? da : NULL;
                return CONV_FN(same_call)(ctx, a, b, n, hres, pd);
            }
        }
        CONV_RES f = CONV_COMPARE(ctx, first(k, a), first(k, b));
        if (!CONV_OK(f)) return CONV_FAIL;
        CONV_RES arg = CONV_COMPARE(ctx, second(k, a), second(k, b));
        return CONV_OK(arg) ? CONV_APP_EQ(ctx, a, b, f, arg) : CONV_FAIL;
    }
    case L_PI:
    case L_LAM:
        return CONV_BINDER_EQ(ctx, op, a, b);
    case L_PROJ: {
        if (first(k, a) != first(k, b) || second(k, a) != second(k, b)) return CONV_FAIL;
        CONV_RES obj = CONV_COMPARE(ctx, third(k, a), third(k, b));
        return CONV_OK(obj) ? CONV_PROJ_EQ(ctx, a, b, obj) : CONV_FAIL;
    }
    default:
        return CONV_FAIL;
    }
}

static CONV_RES CONV_FN(common)(CONV_CTX ctx, const LeanEndpoint *ea, const LeanEndpoint *eb,
                                bool direct, bool initial, bool *similar) {
    LeanKernel *k = ctx.k;
    const LeanDecl *fa = ea->decl, *fb = eb->decl;
    if (!lean_is_def(fa) || !lean_is_def(fb)) return CONV_FAIL;
    /* Zero-allocation projection abbreviation shortcut (HAdd.hAdd, OfNat.ofNat, ...). */
    bool proj_hit = false, proj_clear_sim = false;
    if (lean_proj_abbrev_check(k, ea, eb, &proj_hit, &proj_clear_sim)) {
        if (proj_hit) return CONV_PROJ_ABBREV_HIT(ctx, ea->term, eb->term, fa);
        if (proj_clear_sim && *similar) *similar = false;
        return CONV_FAIL;
    }
    if (fa != fb) {
        /* Exact algebraic head filter: skip unfolding when neither side can meet. */
        LeanTerm ha_out = (ea->arity >= fa->lam_arity && fa->lam_arity < 255u) ? fa->body_head : 0u;
        LeanTerm hb_out = (eb->arity >= fb->lam_arity && fb->lam_arity < 255u) ? fb->body_head : 0u;
        bool a_hits_b = (!ha_out || ha_out == fb->name);
        bool b_hits_a = (!hb_out || hb_out == fa->name);
        bool ab_meet  = (!ha_out || !hb_out || ha_out == hb_out);
        if (!a_hits_b && !b_hits_a && !ab_meet) return CONV_FAIL;
        LeanTerm la = (a_hits_b || ab_meet) ? CONV_UNFOLD_TERM(ctx, ea->term) : 0;
        if (la == eb->term) return CONV_DELTA_RES(ctx, ea->term);
        LeanTerm rb = (b_hits_a || (ab_meet && la)) ? CONV_UNFOLD_TERM(ctx, eb->term) : 0;
        if (rb == ea->term) return CONV_SYMM(ctx, CONV_DELTA_RES(ctx, eb->term));
        if (la && la == rb) return CONV_DELTA_MEET(ctx, ea->term, eb->term);
        /* A wrapper may present the other operation with its arguments
         * rearranged. Compare those arguments before opening a shared record. */
        if (direct && (la || rb)) {
            bool left = la && lean_aligned(k, la, eb);
            bool right = !left && rb && lean_aligned(k, rb, ea);
            if (left || right) {
                LeanAttempt att = lean_begin_attempt(k, k->attempt);
                CONV_RES p = CONV_FN(structural)(ctx, left ? la : ea->term, right ? rb : eb->term);
                if (!lean_end_attempt(k, att) && CONV_OK(p))
                    return left ? CONV_DELTA_LEFT(ctx, ea->term, p)
                                : CONV_DELTA_RIGHT(ctx, eb->term, p);
            }
        }
        return CONV_FAIL;
    }
    LeanTerm la = CONV_UNFOLD_TERM(ctx, ea->term);
    if (la == eb->term) return CONV_DELTA_RES(ctx, ea->term);
    LeanTerm rb = CONV_UNFOLD_TERM(ctx, eb->term);
    if (rb == ea->term) return CONV_SYMM(ctx, CONV_DELTA_RES(ctx, eb->term));
    if (la && la == rb) return CONV_DELTA_MEET(ctx, ea->term, eb->term);
    if (*similar && la && rb && lean_selects(k, la, rb)) *similar = false;
    if (initial && *similar && la && rb && tag(k, ea->term) == L_APP)
        return CONV_COMMON_CHAIN(ctx, ea->term, eb->term, la, rb);
    return CONV_FAIL;
}

/* A projection need only compute its selected field. Look for a common
 * receiver by unfolding definitions before evaluating either record to
 * a constructor. */
static CONV_RES CONV_FN(selection)(CONV_CTX ctx, LeanTerm a, LeanTerm b) {
    LeanKernel *k = ctx.k;
    uint32_t m = 0, n = 0;
    LeanTerm u = lean_spine(k, a, &m), v = lean_spine(k, b, &n);
    if (m != n || tag(k, u) != L_PROJ || tag(k, v) != L_PROJ ||
        first(k, u) != first(k, v) || second(k, u) != second(k, v))
        return CONV_FAIL;
    LeanTerm x = third(k, u), y = third(k, v);
    CONV_STEP l = 0, r = 0;
    while (CONV_ALIVE(ctx) && lean_tick(k)) {
        LeanEndpoint a_view = lean_inspect(k, x), b_view = lean_inspect(k, y);
        const LeanDecl *f = a_view.decl, *h = b_view.decl;
        CONV_RES p = CONV_FAIL;
        if (x == y || (lean_is_def(f) && a_view.arity && lean_alike(&a_view, &b_view))) {
            LeanAttempt att = lean_begin_attempt(k, lean_is_brief(f) ? k->attempt / 16u : k->attempt);
            p = CONV_FN(structural)(ctx, x, y);
            if (lean_end_attempt(k, att)) p = CONV_FAIL;
        } else if (!f && !h) {
            p = CONV_FN(selection)(ctx, x, y);
        }
        if (CONV_OK(p)) {
            CONV_RES obj = CONV_FINISH(ctx, l, p, r);
            if (!CONV_OK(obj)) return CONV_FAIL;
            CONV_RES proj = u == v ? CONV_REFL(ctx, u) : CONV_PROJ_EQ(ctx, u, v, obj);
            return m ? CONV_FN(same_call)(ctx, a, b, m, proj, NULL) : proj;
        }
        CONV_STEP a_step = CONV_LOCAL_VALUE(ctx, x);
        CONV_STEP b_step = CONV_LOCAL_VALUE(ctx, y);
        if (!CONV_STEP_OK(a_step) && !CONV_STEP_OK(b_step)) {
            if (lean_is_def(f) && (!lean_is_def(h) || f->height >= h->height))
                a_step = CONV_DELTA_STEP(ctx, x);
            if (lean_is_def(h) && (!lean_is_def(f) || h->height >= f->height))
                b_step = CONV_DELTA_STEP(ctx, y);
        }
        if (!CONV_STEP_OK(a_step) && !CONV_STEP_OK(b_step)) return CONV_FAIL;
        if (CONV_STEP_OK(a_step)) {
            l = CONV_EXTEND(ctx, l, a_step);
            if (!CONV_STEP_OK(l)) return CONV_FAIL;
            x = CONV_STEP_TERM(k, l);
        }
        if (CONV_STEP_OK(b_step)) {
            r = CONV_EXTEND(ctx, r, b_step);
            if (!CONV_STEP_OK(r)) return CONV_FAIL;
            y = CONV_STEP_TERM(k, r);
        }
    }
    return CONV_FAIL;
}

static CONV_RES CONV_FN(same_receiver)(CONV_CTX ctx, LeanTerm a, LeanTerm b) {
    LeanKernel *k = ctx.k;
    if (tag(k, a) != L_PROJ && !(tag(k, a) == L_APP && tag(k, b) == L_APP)) return CONV_FAIL;
    LeanAttempt att = lean_begin_attempt(k, k->attempt);
    CONV_RES p = CONV_FN(selection)(ctx, a, b);
    return lean_end_attempt(k, att) ? CONV_FAIL : p;
}

static CONV_RES CONV_FN(visible_field)(CONV_CTX ctx, LeanTerm a, LeanTerm b) {
    LeanKernel *k = ctx.k;
    if (tag(k, a) != L_PROJ || !lean_visible_record(k, third(k, a))) return CONV_FAIL;
    CONV_STEP step = CONV_HEAD_STEP(ctx, a, false);
    if (!CONV_STEP_OK(step)) return CONV_FAIL;
    LeanTerm value = CONV_STEP_TERM(k, step);
    if (!value || value == a) return CONV_FAIL;
    if (value == b) return CONV_STEP_TO_RES(ctx, step);
    CONV_RES q = CONV_COMPARE(ctx, value, b);
    return CONV_OK(q) ? CONV_TRANS_STEP(ctx, step, q) : CONV_FAIL;
}

static CONV_RES CONV_FN(current_structure)(CONV_CTX ctx, const LeanEndpoint *ea,
                                           const LeanEndpoint *eb, bool similar) {
    LeanKernel *k = ctx.k;
    if (similar && ea->arity && ea->head == eb->head && CONV_USE_PMASK(ctx)) {
        const LeanDecl *pd = (ea->op == L_CONST && ea->decl &&
                              width(k, second(k, ea->head)) == width(k, ea->decl->params))
                           ? ea->decl : NULL;
        return CONV_FN(same_call)(ctx, ea->term, eb->term, ea->arity, CONV_FAIL, pd);
    }
    return CONV_FN(structural)(ctx, ea->term, eb->term);
}

static CONV_RES CONV_FN(congruent)(CONV_CTX ctx, const LeanEndpoint *ea,
                                   const LeanEndpoint *eb, bool similar, bool *truncated) {
    LeanKernel *k = ctx.k;
    if (k->status || lean_clashing_fields(k, ea, eb, NULL)) return CONV_FAIL;
    if (!similar || !lean_reducible_head(ea))
        return CONV_FN(current_structure)(ctx, ea, eb, similar);
    if (k->attempts && !k->unfold_probes && !lean_is_brief(ea->decl))
        return CONV_FN(current_structure)(ctx, ea, eb, similar);
    LeanAttempt att = lean_begin_attempt(k, k->attempt);
    CONV_RES p = CONV_FN(current_structure)(ctx, ea, eb, similar);
    if (lean_end_attempt(k, att)) {
        if (truncated) *truncated = true;
        return CONV_FAIL;
    }
    return p;
}

static bool CONV_FN(stuck)(CONV_CTX ctx, const LeanEndpoint *ea, const LeanEndpoint *eb,
                           bool similar, LeanTerm *conflict) {
    LeanKernel *k = ctx.k;
    LeanTerm x = ea->term, y = eb->term;
    if (lean_clashing_fields(k, ea, eb, conflict)) return true;
    bool addition = ea->decl && ea->decl->arithmetic == ADD && lean_is_addition(k, x);
    if (similar && addition && lean_same_offset(k, x, y)) {
        CONV_STEP ws = CONV_WHNF(ctx, second(k, x));
        if (CONV_STEP_OK(ws) && tag(k, CONV_STEP_TERM(k, ws)) == L_NAT) return true;
    }
    if (addition && first(k, x) == first(k, y)) {
        CONV_STEP wa = CONV_WHNF(ctx, second(k, x));
        CONV_STEP wb = CONV_STEP_OK(wa) ? CONV_WHNF(ctx, second(k, y)) : 0;
        if (CONV_STEP_OK(wa) && CONV_STEP_OK(wb)) {
            LeanTerm a = CONV_STEP_TERM(k, wa), b = CONV_STEP_TERM(k, wb);
            if (tag(k, a) == L_NAT && tag(k, b) == L_NAT && a != b) {
                if (conflict) *conflict = LEAN_TUPLE(k, a, b);
                return true;
            }
        }
    }
    return CONV_BLOCKED_CASE(ctx, ea->decl, x, eb->decl, y) ||
           CONV_BLOCKED_CASE(ctx, eb->decl, y, ea->decl, x);
}

static CONV_RES CONV_FN(observe_pair)(CONV_CTX ctx, LeanTerm call, LeanTerm value,
                                      const LeanDecl *vdecl, LeanTerm *conflict) {
    LeanKernel *k = ctx.k;
    if (k->status || tag(k, call) != L_APP ||
        !(tag(k, value) == L_NAT ||
          (tag(k, value) == L_CONST && vdecl && vdecl->family == k->boolean)))
        return CONV_FAIL;
    if (lean_power_nonzero(k, call, value)) {
        if (conflict) *conflict = LEAN_TUPLE(k, call, value);
        return CONV_FAIL;
    }
    if (!k->attempts && CONV_AT_ROOT(ctx) && tag(k, value) == L_NAT &&
        lean_large_recursor(k, call)) {
        LeanTerm gap = lean_factor_conflict(k, call, value);
        if (gap) {
            if (conflict) *conflict = gap;
            return CONV_FAIL;
        }
    }
    bool obs_root = false;
    CONV_RES p = CONV_OBSERVE(ctx, call, value, &obs_root);
    if (!CONV_OK(p) && !k->status && !k->observed && k->version->has_byte_arrays) {
        LeanTerm target = lean_take_observation_request(k);
        if (target && obs_root && lean_default_history(k) &&
            !k->checking_equations && !k->attempts && !k->graph.replay &&
            !CONV_EXPANDING(ctx))
            p = CONV_OBSERVE_IMAGE(ctx, call, value, target);
    }
    if (!CONV_OK(p) && !k->status && k->observed && k->observed != value) {
        if (conflict) *conflict = LEAN_TUPLE(k, k->observed, value);
    }
    return p;
}

static CONV_RES CONV_FN(expand_one)(CONV_CTX ctx, LeanTerm a, LeanTerm b,
                                    LeanConvExpand method, const LeanDecl *h) {
    LeanKernel *k = ctx.k;
    bool is_lit = true, is_eta = false;
    switch (method) {
    case LEAN_EXPAND_STRING:
        if ((tag(k, a) != L_STRING && tag(k, a) != L_BYTES) || tag(k, b) == tag(k, a))
            return CONV_FAIL;
        break;
    case LEAN_EXPAND_NUMBER:
        if (tag(k, a) != L_NAT || !lean_is_ctor(h) || h->family != k->nat)
            return CONV_FAIL;
        break;
    case LEAN_EXPAND_ETA:
        if (tag(k, a) == L_LAM || (tag(k, b) != L_LAM && !lean_is_ctor(h)))
            return CONV_FAIL;
        is_lit = false;
        is_eta = (tag(k, b) == L_LAM);
        break;
    }
    CONV_STEP p = CONV_EXPAND_TERM(ctx, a, is_lit, is_eta);
    if (!CONV_STEP_OK(p)) return CONV_FAIL;
    LeanTerm v = CONV_STEP_TERM(k, p);
    CONV_RES q = (method == LEAN_EXPAND_STRING &&
                  (tag(k, a) == L_BYTES || first(k, v) != first(k, b)))
               ? CONV_COMPARE(ctx, v, b)
               : CONV_FN(structural)(ctx, v, b);
    return CONV_OK(q) ? CONV_TRANS_STEP(ctx, p, q) : CONV_FAIL;
}

static CONV_RES CONV_FN(by_parts)(CONV_CTX ctx, LeanTerm a, LeanTerm b, bool is_lam) {
    LeanKernel *k = ctx.k;
    CONV_STEP l = CONV_EXPAND_TERM(ctx, a, false, is_lam);
    if (!CONV_STEP_OK(l)) return CONV_FAIL;
    CONV_STEP r = CONV_EXPAND_TERM(ctx, b, false, is_lam);
    if (!CONV_STEP_OK(r)) return CONV_FAIL;
    LeanTerm x = CONV_STEP_TERM(k, l), y = CONV_STEP_TERM(k, r);
    CONV_EXP_FRAME pending;
    CONV_EXPAND_PUSH(ctx, &pending, a, b);
    CONV_RES parts = CONV_FN(structural)(ctx, x, y);
    CONV_EXPAND_POP(ctx, &pending);
    return CONV_FINISH(ctx, l, parts, r);
}

static bool CONV_FN(single_valued)(CONV_CTX ctx, LeanTerm type) {
    LeanKernel *k = ctx.k;
    uint32_t extra = 0u;
    while (tag(k, type) == L_PI) {
        ++extra;
        type = body_of(k, type);
    }
    uint32_t n = 0;
    LeanTerm head = lean_spine(k, type, &n);
    int local_sv = CONV_SINGLE_VALUED_LOCAL(ctx, head, extra);
    if (local_sv >= 0) return local_sv != 0;
    if (tag(k, head) != L_CONST) return tag(k, head) != L_SORT;
    const LeanDecl *d = lean_find(k, first(k, head));
    if (!d) return true;
    if (d->kind == LD_FAMILY) return (d->features & LEAN_ETA) != 0;
    return d->kind == LD_DEF || d->kind == LD_REC ||
           (d->kind == LD_QUOT && d->ordinal == 2u);
}

static CONV_RES CONV_FN(units)(CONV_CTX ctx, const LeanEndpoint *ea, const LeanEndpoint *eb) {
    LeanKernel *k = ctx.k;
    LeanTerm a = ea->term, b = eb->term;
    if (!lean_ordinary(k, a) || !lean_ordinary(k, b)) return CONV_FAIL;
    bool ctor_a = lean_is_ctor(ea->decl), ctor_b = lean_is_ctor(eb->decl);
    if (!k->version->extended_eta) {
        if ((ctor_a && lean_waits(k, ea)) || (ctor_b && lean_waits(k, eb)))
            return CONV_FN(by_parts)(ctx, a, b, true);
        if (ctor_a || ctor_b) return CONV_FAIL;
        CONV_STEP l = CONV_EXPAND_TERM(ctx, a, false, false);
        if (!CONV_STEP_OK(l)) return CONV_FAIL;
        LeanTerm xa = CONV_STEP_TERM(k, l);
        const LeanDecl *ctor = lean_root_decl(k, xa);
        if (!ctor || ctor->fields) return CONV_FAIL;
        CONV_STEP r = CONV_EXPAND_TERM(ctx, b, false, false);
        if (!CONV_STEP_OK(r)) return CONV_FAIL;
        LeanTerm xb = CONV_STEP_TERM(k, r);
        if (lean_root_decl(k, xb) != ctor) return CONV_FAIL;
        return CONV_FINISH(ctx, l, CONV_COMPARE(ctx, xa, xb), r);
    }
    if (lean_waits(k, ea) || lean_waits(k, eb))
        return CONV_FN(by_parts)(ctx, a, b, true);
    if (ctor_a || ctor_b) return CONV_FAIL;
    CONV_TYPE_RES ta_res = CONV_INFER_WHNF(ctx, a);
    if (!CONV_TYPE_OK(ta_res)) return CONV_FAIL;
    LeanTerm type = CONV_TYPE_TERM(k, ta_res);
    if (!CONV_FN(single_valued)(ctx, type)) return CONV_FAIL;
    if (CONV_IS_UNIT_SELF(ctx, a, b, type))
        return CONV_FN(by_parts)(ctx, a, b, tag(k, type) == L_PI);
    return CONV_UNIT_CHECK(ctx, a, b, ta_res);
}

/* Attempt a one-shot bounded WHNF to reach target's constructor. Latch *tried
 * once invoked so long computations (> k->attempt ticks) do not re-run a
 * discarded 4096-tick WHNF on every step of search_loop (O(N * attempt)). */
static CONV_STEP CONV_FN(ctor_value)(CONV_CTX ctx, const LeanEndpoint *x,
                                     const LeanEndpoint *target, bool *tried) {
    LeanKernel *k = ctx.k;
    if (!lean_ctor_value_eligible(k, x, target)) return 0;
    *tried = true;
    LeanTerm call = x->term;
    LeanAttempt att = lean_begin_attempt(k, k->attempt);
    CONV_STEP p = CONV_WHNF(ctx, call);
    if (lean_end_attempt(k, att) || !CONV_STEP_OK(p)) return 0;
    LeanTerm v = CONV_STEP_TERM(k, p);
    return (v && v != call && lean_root_decl(k, v) == target->decl) ? p : 0;
}

static CONV_STEP CONV_FN(preferred)(CONV_CTX ctx, const LeanEndpoint *a, const LeanEndpoint *b) {
    LeanKernel *k = ctx.k;
    return !k->status && lean_preferred(k, a->decl, a->term, b->decl, b->term)
         ? CONV_STEP_ENDPOINT(ctx, a, true) : 0;
}

/* Unified conversion search loop. Every round settles cheap structural,
 * definition, observation, proof-irrelevance, and projection cases first,
 * then advances an endpoint or falls back to eta/unit/numeral expansion. */
static CONV_RES CONV_FN(search_loop)(CONV_CTX ctx, LeanTerm a, LeanTerm b, LeanTerm *residual) {
    LeanKernel *k = ctx.k;
    CONV_STEP l = 0, r = 0;
    bool initial = true, unasked = true, ctor_tried_a = false, ctor_tried_b = false;
    LeanEndpoint ea = {0}, eb = {0};
    LeanTerm conflict = 0;

    while (CONV_ALIVE(ctx) && lean_tick(k)) {
        if (!initial) {
            if (a == b) return CONV_MEET_EQUAL(ctx, l, r, a);
            CONV_RES cached = CONV_FAIL;
            if (CONV_MID_CACHE(ctx, l, r, a, b, &cached, residual))
                return cached;
        } else if (a == b) {
            return CONV_REFL(ctx, a);
        }

        /* Fast tag dispatch when both endpoints share a rigid constructor tag. */
        LeanTag ta = tag(k, a), tb = tag(k, b);
        if (ta == tb) {
            if (ta == L_SORT) {
                CONV_RES p = CONV_SORT_EQ(ctx, a, b);
                if (CONV_OK(p)) return CONV_FINISH(ctx, l, p, r);
                goto stop;
            }
            if (ta == L_PI) {
                CONV_RES p = CONV_FN(structural)(ctx, a, b);
                if (CONV_OK(p)) return CONV_FINISH(ctx, l, p, r);
                goto stop;
            }
            if (ta == L_NAT || ta == L_STRING || ta == L_BYTES)
                goto stop;
            if (ta == L_CONST) {
                CONV_RES p = CONV_CONST_EQ(ctx, a, b);
                if (CONV_OK(p)) return CONV_FINISH(ctx, l, p, r);
            }
        }

        if (a != ea.term) ea = lean_inspect(k, a);
        if (b != eb.term) eb = lean_inspect(k, b);
        const LeanDecl *fa = ea.decl, *fb = eb.decl;
        bool sim = lean_alike(&ea, &eb);
        bool direct = k->retain_history && !k->trace && !k->checking_equations &&
                      !CONV_EXPANDING(ctx) && k->graph.history && k->graph.history->active;
        bool cong_tried = false, cong_failed = false, cong_truncated = false;
        CONV_STEP sleft = 0, sright = 0;

        /* 0. Direct visible beta, data-family/data-ctor congruence, and
         * constructor-value fast paths. */
        if (direct) {
            if (k->graph.support_only && !CONV_AT_ROOT(ctx) && (!fa || !fb)) {
                if (ea.op == L_LAM && ea.arity && tb != L_NAT && !lean_is_ctor(fb))
                    sleft = CONV_STEP_ENDPOINT(ctx, &ea, false);
                if (eb.op == L_LAM && eb.arity && ta != L_NAT && !lean_is_ctor(fa))
                    sright = CONV_STEP_ENDPOINT(ctx, &eb, false);
                if (CONV_STEP_OK(sleft) || CONV_STEP_OK(sright)) goto move;
            }
            if (sim && fa && fa == fb &&
                (fa->kind == LD_FAMILY ||
                 (lean_is_ctor(fa) && lean_data_family(k, lean_find(k, fa->family))))) {
                cong_tried = true;
                CONV_RES p = CONV_FN(congruent)(ctx, &ea, &eb, sim, &cong_truncated);
                if (CONV_OK(p)) return CONV_FINISH(ctx, l, p, r);
                if (!k->status && !cong_truncated) cong_failed = true;
            } else if (!ctor_tried_a && (!fa || lean_is_def(fa)) && lean_is_ctor(fb)) {
                sleft = CONV_FN(ctor_value)(ctx, &ea, &eb, &ctor_tried_a);
                if (CONV_STEP_OK(sleft)) goto move;
            } else if (!ctor_tried_b && (!fb || lean_is_def(fb)) && lean_is_ctor(fa)) {
                sright = CONV_FN(ctor_value)(ctx, &eb, &ea, &ctor_tried_b);
                if (CONV_STEP_OK(sright)) goto move;
            }
        }

        /* 1. Bounded congruence on same LD_DEF before opening either body. */
        if (k->retain_history && !k->trace && sim && lean_is_def(fa) &&
            (!lean_is_brief(fa) || direct) && ta == L_APP) {
            cong_tried = true;
            CONV_RES p = CONV_FN(congruent)(ctx, &ea, &eb, sim, &cong_truncated);
            if (CONV_OK(p)) return CONV_FINISH(ctx, l, p, r);
            if (!k->status && !cong_truncated) cong_failed = true;
        }

        /* 2. Common definition unfolding (with projection & body_head filters). */
        {
            CONV_RES p = CONV_FN(common)(ctx, &ea, &eb, direct, initial, &sim);
            if (CONV_OK(p)) return CONV_FINISH(ctx, l, p, r);
        }

        /* 3. Concrete call-by-need observation (Nat/Bool reflection). */
        if (initial) {
            CONV_RES p = CONV_FN(observe_pair)(ctx, a, b, fb, &conflict);
            if (CONV_OK(p)) return CONV_FINISH(ctx, l, p, r);
            if (!conflict) {
                p = CONV_FN(observe_pair)(ctx, b, a, fa, &conflict);
                if (CONV_OK(p)) return CONV_FINISH(ctx, l, CONV_SYMM(ctx, p), r);
            }
            if (conflict) goto stop;
        }

        /* 4. Proof irrelevance (asked once after visible untyped redexes clear). */
        bool a_is_proof = false;
        if (unasked && !k->status &&
            (fa || !CONV_UNTYPED_REDEX(ctx, &ea)) &&
            (fb || !CONV_UNTYPED_REDEX(ctx, &eb))) {
            unasked = false;
            if (CONV_FN(proof_candidate)(ctx, &ea) && CONV_FN(proof_candidate)(ctx, &eb)) {
                if (sim && !cong_tried) {
                    cong_tried = true;
                    LeanAttempt att = lean_begin_attempt(k, k->attempt);
                    CONV_RES p = (!k->status && !lean_clashing_fields(k, &ea, &eb, NULL))
                               ? CONV_FN(current_structure)(ctx, &ea, &eb, sim) : CONV_FAIL;
                    if (lean_end_attempt(k, att)) {
                        cong_truncated = true;
                    } else {
                        if (CONV_OK(p)) return CONV_FINISH(ctx, l, p, r);
                        if (!k->status && (lean_reducible_head(&ea) || !CONV_NEED_BLOCKED(ctx)))
                            cong_failed = true;
                    }
                }
                CONV_RES p = CONV_PROOF_EQ(ctx, a, b, &a_is_proof);
                if (CONV_OK(p)) return CONV_FINISH(ctx, l, p, r);
            }
        }
        if (!unasked && (a_is_proof || CONV_IS_KNOWN_PROOF(ctx, a, b, &conflict))) {
            if (a_is_proof) CONV_PROOF_CONFLICT(ctx, a, b, &conflict);
            goto stop;
        }

        /* 5. Same receiver (projections) & visible field of constructor. */
        if (!fa && !fb) {
            CONV_RES p = CONV_FN(same_receiver)(ctx, a, b);
            if (CONV_OK(p)) return CONV_FINISH(ctx, l, p, r);
        }
        {
            CONV_RES p = CONV_FN(visible_field)(ctx, a, b);
            if (CONV_OK(p)) return CONV_FINISH(ctx, l, p, r);
            p = CONV_FN(visible_field)(ctx, b, a);
            if (CONV_OK(p)) return CONV_FINISH(ctx, l, CONV_SYMM(ctx, p), r);
        }

        /* 6. Similar-head congruence (bounded for reducible heads, full for rigid).
         * When a non-brief definition's short congruence trial truncates,
         * geometrically dovetail congruence and unfolding (16:1 favoring
         * congruence) so discarded diverging arguments settle quickly while
         * expensive valid congruences avoid falling into exponential unfolding. */
        if (sim && !cong_failed && !cong_truncated) {
            CONV_RES p = CONV_FN(congruent)(ctx, &ea, &eb, sim, &cong_truncated);
            if (CONV_OK(p)) return CONV_FINISH(ctx, l, p, r);
            if (!k->status && !cong_truncated) cong_failed = true;
        }
        if (sim && cong_truncated && !k->status && !k->attempts &&
            lean_is_def(fa) && !lean_is_brief(fa) &&
            !(fa->arithmetic == ADD && lean_is_addition(k, a) && lean_is_addition(k, b) &&
              first(k, a) != first(k, b) && !lean_same_offset(k, a, b))) {
            LeanTerm ua = CONV_UNFOLD_TERM(ctx, a), ub = CONV_UNFOLD_TERM(ctx, b);
            bool can_unfold = ua && ub && ua != a && ub != b;
            uint64_t last_u = 0;
            for (uint64_t c_budget = k->attempt * 16u;
                 cong_truncated && !k->status && c_budget < k->remaining;
                 c_budget = c_budget <= (UINT64_MAX >> 3) ? c_budget * 8u : UINT64_MAX) {
                if (!lean_clashing_fields(k, &ea, &eb, NULL)) {
                    LeanAttempt watt = lean_begin_attempt(k, c_budget);
                    CONV_RES wp = CONV_FN(current_structure)(ctx, &ea, &eb, sim);
                    if (!lean_end_attempt(k, watt)) {
                        cong_truncated = false;
                        if (CONV_OK(wp)) return CONV_FINISH(ctx, l, wp, r);
                        if (!k->status) cong_failed = true;
                        break;
                    }
                }
                uint64_t u_budget = c_budget / 16u;
                if (u_budget < k->attempt) u_budget = k->attempt;
                if (can_unfold && !k->status && (!last_u || u_budget >= last_u * 4u) &&
                    u_budget < k->remaining) {
                    last_u = u_budget;
                    LeanAttempt uatt = lean_begin_attempt(k, u_budget);
                    ++k->unfold_probes;
                    CONV_RES up = CONV_COMPARE(ctx, ua, ub);
                    --k->unfold_probes;
                    if (!lean_end_attempt(k, uatt)) {
                        if (CONV_OK(up)) {
                            CONV_RES out = CONV_DELTA_LEFT(ctx, a, CONV_DELTA_RIGHT(ctx, b, up));
                            if (CONV_OK(out)) return CONV_FINISH(ctx, l, out, r);
                        }
                        can_unfold = false;
                        cong_truncated = false;
                        if (!k->status) cong_failed = true;
                        break;
                    }
                }
            }
        }

        /* 7. Nat.add offset peeling & incompatibility stop. */
        if (fa && fa->arithmetic == ADD) sleft = CONV_OFFSET(ctx, a, b);
        if (fb && fb->arithmetic == ADD) sright = CONV_OFFSET(ctx, b, a);
        if (CONV_STEP_OK(sleft) || CONV_STEP_OK(sright)) goto move;
        if (sim && cong_truncated && fa && fa->arithmetic == ADD &&
            lean_is_addition(k, a) && lean_same_offset(k, a, b)) {
            CONV_STEP ws = CONV_WHNF(ctx, second(k, a));
            if (CONV_STEP_OK(ws) && tag(k, CONV_STEP_TERM(k, ws)) == L_NAT) {
                /* Nat.add with an identical numeral offset is injective and never
                 * discards its first operand: settle it directly without unfolding
                 * a large successor chain. */
                CONV_RES p = CONV_FN(current_structure)(ctx, &ea, &eb, true);
                if (CONV_OK(p)) return CONV_FINISH(ctx, l, p, r);
                goto stop;
            }
        }
        if (CONV_FN(stuck)(ctx, &ea, &eb, sim && !cong_truncated, &conflict)) goto stop;
        if (sim && !cong_truncated && fa == fb && lean_is_ctor(fa) && ea.arity == eb.arity &&
            ea.arity == (uint64_t)fa->num_params + fa->fields &&
            lean_data_family(k, lean_find(k, fa->family)))
            goto stop;

        /* 8. String / ByteArray literal unpacking. */
        {
            CONV_RES p = CONV_FN(expand_one)(ctx, a, b, LEAN_EXPAND_STRING, fb);
            if (CONV_OK(p)) return CONV_FINISH(ctx, l, p, r);
            p = CONV_FN(expand_one)(ctx, b, a, LEAN_EXPAND_STRING, fa);
            if (CONV_OK(p)) return CONV_FINISH(ctx, l, CONV_SYMM(ctx, p), r);
        }

        /* 9. Non-delta head step on either side. */
        sleft = CONV_STEP_ENDPOINT(ctx, &ea, false);
        sright = CONV_STEP_ENDPOINT(ctx, &eb, false);
        if (CONV_STEP_OK(sleft) || CONV_STEP_OK(sright)) goto move;

        /* 10. Preferred delta / arithmetic head step. */
        sleft = CONV_FN(preferred)(ctx, &ea, &eb);
        sright = CONV_FN(preferred)(ctx, &eb, &ea);
        if (CONV_STEP_OK(sleft) || CONV_STEP_OK(sright)) goto move;

        /* 11. Structural fallback once neither side can head-reduce. */
        if ((!sim || cong_truncated) && !k->status && !lean_clashing_fields(k, &ea, &eb, NULL)) {
            CONV_RES p = CONV_FN(current_structure)(ctx, &ea, &eb, sim);
            if (CONV_OK(p)) return CONV_FINISH(ctx, l, p, r);
        }

        /* 12. One-sided function & structure eta. */
        {
            CONV_RES p = CONV_FN(expand_one)(ctx, a, b, LEAN_EXPAND_ETA, fb);
            if (CONV_OK(p)) return CONV_FINISH(ctx, l, p, r);
            p = CONV_FN(expand_one)(ctx, b, a, LEAN_EXPAND_ETA, fa);
            if (CONV_OK(p)) return CONV_FINISH(ctx, l, CONV_SYMM(ctx, p), r);
        }

        /* 13. Unit-like & extended eta. */
        {
            CONV_RES p = CONV_FN(units)(ctx, &ea, &eb);
            if (CONV_OK(p)) return CONV_FINISH(ctx, l, p, r);
        }

        /* 14. Nat numeral unpacking against Nat.zero / Nat.succ. */
        {
            CONV_RES p = CONV_FN(expand_one)(ctx, a, b, LEAN_EXPAND_NUMBER, fb);
            if (CONV_OK(p)) return CONV_FINISH(ctx, l, p, r);
            p = CONV_FN(expand_one)(ctx, b, a, LEAN_EXPAND_NUMBER, fa);
            if (CONV_OK(p)) return CONV_FINISH(ctx, l, CONV_SYMM(ctx, p), r);
        }
        goto stop;

    move:
        if (k->status) break;
        if (CONV_STEP_OK(sleft)) {
            l = CONV_EXTEND(ctx, l, sleft);
            if (!CONV_STEP_OK(l)) break;
            a = CONV_STEP_TERM(k, l);
            initial = false;
        }
        if (CONV_STEP_OK(sright)) {
            r = CONV_EXTEND(ctx, r, sright);
            if (!CONV_STEP_OK(r)) break;
            b = CONV_STEP_TERM(k, r);
            initial = false;
        }
    }

stop:
    CONV_SET_RESIDUAL(k, residual, conflict, !initial, a, b);
    return CONV_FAIL;
}
