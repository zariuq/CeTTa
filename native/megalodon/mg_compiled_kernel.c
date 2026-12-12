/*
 * mg_compiled_kernel.c - direct C host around the rulec-compiled MegalodonKernel.module.
 *
 * Included by native/megalodon/mg_kernel_instance.c after the rule runtime, components
 * and generated mgk_module.c, so every runtime/component symbol is instance-prefixed
 * (mgck_*) and only the mg_ck_* API is exported.
 */

#include "mg_compiled_kernel.h"
#include "mg_hash.h"

#include <stdlib.h>
#include <string.h>

/* ── per-theory compiled-kernel state ─────────────────────────────────── */

struct MgCkState {
    RcKhClient client;
    uint64_t theory_identity;
    uint64_t intern_epoch;
    uint32_t memo_epoch;

    /* Incremental indexed theory mirror (thy.idx). */
    bool has_base;
    T *prims_val;
    T *rs_val;
    T *tt_val;
    T *tenv_val;
    T *kt_val;
    T *sp_val;
    T *sk_val;
    T *thy_val;
    uint64_t nseq;
    uint64_t synced_rev;
    uint64_t synced_decl_len;
    uint32_t synced_assoc_len;
    uint32_t synced_withdrawal_len;
    uint32_t synced_fill_len;

    /* Pending Deps value computed during the most recent checked theorem/fill
     * so the immediately following ck_sync avoids re-encoding NameSets. */
    uint32_t pending_deps_name;
    const MgPf *pending_deps_proof;
    T *pending_deps_kt;
    T *pending_deps_val;

    /* Reserved-name tracking (1 byte per name id); syntax sorts are zero-copy via mg_host_views.inc. */
    uint8_t *name_reserved_added;
    uint32_t name_cap;

    MgCkStats stats;
};

/* ── Megalodon call context for budget and "identity" relation hook ───── */

static MgCheck *g_ck_cur_check = NULL;
static const MgItem *g_ck_cur_item = NULL;
static T *g_ck_cur_name_val = NULL;
static T *g_ck_cur_tp_val = NULL;
static T *g_ck_cur_body_val = NULL;
static bool g_ck_cur_identity_known = false;
static bool g_ck_cur_identity_ok = false;
static bool g_ck_weights_ready = false;
static uint8_t g_ck_weight[RC_NRULES];

static bool ck_interrupt_hook(void) {
    return g_ck_cur_check && g_ck_cur_check->budget &&
           !mg_budget_poll(g_ck_cur_check->budget);
}

static void ck_init_weights(void) {
    if (g_ck_weights_ready)
        return;
    static const uint16_t heads[] = {
        C_pf_ref, C_pf_lazy, C_tm_infer, C_tm_infer_env,
        C_nf_app, C_nf_tapp, C_delta_named, C_delta_tt_named,
        C_tm_norm, C_tm_norm_tt, C_conv_lazy
    };
    rc_kh_init_head_weights(g_ck_weight, heads, sizeof(heads) / sizeof(heads[0]));
    g_ck_weights_ready = true;
}

static bool ck_budget_begin(MgCheck *c) {
    rc_kh_budget_setup(NULL, 0, 0, NULL, NULL);
    if (!c || !c->budget)
        return true;
    if (!mg_budget_poll(c->budget)) {
        mg_fail(c, c->budget->stop, "budget");
        return false;
    }
    if (c->budget->work_limit && c->budget->work_used >= c->budget->work_limit) {
        c->budget->stop = MG_EXHAUSTED;
        mg_fail(c, MG_EXHAUSTED, "budget");
        return false;
    }
    uint64_t lim = c->budget->work_limit;
    uint64_t raw_lim = lim ? (lim > UINT64_MAX / 128u ? UINT64_MAX : lim * 128u) : 0u;
    rc_kh_budget_setup(&c->budget->work_used, lim, raw_lim, g_ck_weight,
                       c->budget->interrupted ? ck_interrupt_hook : NULL);
    return true;
}

static size_t ck_mark_roots(void *state, void (*mark)(T *v)) {
    const MgCkState *ck = (const MgCkState *)state;
    size_t n = 0;
    T *roots[10] = {ck->prims_val, ck->rs_val, ck->tt_val, ck->tenv_val,
                    ck->kt_val, ck->sp_val, ck->sk_val, ck->thy_val,
                    ck->pending_deps_kt, ck->pending_deps_val};
    for (int i = 0; i < 10; ++i) {
        if (roots[i]) {
            if (mark)
                mark(roots[i]);
            ++n;
        }
    }
    return n;
}

static void ck_clear_node_caches(MgCkState *ck) {
    ck->pending_deps_name = 0;
    ck->pending_deps_proof = NULL;
    ck->pending_deps_kt = NULL;
    ck->pending_deps_val = NULL;
    rc_memo_clear();
}

static void ck_clear_all_caches(MgCkState *ck) {
    ck->has_base = false;
    ck->prims_val = NULL;
    ck->rs_val = NULL;
    ck->tt_val = NULL;
    ck->tenv_val = NULL;
    ck->kt_val = NULL;
    ck->sp_val = NULL;
    ck->sk_val = NULL;
    ck->thy_val = NULL;
    ck->nseq = 0;
    ck->synced_rev = 0;
    ck->synced_decl_len = 0;
    ck->synced_assoc_len = 0;
    ck->synced_withdrawal_len = 0;
    ck->synced_fill_len = 0;
    if (ck->name_reserved_added)
        memset(ck->name_reserved_added, 0, ck->name_cap * sizeof(uint8_t));
    ck_clear_node_caches(ck);
}

/* ── zero-copy boundary: MgStore <-> compiled module host views ───────── */

static inline T *enc_name(MgCkState *ck, uint32_t id) {
    (void)ck;
    return MGCK_NAME_VAL(id);
}

static inline T *enc_tp(MgCkState *ck, MgTp *a) {
    (void)ck;
    return RC_HOST_VAL(a);
}

static inline T *enc_tm(MgCkState *ck, MgTm *m) {
    (void)ck;
    return RC_HOST_VAL(m);
}

/* Returns NULL and sets *had_gpa = true if pf contains an automation placeholder. */
static inline T *enc_pf(MgCkState *ck, const MgPf *pf, bool *had_gpa) {
    (void)ck;
    if (pf->has_gpa) {
        *had_gpa = true;
        return NULL;
    }
    return RC_HOST_VAL((void *)pf);
}

static inline T *enc_tplist(MgCkState *ck, const MgTpList *l) {
    (void)ck;
    return RC_HOST_VAL((void *)l);
}

static inline T *enc_ctx(MgCkState *ck, const MgCtx *ctx) {
    (void)ck;
    return RC_HOST_VAL((void *)ctx);
}

static inline MgTp *dec_tp(MgCkState *ck, MgStore *s, T *v) {
    (void)ck;
    (void)s;
    return (MgTp *)RC_HOST_PTR(v);
}

static inline MgTm *dec_tm(MgCkState *ck, MgStore *s, T *v) {
    (void)ck;
    (void)s;
    return (MgTm *)RC_HOST_PTR(v);
}

/* ── encoding / decoding NameSet and Deps ─────────────────────────────── */

static T *enc_nameset(MgCkState *ck, const uint32_t *ids, uint32_t count) {
    T *acc = RC_NUL_intern(C_ns_nil);
    for (uint32_t i = 0; i < count; ++i) {
        T *sargs[1] = {enc_name(ck, ids[i])};
        T *single = rc_call(C_ns_single, sargs);
        if (!single)
            rc_kh_fail("ns.single failed");
        T *uargs[2] = {acc, single};
        acc = rc_call(C_ns_union, uargs);
        if (!acc)
            rc_kh_fail("ns.union failed");
    }
    return acc;
}

static T *enc_deps(MgCkState *ck, const uint32_t *axioms, uint32_t axiom_count,
                   const uint32_t *holes, uint32_t hole_count) {
    T *axs = enc_nameset(ck, axioms, axiom_count);
    T *hs = enc_nameset(ck, holes, hole_count);
    return RC_MK2_intern(C_deps, axs, hs);
}

static int ck_u32_cmp(const void *a, const void *b) {
    uint32_t x = *(const uint32_t *)a;
    uint32_t y = *(const uint32_t *)b;
    return (x > y) - (x < y);
}

typedef struct {
    uint32_t *v;
    uint32_t len, cap;
    bool nomem;
} CkU32Buf;

static void ck_u32_push(CkU32Buf *buf, uint32_t id) {
    if (buf->nomem)
        return;
    if (buf->len == buf->cap) {
        uint32_t ncap = buf->cap ? buf->cap * 2u : 8u;
        uint32_t *nv = mg_sys_realloc(buf->v, (size_t)ncap * sizeof(uint32_t));
        if (!nv) {
            buf->nomem = true;
            return;
        }
        buf->v = nv;
        buf->cap = ncap;
    }
    buf->v[buf->len++] = id;
}

static void dec_nameset_walk(T *ns, uint32_t acc, uint32_t bit, CkU32Buf *buf) {
    if (!ns || buf->nomem || RC_TAG_intern(ns) == C_ns_nil)
        return;
    if (RC_TAG_intern(ns) != C_ns_node)
        return;
    T *b = RC_KID_intern(ns, 0);
    T *l = RC_KID_intern(ns, 1);
    T *r = RC_KID_intern(ns, 2);
    if (RC_TAG_symbolic(b) == C_bool_t)
        ck_u32_push(buf, acc);
    if (bit < 32u) {
        if (RC_TAG_intern(l) != C_ns_nil)
            dec_nameset_walk(l, acc, bit + 1u, buf);
        if (RC_TAG_intern(r) != C_ns_nil)
            dec_nameset_walk(r, acc | (1u << bit), bit + 1u, buf);
    }
}

static bool dec_nameset(T *ns, uint32_t **out_ids, uint32_t *out_count) {
    *out_ids = NULL;
    *out_count = 0u;
    if (!ns || RC_TAG_intern(ns) == C_ns_nil)
        return true;
    CkU32Buf buf = {0};
    dec_nameset_walk(ns, 0u, 0u, &buf);
    if (buf.nomem) {
        mg_sys_free(buf.v);
        return false;
    }
    if (buf.len > 1u)
        qsort(buf.v, buf.len, sizeof(uint32_t), ck_u32_cmp);
    *out_ids = buf.v;
    *out_count = buf.len;
    return true;
}

static bool dec_deps(T *deps_val, MgKnownDeps *out) {
    memset(out, 0, sizeof(*out));
    if (!deps_val || RC_TAG_intern(deps_val) != C_deps)
        return false;
    T *axs = RC_KID_intern(deps_val, 0);
    T *hs = RC_KID_intern(deps_val, 1);
    if (!dec_nameset(axs, &out->axioms, &out->axiom_count) ||
        !dec_nameset(hs, &out->holes, &out->hole_count)) {
        mg_known_deps_free(out);
        return false;
    }
    return true;
}

static T *ck_take_pending_deps(MgCkState *ck, uint32_t name, const MgPf *proof, T *kt) {
    if (ck->pending_deps_val && ck->pending_deps_name == name &&
        ck->pending_deps_proof == proof && ck->pending_deps_kt == kt) {
        T *v = ck->pending_deps_val;
        ck->pending_deps_name = 0;
        ck->pending_deps_proof = NULL;
        ck->pending_deps_kt = NULL;
        ck->pending_deps_val = NULL;
        return v;
    }
    return NULL;
}

/* ── host relation "identity" for ADMIT-DEF-REALIZE ───────────────────── */

static bool ck_relation_hook(int rel, int n, T *const *args) {
    (void)rel;
    if (n != 3 || !g_ck_cur_check)
        return false;
    if (g_ck_cur_item && args[0] == g_ck_cur_name_val &&
        args[1] == g_ck_cur_tp_val && args[2] == g_ck_cur_body_val &&
        g_ck_cur_identity_known) {
        return g_ck_cur_identity_ok;
    }
    return false;
}

/* ── incremental theory sync ──────────────────────────────────────────── */

static bool ck_is_reserved_name(const MgTheory *t, uint32_t id) {
    const MgName *n = mg_name_get(&t->store, id);
    if (!n)
        return false;
    for (uint32_t i = 0; i < t->reserved_len; ++i) {
        if (strcmp(n->text, t->reserved[i]) == 0)
            return true;
    }
    return false;
}

static T *ck_build_thy_idx(MgCkState *ck) {
    T *kids[6] = {ck->tenv_val, ck->rs_val, RC_IMM(ck->nseq),
                  ck->kt_val, ck->sp_val, ck->sk_val};
    return rc_intern_node(C_thy_idx, 6, kids);
}

static void ck_ensure_reserved_cap(MgCkState *ck, uint32_t id) {
    if (id < ck->name_cap)
        return;
    uint32_t ncap = ck->name_cap ? ck->name_cap : 256u;
    while (ncap <= id)
        ncap *= 2u;
    uint8_t *nr = mg_sys_realloc(ck->name_reserved_added, ncap * sizeof(uint8_t));
    if (!nr)
        rc_kh_fail("out of memory for reserved cache");
    memset(nr + ck->name_cap, 0, (ncap - ck->name_cap) * sizeof(uint8_t));
    ck->name_reserved_added = nr;
    ck->name_cap = ncap;
}

static void ck_ensure_reserved_for(MgCkState *ck, const MgTheory *t, uint32_t id) {
    ck_ensure_reserved_cap(ck, id);
    if (!ck->name_reserved_added[id] && ck_is_reserved_name(t, id)) {
        ck->rs_val = RC_MK2_intern(C_names_cons, enc_name(ck, id), ck->rs_val);
        ck->name_reserved_added[id] = 1;
        ck->thy_val = ck_build_thy_idx(ck);
    }
}

static void ck_sync(MgCkState *ck, MgEnv env) {
    const MgTheory *t = env.theory;
    uint64_t rev = env.rev;
    uint64_t t0 = rc_kh_now_ns();
    uint64_t cur_epoch = rc_intern_epoch();

    bool full_reset = !ck->has_base ||
                      ck->theory_identity != t->identity ||
                      ck->intern_epoch != cur_epoch ||
                      rev < ck->synced_rev ||
                      t->withdrawal_len != ck->synced_withdrawal_len;

    if (!full_reset && ck->memo_epoch != t->store.memo_epoch) {
        /* mg_store_release freed transient Mg nodes after a mark; clear only
         * Mg-pointer caches while keeping the interned theory tries intact. */
        ck_clear_node_caches(ck);
        ck->memo_epoch = t->store.memo_epoch;
    }

    bool tt_changed = full_reset;
    bool changed = full_reset;

    if (full_reset) {
        ck_clear_all_caches(ck);
        ck->theory_identity = t->identity;
        ck->intern_epoch = cur_epoch;
        ck->memo_epoch = t->store.memo_epoch;

        /* Build Prims list in index order: prims.nth(ps, i) = t->prims[i]. */
        T *ps = RC_NUL_intern(C_prims_nil);
        for (uint32_t i = t->prim_len; i > 0u; --i) {
            MgTp *pt = t->prims[i - 1u];
            T *entry = pt ? RC_MK1_intern(C_prim_some, enc_tp(ck, pt))
                          : RC_NUL_intern(C_prim_none);
            ps = RC_MK2_intern(C_prims_cons, entry, ps);
        }
        ck->prims_val = ps;
        ck->rs_val = RC_NUL_intern(C_names_nil);
        for (uint32_t id = 1u; id < t->store.name_len; ++id) {
            if (ck_is_reserved_name(t, id)) {
                ck_ensure_reserved_cap(ck, id);
                T *nv = enc_name(ck, id);
                ck->rs_val = RC_MK2_intern(C_names_cons, nv, ck->rs_val);
                ck->name_reserved_added[id] = 1;
            }
        }
        ck->tt_val = RC_NUL_intern(C_tt_nil);
        ck->kt_val = RC_NUL_intern(C_kt_nil);
        ck->sp_val = RC_NUL_intern(C_st_nil);
        ck->sk_val = RC_NUL_intern(C_st_nil);
        ck->nseq = 0;
        ck->synced_decl_len = 0;
        ck->synced_assoc_len = 0;
        ck->synced_withdrawal_len = t->withdrawal_len;
        ck->synced_fill_len = 0;
        ck->has_base = true;
    }

    /* Incrementally extend SelTries (never charged to theorem budget). */
    for (uint32_t i = ck->synced_assoc_len; i < t->assoc_len; ++i) {
        const MgAssociation *a = &t->assoc[i];
        T *nm = enc_name(ck, a->name);
        if (a->ns == MG_NS_TERM) {
            T *args[3] = {ck->sp_val, nm, RC_MK1_intern(C_se_param, enc_tp(ck, a->type))};
            ck->sp_val = rc_call(C_st_put, args);
        } else {
            T *args[3] = {ck->sk_val, nm, RC_MK1_intern(C_se_known, enc_tm(ck, a->prop))};
            ck->sk_val = rc_call(C_st_put, args);
        }
        changed = true;
    }
    ck->synced_assoc_len = t->assoc_len;

    /* Incrementally extend TermTrie / KnownTrie up to snapshot revision `rev`. */
    uint64_t next_decl = ck->synced_decl_len;
    while (next_decl < t->decl_len) {
        const MgDecl *d = t->decls[next_decl];
        if (d->added_rev > rev)
            break;
        if (mg_env_decl_visible(env, d)) {
            T *nm = enc_name(ck, d->name);
            switch (d->kind) {
            case MG_DECL_PARAMETER: {
                T *args[4] = {ck->tt_val, nm, RC_MK1_intern(C_te_param, enc_tp(ck, d->type)),
                              RC_IMM(d->seq)};
                ck->tt_val = rc_call(C_tt_put, args);
                tt_changed = true;
                break;
            }
            case MG_DECL_DEFINITION: {
                T *args[4] = {ck->tt_val, nm,
                              RC_MK2_intern(C_te_def, enc_tp(ck, d->type), enc_tm(ck, d->def)),
                              RC_IMM(d->seq)};
                ck->tt_val = rc_call(C_tt_put, args);
                tt_changed = true;
                break;
            }
            case MG_DECL_AXIOM: {
                T *sargs[1] = {nm};
                T *ax = rc_call(C_ns_single, sargs);
                T *dval = RC_MK2_intern(C_deps, ax, RC_NUL_intern(C_ns_nil));
                T *args[5] = {ck->kt_val, nm, RC_MK1_intern(C_ke_known, enc_tm(ck, d->prop)),
                              RC_NUL_symbolic(C_ka_axiom), dval};
                ck->kt_val = rc_call(C_kt_put, args);
                break;
            }
            case MG_DECL_HOLE: {
                T *auth_val;
                T *dval;
                if (d->filled_rev <= rev) {
                    auth_val = RC_NUL_symbolic(C_ka_thm);
                    dval = enc_deps(ck, d->fill_axioms, d->fill_axiom_count,
                                    d->fill_holes, d->fill_hole_count);
                } else {
                    T *sargs[1] = {nm};
                    T *hs = rc_call(C_ns_single, sargs);
                    auth_val = RC_NUL_symbolic(C_ka_hole);
                    dval = RC_MK2_intern(C_deps, RC_NUL_intern(C_ns_nil), hs);
                }
                T *args[5] = {ck->kt_val, nm, RC_MK1_intern(C_ke_known, enc_tm(ck, d->prop)),
                              auth_val, dval};
                ck->kt_val = rc_call(C_kt_put, args);
                break;
            }
            case MG_DECL_THEOREM: {
                T *dval = NULL;
                if (d->filled_rev <= rev) {
                    dval = enc_deps(ck, d->fill_axioms, d->fill_axiom_count,
                                    d->fill_holes, d->fill_hole_count);
                } else {
                    dval = ck_take_pending_deps(ck, d->name, d->proof, ck->kt_val);
                    if (!dval)
                        dval = enc_deps(ck, d->known_axioms, d->known_axiom_count,
                                        d->known_holes, d->known_hole_count);
                }
                T *args[5] = {ck->kt_val, nm, RC_MK1_intern(C_ke_known, enc_tm(ck, d->prop)),
                              RC_NUL_symbolic(C_ka_thm), dval};
                ck->kt_val = rc_call(C_kt_put, args);
                break;
            }
            default:
                rc_kh_fail("unknown MgDecl kind");
            }
            if (d->seq + 1u > ck->nseq)
                ck->nseq = d->seq + 1u;
            changed = true;
        }
        ++next_decl;
    }
    ck->synced_decl_len = next_decl;

    /* Incrementally replay hole fills / theorem upgrades up to snapshot `rev`. */
    uint32_t next_fill = ck->synced_fill_len;
    while (next_fill < t->fill_len) {
        const MgHoleFill *hf = &t->fills[next_fill];
        if (hf->rev > rev)
            break;
        const MgDecl *d = hf->decl;
        if (d && mg_env_decl_visible(env, d)) {
            T *nm = enc_name(ck, d->name);
            T *dval = ck_take_pending_deps(ck, d->name, d->fill_proof, ck->kt_val);
            if (!dval)
                dval = enc_deps(ck, d->fill_axioms, d->fill_axiom_count,
                                d->fill_holes, d->fill_hole_count);
            T *args[5] = {ck->kt_val, nm, RC_MK1_intern(C_ke_known, enc_tm(ck, d->prop)),
                          RC_NUL_symbolic(C_ka_thm), dval};
            ck->kt_val = rc_call(C_kt_put, args);
            changed = true;
        }
        ++next_fill;
    }
    ck->synced_fill_len = next_fill;
    ck->synced_rev = rev;

    if (tt_changed || !ck->tenv_val)
        ck->tenv_val = RC_MK2_intern(C_tenv, ck->prims_val, ck->tt_val);
    if (changed || !ck->thy_val)
        ck->thy_val = ck_build_thy_idx(ck);

    ck->stats.sync_ns += rc_kh_now_ns() - t0;
}

static void ck_init_runtime_locked(void) {
    ck_init_weights();
    RcKhConfig cfg = {.relation_hook = ck_relation_hook, .use_tables = false};
    rc_kh_init_locked(&cfg);
}

static void ck_finish_call_locked(bool failed) {
    g_ck_cur_check = NULL;
    g_ck_cur_store = NULL;
    g_ck_cur_item = NULL;
    g_ck_cur_identity_known = false;
    g_ck_cur_identity_ok = false;
    rc_kh_finish_locked(failed);
}

/* ── public lifecycle ─────────────────────────────────────────────────── */

static MgCkState *ck_new_locked(void) {
    MgCkState *ck = mg_sys_alloc(sizeof(*ck));
    if (!ck)
        return NULL;
    memset(ck, 0, sizeof(*ck));
    ck_init_runtime_locked();
    ck->client.mark_roots = ck_mark_roots;
    ck->client.state = ck;
    rc_kh_register_client_locked(&ck->client);
    return ck;
}

MgCkState *mg_ck_new(void) {
    rc_kh_lock();
    MgCkState *ck = ck_new_locked();
    rc_kh_unlock();
    return ck;
}

MgCkState *mg_ck_for_theory(MgTheory *t) {
    if (!t)
        return NULL;
    rc_kh_lock();
    if (!t->ck)
        t->ck = ck_new_locked();
    MgCkState *ck = t->ck;
    rc_kh_unlock();
    return ck;
}

void mg_ck_free(MgCkState *ck) {
    if (!ck)
        return;
    rc_kh_lock();
    mg_sys_free(ck->name_reserved_added);
    rc_memo_clear();
    rc_kh_unregister_client_locked(&ck->client);
    rc_kh_unlock();
    mg_sys_free(ck);
}

MgCkStats mg_ck_stats(const MgCkState *ck) {
    return ck ? ck->stats : (MgCkStats){0};
}

void mg_ck_stats_reset(MgCkState *ck) {
    if (ck)
        memset(&ck->stats, 0, sizeof(ck->stats));
}

void mg_ck_set_timing(bool on) {
    rc_kh_set_timing(on);
}

void mg_ck_dump_profile(FILE *out) {
    rc_kh_dump_profile(out);
}

/* ── compiled-kernel judgment entries ─────────────────────────────────── */

static MgStatus ck_fail_status(MgCheck *c) {
    const char *msg = rc_kh_fail_msg() ? rc_kh_fail_msg() : "compiled kernel failure";
    MgStatus st = MG_CAPACITY;
    if (strstr(msg, "budget exhausted") != NULL) {
        st = MG_EXHAUSTED;
        if (c && c->budget && c->budget->stop == MG_OK)
            c->budget->stop = MG_EXHAUSTED;
    } else if (strstr(msg, "budget interrupted") != NULL) {
        st = MG_INTERRUPTED;
        if (c && c->budget && c->budget->stop == MG_OK)
            c->budget->stop = MG_INTERRUPTED;
    } else if (strstr(msg, "memory") != NULL) {
        st = MG_NOMEM;
    }
    mg_fail(c, st, msg);
    return st;
}

static bool ck_name_withdrawn(MgEnv env, uint32_t name, MgNamespace ns) {
    const MgName *n = mg_name_get(&env.theory->store, name);
    if (!n || !n->decl[ns])
        return false;
    return !mg_env_decl_visible(env, n->decl[ns]);
}

MgStatus mg_ck_item_check_deps(MgCkState *ck, MgCheck *c, const MgItem *item,
                               MgKnownDeps *out_deps) {
    if (out_deps)
        memset(out_deps, 0, sizeof(*out_deps));
    if (!item)
        return MG_MALFORMED;
    /* Protected-fragment / shape check preserves MG_MALFORMED vs MG_REFUSED. */
    switch (item->kind) {
    case MG_ITEM_PARAMETER:
        break;
    case MG_ITEM_DEFINITION:
        if (item->body && !mg_tm_protected(item->body))
            return mg_fail(c, MG_MALFORMED, "definition outside the protected fragment"), MG_MALFORMED;
        if (!item->body)
            return mg_fail(c, MG_MALFORMED, "item outside the protected fragment"), MG_MALFORMED;
        break;
    case MG_ITEM_KNOWN:
    case MG_ITEM_HOLE:
    case MG_ITEM_CONJECTURE:
        if (!item->prop || !mg_tm_protected(item->prop))
            return mg_fail(c, MG_MALFORMED, "proposition outside the protected fragment"), MG_MALFORMED;
        break;
    case MG_ITEM_FILL_HOLE:
        if (!item->proof || !item->proof->payload_protected)
            return mg_fail(c, MG_MALFORMED, "proof outside the protected fragment"), MG_MALFORMED;
        break;
    case MG_ITEM_THEOREM:
        if (!item->prop || !item->proof || !mg_tm_protected(item->prop) ||
            !item->proof->payload_protected)
            return mg_fail(c, MG_MALFORMED, "theorem outside the protected fragment"), MG_MALFORMED;
        break;
    default:
        return MG_MALFORMED;
    }

    /* Precompute realization identity before locking g_ck_lock (mg_hash_names_definition
     * calls mg_tm_nf, avoiding any re-entrant lock acquisition). */
    bool id_known = false, id_ok = false;
    if (item->kind == MG_ITEM_DEFINITION && item->name && item->type && item->body &&
        !mg_theory_name_fresh(c->env.theory, item->name, MG_NS_TERM)) {
        const MgName *n = mg_name_get(&c->env.theory->store, item->name);
        const MgDecl *p = n ? n->decl[MG_NS_TERM] : NULL;
        if (p && p->kind == MG_DECL_PARAMETER && !n->realization &&
            mg_env_decl_visible(c->env, p) && p->type == item->type) {
            id_known = true;
            id_ok = mg_hash_names_definition(c, item->name, item->type, item->body);
            if (c->status != MG_OK)
                return c->status;
        }
    }

    rc_kh_lock();
    ck_init_runtime_locked();
    rc_kh_call_begin_locked();
    g_ck_cur_check = c;
    g_ck_cur_store = &c->env.theory->store;
    g_ck_cur_item = item;
    g_ck_cur_name_val = NULL;
    g_ck_cur_tp_val = NULL;
    g_ck_cur_body_val = NULL;
    g_ck_cur_identity_known = id_known;
    g_ck_cur_identity_ok = id_ok;

    MgStatus status = MG_OK;
    if (setjmp(rc_kh_jmp) != 0) {
        status = ck_fail_status(c);
        goto done;
    }
    rc_kh_jmp_arm_locked();

    ck_sync(ck, c->env);
    ck->pending_deps_name = 0;
    ck->pending_deps_proof = NULL;
    ck->pending_deps_kt = NULL;
    ck->pending_deps_val = NULL;

    uint64_t te0 = rc_kh_now_ns();
    int j = -1;
    T *args[4] = {0};
    bool had_gpa = false;

    switch (item->kind) {
    case MG_ITEM_PARAMETER:
        if (!item->type || !item->name || ck_name_withdrawn(c->env, item->name, MG_NS_TERM)) {
            status = MG_REFUSED;
            mg_fail(c, MG_REFUSED, "parameter malformed or not fresh");
            goto done;
        }
        ck_ensure_reserved_for(ck, c->env.theory, item->name);
        j = C_thy_admit_param;
        args[0] = ck->thy_val;
        args[1] = enc_name(ck, item->name);
        args[2] = enc_tp(ck, item->type);
        break;
    case MG_ITEM_DEFINITION:
        if (!item->type || !item->body || !item->name || ck_name_withdrawn(c->env, item->name, MG_NS_TERM)) {
            status = MG_REFUSED;
            mg_fail(c, MG_REFUSED, "definition malformed");
            goto done;
        }
        ck_ensure_reserved_for(ck, c->env.theory, item->name);
        j = C_thy_admit_def;
        args[0] = ck->thy_val;
        args[1] = enc_name(ck, item->name);
        args[2] = enc_tp(ck, item->type);
        args[3] = enc_tm(ck, item->body);
        g_ck_cur_name_val = args[1];
        g_ck_cur_tp_val = args[2];
        g_ck_cur_body_val = args[3];
        break;
    case MG_ITEM_KNOWN:
        if (!item->name || ck_name_withdrawn(c->env, item->name, MG_NS_KNOWN)) {
            status = MG_REFUSED;
            mg_fail(c, MG_REFUSED, "name is not fresh");
            goto done;
        }
        ck_ensure_reserved_for(ck, c->env.theory, item->name);
        j = C_thy_admit_axiom;
        args[0] = ck->thy_val;
        args[1] = enc_name(ck, item->name);
        args[2] = enc_tm(ck, item->prop);
        break;
    case MG_ITEM_HOLE:
        if (!item->name || ck_name_withdrawn(c->env, item->name, MG_NS_KNOWN)) {
            status = MG_REFUSED;
            mg_fail(c, MG_REFUSED, "name is not fresh");
            goto done;
        }
        ck_ensure_reserved_for(ck, c->env.theory, item->name);
        j = C_thy_admit_hole;
        args[0] = ck->thy_val;
        args[1] = enc_name(ck, item->name);
        args[2] = enc_tm(ck, item->prop);
        break;
    case MG_ITEM_FILL_HOLE:
        if (!item->name || ck_name_withdrawn(c->env, item->name, MG_NS_KNOWN)) {
            status = MG_REFUSED;
            mg_fail(c, MG_REFUSED, "target is not an open hole");
            goto done;
        }
        j = C_thy_fill_hole;
        args[0] = ck->thy_val;
        args[1] = enc_name(ck, item->name);
        args[2] = enc_pf(ck, item->proof, &had_gpa);
        if (had_gpa) {
            status = MG_REFUSED;
            mg_fail(c, MG_REFUSED, "automation placeholder is not a proof");
            goto done;
        }
        break;
    case MG_ITEM_THEOREM:
        if (!item->name || ck_name_withdrawn(c->env, item->name, MG_NS_KNOWN)) {
            status = MG_REFUSED;
            mg_fail(c, MG_REFUSED, "name is not fresh");
            goto done;
        }
        ck_ensure_reserved_for(ck, c->env.theory, item->name);
        j = C_thy_admit_thm;
        args[0] = ck->thy_val;
        args[1] = enc_name(ck, item->name);
        args[2] = enc_tm(ck, item->prop);
        args[3] = enc_pf(ck, item->proof, &had_gpa);
        if (had_gpa) {
            status = MG_REFUSED;
            mg_fail(c, MG_REFUSED, "automation placeholder is not a proof");
            goto done;
        }
        break;
    case MG_ITEM_CONJECTURE:
        j = C_thy_conjecture;
        args[0] = ck->thy_val;
        args[1] = enc_tm(ck, item->prop);
        break;
    }
    uint64_t te1 = rc_kh_now_ns();
    ck->stats.encode_ns += te1 - te0;

    if (!ck_budget_begin(c)) {
        status = c->status;
        goto done;
    }

    uint64_t r0 = rc_kh_count_total();
    T *res = NULL;
    T *deps_val = NULL;
    if (item->kind == MG_ITEM_THEOREM && c->env.theory->reference_conversion) {
        T *fr_args[2] = {ck->thy_val, args[1]};
        T *fr = rc_call(C_thy_fresh_known, fr_args);
        if (fr && RC_TAG_symbolic(fr) == C_bool_t) {
            T *targs[3] = {ck->thy_val, args[2], args[3]};
            res = rc_call(C_thm_check, targs);
            if (res) {
                rc_kh_budget_setup(NULL, 0, 0, NULL, NULL);
                T *pargs[2] = {ck->kt_val, args[3]};
                T *d1 = rc_call(C_pf_deps, pargs);
                if (d1) {
                    T *rargs[2] = {ck->kt_val, d1};
                    deps_val = rc_call(C_deps_resolve, rargs);
                }
            }
        }
    } else if (item->kind == MG_ITEM_FILL_HOLE && c->env.theory->reference_conversion) {
        T *margs[2] = {ck->kt_val, args[1]};
        T *meta = rc_call(C_kt_get_meta, margs);
        if (meta && RC_TAG_intern(meta) == C_km_entry &&
            RC_TAG_symbolic(RC_KID_intern(meta, 1)) == C_ka_hole) {
            T *prop_val = RC_KID_intern(meta, 0);
            T *targs[3] = {ck->thy_val, prop_val, args[2]};
            T *ok = rc_call(C_thm_check, targs);
            if (ok) {
                rc_kh_budget_setup(NULL, 0, 0, NULL, NULL);
                T *pargs[2] = {ck->kt_val, args[2]};
                T *d1 = rc_call(C_pf_deps, pargs);
                T *d2 = NULL;
                if (d1) {
                    T *rargs[2] = {ck->kt_val, d1};
                    d2 = rc_call(C_deps_resolve, rargs);
                }
                if (d2 && RC_TAG_intern(d2) == C_deps) {
                    T *hargs[2] = {RC_KID_intern(d2, 1), args[1]};
                    T *cyc = rc_call(C_ns_has, hargs);
                    if (cyc && RC_TAG_symbolic(cyc) == C_bool_f) {
                        res = ok;
                        deps_val = d2;
                    }
                }
            }
        }
    } else {
        res = rc_call(j, args);
        if (res && (item->kind == MG_ITEM_THEOREM || item->kind == MG_ITEM_FILL_HOLE)) {
            rc_kh_budget_setup(NULL, 0, 0, NULL, NULL);
            T *kt2 = RC_KID_intern(res, 3);
            T *margs[2] = {kt2, args[1]};
            T *meta = rc_call(C_kt_get_meta, margs);
            if (meta && RC_TAG_intern(meta) == C_km_entry)
                deps_val = RC_KID_intern(meta, 2);
        }
    }
    uint64_t tm1 = rc_kh_now_ns();
    ck->stats.module_ns += tm1 - te1;
    ck->stats.rule_apps += rc_kh_count_total() - r0;
    ++ck->stats.calls;

    if (!res) {
        status = (c->status != MG_OK) ? c->status : MG_REFUSED;
        if (c->status == MG_OK) {
            const char *why = "refused by compiled kernel module";
            if (item->kind == MG_ITEM_PARAMETER || item->kind == MG_ITEM_DEFINITION) {
                if (id_known)
                    why = id_ok ? "definition realization refused"
                                : "the parameter's name is not the identity of this body";
                else if (!mg_theory_name_fresh(c->env.theory, item->name, MG_NS_TERM))
                    why = "name is not fresh";
            } else if (item->kind == MG_ITEM_KNOWN || item->kind == MG_ITEM_HOLE) {
                if (!mg_theory_name_fresh(c->env.theory, item->name, MG_NS_KNOWN))
                    why = "name is not fresh";
            } else if (item->kind == MG_ITEM_FILL_HOLE) {
                why = "hole fill refused (not an open hole, invalid proof, or cyclic)";
            } else if (item->kind == MG_ITEM_THEOREM) {
                if (!mg_theory_name_fresh(c->env.theory, item->name, MG_NS_KNOWN))
                    why = "name is not fresh";
                else
                    why = "proof does not prove the stated proposition";
            }
            mg_fail(c, MG_REFUSED, why);
        }
    } else if (deps_val) {
        ck->pending_deps_name = item->name;
        ck->pending_deps_proof = item->proof;
        ck->pending_deps_kt = ck->kt_val;
        ck->pending_deps_val = deps_val;
        if (out_deps && !dec_deps(deps_val, out_deps)) {
            status = MG_NOMEM;
            mg_fail(c, MG_NOMEM, "allocation");
        }
        ck->stats.decode_ns += rc_kh_now_ns() - tm1;
    }

done:
    ck_finish_call_locked(rc_kh_fail_msg() != NULL);
    rc_kh_unlock();
    return status;
}

MgStatus mg_ck_item_check(MgCkState *ck, MgCheck *c, const MgItem *item) {
    return mg_ck_item_check_deps(ck, c, item, NULL);
}

MgStatus mg_ck_check_theorem_proof_deps(MgCkState *ck, MgCheck *c, MgTm *claim, MgPf *proof,
                                        MgKnownDeps *out_deps) {
    if (out_deps)
        memset(out_deps, 0, sizeof(*out_deps));
    if (!claim || !proof)
        return MG_MALFORMED;
    if (!mg_tm_protected(claim) || !proof->payload_protected)
        return mg_fail(c, MG_MALFORMED, "theorem outside the protected fragment"), MG_MALFORMED;

    rc_kh_lock();
    ck_init_runtime_locked();
    rc_kh_call_begin_locked();
    g_ck_cur_check = c;
    g_ck_cur_store = &c->env.theory->store;
    g_ck_cur_item = NULL;

    MgStatus status = MG_OK;
    if (setjmp(rc_kh_jmp) != 0) {
        status = ck_fail_status(c);
        goto done;
    }
    rc_kh_jmp_arm_locked();

    ck_sync(ck, c->env);
    uint64_t te0 = rc_kh_now_ns();
    bool had_gpa = false;
    T *args[3];
    args[0] = ck->thy_val;
    args[1] = enc_tm(ck, claim);
    args[2] = enc_pf(ck, proof, &had_gpa);
    uint64_t te1 = rc_kh_now_ns();
    ck->stats.encode_ns += te1 - te0;

    if (had_gpa) {
        status = MG_REFUSED;
        mg_fail(c, MG_REFUSED, "automation placeholder is not a proof");
        goto done;
    }

    if (!ck_budget_begin(c)) {
        status = c->status;
        goto done;
    }

    uint64_t r0 = rc_kh_count_total();
    T *res = NULL;
    T *deps_val = NULL;
    if (out_deps && !c->env.theory->reference_conversion) {
        deps_val = rc_call(C_thy_check_thm_deps, args);
        res = deps_val;
    } else {
        res = rc_call(c->env.theory->reference_conversion ? C_thm_check : C_thm_check_lazy, args);
        if (res && out_deps) {
            rc_kh_budget_setup(NULL, 0, 0, NULL, NULL);
            T *pargs[2] = {ck->kt_val, args[2]};
            T *d1 = rc_call(C_pf_deps, pargs);
            if (d1) {
                T *rargs[2] = {ck->kt_val, d1};
                deps_val = rc_call(C_deps_resolve, rargs);
            }
        }
    }
    uint64_t tm1 = rc_kh_now_ns();
    ck->stats.module_ns += tm1 - te1;
    ck->stats.rule_apps += rc_kh_count_total() - r0;
    ++ck->stats.calls;

    if (!res) {
        status = (c->status != MG_OK) ? c->status : MG_REFUSED;
        if (c->status == MG_OK)
            mg_fail(c, MG_REFUSED, "proof does not prove the stated proposition");
    } else if (out_deps) {
        if (!deps_val || !dec_deps(deps_val, out_deps)) {
            status = MG_NOMEM;
            mg_fail(c, MG_NOMEM, "allocation");
        }
        ck->stats.decode_ns += rc_kh_now_ns() - tm1;
    }

done:
    ck_finish_call_locked(rc_kh_fail_msg() != NULL);
    rc_kh_unlock();
    return status;
}

MgStatus mg_ck_check_theorem_proof(MgCkState *ck, MgCheck *c, MgTm *claim, MgPf *proof) {
    return mg_ck_check_theorem_proof_deps(ck, c, claim, proof, NULL);
}

MgStatus mg_ck_known_meta(MgCkState *ck, MgCheck *c, uint32_t name,
                          MgKnownAuth *out_auth, MgKnownDeps *out_deps) {
    if (out_deps)
        memset(out_deps, 0, sizeof(*out_deps));
    if (!name)
        return mg_fail(c, MG_REFUSED, "unknown known"), MG_REFUSED;

    rc_kh_lock();
    ck_init_runtime_locked();
    rc_kh_call_begin_locked();
    g_ck_cur_check = c;
    g_ck_cur_store = &c->env.theory->store;
    g_ck_cur_item = NULL;

    MgStatus status = MG_OK;
    if (setjmp(rc_kh_jmp) != 0) {
        status = ck_fail_status(c);
        goto done;
    }
    rc_kh_jmp_arm_locked();

    ck_sync(ck, c->env);
    if (ck_name_withdrawn(c->env, name, MG_NS_KNOWN)) {
        status = MG_REFUSED;
        mg_fail(c, MG_REFUSED, "known was withdrawn");
        goto done;
    }

    uint64_t te0 = rc_kh_now_ns();
    T *args[2] = {ck->thy_val, enc_name(ck, name)};
    uint64_t te1 = rc_kh_now_ns();
    ck->stats.encode_ns += te1 - te0;

    if (!ck_budget_begin(c)) {
        status = c->status;
        goto done;
    }

    uint64_t r0 = rc_kh_count_total();
    T *res = rc_call(C_thy_known_meta, args);
    uint64_t tm1 = rc_kh_now_ns();
    ck->stats.module_ns += tm1 - te1;
    ck->stats.rule_apps += rc_kh_count_total() - r0;
    ++ck->stats.calls;

    if (!res || RC_TAG_intern(res) != C_km_entry) {
        status = (c->status != MG_OK) ? c->status : MG_REFUSED;
        if (c->status == MG_OK)
            mg_fail(c, MG_REFUSED, "unknown known");
    } else {
        if (out_auth) {
            uint16_t atag = RC_TAG_symbolic(RC_KID_intern(res, 1));
            if (atag == C_ka_axiom)
                *out_auth = MG_AUTH_AXIOM;
            else if (atag == C_ka_hole)
                *out_auth = MG_AUTH_HOLE;
            else
                *out_auth = MG_AUTH_THM;
        }
        if (out_deps && !dec_deps(RC_KID_intern(res, 2), out_deps)) {
            status = MG_NOMEM;
            mg_fail(c, MG_NOMEM, "allocation");
        }
        ck->stats.decode_ns += rc_kh_now_ns() - tm1;
    }

done:
    ck_finish_call_locked(rc_kh_fail_msg() != NULL);
    rc_kh_unlock();
    return status;
}

MgTp *mg_ck_infer(MgCkState *ck, MgCheck *c, uint32_t depth, MgTpList *terms, MgTm *m) {
    if (!m)
        return NULL;
    rc_kh_lock();
    ck_init_runtime_locked();
    rc_kh_call_begin_locked();
    g_ck_cur_check = c;
    g_ck_cur_store = &c->env.theory->store;
    g_ck_cur_item = NULL;

    MgTp *out = NULL;
    if (setjmp(rc_kh_jmp) != 0) {
        ck_fail_status(c);
        goto done;
    }
    rc_kh_jmp_arm_locked();

    ck_sync(ck, c->env);
    uint64_t te0 = rc_kh_now_ns();
    T *args[4] = {ck->tenv_val, RC_IMM(depth), enc_tplist(ck, terms), enc_tm(ck, m)};
    uint64_t te1 = rc_kh_now_ns();
    ck->stats.encode_ns += te1 - te0;

    if (!ck_budget_begin(c))
        goto done;

    uint64_t r0 = rc_kh_count_total();
    T *res = rc_call(C_tm_infer_env, args);
    uint64_t tm1 = rc_kh_now_ns();
    ck->stats.module_ns += tm1 - te1;
    ck->stats.rule_apps += rc_kh_count_total() - r0;
    ++ck->stats.calls;

    if (!res) {
        if (c->status == MG_OK) {
            const char *why = "ill-typed term";
            if (m->tag == MG_TM_PRIM &&
                (m->n >= c->env.theory->prim_len || !c->env.theory->prims[m->n]))
                why = "not a primitive of the selected theory";
            mg_fail(c, MG_REFUSED, why);
        }
    } else {
        out = dec_tp(ck, &c->env.theory->store, res);
        ck->stats.decode_ns += rc_kh_now_ns() - tm1;
        if (!out && c->status == MG_OK)
            mg_fail(c, MG_NOMEM, "allocation");
    }

done:
    ck_finish_call_locked(rc_kh_fail_msg() != NULL);
    rc_kh_unlock();
    return out;
}

bool mg_ck_isprop(MgCkState *ck, MgCheck *c, uint32_t depth, MgTpList *terms, MgTm *m) {
    if (!m)
        return false;
    rc_kh_lock();
    ck_init_runtime_locked();
    rc_kh_call_begin_locked();
    g_ck_cur_check = c;
    g_ck_cur_store = &c->env.theory->store;
    g_ck_cur_item = NULL;

    bool ok = false;
    if (setjmp(rc_kh_jmp) != 0) {
        ck_fail_status(c);
        goto done;
    }
    rc_kh_jmp_arm_locked();

    ck_sync(ck, c->env);
    uint64_t te0 = rc_kh_now_ns();
    T *args[4] = {ck->tenv_val, RC_IMM(depth), enc_tplist(ck, terms), enc_tm(ck, m)};
    uint64_t te1 = rc_kh_now_ns();
    ck->stats.encode_ns += te1 - te0;

    if (!ck_budget_begin(c))
        goto done;

    uint64_t r0 = rc_kh_count_total();
    T *res = rc_call(C_tm_isprop_env, args);
    uint64_t tm1 = rc_kh_now_ns();
    ck->stats.module_ns += tm1 - te1;
    ck->stats.rule_apps += rc_kh_count_total() - r0;
    ++ck->stats.calls;

    ok = (res != NULL);
    if (!ok && c->status == MG_OK)
        mg_fail(c, MG_REFUSED, "not a proposition");

done:
    ck_finish_call_locked(rc_kh_fail_msg() != NULL);
    rc_kh_unlock();
    return ok;
}

MgStatus mg_ck_conv(MgCkState *ck, MgCheck *c, uint32_t depth, MgTpList *terms,
                    MgTm *a, MgTm *b, bool *equal) {
    *equal = false;
    if (!a || !b)
        return MG_MALFORMED;
    rc_kh_lock();
    ck_init_runtime_locked();
    rc_kh_call_begin_locked();
    g_ck_cur_check = c;
    g_ck_cur_store = &c->env.theory->store;
    g_ck_cur_item = NULL;

    MgStatus status = MG_OK;
    if (setjmp(rc_kh_jmp) != 0) {
        status = ck_fail_status(c);
        goto done;
    }
    rc_kh_jmp_arm_locked();

    ck_sync(ck, c->env);
    uint64_t te0 = rc_kh_now_ns();
    T *args[5] = {ck->thy_val, RC_IMM(depth), enc_tplist(ck, terms), enc_tm(ck, a), enc_tm(ck, b)};
    uint64_t te1 = rc_kh_now_ns();
    ck->stats.encode_ns += te1 - te0;

    if (!ck_budget_begin(c)) {
        status = c->status;
        goto done;
    }

    uint64_t r0 = rc_kh_count_total();
    T *res = rc_call(C_tm_conv, args);
    uint64_t tm1 = rc_kh_now_ns();
    ck->stats.module_ns += tm1 - te1;
    ck->stats.rule_apps += rc_kh_count_total() - r0;
    ++ck->stats.calls;

    if (!res) {
        status = MG_REFUSED;
        if (c->status == MG_OK)
            mg_fail(c, MG_REFUSED, "conversion refused");
    } else {
        *equal = (RC_TAG_symbolic(res) == C_bool_t);
    }

done:
    ck_finish_call_locked(rc_kh_fail_msg() != NULL);
    rc_kh_unlock();
    return status;
}

MgStatus mg_ck_conv_typed(MgCkState *ck, MgCheck *c, MgTm *a, MgTm *b, bool *equal) {
    *equal = false;
    if (!a || !b)
        return MG_MALFORMED;
    if (c->status != MG_OK)
        return c->status;
    if (a == b) {
        if (c->budget && !mg_budget_charge(c->budget, 1u)) {
            mg_fail(c, c->budget->stop, "budget");
            return c->status;
        }
        *equal = true;
        return MG_OK;
    }
    rc_kh_lock();
    ck_init_runtime_locked();
    rc_kh_call_begin_locked();
    g_ck_cur_check = c;
    g_ck_cur_store = &c->env.theory->store;
    g_ck_cur_item = NULL;

    MgStatus status = MG_OK;
    if (setjmp(rc_kh_jmp) != 0) {
        status = ck_fail_status(c);
        goto done;
    }
    rc_kh_jmp_arm_locked();

    ck_sync(ck, c->env);
    uint64_t te0 = rc_kh_now_ns();
    T *ta = enc_tm(ck, a);
    T *tb = enc_tm(ck, b);
    uint64_t te1 = rc_kh_now_ns();
    ck->stats.encode_ns += te1 - te0;

    if (!ck_budget_begin(c)) {
        status = c->status;
        goto done;
    }

    uint64_t r0 = rc_kh_count_total();
    T *res = NULL;
    if (c->env.theory->reference_conversion) {
        T *args[4] = {ck->thy_val, RC_NUL_symbolic(C_bool_t), ta, tb};
        res = rc_call(C_conv_typed, args);
    } else {
        T *args[3] = {ck->tt_val, ta, tb};
        res = rc_call(C_conv_lazy, args);
    }
    uint64_t tm1 = rc_kh_now_ns();
    ck->stats.module_ns += tm1 - te1;
    ck->stats.rule_apps += rc_kh_count_total() - r0;
    ++ck->stats.calls;

    if (!res) {
        status = MG_REFUSED;
        if (c->status == MG_OK)
            mg_fail(c, MG_REFUSED, "conversion refused");
    } else {
        *equal = (RC_TAG_symbolic(res) == C_bool_t);
    }

done:
    ck_finish_call_locked(rc_kh_fail_msg() != NULL);
    rc_kh_unlock();
    return status;
}

MgTm *mg_ck_tm_nf(MgCkState *ck, MgCheck *c, MgTm *m) {
    if (!m)
        return NULL;
    rc_kh_lock();
    ck_init_runtime_locked();
    rc_kh_call_begin_locked();
    g_ck_cur_check = c;
    g_ck_cur_store = &c->env.theory->store;
    g_ck_cur_item = NULL;

    MgTm *out = NULL;
    if (setjmp(rc_kh_jmp) != 0) {
        ck_fail_status(c);
        goto done;
    }
    rc_kh_jmp_arm_locked();

    uint64_t te0 = rc_kh_now_ns();
    if (ck->intern_epoch != rc_intern_epoch()) {
        ck_sync(ck, c->env);
    } else if (ck->memo_epoch != c->env.theory->store.memo_epoch) {
        ck_clear_node_caches(ck);
        ck->memo_epoch = c->env.theory->store.memo_epoch;
    }
    T *args[1] = {enc_tm(ck, m)};
    uint64_t te1 = rc_kh_now_ns();
    ck->stats.encode_ns += te1 - te0;

    if (!ck_budget_begin(c))
        goto done;

    uint64_t r0 = rc_kh_count_total();
    T *res = rc_call(C_tm_nf, args);
    uint64_t tm1 = rc_kh_now_ns();
    ck->stats.module_ns += tm1 - te1;
    ck->stats.rule_apps += rc_kh_count_total() - r0;
    ++ck->stats.calls;

    if (res) {
        out = (res == args[0]) ? m : dec_tm(ck, &c->env.theory->store, res);
        ck->stats.decode_ns += rc_kh_now_ns() - tm1;
        if (!out && c->status == MG_OK)
            mg_fail(c, MG_NOMEM, "allocation");
    } else if (c->status == MG_OK) {
        mg_fail(c, MG_REFUSED, "tm.nf failed");
    }

done:
    ck_finish_call_locked(rc_kh_fail_msg() != NULL);
    rc_kh_unlock();
    return out;
}

MgTm *mg_ck_tm_normalize(MgCkState *ck, MgCheck *c, MgTm *m) {
    if (!m)
        return NULL;
    rc_kh_lock();
    ck_init_runtime_locked();
    rc_kh_call_begin_locked();
    g_ck_cur_check = c;
    g_ck_cur_store = &c->env.theory->store;
    g_ck_cur_item = NULL;

    MgTm *out = NULL;
    if (setjmp(rc_kh_jmp) != 0) {
        ck_fail_status(c);
        goto done;
    }
    rc_kh_jmp_arm_locked();

    ck_sync(ck, c->env);
    uint64_t te0 = rc_kh_now_ns();
    T *args[2] = {ck->tt_val, enc_tm(ck, m)};
    uint64_t te1 = rc_kh_now_ns();
    ck->stats.encode_ns += te1 - te0;

    if (!ck_budget_begin(c))
        goto done;

    uint64_t r0 = rc_kh_count_total();
    T *res = rc_call(C_tm_norm_tt, args);
    uint64_t tm1 = rc_kh_now_ns();
    ck->stats.module_ns += tm1 - te1;
    ck->stats.rule_apps += rc_kh_count_total() - r0;
    ++ck->stats.calls;

    if (res) {
        out = (res == args[1]) ? m : dec_tm(ck, &c->env.theory->store, res);
        ck->stats.decode_ns += rc_kh_now_ns() - tm1;
        if (!out && c->status == MG_OK)
            mg_fail(c, MG_NOMEM, "allocation");
    } else if (c->status == MG_OK) {
        mg_fail(c, MG_REFUSED, "tm.norm refused");
    }

done:
    ck_finish_call_locked(rc_kh_fail_msg() != NULL);
    rc_kh_unlock();
    return out;
}

MgStatus mg_ck_infer_proof(MgCkState *ck, MgCheck *c, MgCtx *ctx, MgPf *proof,
                           bool reference_mode, MgTm **out_prop) {
    *out_prop = NULL;
    if (!ctx || !proof)
        return MG_MALFORMED;
    if (!ctx->safe || !proof->payload_protected)
        return mg_fail(c, MG_MALFORMED, "proof outside the protected fragment"), MG_MALFORMED;

    rc_kh_lock();
    ck_init_runtime_locked();
    rc_kh_call_begin_locked();
    g_ck_cur_check = c;
    g_ck_cur_store = &c->env.theory->store;
    g_ck_cur_item = NULL;

    MgStatus status = MG_OK;
    if (setjmp(rc_kh_jmp) != 0) {
        status = ck_fail_status(c);
        goto done;
    }
    rc_kh_jmp_arm_locked();

    ck_sync(ck, c->env);
    uint64_t te0 = rc_kh_now_ns();
    bool had_gpa = false;
    T *args[3];
    args[0] = ck->thy_val;
    args[1] = enc_ctx(ck, ctx);
    args[2] = enc_pf(ck, proof, &had_gpa);
    uint64_t te1 = rc_kh_now_ns();
    ck->stats.encode_ns += te1 - te0;

    if (had_gpa) {
        status = MG_REFUSED;
        mg_fail(c, MG_REFUSED, "automation placeholder is not a proof");
        goto done;
    }

    if (!ck_budget_begin(c)) {
        status = c->status;
        goto done;
    }

    uint64_t r0 = rc_kh_count_total();
    T *res = rc_call(reference_mode ? C_pf_check_ref : C_pf_check_lazy, args);
    uint64_t tm1 = rc_kh_now_ns();
    ck->stats.module_ns += tm1 - te1;
    ck->stats.rule_apps += rc_kh_count_total() - r0;
    ++ck->stats.calls;

    if (!res) {
        status = MG_REFUSED;
        if (c->status == MG_OK)
            mg_fail(c, MG_REFUSED, "proof refused by compiled kernel");
    } else {
        *out_prop = dec_tm(ck, &c->env.theory->store, res);
        ck->stats.decode_ns += rc_kh_now_ns() - tm1;
        if (!*out_prop) {
            status = MG_NOMEM;
            mg_fail(c, MG_NOMEM, "allocation");
        }
    }

done:
    ck_finish_call_locked(rc_kh_fail_msg() != NULL);
    rc_kh_unlock();
    return status;
}

/* The nonrecursive parts of MegalodonKernel's eight LAZY rules. A recursive
   pf.lazy premise is supplied by its retained, validated theorem occurrence.
   All other judgments below run the generated module on its native views.
   WhClass is a runtime value; take its native children before the next call. */
static bool ck_lcf_true(T *v) { return v && RC_TAG_symbolic(v)==C_bool_t; }

static T *ck_lcf_conclude(MgCkState *ck,MgWitness *w,MgCtx *ctx,const MgJudgment *p) {
    T *d=RC_IMM(ctx->depth), *ts=enc_tplist(ck,ctx->terms), *hs=RC_HOST_VAL(ctx->hyps);
    if (w->rule==MG_RULE_HYP || w->rule==MG_RULE_KNOWN) {
        T *leaf=w->rule==MG_RULE_HYP ? RC_MK1_s_Pf(C_Pf_hyp,RC_IMM(w->index))
                                    : RC_MK1_s_Pf(C_Pf_known,enc_name(ck,w->name));
        return rc_call(C_pf_check_lazy,(T *[]){ck->thy_val,enc_ctx(ck,ctx),leaf});
    }
    if (!ck_lcf_true(rc_call(C_ctx_safe,(T *[]){enc_ctx(ck,ctx)})) ||
        !rc_call(C_tms_formed_env,(T *[]){ck->tenv_val,d,ts,hs})) return NULL;
    switch (w->rule) {
    case MG_RULE_TERM_APP: {
        T *arg=enc_tm(ck,w->arg);
        if (!ck_lcf_true(rc_call(C_tm_prot,(T *[]){arg}))) return NULL;
        T *wh=rc_call(C_whnf_head,(T *[]){ck->tt_val,enc_tm(ck,p[0].prop)});
        if (!wh || RC_TAG_s_WhClass(wh)!=C_whc_all) return NULL;
        T *domain=RC_KID_s_WhClass(wh,0), *body=RC_KID_s_WhClass(wh,1);
        if (rc_call(C_tm_infer_env,(T *[]){ck->tenv_val,d,ts,arg})!=domain) return NULL;
        w->type=RC_HOST_PTR(domain); w->body=RC_HOST_PTR(body);
        return rc_call(C_tm_inst,(T *[]){RC_IMM(0),arg,body});
    }
    case MG_RULE_PROOF_APP: {
        T *wh=rc_call(C_whnf_head,(T *[]){ck->tt_val,enc_tm(ck,p[0].prop)});
        if (!wh || RC_TAG_s_WhClass(wh)!=C_whc_imp) return NULL;
        T *domain=RC_KID_s_WhClass(wh,0), *range=RC_KID_s_WhClass(wh,1);
        if (!ck_lcf_true(rc_call(C_conv_lazy,(T *[]){ck->tt_val,enc_tm(ck,p[1].prop),domain}))) return NULL;
        w->domain=RC_HOST_PTR(domain);
        return range;
    }
    case MG_RULE_PROOF_LAM: {
        MgCtx *inner=p[0].ctx;
        if (!inner->hyps || ctx->depth!=inner->depth || ctx->terms!=inner->terms ||
            ctx->hyps!=inner->hyps->tail) return NULL;
        T *source=enc_tm(ck,w->source), *actual=enc_tm(ck,inner->hyps->head);
        if (!ck_lcf_true(rc_call(C_tm_prot,(T *[]){source}))) return NULL;
        T *type=rc_call(C_tm_infer_env,(T *[]){ck->tenv_val,d,ts,source});
        if (!type || RC_TAG_s_Tp(type)!=C_Tp_prop) return NULL;
        /* The native LCF accepts a convertible spelling of the discharged
           assumption. Keep the actual inner hypothesis in the result. */
        if (source!=actual && !ck_lcf_true(rc_call(C_conv_lazy,(T *[]){ck->tt_val,source,actual}))) return NULL;
        return RC_MK2_s_Tm(C_Tm_imp,actual,enc_tm(ck,p[0].prop));
    }
    case MG_RULE_TERM_LAM: {
        T *type=enc_tp(ck,w->type);
        if (!ck_lcf_true(rc_call(C_tp_plain,(T *[]){d,type}))) return NULL;
        T *shifted=rc_call(C_tms_shift1,(T *[]){hs});
        MgCtx *inner=p[0].ctx;
        if (!shifted || inner->depth!=ctx->depth || !inner->terms ||
            inner->terms->head!=w->type || inner->terms->tail!=ctx->terms ||
            shifted!=RC_HOST_VAL(inner->hyps)) return NULL;
        return RC_MK2_s_Tm(C_Tm_all,type,enc_tm(ck,p[0].prop));
    }
    case MG_RULE_TYPE_APP: {
        T *type=enc_tp(ck,w->type);
        if (!ck_lcf_true(rc_call(C_tp_plain,(T *[]){d,type}))) return NULL;
        T *wh=rc_call(C_whnf_head,(T *[]){ck->tt_val,enc_tm(ck,p[0].prop)});
        if (!wh || RC_TAG_s_WhClass(wh)!=C_whc_tall) return NULL;
        T *body=RC_KID_s_WhClass(wh,0);
        w->body=RC_HOST_PTR(body);
        return rc_call(C_tm_tinst,(T *[]){RC_IMM(0),type,body});
    }
    case MG_RULE_TYPE_LAM:
        if (ctx->terms || ctx->hyps || ctx->depth==UINT32_MAX ||
            p[0].ctx->depth!=ctx->depth+1 || p[0].ctx->terms || p[0].ctx->hyps) return NULL;
        return RC_MK1_s_Tm(C_Tm_typeAll,enc_tm(ck,p[0].prop));
    default: return NULL;
    }
}

MgStatus mg_ck_lcf_step(MgCkState *ck,MgCheck *c,MgWitness *w,MgCtx *ctx,
                        const MgJudgment *premises,uint32_t count,MgJudgment *out) {
    if (!ck || !c || !w || !out || !ctx || !ctx->safe || count>2 || (count && !premises))
        return MG_MALFORMED;
    if (w->body || w->domain || (!!w->arg != (w->rule==MG_RULE_TERM_APP)) ||
        (!!w->source != (w->rule==MG_RULE_PROOF_LAM)) ||
        (!!w->type != (w->rule==MG_RULE_TERM_LAM || w->rule==MG_RULE_TYPE_APP))) return MG_MALFORMED;

    for (uint32_t i=0;i<count;++i)
        if (!mg_judgment_safe(premises[i])) return MG_MALFORMED;
    unsigned required;
    switch (w->rule) {
    case MG_RULE_HYP: case MG_RULE_KNOWN: required=0; break;
    case MG_RULE_PROOF_APP: required=2; break;
    case MG_RULE_TERM_APP: case MG_RULE_PROOF_LAM: case MG_RULE_TERM_LAM:
    case MG_RULE_TYPE_APP: case MG_RULE_TYPE_LAM: required=1; break;
    default: return MG_MALFORMED;
    }
    if (required!=count || (w->rule==MG_RULE_TERM_APP && !w->arg) ||
        (w->rule==MG_RULE_PROOF_LAM && !w->source) ||
        ((w->rule==MG_RULE_TERM_LAM || w->rule==MG_RULE_TYPE_APP) && !w->type)) return MG_REFUSED;
    if (w->rule==MG_RULE_KNOWN && !mg_env_lookup_quiet(c->env,w->name,MG_NS_KNOWN)) return MG_REFUSED;
    if ((w->rule==MG_RULE_TERM_APP || w->rule==MG_RULE_PROOF_APP || w->rule==MG_RULE_TYPE_APP) &&
        premises[0].ctx!=ctx) return MG_REFUSED;
    if (w->rule==MG_RULE_PROOF_APP && premises[1].ctx!=ctx) {
        bool same=false;
        MgStatus st=mg_ctx_conv(c,ctx,premises[1].ctx,&same);
        if (st!=MG_OK || !same) return st==MG_OK ? MG_REFUSED : st;
    }
    rc_kh_lock();
    ck_init_runtime_locked();
    rc_kh_call_begin_locked();
    g_ck_cur_check=c;
    g_ck_cur_store=&c->env.theory->store;
    g_ck_cur_item=NULL;
    MgStatus status=MG_OK;
    if (setjmp(rc_kh_jmp)!=0) {
        status=ck_fail_status(c);
    } else {
        rc_kh_jmp_arm_locked();
        ck_sync(ck,c->env);
        if (!ck_budget_begin(c)) status=c->status;
        else {
            uint64_t before=rc_kh_count_total(), start=rc_kh_now_ns();
            T *value=ck_lcf_conclude(ck,w,ctx,premises);
            ck->stats.module_ns+=rc_kh_now_ns()-start;
            ck->stats.rule_apps+=rc_kh_count_total()-before;
            ++ck->stats.calls;
            if (value) {
                MgJudgment j={ctx,dec_tm(ck,&c->env.theory->store,value)};
                if (!mg_judgment_safe(j) || !mg_witness_safe(w)) status=MG_REFUSED;
                else *out=j;
            } else status=c->status==MG_OK ? MG_REFUSED : c->status;
        }
    }
    ck_finish_call_locked(rc_kh_fail_msg()!=NULL);
    rc_kh_unlock();
    if (status!=MG_OK && c->status==MG_OK) mg_fail(c,status,"local compiled proof step");
    return status;
}
