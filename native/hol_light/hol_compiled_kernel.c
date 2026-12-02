/*
 * hol_compiled_kernel.c - direct C adapter around the rulec-compiled HOLLightKernel.module.
 *
 * Included by native/hol_light/hol_kernel_instance.c after the shared RcKernelHost
 * (native/rule_module/rc_kernel_instance.inc) and generated hol_module.c, so every
 * runtime/component/generated symbol is instance-prefixed (hlck_*) and only the
 * hol_ck_* API is exported.
 *
 * Calls ZERO native HOL Light logical rules, substitutions, alphaorder, type matching,
 * or standard-axiom parsers; uses only HolKernel's hash-cons storage and handle/branch
 * bookkeeping.
 */

#include "hol_compiled_kernel.h"

#include <stdlib.h>
#include <string.h>

/* ── per-kernel compiled-kernel state ─────────────────────────────────── */

struct HolCkState {
    RcKhClient client;
    uint16_t kernel_tag;
    uint64_t intern_epoch;
    uint64_t gc_epoch;

    /* Name id -> interned Str (T*). */
    T **name_vals;
    uint32_t name_cap;

    /* Forward node caches (Hol* -> interned T*); cleared on GC or intern epoch change. */
    RcPtrMap ty_map;
    RcPtrMap tm_map;
    RcPtrMap thm_hyps_map;

    /* Reverse decode caches (interned T* -> Hol*); validated by hk_decl_le(hit->anchor, env). */
    RcPtrMap dec_ty_map;
    RcPtrMap dec_tm_map;

    /* Persistent per-HolDecl theory mirrors (all interned sorts: TyCons, Cons, Std). */
    RcPtrMap env_tcs_map;
    RcPtrMap env_ccs_map;
    RcPtrMap env_std_map;

    /* Pending interned conclusions from hol_ck_check_new_type_definition until committed. */
    T *pending_tydef_e1;
    T *pending_tydef_e2;

    RcKernelStats stats;
};

/* ── per-call fuel/interruption context ───────────────────────────────── */

static HolKernel *g_hck_cur_k = NULL;
static uint64_t g_hck_fuel_used = 0;
static bool g_hck_weights_ready = false;
static uint8_t g_hck_weight[RC_NRULES];

static bool hck_interrupted_now(const HolKernel *k) {
    return (k->interrupt && *k->interrupt) ||
           (k->interrupt_poll && k->interrupt_poll(k->interrupt_context));
}

static bool hck_interrupt_hook(void) {
    return g_hck_cur_k && hck_interrupted_now(g_hck_cur_k);
}

static void hck_init_weights(void) {
    if (g_hck_weights_ready)
        return;
    static const uint16_t heads[] = {
        C_hl_vsubst_rec, C_hl_inst_rec, C_hl_orda, C_hl_type_subst,
        C_hl_type_of, C_hl_frees, C_hl_freesin, C_hl_vfree_in,
        C_hl_tyvars, C_hl_type_vars_in_term, C_hl_variant,
        C_hl_ty_match, C_hl_get_type_arity, C_hl_get_const_type,
        C_hl_term_union, C_hl_term_remove,
        C_hl_term_image_inst, C_hl_term_image_vsubst,
        C_hl_type_std, C_hl_term_std
    };
    rc_kh_init_head_weights(g_hck_weight, heads, sizeof(heads) / sizeof(heads[0]));
    g_hck_weights_ready = true;
}

static bool hck_budget_begin(HolKernel *k) {
    g_hck_cur_k = k;
    g_hck_fuel_used = 0;
    if (hck_interrupted_now(k)) {
        hk_fail(k, HOL_INTERRUPTED, HOL_R_INTERRUPT);
        return false;
    }
    bool has_intr = (k->interrupt != NULL || k->interrupt_poll != NULL);
    if (k->fuel_per_call > 0u) {
        uint64_t lim = k->fuel_per_call;
        uint64_t raw_lim = lim > UINT64_MAX / 64u ? UINT64_MAX : lim * 64u;
        rc_kh_budget_setup(&g_hck_fuel_used, lim, raw_lim, g_hck_weight,
                           has_intr ? hck_interrupt_hook : NULL);
    } else if (has_intr) {
        rc_kh_budget_setup(&g_hck_fuel_used, 0u, 0u, NULL, hck_interrupt_hook);
    } else {
        rc_kh_budget_setup(NULL, 0u, 0u, NULL, NULL);
    }
    return true;
}

static void hck_fail_status(HolKernel *k) {
    const char *msg = rc_kh_fail_msg() ? rc_kh_fail_msg() : "compiled kernel failure";
    if (strstr(msg, "budget exhausted") != NULL) {
        hk_fail(k, HOL_INTERRUPTED, HOL_R_FUEL);
    } else if (strstr(msg, "budget interrupted") != NULL) {
        hk_fail(k, HOL_INTERRUPTED, HOL_R_INTERRUPT);
    } else if (strstr(msg, "memory") != NULL) {
        hk_fail(k, HOL_NOMEM, HOL_R_NOMEM);
    } else {
        hk_fail(k, HOL_LIMIT, HOL_R_DEPTH);
    }
}

/* ── root marking and cache invalidation ──────────────────────────────── */

static size_t hck_mark_roots(void *state, void (*mark)(T *v)) {
    const HolCkState *ck = (const HolCkState *)state;
    size_t n = 0;
    for (uint32_t i = 0; i < ck->name_cap; ++i) {
        if (ck->name_vals[i]) {
            if (mark) mark(ck->name_vals[i]);
            ++n;
        }
    }
    if (ck->pending_tydef_e1) { if (mark) mark(ck->pending_tydef_e1); ++n; }
    if (ck->pending_tydef_e2) { if (mark) mark(ck->pending_tydef_e2); ++n; }
    n += rc_ptrmap_mark(&ck->ty_map, mark);
    n += rc_ptrmap_mark(&ck->tm_map, mark);
    n += rc_ptrmap_mark(&ck->thm_hyps_map, mark);
    n += rc_ptrmap_mark(&ck->env_tcs_map, mark);
    n += rc_ptrmap_mark(&ck->env_ccs_map, mark);
    n += rc_ptrmap_mark(&ck->env_std_map, mark);
    return n;
}

static void hck_clear_ptr_caches(HolCkState *ck) {
    rc_ptrmap_clear(&ck->ty_map);
    rc_ptrmap_clear(&ck->tm_map);
    rc_ptrmap_clear(&ck->thm_hyps_map);
    rc_ptrmap_clear(&ck->dec_ty_map);
    rc_ptrmap_clear(&ck->dec_tm_map);
    rc_ptrmap_clear(&ck->env_tcs_map);
    rc_ptrmap_clear(&ck->env_ccs_map);
    rc_ptrmap_clear(&ck->env_std_map);
}

static void hck_clear_all_caches(HolCkState *ck) {
    if (ck->name_vals)
        memset(ck->name_vals, 0, ck->name_cap * sizeof(T *));
    ck->pending_tydef_e1 = NULL;
    ck->pending_tydef_e2 = NULL;
    hck_clear_ptr_caches(ck);
}

static void hck_init_runtime_locked(void) {
    hck_init_weights();
    RcKhConfig cfg = {.relation_hook = NULL, .use_tables = false};
    rc_kh_init_locked(&cfg);
}

static void hck_finish_call_locked(bool failed) {
    g_hck_cur_k = NULL;
    rc_kh_finish_locked(failed);
}

static void hck_abort_call_locked(HolKernel *k) {
    hck_fail_status(k);
    hck_finish_call_locked(true);
    rc_kh_unlock();
}

static void hck_sync_epochs(HolCkState *ck, HolKernel *k) {
    uint64_t cur_epoch = rc_intern_epoch();
    if (ck->kernel_tag != k->tag || ck->intern_epoch != cur_epoch) {
        hck_clear_all_caches(ck);
        ck->kernel_tag = k->tag;
        ck->intern_epoch = cur_epoch;
        ck->gc_epoch = k->gc_epoch;
    } else if (ck->gc_epoch != k->gc_epoch) {
        /* hol_gc freed unreachable HolType/HolTerm/HolThm/HolDecl pointers. */
        hck_clear_ptr_caches(ck);
        ck->gc_epoch = k->gc_epoch;
    }
}

/* ── public lifecycle ─────────────────────────────────────────────────── */

static HolCkState *hck_new_locked(void) {
    HolCkState *ck = (HolCkState *)calloc(1u, sizeof(*ck));
    if (!ck)
        return NULL;
    RcAllocOps ops = {NULL, NULL}; /* standard malloc/free: keep k->bytes_live exact */
    rc_ptrmap_init(&ck->ty_map, ops);
    rc_ptrmap_init(&ck->tm_map, ops);
    rc_ptrmap_init(&ck->thm_hyps_map, ops);
    rc_ptrmap_init(&ck->dec_ty_map, ops);
    rc_ptrmap_init(&ck->dec_tm_map, ops);
    rc_ptrmap_init(&ck->env_tcs_map, ops);
    rc_ptrmap_init(&ck->env_ccs_map, ops);
    rc_ptrmap_init(&ck->env_std_map, ops);
    hck_init_runtime_locked();
    ck->client.mark_roots = hck_mark_roots;
    ck->client.state = ck;
    rc_kh_register_client_locked(&ck->client);
    return ck;
}

HolCkState *hol_ck_new(void) {
    rc_kh_lock();
    HolCkState *ck = hck_new_locked();
    rc_kh_unlock();
    return ck;
}

HolCkState *hol_ck_for_kernel(HolKernel *k) {
    if (!k)
        return NULL;
    if (k->ck)
        return k->ck;
    rc_kh_lock();
    if (!k->ck)
        k->ck = hck_new_locked();
    HolCkState *ck = k->ck;
    rc_kh_unlock();
    return ck;
}

void hol_ck_free(HolCkState *ck) {
    if (!ck)
        return;
    rc_kh_lock();
    free(ck->name_vals);
    rc_ptrmap_free(&ck->ty_map);
    rc_ptrmap_free(&ck->tm_map);
    rc_ptrmap_free(&ck->thm_hyps_map);
    rc_ptrmap_free(&ck->dec_ty_map);
    rc_ptrmap_free(&ck->dec_tm_map);
    rc_ptrmap_free(&ck->env_tcs_map);
    rc_ptrmap_free(&ck->env_ccs_map);
    rc_ptrmap_free(&ck->env_std_map);
    rc_kh_unregister_client_locked(&ck->client);
    rc_kh_unlock();
    free(ck);
}

RcKernelStats hol_ck_stats(const HolCkState *ck) {
    return ck ? ck->stats : (RcKernelStats){0};
}

RcKernelStats hol_ck_stats_for_kernel(const HolKernel *k) {
    return (k && k->ck) ? k->ck->stats : (RcKernelStats){0};
}

void hol_ck_stats_reset(HolCkState *ck) {
    if (ck)
        memset(&ck->stats, 0, sizeof(ck->stats));
}

void hol_ck_set_timing(bool on) {
    rc_kh_set_timing(on);
}

void hol_ck_dump_profile(FILE *out) {
    rc_kh_dump_profile(out);
}

/* ── iterative encoding: HolKernel -> HOLLightKernel.module values ────── */

static T *enc_name(HolCkState *ck, const HolKernel *k, HolName id) {
    if (id >= ck->name_cap) {
        uint32_t ncap = ck->name_cap ? ck->name_cap : 256u;
        while (ncap <= id)
            ncap *= 2u;
        T **nv = (T **)realloc(ck->name_vals, (size_t)ncap * sizeof(T *));
        if (!nv)
            rc_kh_fail("out of memory for HOL name cache");
        memset(nv + ck->name_cap, 0, (size_t)(ncap - ck->name_cap) * sizeof(T *));
        ck->name_vals = nv;
        ck->name_cap = ncap;
    }
    if (ck->name_vals[id])
        return ck->name_vals[id];
    const HolNameRec *nr = hk_name(k, id);
    T *v = rc_intern_bytes((const uint8_t *)nr->bytes, nr->len);
    ck->name_vals[id] = v;
    return v;
}

static HolName dec_name(HolKernel *k, T *v) {
    return hk_name_intern(k, (const char *)rc_ibytes(v), rc_ibytes_len(v));
}

typedef struct {
    HolType *ty;
    uint32_t next;
    T *small[4];
    T **wide;
} EncTyFrame;

static T *enc_ty(HolCkState *ck, const HolKernel *k, HolType *root) {
    T *hit = (T *)rc_ptrmap_get(&ck->ty_map, root);
    if (hit)
        return hit;

    EncTyFrame local[64];
    EncTyFrame *st = local;
    size_t cap = 64u, top = 0u;
    HolType *cur = root;
    T *val = NULL;
    bool entering = true;

    for (;;) {
        if (entering) {
            T *cached = (T *)rc_ptrmap_get(&ck->ty_map, cur);
            if (cached) {
                val = cached;
            } else if (cur->kind == HOL_TY_VAR) {
                val = RC_MK1_intern(C_hl_Tyvar, enc_name(ck, k, cur->name));
                if (!rc_ptrmap_put(&ck->ty_map, cur, val))
                    goto oom;
                if (!cur->anchor || cur->anchor->committed)
                    (void)rc_ptrmap_put(&ck->dec_ty_map, val, cur);
            } else if (cur->nargs == 0u) {
                val = RC_MK2_intern(C_hl_Tyapp, enc_name(ck, k, cur->name),
                                    RC_NUL_intern(C_hl_tynil));
                if (!rc_ptrmap_put(&ck->ty_map, cur, val))
                    goto oom;
                if (!cur->anchor || cur->anchor->committed)
                    (void)rc_ptrmap_put(&ck->dec_ty_map, val, cur);
            } else {
                if (top == cap) {
                    size_t ncap = cap * 2u;
                    EncTyFrame *ns = (st == local)
                        ? (EncTyFrame *)malloc(ncap * sizeof(*ns))
                        : (EncTyFrame *)realloc(st, ncap * sizeof(*ns));
                    if (!ns)
                        goto oom;
                    if (st == local)
                        memcpy(ns, local, top * sizeof(*ns));
                    st = ns;
                    cap = ncap;
                }
                EncTyFrame *f = &st[top++];
                f->ty = cur;
                f->next = 0u;
                f->wide = NULL;
                if (cur->nargs > 4u) {
                    f->wide = (T **)malloc((size_t)cur->nargs * sizeof(T *));
                    if (!f->wide) {
                        --top;
                        goto oom;
                    }
                }
                cur = cur->args[0];
                continue;
            }
        }
        if (top == 0u)
            break;
        EncTyFrame *f = &st[top - 1u];
        T **kids = f->wide ? f->wide : f->small;
        kids[f->next++] = val;
        if (f->next < f->ty->nargs) {
            cur = f->ty->args[f->next];
            entering = true;
            continue;
        }
        T *acc = RC_NUL_intern(C_hl_tynil);
        for (uint32_t i = f->ty->nargs; i-- > 0u;)
            acc = RC_MK2_intern(C_hl_tycons, kids[i], acc);
        val = RC_MK2_intern(C_hl_Tyapp, enc_name(ck, k, f->ty->name), acc);
        free(f->wide);
        HolType *done_ty = f->ty;
        --top;
        if (!rc_ptrmap_put(&ck->ty_map, done_ty, val))
            goto oom;
        if (!done_ty->anchor || done_ty->anchor->committed)
            (void)rc_ptrmap_put(&ck->dec_ty_map, val, done_ty);
        entering = false;
    }

    if (st != local)
        free(st);
    return val;

oom:
    for (size_t i = 0; i < top; ++i)
        free(st[i].wide);
    if (st != local)
        free(st);
    rc_kh_fail("out of memory encoding HOL type");
}

typedef struct {
    HolTerm *tm;
    T *left;
    uint8_t stage;
} EncTmFrame;

static T *enc_tm(HolCkState *ck, const HolKernel *k, HolTerm *root) {
    T *hit = (T *)rc_ptrmap_get(&ck->tm_map, root);
    if (hit)
        return hit;

    EncTmFrame local[64];
    EncTmFrame *st = local;
    size_t cap = 64u, top = 0u;
    HolTerm *cur = root;
    T *val = NULL;
    bool entering = true;

    for (;;) {
        if (entering) {
            T *cached = (T *)rc_ptrmap_get(&ck->tm_map, cur);
            if (cached) {
                val = cached;
            } else if (cur->kind == HOL_TM_VAR || cur->kind == HOL_TM_CONST) {
                uint16_t ctor = (cur->kind == HOL_TM_VAR) ? C_hl_Var : C_hl_Const;
                T *nm = enc_name(ck, k, cur->u.leaf.name);
                T *ty = enc_ty(ck, k, cur->type);
                val = RC_MK2_intern(ctor, nm, ty);
                if (!rc_ptrmap_put(&ck->tm_map, cur, val))
                    goto oom;
                if (!cur->anchor || cur->anchor->committed)
                    (void)rc_ptrmap_put(&ck->dec_tm_map, val, cur);
            } else {
                if (top == cap) {
                    size_t ncap = cap * 2u;
                    EncTmFrame *ns = (st == local)
                        ? (EncTmFrame *)malloc(ncap * sizeof(*ns))
                        : (EncTmFrame *)realloc(st, ncap * sizeof(*ns));
                    if (!ns)
                        goto oom;
                    if (st == local)
                        memcpy(ns, local, top * sizeof(*ns));
                    st = ns;
                    cap = ncap;
                }
                st[top++] = (EncTmFrame){cur, NULL, 0u};
                cur = cur->u.node.l;
                continue;
            }
        }
        if (top == 0u)
            break;
        EncTmFrame *f = &st[top - 1u];
        if (f->stage == 0u) {
            f->left = val;
            f->stage = 1u;
            cur = f->tm->u.node.r;
            entering = true;
            continue;
        }
        uint16_t ctor = (f->tm->kind == HOL_TM_COMB) ? C_hl_Comb : C_hl_Abs;
        val = RC_MK2_intern(ctor, f->left, val);
        HolTerm *done_tm = f->tm;
        --top;
        if (!rc_ptrmap_put(&ck->tm_map, done_tm, val))
            goto oom;
        if (!done_tm->anchor || done_tm->anchor->committed)
            (void)rc_ptrmap_put(&ck->dec_tm_map, val, done_tm);
        entering = false;
    }

    if (st != local)
        free(st);
    return val;

oom:
    if (st != local)
        free(st);
    rc_kh_fail("out of memory encoding HOL term");
}

static T *enc_tys(HolCkState *ck, const HolKernel *k, HolType *const *args, size_t n) {
    T *acc = RC_NUL_intern(C_hl_tynil);
    for (size_t i = n; i-- > 0u;)
        acc = RC_MK2_intern(C_hl_tycons, enc_ty(ck, k, args[i]), acc);
    return acc;
}

static T *enc_tms(HolCkState *ck, const HolKernel *k, HolTerm *const *arr, size_t n) {
    T *acc = RC_NUL_intern(C_hl_tmnil);
    for (size_t i = n; i-- > 0u;)
        acc = RC_MK2_intern(C_hl_tmcons, enc_tm(ck, k, arr[i]), acc);
    return acc;
}

static T *enc_typairs(HolCkState *ck, const HolKernel *k, const HolTyPair *p, size_t n) {
    T *acc = RC_NUL_intern(C_hl_typ_nil);
    for (size_t i = n; i-- > 0u;)
        acc = RC_MK3_intern(C_hl_typ_cons, enc_ty(ck, k, p[i].repl), enc_ty(ck, k, p[i].key), acc);
    return acc;
}

static T *enc_tmpairs(HolCkState *ck, const HolKernel *k, const HolTmPair *p, size_t n) {
    T *acc = RC_NUL_intern(C_hl_tmp_nil);
    for (size_t i = n; i-- > 0u;)
        acc = RC_MK3_intern(C_hl_tmp_cons, enc_tm(ck, k, p[i].t), enc_tm(ck, k, p[i].x), acc);
    return acc;
}

static T *enc_thm(HolCkState *ck, const HolKernel *k, HolThm *th) {
    T *asl = (T *)rc_ptrmap_get(&ck->thm_hyps_map, th);
    if (!asl) {
        asl = enc_tms(ck, k, th->hyps, th->nhyps);
        if (!rc_ptrmap_put(&ck->thm_hyps_map, th, asl))
            rc_kh_fail("out of memory encoding HOL theorem hypotheses");
    }
    T *c = enc_tm(ck, k, th->concl);
    return RC_MK2_symbolic(C_hl_Sequent, asl, c);
}

/* ── persistent incremental theory mirror (branch-safe) ───────────────── */

static void enc_env(HolCkState *ck, HolKernel *k, HolDecl *env,
                    T **tcs_out, T **ccs_out, T **std_out) {
    uint64_t t0 = rc_kh_now_ns();
    T *tcs = (T *)rc_ptrmap_get(&ck->env_tcs_map, env);
    if (tcs) {
        *tcs_out = tcs;
        *ccs_out = (T *)rc_ptrmap_get(&ck->env_ccs_map, env);
        *std_out = (T *)rc_ptrmap_get(&ck->env_std_map, env);
        ck->stats.sync_ns += rc_kh_now_ns() - t0;
        return;
    }

    /* Walk ancestors until hitting a cached event or the bootstrap k->d_eq. */
    HolDecl *local[64];
    HolDecl **chain = local;
    size_t cap = 64u, len = 0u;
    HolDecl *cur = env;
    while (cur && cur != k->d_eq && !rc_ptrmap_get(&ck->env_tcs_map, cur)) {
        if (len == cap) {
            size_t ncap = cap * 2u;
            HolDecl **nc = (chain == local)
                ? (HolDecl **)malloc(ncap * sizeof(*nc))
                : (HolDecl **)realloc(chain, ncap * sizeof(*nc));
            if (!nc) {
                if (chain != local) free(chain);
                rc_kh_fail("out of memory syncing HOL theory");
            }
            if (chain == local)
                memcpy(nc, local, len * sizeof(*nc));
            chain = nc;
            cap = ncap;
        }
        chain[len++] = cur;
        cur = cur->parent;
    }

    T *ccs = NULL;
    T *std = NULL;
    if (cur && rc_ptrmap_get(&ck->env_tcs_map, cur)) {
        tcs = (T *)rc_ptrmap_get(&ck->env_tcs_map, cur);
        ccs = (T *)rc_ptrmap_get(&ck->env_ccs_map, cur);
        std = (T *)rc_ptrmap_get(&ck->env_std_map, cur);
    } else {
        /* Base bootstrap k->d_eq via compiled hl:initial-theory and hl:initial-std. */
        T *init_thy = rc_call(C_hl_initial_theory, NULL);
        T *init_std = rc_call(C_hl_initial_std, NULL);
        if (!init_thy || !init_std) {
            if (chain != local) free(chain);
            rc_kh_fail("compiled initial-theory failed");
        }
        tcs = RC_KID_symbolic(init_thy, 0);
        ccs = RC_KID_symbolic(init_thy, 1);
        std = init_std;
        (void)rc_ptrmap_put(&ck->env_tcs_map, k->d_eq, tcs);
        (void)rc_ptrmap_put(&ck->env_ccs_map, k->d_eq, ccs);
        (void)rc_ptrmap_put(&ck->env_std_map, k->d_eq, std);
    }

    T *std_defs = NULL;
    for (size_t i = len; i-- > 0u;) {
        HolDecl *d = chain[i];
        switch (d->kind) {
        case HOL_DECL_TYPE: {
            T *nm = enc_name(ck, k, d->name);
            T *ar = RC_IMM(d->arity);
            tcs = RC_MK3_intern(C_hl_tc_cons, nm, ar, tcs);
            T *sargs[3] = {std, nm, ar};
            T *nstd = rc_call(C_hl_std_after_new_type, sargs);
            if (nstd) std = nstd;
            break;
        }
        case HOL_DECL_TYDEF: {
            T *nm = enc_name(ck, k, d->name);
            tcs = RC_MK3_intern(C_hl_tc_cons, nm, RC_IMM(d->arity), tcs);
            break;
        }
        case HOL_DECL_CONST: {
            T *nm = enc_name(ck, k, d->name);
            T *gt = enc_ty(ck, k, d->gtype);
            ccs = RC_MK3_intern(C_hl_cc_cons, nm, gt, ccs);
            T *sargs[3] = {std, nm, gt};
            T *nstd = rc_call(C_hl_std_after_new_constant, sargs);
            if (nstd) std = nstd;
            break;
        }
        case HOL_DECL_TYDEF_ABS:
        case HOL_DECL_TYDEF_REP: {
            T *nm = enc_name(ck, k, d->name);
            T *gt = enc_ty(ck, k, d->gtype);
            ccs = RC_MK3_intern(C_hl_cc_cons, nm, gt, ccs);
            break;
        }
        case HOL_DECL_DEF: {
            T *nm = enc_name(ck, k, d->name);
            T *gt = enc_ty(ck, k, d->gtype);
            T *bd = enc_tm(ck, k, d->body);
            ccs = RC_MK3_intern(C_hl_cc_cons, nm, gt, ccs);
            if (!std_defs)
                std_defs = rc_call(C_hl_std_defs, NULL);
            if (std_defs) {
                T *sargs[5] = {std_defs, nm, gt, bd, std};
                T *nstd = rc_call(C_hl_std_def_lookup, sargs);
                if (nstd) std = nstd;
            }
            break;
        }
        case HOL_DECL_AXIOM:
        case HOL_DECL_POLICY:
        default:
            break;
        }
        if (d->committed) {
            (void)rc_ptrmap_put(&ck->env_tcs_map, d, tcs);
            (void)rc_ptrmap_put(&ck->env_ccs_map, d, ccs);
            (void)rc_ptrmap_put(&ck->env_std_map, d, std);
        }
    }

    if (chain != local)
        free(chain);
    *tcs_out = tcs;
    *ccs_out = ccs;
    *std_out = std;
    ck->stats.sync_ns += rc_kh_now_ns() - t0;
}

static T *mk_thy(T *tcs, T *ccs) {
    return RC_MK4_symbolic(C_hl_Theory, tcs, ccs,
                           RC_NUL_symbolic(C_hl_thnil), RC_NUL_symbolic(C_hl_thnil));
}

/* ── iterative decoding: HOLLightKernel.module values -> HolKernel ────── */

static HolDecl *lookup_type_prov(HolKernel *k, HolDecl *env, HolName name) {
    for (HolDecl *d = env; d && !d->committed; d = d->parent) {
        if ((d->kind == HOL_DECL_TYPE || d->kind == HOL_DECL_TYDEF) && d->name == name)
            return d;
    }
    return hk_lookup_type(k, env, name);
}

static HolDecl *lookup_const_prov(HolKernel *k, HolDecl *env, HolName name) {
    for (HolDecl *d = env; d && !d->committed; d = d->parent) {
        if ((d->kind == HOL_DECL_CONST || d->kind == HOL_DECL_DEF ||
             d->kind == HOL_DECL_TYDEF_ABS || d->kind == HOL_DECL_TYDEF_REP) &&
            d->name == name)
            return d;
    }
    return hk_lookup_const(k, env, name);
}

typedef struct {
    T *v;
    HolDecl *op;
    uint32_t nargs;
    uint32_t next;
    T *rest;
    HolType *small[4];
    HolType **wide;
} DecTyFrame;

static inline bool hck_anchor_cacheable(const HolDecl *a) {
    return !a || a->committed;
}

static inline bool hck_dec_hit_ok(const HolDecl *hit_anchor, const HolDecl *env) {
    return !hit_anchor || (hit_anchor->committed && hk_decl_le(hit_anchor, env));
}

static HolType *dec_ty(HolCkState *ck, HolKernel *k, HolDecl *env, T *root) {
    HolType *hit = (HolType *)rc_ptrmap_get(&ck->dec_ty_map, root);
    if (hit && hck_dec_hit_ok(hit->anchor, env))
        return hit;

    DecTyFrame local[64];
    DecTyFrame *st = local;
    size_t cap = 64u, top = 0u;
    T *cur = root;
    HolType *val = NULL;
    bool entering = true;

    for (;;) {
        if (entering) {
            HolType *cached = (HolType *)rc_ptrmap_get(&ck->dec_ty_map, cur);
            if (cached && hck_dec_hit_ok(cached->anchor, env)) {
                val = cached;
            } else if (RC_TAG_intern(cur) == C_hl_Tyvar) {
                HolName nm = dec_name(k, RC_KID_intern(cur, 0));
                if (!nm)
                    goto fail;
                val = hk_ty_var(k, nm);
                if (!val)
                    goto fail;
                (void)rc_ptrmap_put(&ck->ty_map, val, cur);
                (void)rc_ptrmap_put(&ck->dec_ty_map, cur, val);
            } else if (RC_TAG_intern(cur) == C_hl_Tyapp) {
                HolName nm = dec_name(k, RC_KID_intern(cur, 0));
                if (!nm)
                    goto fail;
                HolDecl *op = lookup_type_prov(k, env, nm);
                if (!op) {
                    hk_fail(k, HOL_REFUSED, HOL_R_MK_TYPE_UNDECLARED);
                    goto fail;
                }
                T *args_list = RC_KID_intern(cur, 1);
                uint32_t nargs = 0u;
                for (T *p = args_list; RC_TAG_intern(p) == C_hl_tycons; p = RC_KID_intern(p, 1))
                    ++nargs;
                if (nargs == 0u) {
                    val = hk_ty_app(k, op, NULL, 0u);
                    if (!val)
                        goto fail;
                    if (hck_anchor_cacheable(val->anchor)) {
                        (void)rc_ptrmap_put(&ck->ty_map, val, cur);
                        (void)rc_ptrmap_put(&ck->dec_ty_map, cur, val);
                    }
                } else {
                    if (top == cap) {
                        size_t ncap = cap * 2u;
                        DecTyFrame *ns = (st == local)
                            ? (DecTyFrame *)malloc(ncap * sizeof(*ns))
                            : (DecTyFrame *)realloc(st, ncap * sizeof(*ns));
                        if (!ns) {
                            hk_fail(k, HOL_NOMEM, HOL_R_NOMEM);
                            goto fail;
                        }
                        if (st == local)
                            memcpy(ns, local, top * sizeof(*ns));
                        st = ns;
                        cap = ncap;
                    }
                    DecTyFrame *f = &st[top++];
                    f->v = cur;
                    f->op = op;
                    f->nargs = nargs;
                    f->next = 0u;
                    f->rest = RC_KID_intern(args_list, 1);
                    f->wide = NULL;
                    if (nargs > 4u) {
                        f->wide = (HolType **)malloc((size_t)nargs * sizeof(HolType *));
                        if (!f->wide) {
                            --top;
                            hk_fail(k, HOL_NOMEM, HOL_R_NOMEM);
                            goto fail;
                        }
                    }
                    cur = RC_KID_intern(args_list, 0);
                    continue;
                }
            } else {
                hk_fail(k, HOL_MALFORMED, HOL_R_BAD_INDEX);
                goto fail;
            }
        }
        if (top == 0u)
            break;
        DecTyFrame *f = &st[top - 1u];
        HolType **kids = f->wide ? f->wide : f->small;
        kids[f->next++] = val;
        if (f->next < f->nargs) {
            cur = RC_KID_intern(f->rest, 0);
            f->rest = RC_KID_intern(f->rest, 1);
            entering = true;
            continue;
        }
        val = hk_ty_app(k, f->op, kids, f->nargs);
        free(f->wide);
        T *done_v = f->v;
        --top;
        if (!val)
            goto fail;
        if (hck_anchor_cacheable(val->anchor)) {
            (void)rc_ptrmap_put(&ck->ty_map, val, done_v);
            (void)rc_ptrmap_put(&ck->dec_ty_map, done_v, val);
        }
        entering = false;
    }

    if (st != local)
        free(st);
    return val;

fail:
    for (size_t i = 0; i < top; ++i)
        free(st[i].wide);
    if (st != local)
        free(st);
    return NULL;
}

typedef struct {
    T *v;
    HolTerm *left;
    uint8_t stage;
} DecTmFrame;

static HolTerm *dec_tm(HolCkState *ck, HolKernel *k, HolDecl *env, T *root) {
    HolTerm *hit = (HolTerm *)rc_ptrmap_get(&ck->dec_tm_map, root);
    if (hit && hck_dec_hit_ok(hit->anchor, env))
        return hit;

    DecTmFrame local[64];
    DecTmFrame *st = local;
    size_t cap = 64u, top = 0u;
    T *cur = root;
    HolTerm *val = NULL;
    bool entering = true;

    for (;;) {
        if (entering) {
            HolTerm *cached = (HolTerm *)rc_ptrmap_get(&ck->dec_tm_map, cur);
            if (cached && hck_dec_hit_ok(cached->anchor, env)) {
                val = cached;
            } else {
                uint16_t tag = RC_TAG_intern(cur);
                if (tag == C_hl_Var || tag == C_hl_Const) {
                    HolName nm = dec_name(k, RC_KID_intern(cur, 0));
                    if (!nm)
                        goto fail;
                    HolType *ty = dec_ty(ck, k, env, RC_KID_intern(cur, 1));
                    if (!ty)
                        goto fail;
                    if (tag == C_hl_Var) {
                        val = hk_tm_var(k, nm, ty);
                    } else {
                        HolDecl *d = lookup_const_prov(k, env, nm);
                        if (!d) {
                            hk_fail(k, HOL_REFUSED, HOL_R_MK_CONST_UNDECLARED);
                            goto fail;
                        }
                        val = hk_tm_const(k, d, ty);
                    }
                    if (!val)
                        goto fail;
                    if (hck_anchor_cacheable(val->anchor)) {
                        (void)rc_ptrmap_put(&ck->tm_map, val, cur);
                        (void)rc_ptrmap_put(&ck->dec_tm_map, cur, val);
                    }
                } else if (tag == C_hl_Comb || tag == C_hl_Abs) {
                    if (top == cap) {
                        size_t ncap = cap * 2u;
                        DecTmFrame *ns = (st == local)
                            ? (DecTmFrame *)malloc(ncap * sizeof(*ns))
                            : (DecTmFrame *)realloc(st, ncap * sizeof(*ns));
                        if (!ns) {
                            hk_fail(k, HOL_NOMEM, HOL_R_NOMEM);
                            goto fail;
                        }
                        if (st == local)
                            memcpy(ns, local, top * sizeof(*ns));
                        st = ns;
                        cap = ncap;
                    }
                    st[top++] = (DecTmFrame){cur, NULL, 0u};
                    cur = RC_KID_intern(cur, 0);
                    continue;
                } else {
                    hk_fail(k, HOL_MALFORMED, HOL_R_BAD_INDEX);
                    goto fail;
                }
            }
        }
        if (top == 0u)
            break;
        DecTmFrame *f = &st[top - 1u];
        if (f->stage == 0u) {
            f->left = val;
            f->stage = 1u;
            cur = RC_KID_intern(f->v, 1);
            entering = true;
            continue;
        }
        T *done_v = f->v;
        HolTerm *l = f->left;
        HolTerm *r = val;
        --top;
        if (RC_TAG_intern(done_v) == C_hl_Comb) {
            if (!hk_ty_is_fun(k, l->type)) {
                hk_fail(k, HOL_REFUSED, HOL_R_MK_COMB_TYPES);
                goto fail;
            }
            val = hk_tm_node(k, HOL_TM_COMB, l, r, l->type->args[1]);
        } else {
            HolType *fty = hk_ty_fun(k, l->type, r->type);
            val = fty ? hk_tm_node(k, HOL_TM_ABS, l, r, fty) : NULL;
        }
        if (!val)
            goto fail;
        if (hck_anchor_cacheable(val->anchor)) {
            (void)rc_ptrmap_put(&ck->tm_map, val, done_v);
            (void)rc_ptrmap_put(&ck->dec_tm_map, done_v, val);
        }
        entering = false;
    }

    if (st != local)
        free(st);
    return val;

fail:
    if (st != local)
        free(st);
    return NULL;
}

static HolThm *dec_sequent(HolCkState *ck, HolKernel *k, HolDecl *env,
                           HolDeps *deps, HolDecl *anchor, bool join_concl, T *seq) {
    if (!seq || RC_TAG_symbolic(seq) != C_hl_Sequent)
        return NULL;
    T *asl = RC_KID_symbolic(seq, 0);
    T *concl_v = RC_KID_symbolic(seq, 1);
    HolTerm *concl = dec_tm(ck, k, env, concl_v);
    if (!concl)
        return NULL;
    uint32_t nhyps = 0u;
    for (T *p = asl; RC_TAG_intern(p) == C_hl_tmcons; p = RC_KID_intern(p, 1))
        ++nhyps;
    HolTerm *small[16];
    HolTerm **hyps = small;
    if (nhyps > 16u) {
        hyps = (HolTerm **)hk_alloc(k, (size_t)nhyps * sizeof(HolTerm *));
        if (!hyps)
            return NULL;
    }
    uint32_t i = 0u;
    for (T *p = asl; RC_TAG_intern(p) == C_hl_tmcons; p = RC_KID_intern(p, 1)) {
        hyps[i] = dec_tm(ck, k, env, RC_KID_intern(p, 0));
        if (!hyps[i]) {
            if (hyps != small)
                hk_dealloc(k, hyps, (size_t)nhyps * sizeof(HolTerm *));
            return NULL;
        }
        ++i;
    }
    HolDecl *eff_anchor = anchor;
    if (join_concl && hk_anchor_join(eff_anchor, concl->anchor, &eff_anchor) < 0) {
        if (hyps != small)
            hk_dealloc(k, hyps, (size_t)nhyps * sizeof(HolTerm *));
        hk_fail(k, HOL_FOREIGN, HOL_R_INCOMPATIBLE_ENV);
        return NULL;
    }
    HolThm *th = hk_thm_make(k, hyps, nhyps, concl, deps, eff_anchor);
    if (hyps != small)
        hk_dealloc(k, hyps, (size_t)nhyps * sizeof(HolTerm *));
    if (th)
        (void)rc_ptrmap_put(&ck->thm_hyps_map, th, asl);
    return th;
}

static HolReason map_reason(T *r) {
    if (!r)
        return HOL_R_BAD_INDEX;
    switch (RC_TAG_symbolic(r)) {
    case C_hl_r_mk_type_undeclared: return HOL_R_MK_TYPE_UNDECLARED;
    case C_hl_r_mk_type_arity: return HOL_R_MK_TYPE_ARITY;
    case C_hl_r_mk_const_undeclared: return HOL_R_MK_CONST_UNDECLARED;
    case C_hl_r_const_not_instance: return HOL_R_CONST_NOT_INSTANCE;
    case C_hl_r_mk_abs_not_var: return HOL_R_MK_ABS_NOT_VAR;
    case C_hl_r_mk_comb_types: return HOL_R_MK_COMB_TYPES;
    case C_hl_r_vsubst_bad: return HOL_R_VSUBST_BAD;
    case C_hl_r_trans: return HOL_R_TRANS;
    case C_hl_r_mk_comb_not_eqs: return HOL_R_MK_COMB_NOT_EQS;
    case C_hl_r_mk_comb_rule_types: return HOL_R_MK_COMB_RULE_TYPES;
    case C_hl_r_abs: return HOL_R_ABS_FREE_IN_HYP;
    case C_hl_r_beta: return HOL_R_BETA;
    case C_hl_r_assume: return HOL_R_ASSUME_NOT_BOOL;
    case C_hl_r_eq_mp: return HOL_R_EQ_MP;
    case C_hl_r_type_exists: return HOL_R_TYPE_EXISTS;
    case C_hl_r_const_exists: return HOL_R_CONST_EXISTS;
    case C_hl_r_axiom_not_bool: return HOL_R_AXIOM_NOT_BOOL;
    case C_hl_r_def_shape: return HOL_R_DEF_SHAPE;
    case C_hl_r_def_already_const: return HOL_R_DEF_ALREADY_CONST;
    case C_hl_r_def_not_closed: return HOL_R_DEF_NOT_CLOSED;
    case C_hl_r_def_tyvars: return HOL_R_DEF_TYVARS;
    case C_hl_r_tydef_consts: return HOL_R_TYDEF_CONSTS_IN_USE;
    case C_hl_r_tydef_hyps: return HOL_R_TYDEF_HYPS;
    case C_hl_r_tydef_not_comb: return HOL_R_TYDEF_NOT_COMB;
    case C_hl_r_tydef_not_closed: return HOL_R_TYDEF_NOT_CLOSED;
    case C_hl_r_tydef_type_exists: return HOL_R_TYDEF_TYPE_EXISTS;
    case C_hl_r_axiom_policy: return HOL_R_AXIOM_POLICY;
    default: return HOL_R_BAD_INDEX;
    }
}

static int map_ord(T *o) {
    uint16_t tag = RC_TAG_symbolic(o);
    if (tag == C_hl_lt) return -1;
    if (tag == C_hl_gt) return 1;
    return 0;
}

static bool hck_check_in_env(HolKernel *k, HolDecl *env, HolDecl *anchor) {
    if (hk_decl_le(anchor, env))
        return true;
    hk_fail(k, HOL_FOREIGN, HOL_R_INCOMPATIBLE_ENV);
    return false;
}

static bool hck_join_anchor(HolKernel *k, HolDecl *a, HolDecl *b, HolDecl **out) {
    if (hk_anchor_join(a, b, out) < 0) {
        hk_fail(k, HOL_FOREIGN, HOL_R_INCOMPATIBLE_ENV);
        return false;
    }
    return true;
}

static HolDecl *env_of_anchor(HolKernel *k, HolDecl *anchor) {
    return (anchor && hk_decl_le(k->d_eq, anchor)) ? anchor : k->d_eq;
}

/* ── Types & terms ────────────────────────────────────────────────────── */

HolType *hol_ck_mk_type_in(HolCkState *ck, HolKernel *k, HolDecl *env, HolName name,
                           HolType *const *args, uint32_t n) {
    rc_kh_lock();
    hck_init_runtime_locked();
    rc_kh_call_begin_locked();
    if (setjmp(rc_kh_jmp) != 0) {
        hck_abort_call_locked(k);
        return NULL;
    }
    rc_kh_jmp_arm_locked();
    hck_sync_epochs(ck, k);
    HolType *out = NULL;

    T *tcs, *ccs, *std;
    enc_env(ck, k, env, &tcs, &ccs, &std);
    uint64_t te0 = rc_kh_now_ns();
    T *margs[3] = {mk_thy(tcs, ccs), enc_name(ck, k, name), enc_tys(ck, k, args, n)};
    uint64_t te1 = rc_kh_now_ns();
    ck->stats.encode_ns += te1 - te0;

    if (!hck_budget_begin(k))
        goto done;
    uint64_t r0 = rc_kh_count_total();
    T *res = rc_call(C_hl_mk_type, margs);
    uint64_t tm1 = rc_kh_now_ns();
    ck->stats.module_ns += tm1 - te1;
    ck->stats.rule_apps += rc_kh_count_total() - r0;
    ++ck->stats.calls;

    if (!res) {
        hk_fail(k, HOL_REFUSED, HOL_R_MK_TYPE_UNDECLARED);
    } else if (RC_TAG_symbolic(res) == C_hl_ty_fail) {
        hk_fail(k, HOL_REFUSED, map_reason(RC_KID_symbolic(res, 0)));
    } else {
        /* Enforce branch ancestry on arguments (matching hol_env.c order). */
        for (uint32_t i = 0; i < n; ++i) {
            if (!hck_check_in_env(k, env, args[i]->anchor))
                goto done;
        }
        out = dec_ty(ck, k, env, RC_KID_symbolic(res, 0));
        ck->stats.decode_ns += rc_kh_now_ns() - tm1;
    }

done:
    hck_finish_call_locked(rc_kh_fail_msg() != NULL);
    rc_kh_unlock();
    return out;
}

HolType *hol_ck_type_subst(HolCkState *ck, HolKernel *k, const HolTyPair *p, size_t n,
                           HolType *ty) {
    if (n == 0u)
        return ty;
    HolDecl *anc = ty->anchor;
    for (size_t i = 0; i < n; ++i) {
        if (!hck_join_anchor(k, anc, p[i].repl->anchor, &anc))
            return NULL;
        if (!hck_join_anchor(k, anc, p[i].key->anchor, &anc))
            return NULL;
    }
    rc_kh_lock();
    hck_init_runtime_locked();
    rc_kh_call_begin_locked();
    if (setjmp(rc_kh_jmp) != 0) {
        hck_abort_call_locked(k);
        return NULL;
    }
    rc_kh_jmp_arm_locked();
    hck_sync_epochs(ck, k);
    HolType *out = NULL;

    uint64_t te0 = rc_kh_now_ns();
    T *margs[2] = {enc_typairs(ck, k, p, n), enc_ty(ck, k, ty)};
    uint64_t te1 = rc_kh_now_ns();
    ck->stats.encode_ns += te1 - te0;

    if (!hck_budget_begin(k))
        goto done;
    uint64_t r0 = rc_kh_count_total();
    T *res = rc_call(C_hl_type_subst, margs);
    uint64_t tm1 = rc_kh_now_ns();
    ck->stats.module_ns += tm1 - te1;
    ck->stats.rule_apps += rc_kh_count_total() - r0;
    ++ck->stats.calls;

    if (res) {
        out = (res == margs[1]) ? ty : dec_ty(ck, k, env_of_anchor(k, anc), res);
        ck->stats.decode_ns += rc_kh_now_ns() - tm1;
    }

done:
    hck_finish_call_locked(rc_kh_fail_msg() != NULL);
    rc_kh_unlock();
    return out;
}

int hol_ck_tyvars_exact(HolCkState *ck, HolKernel *k, HolType *ty, HolVec *out) {
    rc_kh_lock();
    hck_init_runtime_locked();
    rc_kh_call_begin_locked();
    if (setjmp(rc_kh_jmp) != 0) {
        hck_abort_call_locked(k);
        return -1;
    }
    rc_kh_jmp_arm_locked();
    hck_sync_epochs(ck, k);
    int rc = -1;

    uint64_t te0 = rc_kh_now_ns();
    T *margs[1] = {enc_ty(ck, k, ty)};
    uint64_t te1 = rc_kh_now_ns();
    ck->stats.encode_ns += te1 - te0;

    if (!hck_budget_begin(k))
        goto done;
    uint64_t r0 = rc_kh_count_total();
    T *res = rc_call(C_hl_tyvars, margs);
    uint64_t tm1 = rc_kh_now_ns();
    ck->stats.module_ns += tm1 - te1;
    ck->stats.rule_apps += rc_kh_count_total() - r0;
    ++ck->stats.calls;

    if (res) {
        HolDecl *env = env_of_anchor(k, ty->anchor);
        rc = 0;
        for (T *p = res; RC_TAG_intern(p) == C_hl_tycons; p = RC_KID_intern(p, 1)) {
            HolType *tv = dec_ty(ck, k, env, RC_KID_intern(p, 0));
            if (!tv || hk_vec_push(k, out, tv) < 0) {
                rc = -1;
                break;
            }
        }
        ck->stats.decode_ns += rc_kh_now_ns() - tm1;
    }

done:
    hck_finish_call_locked(rc_kh_fail_msg() != NULL);
    rc_kh_unlock();
    return rc;
}

HolTerm *hol_ck_mk_const_in(HolCkState *ck, HolKernel *k, HolDecl *env, HolName name,
                            const HolTyPair *theta, size_t n) {
    rc_kh_lock();
    hck_init_runtime_locked();
    rc_kh_call_begin_locked();
    if (setjmp(rc_kh_jmp) != 0) {
        hck_abort_call_locked(k);
        return NULL;
    }
    rc_kh_jmp_arm_locked();
    hck_sync_epochs(ck, k);
    HolTerm *out = NULL;

    T *tcs, *ccs, *std;
    enc_env(ck, k, env, &tcs, &ccs, &std);
    uint64_t te0 = rc_kh_now_ns();
    T *gargs[2] = {ccs, enc_name(ck, k, name)};
    T *th_v = n ? enc_typairs(ck, k, theta, n) : RC_NUL_intern(C_hl_typ_nil);
    uint64_t te1 = rc_kh_now_ns();
    ck->stats.encode_ns += te1 - te0;

    if (!hck_budget_begin(k))
        goto done;
    uint64_t r0 = rc_kh_count_total();
    T *opt = rc_call(C_hl_get_const_type, gargs);
    T *inst_ty = NULL;
    if (opt && RC_TAG_intern(opt) == C_hl_some_ty) {
        T *gty = RC_KID_intern(opt, 0);
        if (n) {
            T *sargs[2] = {th_v, gty};
            inst_ty = rc_call(C_hl_type_subst, sargs);
        } else {
            inst_ty = gty;
        }
    }
    uint64_t tm1 = rc_kh_now_ns();
    ck->stats.module_ns += tm1 - te1;
    ck->stats.rule_apps += rc_kh_count_total() - r0;
    ++ck->stats.calls;

    if (!opt || RC_TAG_intern(opt) != C_hl_some_ty) {
        hk_fail(k, HOL_REFUSED, HOL_R_MK_CONST_UNDECLARED);
    } else {
        for (size_t i = 0; i < n; ++i) {
            if (!hck_check_in_env(k, env, theta[i].repl->anchor) ||
                !hck_check_in_env(k, env, theta[i].key->anchor))
                goto done;
        }
        HolDecl *d = lookup_const_prov(k, env, name);
        HolType *ty = inst_ty ? dec_ty(ck, k, env, inst_ty) : NULL;
        if (d && ty)
            out = hk_tm_const(k, d, ty);
        ck->stats.decode_ns += rc_kh_now_ns() - tm1;
    }

done:
    hck_finish_call_locked(rc_kh_fail_msg() != NULL);
    rc_kh_unlock();
    return out;
}

HolTerm *hol_ck_mk_const_at(HolCkState *ck, HolKernel *k, HolDecl *env, HolName name,
                            HolType *ty) {
    rc_kh_lock();
    hck_init_runtime_locked();
    rc_kh_call_begin_locked();
    if (setjmp(rc_kh_jmp) != 0) {
        hck_abort_call_locked(k);
        return NULL;
    }
    rc_kh_jmp_arm_locked();
    hck_sync_epochs(ck, k);
    HolTerm *out = NULL;

    T *tcs, *ccs, *std;
    enc_env(ck, k, env, &tcs, &ccs, &std);
    uint64_t te0 = rc_kh_now_ns();
    T *margs[3] = {mk_thy(tcs, ccs), enc_name(ck, k, name), enc_ty(ck, k, ty)};
    uint64_t te1 = rc_kh_now_ns();
    ck->stats.encode_ns += te1 - te0;

    if (!hck_budget_begin(k))
        goto done;
    uint64_t r0 = rc_kh_count_total();
    T *res = rc_call(C_hl_mk_const_at, margs);
    uint64_t tm1 = rc_kh_now_ns();
    ck->stats.module_ns += tm1 - te1;
    ck->stats.rule_apps += rc_kh_count_total() - r0;
    ++ck->stats.calls;

    if (!res) {
        hk_fail(k, HOL_REFUSED, HOL_R_MK_CONST_UNDECLARED);
    } else if (RC_TAG_symbolic(res) == C_hl_tm_fail) {
        HolReason r = map_reason(RC_KID_symbolic(res, 0));
        if (r == HOL_R_CONST_NOT_INSTANCE && !hck_check_in_env(k, env, ty->anchor))
            goto done;
        hk_fail(k, HOL_REFUSED, r);
    } else {
        if (!hck_check_in_env(k, env, ty->anchor))
            goto done;
        out = dec_tm(ck, k, env, RC_KID_symbolic(res, 0));
        ck->stats.decode_ns += rc_kh_now_ns() - tm1;
    }

done:
    hck_finish_call_locked(rc_kh_fail_msg() != NULL);
    rc_kh_unlock();
    return out;
}

HolTerm *hol_ck_tm_comb(HolCkState *ck, HolKernel *k, HolTerm *f, HolTerm *x) {
    rc_kh_lock();
    hck_init_runtime_locked();
    rc_kh_call_begin_locked();
    if (setjmp(rc_kh_jmp) != 0) {
        hck_abort_call_locked(k);
        return NULL;
    }
    rc_kh_jmp_arm_locked();
    hck_sync_epochs(ck, k);
    HolTerm *out = NULL;

    uint64_t te0 = rc_kh_now_ns();
    T *margs[2] = {enc_tm(ck, k, f), enc_tm(ck, k, x)};
    uint64_t te1 = rc_kh_now_ns();
    ck->stats.encode_ns += te1 - te0;

    if (!hck_budget_begin(k))
        goto done;
    uint64_t r0 = rc_kh_count_total();
    T *res = rc_call(C_hl_mk_comb, margs);
    uint64_t tm1 = rc_kh_now_ns();
    ck->stats.module_ns += tm1 - te1;
    ck->stats.rule_apps += rc_kh_count_total() - r0;
    ++ck->stats.calls;

    if (!res) {
        hk_fail(k, HOL_REFUSED, HOL_R_MK_COMB_TYPES);
    } else if (RC_TAG_symbolic(res) == C_hl_tm_fail) {
        hk_fail(k, HOL_REFUSED, map_reason(RC_KID_symbolic(res, 0)));
    } else {
        HolDecl *anc = NULL;
        if (!hck_join_anchor(k, f->anchor, x->anchor, &anc))
            goto done;
        out = hk_tm_node(k, HOL_TM_COMB, f, x, f->type->args[1]);
        if (out && hck_anchor_cacheable(out->anchor)) {
            T *cv = RC_KID_symbolic(res, 0);
            if (rc_ptrmap_get(&ck->tm_map, out) != cv) {
                (void)rc_ptrmap_put(&ck->tm_map, out, cv);
                (void)rc_ptrmap_put(&ck->dec_tm_map, cv, out);
            }
        }
        ck->stats.decode_ns += rc_kh_now_ns() - tm1;
    }

done:
    hck_finish_call_locked(rc_kh_fail_msg() != NULL);
    rc_kh_unlock();
    return out;
}

HolTerm *hol_ck_tm_abs(HolCkState *ck, HolKernel *k, HolTerm *v, HolTerm *body) {
    rc_kh_lock();
    hck_init_runtime_locked();
    rc_kh_call_begin_locked();
    if (setjmp(rc_kh_jmp) != 0) {
        hck_abort_call_locked(k);
        return NULL;
    }
    rc_kh_jmp_arm_locked();
    hck_sync_epochs(ck, k);
    HolTerm *out = NULL;

    uint64_t te0 = rc_kh_now_ns();
    T *margs[2] = {enc_tm(ck, k, v), enc_tm(ck, k, body)};
    uint64_t te1 = rc_kh_now_ns();
    ck->stats.encode_ns += te1 - te0;

    if (!hck_budget_begin(k))
        goto done;
    uint64_t r0 = rc_kh_count_total();
    T *res = rc_call(C_hl_mk_abs, margs);
    uint64_t tm1 = rc_kh_now_ns();
    ck->stats.module_ns += tm1 - te1;
    ck->stats.rule_apps += rc_kh_count_total() - r0;
    ++ck->stats.calls;

    if (!res) {
        hk_fail(k, HOL_REFUSED, HOL_R_MK_ABS_NOT_VAR);
    } else if (RC_TAG_symbolic(res) == C_hl_tm_fail) {
        hk_fail(k, HOL_REFUSED, map_reason(RC_KID_symbolic(res, 0)));
    } else {
        HolDecl *anc = NULL;
        if (!hck_join_anchor(k, v->anchor, body->anchor, &anc))
            goto done;
        HolType *fty = hk_ty_fun(k, v->type, body->type);
        out = fty ? hk_tm_node(k, HOL_TM_ABS, v, body, fty) : NULL;
        if (out && hck_anchor_cacheable(out->anchor)) {
            T *av = RC_KID_symbolic(res, 0);
            if (rc_ptrmap_get(&ck->tm_map, out) != av) {
                (void)rc_ptrmap_put(&ck->tm_map, out, av);
                (void)rc_ptrmap_put(&ck->dec_tm_map, av, out);
            }
        }
        ck->stats.decode_ns += rc_kh_now_ns() - tm1;
    }

done:
    hck_finish_call_locked(rc_kh_fail_msg() != NULL);
    rc_kh_unlock();
    return out;
}

HolType *hol_ck_type_of(HolCkState *ck, HolKernel *k, HolTerm *tm) {
    rc_kh_lock();
    hck_init_runtime_locked();
    rc_kh_call_begin_locked();
    if (setjmp(rc_kh_jmp) != 0) {
        hck_abort_call_locked(k);
        return NULL;
    }
    rc_kh_jmp_arm_locked();
    hck_sync_epochs(ck, k);
    HolType *out = NULL;

    uint64_t te0 = rc_kh_now_ns();
    T *margs[1] = {enc_tm(ck, k, tm)};
    uint64_t te1 = rc_kh_now_ns();
    ck->stats.encode_ns += te1 - te0;

    if (!hck_budget_begin(k))
        goto done;
    uint64_t r0 = rc_kh_count_total();
    T *res = rc_call(C_hl_type_of, margs);
    uint64_t tm1 = rc_kh_now_ns();
    ck->stats.module_ns += tm1 - te1;
    ck->stats.rule_apps += rc_kh_count_total() - r0;
    ++ck->stats.calls;

    if (res) {
        out = dec_ty(ck, k, env_of_anchor(k, tm->anchor), res);
        ck->stats.decode_ns += rc_kh_now_ns() - tm1;
    }

done:
    hck_finish_call_locked(rc_kh_fail_msg() != NULL);
    rc_kh_unlock();
    return out;
}

int hol_ck_alphaorder(HolCkState *ck, HolKernel *k, HolTerm *a, HolTerm *b, int *out) {
    rc_kh_lock();
    hck_init_runtime_locked();
    rc_kh_call_begin_locked();
    if (setjmp(rc_kh_jmp) != 0) {
        hck_abort_call_locked(k);
        return -1;
    }
    rc_kh_jmp_arm_locked();
    hck_sync_epochs(ck, k);
    int rc = -1;

    uint64_t te0 = rc_kh_now_ns();
    T *margs[2] = {enc_tm(ck, k, a), enc_tm(ck, k, b)};
    uint64_t te1 = rc_kh_now_ns();
    ck->stats.encode_ns += te1 - te0;

    if (!hck_budget_begin(k))
        goto done;
    uint64_t r0 = rc_kh_count_total();
    T *res = rc_call(C_hl_alphaorder, margs);
    uint64_t tm1 = rc_kh_now_ns();
    ck->stats.module_ns += tm1 - te1;
    ck->stats.rule_apps += rc_kh_count_total() - r0;
    ++ck->stats.calls;

    if (res) {
        *out = map_ord(res);
        rc = 0;
    }

done:
    hck_finish_call_locked(rc_kh_fail_msg() != NULL);
    rc_kh_unlock();
    return rc;
}

int hol_ck_vfree_in(HolCkState *ck, HolKernel *k, HolTerm *v, HolTerm *tm) {
    rc_kh_lock();
    hck_init_runtime_locked();
    rc_kh_call_begin_locked();
    if (setjmp(rc_kh_jmp) != 0) {
        hck_abort_call_locked(k);
        return -1;
    }
    rc_kh_jmp_arm_locked();
    hck_sync_epochs(ck, k);
    int rc = -1;

    uint64_t te0 = rc_kh_now_ns();
    T *margs[2] = {enc_tm(ck, k, v), enc_tm(ck, k, tm)};
    uint64_t te1 = rc_kh_now_ns();
    ck->stats.encode_ns += te1 - te0;

    if (!hck_budget_begin(k))
        goto done;
    uint64_t r0 = rc_kh_count_total();
    T *res = rc_call(C_hl_vfree_in, margs);
    uint64_t tm1 = rc_kh_now_ns();
    ck->stats.module_ns += tm1 - te1;
    ck->stats.rule_apps += rc_kh_count_total() - r0;
    ++ck->stats.calls;

    if (res)
        rc = (RC_TAG_symbolic(res) == C_hl_yes) ? 1 : 0;

done:
    hck_finish_call_locked(rc_kh_fail_msg() != NULL);
    rc_kh_unlock();
    return rc;
}

int hol_ck_freesin(HolCkState *ck, HolKernel *k, HolTerm *const *acc, size_t n, HolTerm *tm) {
    rc_kh_lock();
    hck_init_runtime_locked();
    rc_kh_call_begin_locked();
    if (setjmp(rc_kh_jmp) != 0) {
        hck_abort_call_locked(k);
        return -1;
    }
    rc_kh_jmp_arm_locked();
    hck_sync_epochs(ck, k);
    int rc = -1;

    uint64_t te0 = rc_kh_now_ns();
    T *margs[2] = {enc_tms(ck, k, acc, n), enc_tm(ck, k, tm)};
    uint64_t te1 = rc_kh_now_ns();
    ck->stats.encode_ns += te1 - te0;

    if (!hck_budget_begin(k))
        goto done;
    uint64_t r0 = rc_kh_count_total();
    T *res = rc_call(C_hl_freesin, margs);
    uint64_t tm1 = rc_kh_now_ns();
    ck->stats.module_ns += tm1 - te1;
    ck->stats.rule_apps += rc_kh_count_total() - r0;
    ++ck->stats.calls;

    if (res)
        rc = (RC_TAG_symbolic(res) == C_hl_yes) ? 1 : 0;

done:
    hck_finish_call_locked(rc_kh_fail_msg() != NULL);
    rc_kh_unlock();
    return rc;
}

int hol_ck_frees_exact(HolCkState *ck, HolKernel *k, HolTerm *tm, HolVec *out) {
    rc_kh_lock();
    hck_init_runtime_locked();
    rc_kh_call_begin_locked();
    if (setjmp(rc_kh_jmp) != 0) {
        hck_abort_call_locked(k);
        return -1;
    }
    rc_kh_jmp_arm_locked();
    hck_sync_epochs(ck, k);
    int rc = -1;

    uint64_t te0 = rc_kh_now_ns();
    T *margs[1] = {enc_tm(ck, k, tm)};
    uint64_t te1 = rc_kh_now_ns();
    ck->stats.encode_ns += te1 - te0;

    if (!hck_budget_begin(k))
        goto done;
    uint64_t r0 = rc_kh_count_total();
    T *res = rc_call(C_hl_frees, margs);
    uint64_t tm1 = rc_kh_now_ns();
    ck->stats.module_ns += tm1 - te1;
    ck->stats.rule_apps += rc_kh_count_total() - r0;
    ++ck->stats.calls;

    if (res) {
        HolDecl *env = env_of_anchor(k, tm->anchor);
        rc = 0;
        for (T *p = res; RC_TAG_intern(p) == C_hl_tmcons; p = RC_KID_intern(p, 1)) {
            HolTerm *v = dec_tm(ck, k, env, RC_KID_intern(p, 0));
            if (!v || hk_vec_push(k, out, v) < 0) {
                rc = -1;
                break;
            }
        }
        ck->stats.decode_ns += rc_kh_now_ns() - tm1;
    }

done:
    hck_finish_call_locked(rc_kh_fail_msg() != NULL);
    rc_kh_unlock();
    return rc;
}

int hol_ck_type_vars_in_term_exact(HolCkState *ck, HolKernel *k, HolTerm *tm, HolVec *out) {
    rc_kh_lock();
    hck_init_runtime_locked();
    rc_kh_call_begin_locked();
    if (setjmp(rc_kh_jmp) != 0) {
        hck_abort_call_locked(k);
        return -1;
    }
    rc_kh_jmp_arm_locked();
    hck_sync_epochs(ck, k);
    int rc = -1;

    uint64_t te0 = rc_kh_now_ns();
    T *margs[1] = {enc_tm(ck, k, tm)};
    uint64_t te1 = rc_kh_now_ns();
    ck->stats.encode_ns += te1 - te0;

    if (!hck_budget_begin(k))
        goto done;
    uint64_t r0 = rc_kh_count_total();
    T *res = rc_call(C_hl_type_vars_in_term, margs);
    uint64_t tm1 = rc_kh_now_ns();
    ck->stats.module_ns += tm1 - te1;
    ck->stats.rule_apps += rc_kh_count_total() - r0;
    ++ck->stats.calls;

    if (res) {
        HolDecl *env = env_of_anchor(k, tm->anchor);
        rc = 0;
        for (T *p = res; RC_TAG_intern(p) == C_hl_tycons; p = RC_KID_intern(p, 1)) {
            HolType *tv = dec_ty(ck, k, env, RC_KID_intern(p, 0));
            if (!tv || hk_vec_push(k, out, tv) < 0) {
                rc = -1;
                break;
            }
        }
        ck->stats.decode_ns += rc_kh_now_ns() - tm1;
    }

done:
    hck_finish_call_locked(rc_kh_fail_msg() != NULL);
    rc_kh_unlock();
    return rc;
}

HolTerm *hol_ck_variant(HolCkState *ck, HolKernel *k, HolTerm *const *avoid, size_t n,
                        HolTerm *v) {
    rc_kh_lock();
    hck_init_runtime_locked();
    rc_kh_call_begin_locked();
    if (setjmp(rc_kh_jmp) != 0) {
        hck_abort_call_locked(k);
        return NULL;
    }
    rc_kh_jmp_arm_locked();
    hck_sync_epochs(ck, k);
    HolTerm *out = NULL;

    uint64_t te0 = rc_kh_now_ns();
    T *margs[2] = {enc_tms(ck, k, avoid, n), enc_tm(ck, k, v)};
    uint64_t te1 = rc_kh_now_ns();
    ck->stats.encode_ns += te1 - te0;

    if (!hck_budget_begin(k))
        goto done;
    uint64_t r0 = rc_kh_count_total();
    T *res = NULL;
    if (v->kind == HOL_TM_VAR) {
        res = rc_call(C_hl_variant, margs);
    } else {
        /* fusion.ml checks exists (vfree_in v) avoid before refusing non-variables. */
        T *eargs[2] = {margs[1], margs[0]};
        T *hit = rc_call(C_hl_exists_vfree_in, eargs);
        if (hit && RC_TAG_symbolic(hit) == C_hl_no)
            res = margs[1];
    }
    uint64_t tm1 = rc_kh_now_ns();
    ck->stats.module_ns += tm1 - te1;
    ck->stats.rule_apps += rc_kh_count_total() - r0;
    ++ck->stats.calls;

    if (!res) {
        hk_fail(k, HOL_REFUSED, HOL_R_VARIANT_NOT_VAR);
    } else {
        out = (res == margs[1]) ? v : dec_tm(ck, k, env_of_anchor(k, v->anchor), res);
        ck->stats.decode_ns += rc_kh_now_ns() - tm1;
    }

done:
    hck_finish_call_locked(rc_kh_fail_msg() != NULL);
    rc_kh_unlock();
    return out;
}

static HolTerm *hol_ck_vsubst_run(HolCkState *ck, HolKernel *k, const HolTmPair *p, size_t n,
                                  HolTerm *tm) {
    rc_kh_lock();
    hck_init_runtime_locked();
    rc_kh_call_begin_locked();
    if (setjmp(rc_kh_jmp) != 0) {
        hck_abort_call_locked(k);
        return NULL;
    }
    rc_kh_jmp_arm_locked();
    hck_sync_epochs(ck, k);
    HolTerm *out = NULL;

    uint64_t te0 = rc_kh_now_ns();
    T *margs[2] = {enc_tmpairs(ck, k, p, n), enc_tm(ck, k, tm)};
    uint64_t te1 = rc_kh_now_ns();
    ck->stats.encode_ns += te1 - te0;

    if (!hck_budget_begin(k))
        goto done;
    uint64_t r0 = rc_kh_count_total();
    T *res = rc_call(C_hl_vsubst, margs);
    uint64_t tm1 = rc_kh_now_ns();
    ck->stats.module_ns += tm1 - te1;
    ck->stats.rule_apps += rc_kh_count_total() - r0;
    ++ck->stats.calls;

    if (!res || RC_TAG_symbolic(res) == C_hl_vs_bad) {
        hk_fail(k, HOL_REFUSED, HOL_R_VSUBST_BAD);
    } else {
        HolDecl *anc = tm->anchor;
        for (size_t i = 0; i < n; ++i) {
            if (!hck_join_anchor(k, anc, p[i].t->anchor, &anc) ||
                !hck_join_anchor(k, anc, p[i].x->anchor, &anc))
                goto done;
        }
        T *rv = RC_KID_symbolic(res, 0);
        out = (rv == margs[1]) ? tm : dec_tm(ck, k, env_of_anchor(k, anc), rv);
        ck->stats.decode_ns += rc_kh_now_ns() - tm1;
    }

done:
    hck_finish_call_locked(rc_kh_fail_msg() != NULL);
    rc_kh_unlock();
    return out;
}

HolTerm *hol_ck_vsubst(HolCkState *ck, HolKernel *k, const HolTmPair *p, size_t n,
                       HolTerm *tm) {
    if (n == 0u)
        return tm;
    return hol_ck_vsubst_run(ck, k, p, n, tm);
}

static HolTerm *hol_ck_inst_run(HolCkState *ck, HolKernel *k, const HolTyPair *p, size_t n,
                                HolTerm *tm, HolDecl *anc) {
    rc_kh_lock();
    hck_init_runtime_locked();
    rc_kh_call_begin_locked();
    if (setjmp(rc_kh_jmp) != 0) {
        hck_abort_call_locked(k);
        return NULL;
    }
    rc_kh_jmp_arm_locked();
    hck_sync_epochs(ck, k);
    HolTerm *out = NULL;

    uint64_t te0 = rc_kh_now_ns();
    T *margs[2] = {enc_typairs(ck, k, p, n), enc_tm(ck, k, tm)};
    uint64_t te1 = rc_kh_now_ns();
    ck->stats.encode_ns += te1 - te0;

    if (!hck_budget_begin(k))
        goto done;
    uint64_t r0 = rc_kh_count_total();
    T *res = rc_call(C_hl_inst, margs);
    uint64_t tm1 = rc_kh_now_ns();
    ck->stats.module_ns += tm1 - te1;
    ck->stats.rule_apps += rc_kh_count_total() - r0;
    ++ck->stats.calls;

    if (res) {
        out = (res == margs[1]) ? tm : dec_tm(ck, k, env_of_anchor(k, anc), res);
        ck->stats.decode_ns += rc_kh_now_ns() - tm1;
    }

done:
    hck_finish_call_locked(rc_kh_fail_msg() != NULL);
    rc_kh_unlock();
    return out;
}

HolTerm *hol_ck_inst(HolCkState *ck, HolKernel *k, const HolTyPair *p, size_t n,
                     HolTerm *tm) {
    if (n == 0u)
        return tm;
    HolDecl *anc = tm->anchor;
    for (size_t i = 0; i < n; ++i) {
        if (!hck_join_anchor(k, anc, p[i].repl->anchor, &anc))
            return NULL;
    }
    return hol_ck_inst_run(ck, k, p, n, tm, anc);
}

/* ── The ten primitive inference rules ────────────────────────────────── */

HolThm *hol_ck_REFL(HolCkState *ck, HolKernel *k, HolTerm *tm) {
    rc_kh_lock();
    hck_init_runtime_locked();
    rc_kh_call_begin_locked();
    if (setjmp(rc_kh_jmp) != 0) {
        hck_abort_call_locked(k);
        return NULL;
    }
    rc_kh_jmp_arm_locked();
    hck_sync_epochs(ck, k);
    HolThm *out = NULL;

    uint64_t te0 = rc_kh_now_ns();
    T *margs[1] = {enc_tm(ck, k, tm)};
    uint64_t te1 = rc_kh_now_ns();
    ck->stats.encode_ns += te1 - te0;

    if (!hck_budget_begin(k))
        goto done;
    uint64_t r0 = rc_kh_count_total();
    T *res = rc_call(C_hl_REFL, margs);
    uint64_t tm1 = rc_kh_now_ns();
    ck->stats.module_ns += tm1 - te1;
    ck->stats.rule_apps += rc_kh_count_total() - r0;
    ++ck->stats.calls;

    if (res) {
        out = dec_sequent(ck, k, env_of_anchor(k, tm->anchor), NULL, tm->anchor, false, res);
        ck->stats.decode_ns += rc_kh_now_ns() - tm1;
    }

done:
    hck_finish_call_locked(rc_kh_fail_msg() != NULL);
    rc_kh_unlock();
    return out;
}

static HolThm *hck_binary_kr(HolCkState *ck, HolKernel *k, int judgment,
                             HolThm *a, HolThm *b, HolReason fallback) {
    HolDecl *anc = NULL;
    if (!hck_join_anchor(k, a->anchor, b->anchor, &anc))
        return NULL;
    rc_kh_lock();
    hck_init_runtime_locked();
    rc_kh_call_begin_locked();
    if (setjmp(rc_kh_jmp) != 0) {
        hck_abort_call_locked(k);
        return NULL;
    }
    rc_kh_jmp_arm_locked();
    hck_sync_epochs(ck, k);
    HolThm *out = NULL;

    uint64_t te0 = rc_kh_now_ns();
    T *margs[2] = {enc_thm(ck, k, a), enc_thm(ck, k, b)};
    uint64_t te1 = rc_kh_now_ns();
    ck->stats.encode_ns += te1 - te0;

    if (!hck_budget_begin(k))
        goto done;
    uint64_t r0 = rc_kh_count_total();
    T *res = rc_call(judgment, margs);
    uint64_t tm1 = rc_kh_now_ns();
    ck->stats.module_ns += tm1 - te1;
    ck->stats.rule_apps += rc_kh_count_total() - r0;
    ++ck->stats.calls;

    if (!res) {
        hk_fail(k, HOL_REFUSED, fallback);
    } else if (RC_TAG_symbolic(res) == C_hl_fail) {
        hk_fail(k, HOL_REFUSED, map_reason(RC_KID_symbolic(res, 0)));
    } else {
        HolDeps *deps = hk_deps_union(k, a->deps, b->deps);
        if (!HOL_ERR(k))
            out = dec_sequent(ck, k, env_of_anchor(k, anc), deps, anc, true,
                              RC_KID_symbolic(res, 0));
        ck->stats.decode_ns += rc_kh_now_ns() - tm1;
    }

done:
    hck_finish_call_locked(rc_kh_fail_msg() != NULL);
    rc_kh_unlock();
    return out;
}

HolThm *hol_ck_TRANS(HolCkState *ck, HolKernel *k, HolThm *a, HolThm *b) {
    return hck_binary_kr(ck, k, C_hl_TRANS, a, b, HOL_R_TRANS);
}

HolThm *hol_ck_MK_COMB(HolCkState *ck, HolKernel *k, HolThm *a, HolThm *b) {
    return hck_binary_kr(ck, k, C_hl_MK_COMB, a, b, HOL_R_MK_COMB_NOT_EQS);
}

HolThm *hol_ck_EQ_MP(HolCkState *ck, HolKernel *k, HolThm *a, HolThm *b) {
    return hck_binary_kr(ck, k, C_hl_EQ_MP, a, b, HOL_R_EQ_MP);
}

HolThm *hol_ck_ABS(HolCkState *ck, HolKernel *k, HolTerm *v, HolThm *th) {
    HolDecl *anc = NULL;
    if (!hck_join_anchor(k, v->anchor, th->anchor, &anc))
        return NULL;
    rc_kh_lock();
    hck_init_runtime_locked();
    rc_kh_call_begin_locked();
    if (setjmp(rc_kh_jmp) != 0) {
        hck_abort_call_locked(k);
        return NULL;
    }
    rc_kh_jmp_arm_locked();
    hck_sync_epochs(ck, k);
    HolThm *out = NULL;

    uint64_t te0 = rc_kh_now_ns();
    T *margs[2] = {enc_tm(ck, k, v), enc_thm(ck, k, th)};
    uint64_t te1 = rc_kh_now_ns();
    ck->stats.encode_ns += te1 - te0;

    if (!hck_budget_begin(k))
        goto done;
    uint64_t r0 = rc_kh_count_total();
    T *res = rc_call(C_hl_ABS, margs);
    uint64_t tm1 = rc_kh_now_ns();
    ck->stats.module_ns += tm1 - te1;
    ck->stats.rule_apps += rc_kh_count_total() - r0;
    ++ck->stats.calls;

    if (!res || RC_TAG_symbolic(res) == C_hl_fail) {
        HolReason r = (v->kind != HOL_TM_VAR || !hk_tm_is_eq(k, th->concl))
                          ? HOL_R_ABS_NOT_VAR_OR_EQ
                          : HOL_R_ABS_FREE_IN_HYP;
        hk_fail(k, HOL_REFUSED, r);
    } else {
        out = dec_sequent(ck, k, env_of_anchor(k, anc), th->deps, anc, false,
                          RC_KID_symbolic(res, 0));
        ck->stats.decode_ns += rc_kh_now_ns() - tm1;
    }

done:
    hck_finish_call_locked(rc_kh_fail_msg() != NULL);
    rc_kh_unlock();
    return out;
}

HolThm *hol_ck_BETA(HolCkState *ck, HolKernel *k, HolTerm *tm) {
    rc_kh_lock();
    hck_init_runtime_locked();
    rc_kh_call_begin_locked();
    if (setjmp(rc_kh_jmp) != 0) {
        hck_abort_call_locked(k);
        return NULL;
    }
    rc_kh_jmp_arm_locked();
    hck_sync_epochs(ck, k);
    HolThm *out = NULL;

    uint64_t te0 = rc_kh_now_ns();
    T *margs[1] = {enc_tm(ck, k, tm)};
    uint64_t te1 = rc_kh_now_ns();
    ck->stats.encode_ns += te1 - te0;

    if (!hck_budget_begin(k))
        goto done;
    uint64_t r0 = rc_kh_count_total();
    T *res = rc_call(C_hl_BETA, margs);
    uint64_t tm1 = rc_kh_now_ns();
    ck->stats.module_ns += tm1 - te1;
    ck->stats.rule_apps += rc_kh_count_total() - r0;
    ++ck->stats.calls;

    if (!res || RC_TAG_symbolic(res) == C_hl_fail) {
        hk_fail(k, HOL_REFUSED, HOL_R_BETA);
    } else {
        out = dec_sequent(ck, k, env_of_anchor(k, tm->anchor), NULL, tm->anchor, false,
                          RC_KID_symbolic(res, 0));
        ck->stats.decode_ns += rc_kh_now_ns() - tm1;
    }

done:
    hck_finish_call_locked(rc_kh_fail_msg() != NULL);
    rc_kh_unlock();
    return out;
}

HolThm *hol_ck_ASSUME(HolCkState *ck, HolKernel *k, HolTerm *tm) {
    rc_kh_lock();
    hck_init_runtime_locked();
    rc_kh_call_begin_locked();
    if (setjmp(rc_kh_jmp) != 0) {
        hck_abort_call_locked(k);
        return NULL;
    }
    rc_kh_jmp_arm_locked();
    hck_sync_epochs(ck, k);
    HolThm *out = NULL;

    uint64_t te0 = rc_kh_now_ns();
    T *margs[1] = {enc_tm(ck, k, tm)};
    uint64_t te1 = rc_kh_now_ns();
    ck->stats.encode_ns += te1 - te0;

    if (!hck_budget_begin(k))
        goto done;
    uint64_t r0 = rc_kh_count_total();
    T *res = rc_call(C_hl_ASSUME, margs);
    uint64_t tm1 = rc_kh_now_ns();
    ck->stats.module_ns += tm1 - te1;
    ck->stats.rule_apps += rc_kh_count_total() - r0;
    ++ck->stats.calls;

    if (!res || RC_TAG_symbolic(res) == C_hl_fail) {
        hk_fail(k, HOL_REFUSED, HOL_R_ASSUME_NOT_BOOL);
    } else {
        out = dec_sequent(ck, k, env_of_anchor(k, tm->anchor), NULL, tm->anchor, false,
                          RC_KID_symbolic(res, 0));
        ck->stats.decode_ns += rc_kh_now_ns() - tm1;
    }

done:
    hck_finish_call_locked(rc_kh_fail_msg() != NULL);
    rc_kh_unlock();
    return out;
}

HolThm *hol_ck_DEDUCT_ANTISYM_RULE(HolCkState *ck, HolKernel *k, HolThm *a, HolThm *b) {
    HolDecl *anc = NULL;
    if (!hck_join_anchor(k, a->anchor, b->anchor, &anc))
        return NULL;
    rc_kh_lock();
    hck_init_runtime_locked();
    rc_kh_call_begin_locked();
    if (setjmp(rc_kh_jmp) != 0) {
        hck_abort_call_locked(k);
        return NULL;
    }
    rc_kh_jmp_arm_locked();
    hck_sync_epochs(ck, k);
    HolThm *out = NULL;

    uint64_t te0 = rc_kh_now_ns();
    T *margs[2] = {enc_thm(ck, k, a), enc_thm(ck, k, b)};
    uint64_t te1 = rc_kh_now_ns();
    ck->stats.encode_ns += te1 - te0;

    if (!hck_budget_begin(k))
        goto done;
    uint64_t r0 = rc_kh_count_total();
    T *res = rc_call(C_hl_DEDUCT_ANTISYM_RULE, margs);
    uint64_t tm1 = rc_kh_now_ns();
    ck->stats.module_ns += tm1 - te1;
    ck->stats.rule_apps += rc_kh_count_total() - r0;
    ++ck->stats.calls;

    if (res) {
        HolDeps *deps = hk_deps_union(k, a->deps, b->deps);
        if (!HOL_ERR(k))
            out = dec_sequent(ck, k, env_of_anchor(k, anc), deps, anc, false, res);
        ck->stats.decode_ns += rc_kh_now_ns() - tm1;
    }

done:
    hck_finish_call_locked(rc_kh_fail_msg() != NULL);
    rc_kh_unlock();
    return out;
}

static HolThm *hol_ck_INST_TYPE_run(HolCkState *ck, HolKernel *k, const HolTyPair *p, size_t n,
                                    HolThm *th, HolDecl *anc) {
    rc_kh_lock();
    hck_init_runtime_locked();
    rc_kh_call_begin_locked();
    if (setjmp(rc_kh_jmp) != 0) {
        hck_abort_call_locked(k);
        return NULL;
    }
    rc_kh_jmp_arm_locked();
    hck_sync_epochs(ck, k);
    HolThm *out = NULL;

    uint64_t te0 = rc_kh_now_ns();
    T *margs[2] = {enc_typairs(ck, k, p, n), enc_thm(ck, k, th)};
    uint64_t te1 = rc_kh_now_ns();
    ck->stats.encode_ns += te1 - te0;

    if (!hck_budget_begin(k))
        goto done;
    uint64_t r0 = rc_kh_count_total();
    T *res = rc_call(C_hl_INST_TYPE, margs);
    uint64_t tm1 = rc_kh_now_ns();
    ck->stats.module_ns += tm1 - te1;
    ck->stats.rule_apps += rc_kh_count_total() - r0;
    ++ck->stats.calls;

    if (res) {
        out = dec_sequent(ck, k, env_of_anchor(k, anc), th->deps, anc, false, res);
        ck->stats.decode_ns += rc_kh_now_ns() - tm1;
    }

done:
    hck_finish_call_locked(rc_kh_fail_msg() != NULL);
    rc_kh_unlock();
    return out;
}

HolThm *hol_ck_INST_TYPE(HolCkState *ck, HolKernel *k, const HolTyPair *p, size_t n,
                         HolThm *th) {
    HolDecl *anc = th->anchor;
    for (size_t i = 0; i < n; ++i) {
        if (!hck_join_anchor(k, anc, p[i].repl->anchor, &anc) ||
            !hck_join_anchor(k, anc, p[i].key->anchor, &anc))
            return NULL;
    }
    if (n == 0u)
        return th;
    return hol_ck_INST_TYPE_run(ck, k, p, n, th, anc);
}

static HolThm *hol_ck_INST_run(HolCkState *ck, HolKernel *k, const HolTmPair *p, size_t n,
                               HolThm *th) {
    rc_kh_lock();
    hck_init_runtime_locked();
    rc_kh_call_begin_locked();
    if (setjmp(rc_kh_jmp) != 0) {
        hck_abort_call_locked(k);
        return NULL;
    }
    rc_kh_jmp_arm_locked();
    hck_sync_epochs(ck, k);
    HolThm *out = NULL;

    uint64_t te0 = rc_kh_now_ns();
    T *margs[2] = {enc_tmpairs(ck, k, p, n), enc_thm(ck, k, th)};
    uint64_t te1 = rc_kh_now_ns();
    ck->stats.encode_ns += te1 - te0;

    if (!hck_budget_begin(k))
        goto done;
    uint64_t r0 = rc_kh_count_total();
    T *res = rc_call(C_hl_INST, margs);
    uint64_t tm1 = rc_kh_now_ns();
    ck->stats.module_ns += tm1 - te1;
    ck->stats.rule_apps += rc_kh_count_total() - r0;
    ++ck->stats.calls;

    if (!res || RC_TAG_symbolic(res) == C_hl_fail) {
        hk_fail(k, HOL_REFUSED, HOL_R_VSUBST_BAD);
    } else {
        HolDecl *anc = th->anchor;
        for (size_t i = 0; i < n; ++i) {
            if (!hck_join_anchor(k, anc, p[i].t->anchor, &anc) ||
                !hck_join_anchor(k, anc, p[i].x->anchor, &anc))
                goto done;
        }
        out = dec_sequent(ck, k, env_of_anchor(k, anc), th->deps, anc, false,
                          RC_KID_symbolic(res, 0));
        ck->stats.decode_ns += rc_kh_now_ns() - tm1;
    }

done:
    hck_finish_call_locked(rc_kh_fail_msg() != NULL);
    rc_kh_unlock();
    return out;
}

HolThm *hol_ck_INST(HolCkState *ck, HolKernel *k, const HolTmPair *p, size_t n,
                    HolThm *th) {
    if (n == 0u)
        return th;
    return hol_ck_INST_run(ck, k, p, n, th);
}

/* ── Theory extension & standard certification checks ─────────────────── */

bool hol_ck_check_new_type(HolCkState *ck, HolKernel *k, HolDecl *env, HolName name,
                           uint32_t arity) {
    rc_kh_lock();
    hck_init_runtime_locked();
    rc_kh_call_begin_locked();
    if (setjmp(rc_kh_jmp) != 0) {
        hck_abort_call_locked(k);
        return false;
    }
    rc_kh_jmp_arm_locked();
    hck_sync_epochs(ck, k);
    bool ok = false;

    T *tcs, *ccs, *std;
    enc_env(ck, k, env, &tcs, &ccs, &std);
    uint64_t te0 = rc_kh_now_ns();
    T *margs[3] = {mk_thy(tcs, ccs), enc_name(ck, k, name), RC_IMM(arity)};
    uint64_t te1 = rc_kh_now_ns();
    ck->stats.encode_ns += te1 - te0;

    if (!hck_budget_begin(k))
        goto done;
    uint64_t r0 = rc_kh_count_total();
    T *res = rc_call(C_hl_new_type, margs);
    uint64_t tm1 = rc_kh_now_ns();
    ck->stats.module_ns += tm1 - te1;
    ck->stats.rule_apps += rc_kh_count_total() - r0;
    ++ck->stats.calls;

    if (!res || RC_TAG_symbolic(res) == C_hl_thy_fail) {
        hk_fail(k, HOL_REFUSED, res ? map_reason(RC_KID_symbolic(res, 0)) : HOL_R_TYPE_EXISTS);
    } else {
        ok = true;
    }

done:
    hck_finish_call_locked(rc_kh_fail_msg() != NULL);
    rc_kh_unlock();
    return ok;
}

bool hol_ck_check_new_constant(HolCkState *ck, HolKernel *k, HolDecl *env, HolName name,
                               HolType *ty) {
    if (!hck_check_in_env(k, env, ty->anchor))
        return false;
    rc_kh_lock();
    hck_init_runtime_locked();
    rc_kh_call_begin_locked();
    if (setjmp(rc_kh_jmp) != 0) {
        hck_abort_call_locked(k);
        return false;
    }
    rc_kh_jmp_arm_locked();
    hck_sync_epochs(ck, k);
    bool ok = false;

    T *tcs, *ccs, *std;
    enc_env(ck, k, env, &tcs, &ccs, &std);
    uint64_t te0 = rc_kh_now_ns();
    T *margs[3] = {mk_thy(tcs, ccs), enc_name(ck, k, name), enc_ty(ck, k, ty)};
    uint64_t te1 = rc_kh_now_ns();
    ck->stats.encode_ns += te1 - te0;

    if (!hck_budget_begin(k))
        goto done;
    uint64_t r0 = rc_kh_count_total();
    T *res = rc_call(C_hl_new_constant, margs);
    uint64_t tm1 = rc_kh_now_ns();
    ck->stats.module_ns += tm1 - te1;
    ck->stats.rule_apps += rc_kh_count_total() - r0;
    ++ck->stats.calls;

    if (!res || RC_TAG_symbolic(res) == C_hl_thy_fail) {
        hk_fail(k, HOL_REFUSED, res ? map_reason(RC_KID_symbolic(res, 0)) : HOL_R_CONST_EXISTS);
    } else {
        ok = true;
    }

done:
    hck_finish_call_locked(rc_kh_fail_msg() != NULL);
    rc_kh_unlock();
    return ok;
}

bool hol_ck_check_new_axiom(HolCkState *ck, HolKernel *k, HolDecl *env, HolTerm *tm,
                            int *std_auth) {
    *std_auth = 0;
    if (!hck_check_in_env(k, env, tm->anchor))
        return false;
    rc_kh_lock();
    hck_init_runtime_locked();
    rc_kh_call_begin_locked();
    if (setjmp(rc_kh_jmp) != 0) {
        hck_abort_call_locked(k);
        return false;
    }
    rc_kh_jmp_arm_locked();
    hck_sync_epochs(ck, k);
    bool ok = false;

    T *tcs, *ccs, *std;
    enc_env(ck, k, env, &tcs, &ccs, &std);
    uint64_t te0 = rc_kh_now_ns();
    T *tm_v = enc_tm(ck, k, tm);
    T *margs[2] = {mk_thy(tcs, ccs), tm_v};
    uint64_t te1 = rc_kh_now_ns();
    ck->stats.encode_ns += te1 - te0;

    if (!hck_budget_begin(k))
        goto done;
    uint64_t r0 = rc_kh_count_total();
    T *res = rc_call(C_hl_new_axiom, margs);
    if (!res || RC_TAG_symbolic(res) == C_hl_thy_thm_fail) {
        ck->stats.module_ns += rc_kh_now_ns() - te1;
        ck->stats.rule_apps += rc_kh_count_total() - r0;
        ++ck->stats.calls;
        hk_fail(k, HOL_REFUSED, res ? map_reason(RC_KID_symbolic(res, 0)) : HOL_R_AXIOM_NOT_BOOL);
        goto done;
    }
    if (env->policy == HOL_AXIOMS_SEALED) {
        ck->stats.module_ns += rc_kh_now_ns() - te1;
        ck->stats.rule_apps += rc_kh_count_total() - r0;
        ++ck->stats.calls;
        hk_fail(k, HOL_POLICY, HOL_R_AXIOM_POLICY);
        goto done;
    }
    T *sargs[2] = {std, tm_v};
    T *is_std = rc_call(C_hl_std_axiom, sargs);
    int auth = 0;
    if (is_std && RC_TAG_symbolic(is_std) == C_hl_yes) {
        static const int std_judgs[3] = {C_hl_std_eta, C_hl_std_select, C_hl_std_infinity};
        static const int std_labels[3] = {HOL_AUTH_STD_ETA, HOL_AUTH_STD_SELECT, HOL_AUTH_STD_INFINITY};
        for (int i = 0; i < 3; ++i) {
            T *ax_v = rc_call(std_judgs[i], NULL);
            if (ax_v) {
                T *aargs[2] = {ax_v, tm_v};
                T *ord = rc_call(C_hl_alphaorder, aargs);
                if (ord && RC_TAG_symbolic(ord) == C_hl_eq) {
                    auth = std_labels[i];
                    break;
                }
            }
        }
    }
    ck->stats.module_ns += rc_kh_now_ns() - te1;
    ck->stats.rule_apps += rc_kh_count_total() - r0;
    ++ck->stats.calls;

    if (env->policy == HOL_AXIOMS_STANDARD && auth == 0) {
        hk_fail(k, HOL_POLICY, HOL_R_AXIOM_POLICY);
        goto done;
    }
    *std_auth = auth;
    ok = true;

done:
    hck_finish_call_locked(rc_kh_fail_msg() != NULL);
    rc_kh_unlock();
    return ok;
}

bool hol_ck_check_new_definition(HolCkState *ck, HolKernel *k, HolDecl *env, HolTerm *tm,
                                 HolName *cname, HolType **ctype, HolTerm **rhs) {
    if (!hck_check_in_env(k, env, tm->anchor))
        return false;
    rc_kh_lock();
    hck_init_runtime_locked();
    rc_kh_call_begin_locked();
    if (setjmp(rc_kh_jmp) != 0) {
        hck_abort_call_locked(k);
        return false;
    }
    rc_kh_jmp_arm_locked();
    hck_sync_epochs(ck, k);
    bool ok = false;

    T *tcs, *ccs, *std;
    enc_env(ck, k, env, &tcs, &ccs, &std);
    uint64_t te0 = rc_kh_now_ns();
    T *margs[2] = {mk_thy(tcs, ccs), enc_tm(ck, k, tm)};
    uint64_t te1 = rc_kh_now_ns();
    ck->stats.encode_ns += te1 - te0;

    if (!hck_budget_begin(k))
        goto done;
    uint64_t r0 = rc_kh_count_total();
    T *res = rc_call(C_hl_new_basic_definition, margs);
    uint64_t tm1 = rc_kh_now_ns();
    ck->stats.module_ns += tm1 - te1;
    ck->stats.rule_apps += rc_kh_count_total() - r0;
    ++ck->stats.calls;

    if (!res || RC_TAG_symbolic(res) == C_hl_thy_thm_fail) {
        hk_fail(k, HOL_REFUSED, res ? map_reason(RC_KID_symbolic(res, 0)) : HOL_R_DEF_SHAPE);
    } else {
        /* res = hl:thy-thm(thy', hl:Sequent(tmnil, Comb(Comb(Const("="), Const(n, ty)), r))) */
        T *seq = RC_KID_symbolic(res, 1);
        T *eq_tm = RC_KID_symbolic(seq, 1);
        T *c_tm = RC_KID_intern(RC_KID_intern(eq_tm, 0), 1);
        T *r_tm = RC_KID_intern(eq_tm, 1);
        HolName nm = dec_name(k, RC_KID_intern(c_tm, 0));
        HolType *ty = nm ? dec_ty(ck, k, env, RC_KID_intern(c_tm, 1)) : NULL;
        HolTerm *rv = ty ? dec_tm(ck, k, env, r_tm) : NULL;
        ck->stats.decode_ns += rc_kh_now_ns() - tm1;
        if (nm && ty && rv) {
            *cname = nm;
            *ctype = ty;
            *rhs = rv;
            ok = true;
        }
    }

done:
    hck_finish_call_locked(rc_kh_fail_msg() != NULL);
    rc_kh_unlock();
    return ok;
}

bool hol_ck_check_new_type_definition(HolCkState *ck, HolKernel *k, HolDecl *env,
                                      HolName tyname, HolName absname, HolName repname,
                                      HolThm *witness, HolVec *tv_out,
                                      HolTerm **pred_out, HolType **rty_out) {
    if (!hck_check_in_env(k, env, witness->anchor))
        return false;
    rc_kh_lock();
    hck_init_runtime_locked();
    rc_kh_call_begin_locked();
    if (setjmp(rc_kh_jmp) != 0) {
        hck_abort_call_locked(k);
        return false;
    }
    rc_kh_jmp_arm_locked();
    hck_sync_epochs(ck, k);
    bool ok = false;
    ck->pending_tydef_e1 = NULL;
    ck->pending_tydef_e2 = NULL;

    T *tcs, *ccs, *std;
    enc_env(ck, k, env, &tcs, &ccs, &std);
    uint64_t te0 = rc_kh_now_ns();
    T *margs[5] = {mk_thy(tcs, ccs), enc_name(ck, k, tyname), enc_name(ck, k, absname),
                   enc_name(ck, k, repname), enc_thm(ck, k, witness)};
    uint64_t te1 = rc_kh_now_ns();
    ck->stats.encode_ns += te1 - te0;

    if (!hck_budget_begin(k))
        goto done;
    uint64_t r0 = rc_kh_count_total();
    T *res = rc_call(C_hl_new_basic_type_definition, margs);
    uint64_t tm1 = rc_kh_now_ns();
    ck->stats.module_ns += tm1 - te1;
    ck->stats.rule_apps += rc_kh_count_total() - r0;
    ++ck->stats.calls;

    if (!res) {
        hk_fail(k, HOL_REFUSED, HOL_R_TYDEF_NOT_COMB);
    } else if (RC_TAG_symbolic(res) == C_hl_tydef_fail) {
        hk_fail(k, HOL_REFUSED, map_reason(RC_KID_symbolic(res, 0)));
    } else if (RC_TAG_symbolic(res) == C_hl_tydef_fail_partial) {
        /* Atomic refusal matching HolKernel's contract when absname == repname. */
        hk_fail(k, HOL_REFUSED, HOL_R_TYDEF_SAME_NAMES);
    } else {
        /* res = hl:tydef-ok(thy2, th1, th2)
         * th1 = Sequent([], Comb(Comb(=, abs(rep a)), Var("a", Tyapp(tyname, stvs))))
         * th2 = Sequent([], Comb(Comb(=, Comb(P, Var("r", rty))), ...)) */
        T *e1 = RC_KID_symbolic(RC_KID_symbolic(res, 1), 1);
        T *e2 = RC_KID_symbolic(RC_KID_symbolic(res, 2), 1);
        T *a_var = RC_KID_intern(e1, 1);
        T *aty_v = RC_KID_intern(a_var, 1);
        T *stvs_v = RC_KID_intern(aty_v, 1);
        T *p_r = RC_KID_intern(RC_KID_intern(e2, 0), 1);
        T *p_v = RC_KID_intern(p_r, 0);
        T *r_var = RC_KID_intern(p_r, 1);
        T *rty_v = RC_KID_intern(r_var, 1);

        bool dec_ok = true;
        for (T *p = stvs_v; RC_TAG_intern(p) == C_hl_tycons; p = RC_KID_intern(p, 1)) {
            HolType *tv = dec_ty(ck, k, env, RC_KID_intern(p, 0));
            if (!tv || hk_vec_push(k, tv_out, tv) < 0) {
                dec_ok = false;
                break;
            }
        }
        HolTerm *pred = dec_ok ? dec_tm(ck, k, env, p_v) : NULL;
        HolType *rty = pred ? dec_ty(ck, k, env, rty_v) : NULL;
        ck->stats.decode_ns += rc_kh_now_ns() - tm1;
        if (rty) {
            ck->pending_tydef_e1 = e1;
            ck->pending_tydef_e2 = e2;
            *pred_out = pred;
            *rty_out = rty;
            ok = true;
        }
    }

done:
    hck_finish_call_locked(rc_kh_fail_msg() != NULL);
    rc_kh_unlock();
    return ok;
}

bool hol_ck_finish_new_type_definition(HolCkState *ck, HolKernel *k, HolDecl *env,
                                       HolDecl *dr, HolName tyname, HolName absname,
                                       HolName repname, HolThm *witness,
                                       HolThm **th1_out, HolThm **th2_out) {
    (void)env; (void)tyname; (void)absname; (void)repname;
    rc_kh_lock();
    hck_init_runtime_locked();
    rc_kh_call_begin_locked();
    if (setjmp(rc_kh_jmp) != 0) {
        hck_abort_call_locked(k);
        return false;
    }
    rc_kh_jmp_arm_locked();
    hck_sync_epochs(ck, k);
    bool ok = false;

    T *e1 = ck->pending_tydef_e1;
    T *e2 = ck->pending_tydef_e2;
    ck->pending_tydef_e1 = NULL;
    ck->pending_tydef_e2 = NULL;
    if (!e1 || !e2) {
        hk_fail(k, HOL_MALFORMED, HOL_R_BAD_INDEX);
        goto done;
    }
    uint64_t td0 = rc_kh_now_ns();
    HolTerm *c1 = dec_tm(ck, k, dr, e1);
    HolTerm *c2 = c1 ? dec_tm(ck, k, dr, e2) : NULL;
    HolThm *th1 = c2 ? hk_thm_make(k, NULL, 0u, c1, witness->deps, dr) : NULL;
    HolThm *th2 = th1 ? hk_thm_make(k, NULL, 0u, c2, witness->deps, dr) : NULL;
    ck->stats.decode_ns += rc_kh_now_ns() - td0;
    if (th2) {
        *th1_out = th1;
        *th2_out = th2;
        ok = true;
    }

done:
    hck_finish_call_locked(rc_kh_fail_msg() != NULL);
    rc_kh_unlock();
    return ok;
}

int hol_ck_decl_standard(HolCkState *ck, HolKernel *k, HolDecl *d) {
    if (d->authority == HOL_AUTH_PRIMITIVE)
        return 1;
    if (d->kind == HOL_DECL_AXIOM)
        return (d->authority >= HOL_AUTH_STD_ETA && d->authority <= HOL_AUTH_STD_INFINITY) ? 1 : 0;
    if (d->kind != HOL_DECL_TYPE && d->kind != HOL_DECL_CONST && d->kind != HOL_DECL_DEF)
        return 0;

    rc_kh_lock();
    hck_init_runtime_locked();
    rc_kh_call_begin_locked();
    if (setjmp(rc_kh_jmp) != 0) {
        hck_abort_call_locked(k);
        return -1;
    }
    rc_kh_jmp_arm_locked();
    hck_sync_epochs(ck, k);
    int rc = -1;
    if (!hck_budget_begin(k))
        goto done;

    T *ptcs, *pccs, *pstd;
    T *tcs, *ccs, *std;
    enc_env(ck, k, d->parent ? d->parent : k->d_eq, &ptcs, &pccs, &pstd);
    enc_env(ck, k, d, &tcs, &ccs, &std);
    rc = (std != pstd) ? 1 : 0;
    ++ck->stats.calls;

done:
    hck_finish_call_locked(rc_kh_fail_msg() != NULL);
    rc_kh_unlock();
    return rc;
}
