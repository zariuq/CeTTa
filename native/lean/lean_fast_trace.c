/* Reconstructible Elementary Trace Emitter (FTT/FTC/FTO/FTR)
 *
 * Completely isolated from the non-tracing hot path (zero instruction overhead when
 * !k->strat.emit_trace). Emits exact, rollback-safe elementary proof traces verifiable
 * by an independent search-free elementary replayer + stock lean_replay(). */
#include "lean_fast.h"
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* Helpers from lean_fast_lit.c */
bool  fk_naturals_installed(FastKernel *k);
FExpr fk_literal_type(FastKernel *k, FExpr src);
FExpr fk_literal_payload(FastKernel *k, FExpr src);
bool  fk_encoding_check(FastKernel *k, FExpr src, FExpr *from, FExpr *to);
bool  fk_natural_operation(FastKernel *k, const FastDecl *d, uint32_t n);
bool  fk_is_addition(FastKernel *k, FExpr e);
bool  fk_is_zero_numeral(const FastKernel *k, FExpr e);
bool  fk_power_nonzero(FastKernel *k, FExpr a, FExpr b);
FExpr fk_natural_reduce(FastKernel *k, FExpr src, bool expand);
void  fk_recognize_arithmetic(FastKernel *k, FastDecl *d);
void  fk_recognize_lookup(FastKernel *k, FastDecl *d);

/* Helpers from lean_fast_check.c */
bool  fk_axiom_allowed_pub(FastKernel *k, const FastDecl *d);
FExpr fk_field_type_pub(FastKernel *k, FExpr obj, FExpr obj_ty, FName sname, uint32_t idx, uint32_t *dep);
FExpr fk_struct_eta_pub(FastKernel *k, FExpr e, FExpr ty);
bool  fk_gives_proofs_only_pub(FastKernel *k, FLevel lvl);
bool  fk_eliminates_proof_pub(FastKernel *k, const FastDecl *rec, const FLevel *us, uint32_t uc);
bool  fk_record_elimination_pub(FastKernel *k, const FastDecl *rec, const FLevel *us, uint32_t uc);
FExpr fk_try_iota_step_pub(FastKernel *k, const FastDecl *rec, const FLevel *us, uint32_t uc,
                           const FExpr *args, uint32_t arity, FExpr val);
FExpr fk_reveal_theorem_pub(FastKernel *k, FExpr e);
FExpr fk_subst_fvars_pub(FastKernel *k, FExpr e, const uint32_t *fvs, const FExpr *vals, uint32_t n);
FExpr fk_open_lambda_prefix_pub(FastKernel *k, FExpr fn, const FExpr *args, uint32_t n);
FExpr fk_unfold_def_app_pub(FastKernel *k, const FastDecl *d, const FLevel *us, uint32_t uc,
                            const FExpr *args, uint32_t argc);

enum { TR_MAX_SPINE = 24 };

static inline FExpr tr_spine(const FastKernel *k, FExpr e, uint32_t *argc) {
    uint32_t n = 0;
    while (fk_node(k, e)->tag == FE_APP) { e = fk_node(k, e)->a; ++n; }
    *argc = n;
    return e;
}

static inline void tr_collect_args(const FastKernel *k, FExpr e, FExpr *out, uint32_t n) {
    while (n) {
        const FastExpr *nd = fk_node(k, e);
        out[--n] = nd->b;
        e = nd->a;
    }
}

static inline FExpr tr_arg_r(const FastKernel *k, FExpr e, uint32_t from_right) {
    while (from_right--) e = fk_node(k, e)->a;
    return fk_node(k, e)->b;
}

static inline const FastDecl *tr_root_decl(const FastKernel *k, FExpr e) {
    const FastExpr *nd = fk_node(k, e);
    if (nd->tag == FE_CONST) return fk_find_decl(k, nd->a);
    if (nd->tag != FE_APP) return NULL;
    uint32_t n;
    FExpr h = tr_spine(k, e, &n);
    nd = fk_node(k, h);
    return nd->tag == FE_CONST ? fk_find_decl(k, nd->a) : NULL;
}

static inline uint32_t tr_elim_arity(const FastDecl *d) {
    if (!d) return 0;
    if (d->kind == LD_REC) return d->num_params + d->motives + d->minors + d->indices + 1u;
    if (d->kind == LD_QUOT && d->ordinal == 2) return 6u;
    if (d->kind == LD_QUOT && d->ordinal == 3) return 5u;
    return 0;
}

static inline const FastDecl *tr_ref_decl(FastKernel *k, FName nm) {
    const FastDecl *d = fk_find_decl(k, nm);
    if (!d && fk_is_quot_name(k, nm)) fk_fail(k, LEAN_REFUSE, "missing Quot declaration");
    if (d && d->hidden) k->hidden = true;
    return d;
}

static bool tr_argument_of(FastKernel *k, FExpr arg, FExpr t) {
    if (fk_node(k, t)->tag != FE_APP) return false;
    bool closed = fk_is_closed(k, arg);
    while (fk_node(k, t)->tag == FE_APP) {
        FExpr x = fk_node(k, t)->b;
        while (closed && fk_node(k, x)->tag == FE_LAM) x = fk_node(k, x)->b;
        if (fk_expr_eq(k, x, arg)) return true;
        t = fk_node(k, t)->a;
    }
    return false;
}

static bool tr_single_valued(const FastKernel *k, FExpr ty) {
    while (fk_node(k, ty)->tag == FE_PI) ty = fk_node(k, ty)->b;
    uint32_t n;
    FExpr h = tr_spine(k, ty, &n);
    const FastExpr *nh = fk_node(k, h);
    if (nh->tag == FE_BVAR) return false;
    if (nh->tag == FE_FVAR) return nh->a < k->next_fvar && k->lctx[nh->a].val != 0;
    if (nh->tag != FE_CONST) return nh->tag != FE_SORT;
    const FastDecl *d = fk_find_decl(k, nh->a);
    if (!d) return true;
    if (d->kind == LD_FAMILY) return (d->features & LEAN_ETA) != 0;
    return d->kind == LD_DEF || d->kind == LD_REC || (d->kind == LD_QUOT && d->ordinal == 2);
}

static bool tr_selects_case(FastKernel *k, FExpr a, FExpr b) {
    if (fk_node(k, a)->tag == FE_PROJ || fk_node(k, b)->tag == FE_PROJ) return true;
    if (fk_node(k, a)->tag != FE_APP || fk_node(k, b)->tag != FE_APP) return false;
    uint32_t m, n;
    FExpr ha = tr_spine(k, a, &m), hb = tr_spine(k, b, &n);
    if (m != n || fk_node(k, ha)->tag != FE_CONST || !fk_expr_eq(k, ha, hb)) return false;
    const FastDecl *rec = fk_find_decl(k, fk_node(k, ha)->a);
    if (!fk_rec_computes(k, rec) || m != tr_elim_arity(rec)) return false;
    const FastDecl *fam = fk_find_decl(k, rec->family);
    const FastDecl *ca = tr_root_decl(k, fk_node(k, a)->b), *cb = tr_root_decl(k, fk_node(k, b)->b);
    return fam && !fam->recursive && ca && ca->kind == LD_CTOR && cb && cb->kind == LD_CTOR;
}

static bool tr_same_offset(FastKernel *k, FExpr a, FExpr b) {
    return fk_node(k, b)->tag == FE_APP &&
           fk_expr_eq(k, fk_node(k, a)->b, fk_node(k, b)->b) &&
           fk_expr_eq(k, fk_node(k, fk_node(k, a)->a)->a, fk_node(k, fk_node(k, b)->a)->a);
}

static bool tr_is_similar(const FastKernel *k, const FastDecl *f, FExpr a, const FastDecl *h, FExpr b) {
    uint8_t ta = fk_node(k, a)->tag, tb = fk_node(k, b)->tag;
    if (ta != tb || ta == FE_PROJ || ta == FE_LET) return false;
    if (ta != FE_APP) return true;
    if (!f || f != h || f->kind == LD_REC) return false;
    uint32_t m, n;
    tr_spine(k, a, &m);
    tr_spine(k, b, &n);
    return m == n;
}

static bool tb_prepend_u8(FastTraceBuf *b, size_t mark, uint8_t op) {
    if (!fk_trace_u8(b, 0)) return false;
    memmove(b->data + mark + 1u, b->data + mark, b->len - 1u - mark);
    b->data[mark] = op;
    return true;
}

static inline bool tb_emit_r(FastTraceBuf *b, uint8_t op) {
    b->has_back = true;
    return fk_trace_u8(b, op);
}

static inline bool tb_join(FastTraceBuf *dst, const FastTraceBuf *src) {
    if (src->has_back) dst->has_back = true;
    return fk_trace_bytes(dst, src->data, src->len);
}

/* =========================================================================
 * 0. Per-Declaration Explicit Proof-DAG Memo Table (LIFO Rollback-Safe!)
 *    Stack-indexed chained hash table: slot_id == entry index.
 *    Every *_MEMO_DEF inserts post-order matching Pass 2's rc_push_slot().
 *    Speculative branches roll back in O(added) with zero tombstones.
 * ========================================================================= */

typedef enum { TM_INFER = 1, TM_WHNF = 2, TM_DEFEQ = 3 } TrMemoKind;

typedef struct {
    uint8_t  kind;
    uint8_t  has_back;
    uint32_t ctx_id;
    FExpr    k1;
    FExpr    k2;
    FExpr    res;
    uint32_t next; /* 1-based entry index in bucket chain (0 = end) */
} TrMemoEntry;

typedef struct {
    TrMemoEntry *entries;
    uint32_t    *buckets;
    uint32_t     nslots;
    uint32_t     cap;
    uint32_t     mask;
    uint32_t     ctx_id;
    uint32_t     next_ctx;
    bool         oom;
} TrMemo;

static _Thread_local TrMemo *g_tm = NULL;

static inline uint32_t tr_memo_hash(uint8_t kind, uint32_t ctx_id, FExpr k1, FExpr k2) {
    uint64_t h = ((uint64_t)kind << 56) ^ ((uint64_t)ctx_id << 32) ^ (uint64_t)k1;
    h = (h ^ (h >> 30)) * 0xbf58476d1ce4e5b9ULL;
    h ^= (uint64_t)k2 * 0x94d049bb133111ebULL;
    h ^= h >> 31;
    return (uint32_t)h;
}

static bool tr_memo_init(TrMemo *tm) {
    memset(tm, 0, sizeof(*tm));
    tm->cap = 1024u;
    tm->mask = 2047u;
    tm->entries = malloc((size_t)tm->cap * sizeof(*tm->entries));
    tm->buckets = calloc((size_t)(tm->mask + 1u), sizeof(*tm->buckets));
    if (!tm->entries || !tm->buckets) {
        free(tm->entries); free(tm->buckets);
        memset(tm, 0, sizeof(*tm));
        tm->oom = true;
        return false;
    }
    tm->ctx_id = 0;
    tm->next_ctx = 1;
    return true;
}

static void tr_memo_reset(TrMemo *tm) {
    if (!tm || !tm->buckets) return;
    while (tm->nslots > 0) {
        uint32_t sid = --tm->nslots;
        const TrMemoEntry *e = &tm->entries[sid];
        tm->buckets[tr_memo_hash(e->kind, e->ctx_id, e->k1, e->k2) & tm->mask] = e->next;
    }
    tm->ctx_id = 0;
    tm->next_ctx = 1;
}

static void tr_memo_free(TrMemo *tm) {
    free(tm->entries);
    free(tm->buckets);
    memset(tm, 0, sizeof(*tm));
}

static inline uint32_t tr_memo_mark(void) {
    return g_tm ? g_tm->nslots : 0u;
}

static inline void tr_memo_rollback(uint32_t mark) {
    TrMemo *tm = g_tm;
    if (!tm) return;
    while (tm->nslots > mark) {
        uint32_t sid = --tm->nslots;
        const TrMemoEntry *e = &tm->entries[sid];
        tm->buckets[tr_memo_hash(e->kind, e->ctx_id, e->k1, e->k2) & tm->mask] = e->next;
    }
}

static bool tr_memo_find(uint8_t kind, uint32_t ctx_id, FExpr k1, FExpr k2,
                         uint32_t *out_sid, FExpr *out_res, bool *out_back) {
    TrMemo *tm = g_tm;
    if (!tm || !tm->buckets) return false;
    uint32_t b = tm->buckets[tr_memo_hash(kind, ctx_id, k1, k2) & tm->mask];
    while (b) {
        uint32_t sid = b - 1u;
        const TrMemoEntry *e = &tm->entries[sid];
        if (e->kind == kind && e->ctx_id == ctx_id && e->k1 == k1 && e->k2 == k2) {
            *out_sid = sid;
            if (out_res) *out_res = e->res;
            if (out_back) *out_back = e->has_back != 0;
            return true;
        }
        b = e->next;
    }
    return false;
}

static bool tr_memo_put(uint8_t kind, uint32_t ctx_id, FExpr k1, FExpr k2, FExpr res, bool has_back) {
    TrMemo *tm = g_tm;
    if (!tm || tm->oom) return false;
    if (tm->nslots == tm->cap) {
        uint32_t ncap = tm->cap * 2u;
        TrMemoEntry *ne = realloc(tm->entries, (size_t)ncap * sizeof(*ne));
        if (!ne) { tm->oom = true; return false; }
        tm->entries = ne;
        tm->cap = ncap;
    }
    if ((tm->nslots + 1u) * 2u > tm->mask + 1u) {
        uint32_t nb = (tm->mask + 1u) * 2u;
        uint32_t *bk = calloc((size_t)nb, sizeof(*bk));
        if (!bk) { tm->oom = true; return false; }
        uint32_t nmask = nb - 1u;
        for (uint32_t i = 0; i < tm->nslots; ++i) {
            TrMemoEntry *e = &tm->entries[i];
            uint32_t h = tr_memo_hash(e->kind, e->ctx_id, e->k1, e->k2) & nmask;
            e->next = bk[h];
            bk[h] = i + 1u;
        }
        free(tm->buckets);
        tm->buckets = bk;
        tm->mask = nmask;
    }
    uint32_t sid = tm->nslots++;
    uint32_t h = tr_memo_hash(kind, ctx_id, k1, k2) & tm->mask;
    tm->entries[sid] = (TrMemoEntry){kind, has_back ? 1u : 0u, ctx_id, k1, k2, res, tm->buckets[h]};
    tm->buckets[h] = sid + 1u;
    return true;
}

static inline uint32_t tr_push_local(FastKernel *k, FExpr ty, FExpr val, uint32_t *saved_ctx) {
    uint32_t fv = fk_push_local(k, ty, val);
    if (fv != UINT32_MAX && g_tm) {
        *saved_ctx = g_tm->ctx_id;
        g_tm->ctx_id = g_tm->next_ctx++;
    }
    return fv;
}

static inline void tr_pop_local(FastKernel *k, uint32_t fv, uint32_t saved_ctx) {
    fk_pop_local(k, fv);
    if (g_tm) g_tm->ctx_id = saved_ctx;
}

static bool tb_emit_nat_obs(FastKernel *k, FastTraceBuf *tr, FExpr nat_e) {
    const FastExpr *nd = fk_node(k, nat_e);
    if (nd->tag == FE_CONST && nd->a == k->n_true)
        return fk_trace_u8(tr, FTR_OBSERVE) && fk_trace_u8(tr, 1);
    if (nd->tag == FE_CONST && nd->a == k->n_false)
        return fk_trace_u8(tr, FTR_OBSERVE) && fk_trace_u8(tr, 2);
    if (nd->tag != FE_NAT) return false;
    if (nd->flags & FE_F_SMALL_NAT) {
        char buf[32];
        int len = snprintf(buf, sizeof buf, "%" PRIu32, nd->a);
        return len > 0 && fk_trace_u8(tr, FTR_OBSERVE) && fk_trace_u8(tr, 0) &&
               fk_trace_uleb(tr, (uint32_t)len) && fk_trace_bytes(tr, (const uint8_t *)buf, (size_t)len);
    }
    char *dec = cetta_big_text(fk_big_ptr(k, nd->a));
    if (!dec) return false;
    size_t len = strlen(dec);
    bool ok = fk_trace_u8(tr, FTR_OBSERVE) && fk_trace_u8(tr, 0) &&
              fk_trace_uleb(tr, (uint32_t)len) && fk_trace_bytes(tr, (const uint8_t *)dec, len);
    free(dec);
    return ok;
}

static FExpr tr_infer(FastKernel *k, FExpr e, FastTraceBuf *tr);
static bool  tr_check(FastKernel *k, FExpr e, FExpr expected, FastTraceBuf *tr);
static FExpr tr_whnf(FastKernel *k, FExpr e, bool unfold_defs, FastTraceBuf *tr);
static bool  tr_def_eq(FastKernel *k, FExpr a, FExpr b, FastTraceBuf *tr);

static FExpr tr_infer_as_sort(FastKernel *k, FExpr e, FastTraceBuf *tr) {
    size_t mark = tr->len;
    uint32_t m_save = tr_memo_mark();
    FExpr ty = tr_infer(k, e, tr);
    if (!ty) { tr->len = mark; tr_memo_rollback(m_save); return 0; }
    if (fk_node(k, ty)->tag == FE_SORT) return ty;
    FastTraceBuf rbuf = {0};
    FExpr w = tr_whnf(k, ty, true, &rbuf);
    if (!w || fk_node(k, w)->tag != FE_SORT || rbuf.oom ||
        !tb_prepend_u8(tr, mark, FTT_CONV_RED) || !fk_trace_bytes(tr, rbuf.data, rbuf.len)) {
        fk_trace_free(&rbuf);
        tr->len = mark;
        tr_memo_rollback(m_save);
        return 0;
    }
    fk_trace_free(&rbuf);
    return w;
}

static FExpr tr_infer_as_prop(FastKernel *k, FExpr e, FastTraceBuf *tr) {
    size_t mark = tr->len;
    uint32_t m_save = tr_memo_mark();
    FExpr ty = tr_infer_as_sort(k, e, tr);
    if (!ty) return 0;
    if (fk_node(k, ty)->a == 0u) return ty;
    if (!fk_lvl_eq(k, fk_node(k, ty)->a, 0u)) { tr->len = mark; tr_memo_rollback(m_save); return 0; }
    if (!tb_prepend_u8(tr, mark, FTT_CONV_PROP)) { tr->len = mark; tr_memo_rollback(m_save); return 0; }
    return k->e_prop;
}

static FExpr tr_infer_whnf(FastKernel *k, FExpr e, FastTraceBuf *tr) {
    size_t mark = tr->len;
    uint32_t m_save = tr_memo_mark();
    FExpr ty = tr_infer(k, e, tr);
    if (!ty) { tr->len = mark; tr_memo_rollback(m_save); return 0; }
    uint32_t m_wh = tr_memo_mark();
    FastTraceBuf rbuf = {0};
    FExpr w = tr_whnf(k, ty, true, &rbuf);
    if (!w || rbuf.oom) { fk_trace_free(&rbuf); tr->len = mark; tr_memo_rollback(m_save); return 0; }
    if (w != ty && !fk_expr_eq(k, w, ty)) {
        if (!tb_prepend_u8(tr, mark, FTT_CONV_RED) || !fk_trace_bytes(tr, rbuf.data, rbuf.len)) {
            fk_trace_free(&rbuf); tr->len = mark; tr_memo_rollback(m_save); return 0;
        }
    } else {
        tr_memo_rollback(m_wh);
    }
    fk_trace_free(&rbuf);
    return w;
}

static bool tr_proof_eq(FastKernel *k, FExpr a, FExpr b, FastTraceBuf *tr) {
    /* Fast non-tracing oracle before allocating trace slots! */
    FExpr fta = fk_infer(k, a, NULL);
    if (!fta || fk_node(k, fta)->tag == FE_SORT) return false;
    FExpr fts = fk_whnf(k, fk_infer(k, fta, NULL), NULL);
    if (!fts || fk_node(k, fts)->tag != FE_SORT || !fk_lvl_eq(k, fk_node(k, fts)->a, 0u)) return false;
    FExpr ftb = fk_infer(k, b, NULL);
    if (!ftb || !fk_def_eq(k, fta, ftb, NULL)) return false;

    size_t mark = tr->len;
    uint32_t m_save = tr_memo_mark();
    FastTraceBuf ba = {0}, bb = {0}, beq = {0}, bpr = {0};
    /* Exact left-to-right replay emission order: ba -> bb -> beq -> bpr! */
    FExpr ta = tr_infer(k, a, &ba);
    if (!ta || fk_node(k, ta)->tag == FE_SORT) goto fail;
    FExpr tb = tr_infer(k, b, &bb);
    if (!tb) goto fail;
    if (!tr_def_eq(k, ta, tb, &beq)) goto fail;
    if (!tr_infer_as_prop(k, ta, &bpr)) goto fail;
    if (ba.oom || bb.oom || beq.oom || bpr.oom ||
        !fk_trace_u8(tr, FTO_IRREL) ||
        !fk_trace_bytes(tr, ba.data, ba.len) ||
        !fk_trace_bytes(tr, bb.data, bb.len) ||
        !fk_trace_bytes(tr, beq.data, beq.len) ||
        !fk_trace_bytes(tr, bpr.data, bpr.len)) goto fail;
    fk_trace_free(&ba); fk_trace_free(&bb); fk_trace_free(&beq); fk_trace_free(&bpr);
    return true;
fail:
    fk_trace_free(&ba); fk_trace_free(&bb); fk_trace_free(&beq); fk_trace_free(&bpr);
    tr->len = mark;
    tr_memo_rollback(m_save);
    return false;
}

/* =========================================================================
 * 1. Elementary Forward Head-Step Tracer (emits FTR_* steps without FTR_END)
 * ========================================================================= */

static FExpr tr_data_head(FastKernel *k, FExpr t, FastTraceBuf *tr) {
    uint32_t m_save = tr_memo_mark();
    FastTraceBuf r1 = {0};
    FExpr v = tr_whnf(k, t, true, &r1);
    if (!v || r1.oom) { fk_trace_free(&r1); tr_memo_rollback(m_save); return 0; }
    if (!k->version->has_byte_arrays && fk_node(k, v)->tag == FE_STR) {
        FExpr exp = fk_natural_reduce(k, v, true);
        if (!exp) { fk_trace_free(&r1); tr_memo_rollback(m_save); return 0; }
        FastTraceBuf r2 = {0};
        FExpr w = tr_whnf(k, exp, true, &r2);
        if (!w || r2.oom) { fk_trace_free(&r1); fk_trace_free(&r2); tr_memo_rollback(m_save); return 0; }
        /* r1 ends with FTR_END; strip it, emit FTR_LITERAL, append r2 (with its FTR_END)! */
        if (r1.len > 0) --r1.len;
        bool ok = fk_trace_bytes(tr, r1.data, r1.len) &&
                  fk_trace_u8(tr, FTR_LITERAL) &&
                  fk_trace_bytes(tr, r2.data, r2.len);
        fk_trace_free(&r1); fk_trace_free(&r2);
        if (!ok) tr_memo_rollback(m_save);
        return ok ? w : 0;
    }
    bool ok = fk_trace_bytes(tr, r1.data, r1.len);
    fk_trace_free(&r1);
    if (!ok) tr_memo_rollback(m_save);
    return ok ? v : 0;
}

static FExpr tr_operand_head(FastKernel *k, FExpr t, FastTraceBuf *tr) {
    uint32_t m_save = tr_memo_mark();
    FastTraceBuf r1 = {0};
    FExpr v = tr_whnf(k, t, true, &r1);
    if (!v || r1.oom) { fk_trace_free(&r1); tr_memo_rollback(m_save); return 0; }
    const FastExpr *nv = fk_node(k, v);
    if (nv->tag == FE_APP) {
        const FastExpr *nh = fk_node(k, nv->a);
        if (nh->tag == FE_CONST && nh->extra == 0 && nh->a == k->n_nat_succ) {
            FExpr obs = fk_observed_number(k, v);
            if (obs && fk_node(k, obs)->tag == FE_NAT) {
                if (r1.len > 0) --r1.len;
                bool ok = fk_trace_bytes(tr, r1.data, r1.len) &&
                          tb_emit_nat_obs(k, tr, obs) &&
                          fk_trace_u8(tr, FTR_END);
                fk_trace_free(&r1);
                if (!ok) tr_memo_rollback(m_save);
                return ok ? obs : 0;
            }
        }
    }
    bool ok = fk_trace_bytes(tr, r1.data, r1.len);
    fk_trace_free(&r1);
    if (!ok) tr_memo_rollback(m_save);
    return ok ? v : 0;
}

static FExpr tr_reveal_chain(FastKernel *k, FExpr ov, FastTraceBuf *sub_tr) {
    /* sub_tr currently ends with FTR_END; strip and extend with FTR_REVEAL + whnf */
    if (!k->version->reveals_theorems) return ov;
    while (ov) {
        FExpr body = fk_reveal_theorem_pub(k, ov);
        if (!body) break;
        uint32_t m_step = tr_memo_mark();
        FastTraceBuf eq = {0}, rw = {0};
        if (!tr_proof_eq(k, ov, body, &eq)) { fk_trace_free(&eq); tr_memo_rollback(m_step); break; }
        FExpr nxt = tr_whnf(k, body, true, &rw);
        if (!nxt || rw.oom) { fk_trace_free(&eq); fk_trace_free(&rw); tr_memo_rollback(m_step); return 0; }
        if (sub_tr->len > 0) --sub_tr->len;
        bool ok = fk_trace_u8(sub_tr, FTR_REVEAL) &&
                  fk_trace_bytes(sub_tr, eq.data, eq.len) &&
                  fk_trace_bytes(sub_tr, rw.data, rw.len);
        fk_trace_free(&eq); fk_trace_free(&rw);
        if (!ok) { tr_memo_rollback(m_step); return 0; }
        ov = nxt;
    }
    return ov;
}

static FExpr tr_reduce_recursor(FastKernel *k, FExpr call, const FastDecl *d,
                                const FLevel *us_in, uint32_t uc,
                                const FExpr *args, uint32_t arity, FastTraceBuf *tr) {
    bool is_quot = (d->kind == LD_QUOT);
    if (!is_quot && !fk_rec_computes(k, d)) return 0;
    uint32_t m_rec = tr_memo_mark();
    FLevel uloc[16], *us = uc <= 16 ? uloc : malloc((size_t)uc * sizeof(FLevel));
    if (uc > 16 && !us) { fk_fail(k, LEAN_RESOURCE, "tr rec levels"); return 0; }
    if (uc) memcpy(us, us_in, (size_t)uc * sizeof(FLevel));
    FExpr res = 0;
    FExpr major = args[arity - 1u];
    bool proof_given = !is_quot && !k->version->evaluates_proof_major &&
                       fk_eliminates_proof_pub(k, d, us, uc);

    FastTraceBuf mbuf = {0};
    FExpr mv = 0;
    const FastDecl *md = tr_root_decl(k, major);
    if (md && md->kind == LD_CTOR) {
        mv = major;
        fk_trace_u8(&mbuf, FTR_END);
    } else if (!proof_given) {
        if (!mv && !k->status) {
            /* Fast cached non-tracing oracle: skip tr_data_head when major won't reduce iota/quot! */
            FExpr m_chk = fk_whnf(k, major, NULL);
            if (m_chk && !k->version->has_byte_arrays && fk_node(k, m_chk)->tag == FE_STR) {
                FExpr exp = fk_natural_reduce(k, m_chk, true);
                m_chk = exp ? fk_whnf(k, exp, NULL) : 0;
            }
            bool will_hit = false;
            if (m_chk) {
                if (is_quot) {
                    uint32_t qc; FExpr qh = tr_spine(k, m_chk, &qc);
                    will_hit = (qc == 3 && fk_node(k, qh)->tag == FE_CONST && fk_node(k, qh)->a == k->n_quot[1]) ||
                               k->version->reveals_theorems;
                } else {
                    will_hit = fk_try_iota_step_pub(k, d, us, uc, args, arity, m_chk) != 0;
                }
            }
            if (will_hit) mv = tr_data_head(k, major, &mbuf);
        }
    }
    if (mv) {
        if (is_quot) {
            uint32_t qc; FExpr qh = tr_spine(k, mv, &qc);
            if (qc == 3 && fk_node(k, qh)->tag == FE_CONST && fk_node(k, qh)->a == k->n_quot[1]) {
                if (fk_trace_u8(tr, FTR_QUOT) && fk_trace_bytes(tr, mbuf.data, mbuf.len))
                    res = fk_mk_app(k, args[3], fk_node(k, mv)->b, 1);
                goto done;
            }
        } else {
            FExpr r = fk_try_iota_step_pub(k, d, us, uc, args, arity, mv);
            if (r) {
                if (fk_trace_u8(tr, FTR_IOTA) && fk_trace_bytes(tr, mbuf.data, mbuf.len)) res = r;
                goto done;
            }
        }
    }
    if (is_quot) {
        if (k->version->reveals_theorems && mv) {
            FExpr rv = tr_reveal_chain(k, mv, &mbuf);
            if (rv) {
                uint32_t qc; FExpr qh = tr_spine(k, rv, &qc);
                if (qc == 3 && fk_node(k, qh)->tag == FE_CONST && fk_node(k, qh)->a == k->n_quot[1]) {
                    if (fk_trace_u8(tr, FTR_QUOT) && fk_trace_bytes(tr, mbuf.data, mbuf.len))
                        res = fk_mk_app(k, args[3], fk_node(k, rv)->b, 1);
                }
            }
        }
        goto done;
    }
    /* Discard unused mbuf & its memo slots before Singleton K / Record eta / Indexed proof! */
    tr_memo_rollback(m_rec);
    mbuf.len = 0;
    mv = 0;
    /* Singleton K */
    if (d->singleton && d->rule_count == 1 && d->rules[0].fields == 0) {
        const FastDecl *ctor = fk_find_decl(k, d->rules[0].constructor);
        if (ctor && uc >= ctor->params_count) {
            FExpr c = fk_mk_const(k, ctor->name, us + (uc - ctor->params_count), ctor->params_count, 1);
            c = fk_apply_spine(k, c, args, d->num_params, 1);
            FastTraceBuf eq = {0};
            if (tr_proof_eq(k, major, c, &eq)) {
                FExpr r = fk_try_iota_step_pub(k, d, us, uc, args, arity, c);
                if (r && fk_trace_u8(tr, FTR_K_IOTA) && fk_trace_u8(tr, 0) &&
                    fk_trace_bytes(tr, eq.data, eq.len))
                    res = r;
            }
            fk_trace_free(&eq);
            if (res) goto done;
            tr_memo_rollback(m_rec);
        }
    }
    /* Record eta elimination */
    if (fk_record_elimination_pub(k, d, us, uc)) {
        FastTraceBuf tbuf = {0};
        FExpr mty = tr_infer_whnf(k, major, &tbuf);
        FExpr eta = mty ? fk_struct_eta_pub(k, major, mty) : 0;
        if (eta) {
            FExpr r = fk_try_iota_step_pub(k, d, us, uc, args, arity, eta);
            if (r && fk_trace_u8(tr, FTR_IOTA) && fk_trace_u8(tr, FTR_STRUCT) &&
                fk_trace_bytes(tr, tbuf.data, tbuf.len) && fk_trace_u8(tr, FTR_END))
                res = r;
        }
        fk_trace_free(&tbuf);
        if (res) goto done;
        tr_memo_rollback(m_rec);
    }
    /* Indexed proof elimination */
    if (d->indices && d->rule_count == 1 && d->rules[0].fields && d->rules[0].fields <= d->indices &&
        fk_eliminates_proof_pub(k, d, us, uc)) {
        const FastDecl *ctor = fk_find_decl(k, d->rules[0].constructor);
        if (ctor && ctor->kind == LD_CTOR && ctor->family == d->family && ctor->fields == d->rules[0].fields) {
            FastTraceBuf tbuf = {0};
            FExpr mty = tr_infer_whnf(k, major, &tbuf);
            if (mty) {
                FExpr image = ctor->type;
                while (fk_node(k, image)->tag == FE_PI) image = fk_node(k, image)->b;
                uint32_t tn, im;
                FExpr th = tr_spine(k, mty, &tn), tg = tr_spine(k, image, &im);
                if (fk_node(k, th)->tag == FE_CONST && fk_node(k, th)->a == d->family &&
                    fk_node(k, tg)->tag == FE_CONST && fk_node(k, tg)->a == d->family &&
                    tn == im && tn >= d->indices && tn - d->indices == ctor->num_params &&
                    fk_node(k, th)->extra == ctor->params_count) {
                    uint32_t cnt = ctor->num_params + ctor->fields;
                    FExpr lxs[16] = {0}, *xs = cnt <= 16 ? lxs : calloc(cnt, sizeof(FExpr));
                    if (xs) {
                        FExpr cur_ty = mty, cur_im = image;
                        for (uint32_t j = 0; j < d->indices; ++j) {
                            FExpr idx_e = fk_node(k, cur_im)->b;
                            if (fk_node(k, idx_e)->tag == FE_BVAR && fk_node(k, idx_e)->a < ctor->fields)
                                xs[cnt - 1u - fk_node(k, idx_e)->a] = fk_node(k, cur_ty)->b;
                            cur_ty = fk_node(k, cur_ty)->a;
                            cur_im = fk_node(k, cur_im)->a;
                        }
                        tr_collect_args(k, cur_ty, xs, ctor->num_params);
                        bool full = true;
                        for (uint32_t j = ctor->num_params; j < cnt; ++j) if (!xs[j]) full = false;
                        if (full) {
                            FLevel cib; uint32_t cuc = 0;
                            const FLevel *cus = fk_const_levels(k, fk_node(k, th), &cib, &cuc);
                            FExpr cand = fk_apply_spine(k, fk_mk_const(k, ctor->name, cus, cuc, 1), xs, cnt, 1);
                            FastTraceBuf eq = {0};
                            if (cand && tr_proof_eq(k, major, cand, &eq)) {
                                FExpr r = fk_try_iota_step_pub(k, d, us, uc, args, arity, cand);
                                if (r && fk_trace_u8(tr, FTR_K_IOTA) && fk_trace_u8(tr, 1) &&
                                    fk_trace_bytes(tr, tbuf.data, tbuf.len) &&
                                    fk_trace_bytes(tr, eq.data, eq.len))
                                    res = r;
                            }
                            fk_trace_free(&eq);
                        }
                        if (xs != lxs) free(xs);
                    }
                }
            }
            fk_trace_free(&tbuf);
            if (res) goto done;
            tr_memo_rollback(m_rec);
        }
    }
    /* Historical theorem reveal */
    if (k->version->reveals_theorems) {
        if (!mv) { mbuf.len = 0; mv = tr_whnf(k, major, true, &mbuf); }
        if (mv && proof_given) {
            FExpr r = fk_try_iota_step_pub(k, d, us, uc, args, arity, mv);
            if (r && fk_trace_u8(tr, FTR_IOTA) && fk_trace_bytes(tr, mbuf.data, mbuf.len)) {
                res = r; goto done;
            }
        }
        if (mv) {
            FExpr rv = tr_reveal_chain(k, mv, &mbuf);
            if (rv) {
                FExpr r = fk_try_iota_step_pub(k, d, us, uc, args, arity, rv);
                if (r && fk_trace_u8(tr, FTR_IOTA) && fk_trace_bytes(tr, mbuf.data, mbuf.len))
                    res = r;
            }
        }
    }
done:
    (void)call;
    if (!res) tr_memo_rollback(m_rec);
    fk_trace_free(&mbuf);
    if (us != uloc) free(us);
    return res;
}

static FExpr tr_head_step(FastKernel *k, FExpr e, bool unfold_defs, FastTraceBuf *tr) {
    if (!e || !fk_tick(k)) return 0;
    FastExpr nd = *fk_node(k, e);
    switch ((FExprTag)nd.tag) {
    case FE_FVAR: {
        uint32_t fv = nd.a;
        if (fv < k->next_fvar && k->lctx[fv].val) {
            return fk_trace_u8(tr, FTR_LOOKUP) ? k->lctx[fv].val : 0;
        }
        return 0;
    }
    case FE_LET: {
        FExpr out = fk_inst1(k, nd.extra, nd.b);
        return (out && fk_trace_u8(tr, FTR_ZETA)) ? out : 0;
    }
    case FE_CONST: {
        if (!unfold_defs) return 0;
        const FastDecl *d = fk_find_decl(k, nd.a);
        if (!d || d->kind != LD_DEF) return 0;
        FLevel ibuf; uint32_t uc = 0;
        const FLevel *us = fk_const_levels(k, &nd, &ibuf, &uc);
        if (uc != d->params_count) return 0;
        if (d->hidden) k->hidden = true;
        FExpr out = fk_unfold_def_app_pub(k, d, us, uc, NULL, 0);
        return (out && !fk_expr_eq(k, out, e) && fk_trace_u8(tr, FTR_DELTA)) ? out : 0;
    }
    case FE_PROJ: {
        FName sname = nd.a; uint32_t fidx = nd.b; FExpr obj = nd.extra;
        const FastDecl *fam = fk_find_decl(k, sname);
        if (!fam || fam->kind != LD_FAMILY || !(fam->features & LEAN_PROJECTIONS)) return 0;
        uint32_t m_proj = tr_memo_mark();
        FastTraceBuf obuf = {0};
        FExpr ov = tr_data_head(k, obj, &obuf);
        if (!ov || obuf.oom) { fk_trace_free(&obuf); tr_memo_rollback(m_proj); return 0; }
        ov = tr_reveal_chain(k, ov, &obuf);
        if (!ov) { fk_trace_free(&obuf); tr_memo_rollback(m_proj); return 0; }
        if (k->version->has_byte_arrays && (fk_node(k, ov)->tag == FE_STR || fk_node(k, ov)->tag == FE_BYTES)) {
            if (fidx == 0) {
                if (fk_node(k, ov)->tag == FE_STR && sname == k->n_string) {
                    FExpr fr, to;
                    FastTraceBuf ebuf = {0};
                    uint32_t m_enc = tr_memo_mark();
                    uint32_t sc = g_tm ? g_tm->ctx_id : 0u;
                    if (g_tm) g_tm->ctx_id = 0u;
                    bool eok = fk_encoding_check(k, ov, &fr, &to) && tr_def_eq(k, fr, to, &ebuf);
                    if (g_tm) g_tm->ctx_id = sc;
                    if (eok) {
                        FExpr pay = fk_literal_payload(k, ov);
                        bool ok = pay && fk_trace_u8(tr, FTR_FIELD) && fk_trace_u8(tr, 1) &&
                                  fk_trace_bytes(tr, obuf.data, obuf.len) &&
                                  fk_trace_bytes(tr, ebuf.data, ebuf.len);
                        fk_trace_free(&ebuf); fk_trace_free(&obuf);
                        if (!ok) tr_memo_rollback(m_proj);
                        return ok ? pay : 0;
                    }
                    fk_trace_free(&ebuf);
                    tr_memo_rollback(m_enc);
                } else if (fk_node(k, ov)->tag == FE_BYTES && sname == k->n_byte_array) {
                    FExpr pay = fk_literal_payload(k, ov);
                    bool ok = pay && fk_trace_u8(tr, FTR_FIELD) && fk_trace_u8(tr, 0) &&
                              fk_trace_bytes(tr, obuf.data, obuf.len);
                    fk_trace_free(&obuf);
                    if (!ok) tr_memo_rollback(m_proj);
                    return ok ? pay : 0;
                }
            }
            if (!fk_expr_eq(k, ov, obj)) {
                bool ok = fk_trace_u8(tr, FTR_PROJ_STEP) && fk_trace_bytes(tr, obuf.data, obuf.len);
                fk_trace_free(&obuf);
                if (!ok) tr_memo_rollback(m_proj);
                return ok ? fk_mk_proj(k, sname, fidx, ov, 1) : 0;
            }
            fk_trace_free(&obuf);
            tr_memo_rollback(m_proj);
            return 0;
        }
        uint8_t otg = fk_node(k, ov)->tag;
        FExpr cf = (otg == FE_NAT || otg == FE_STR || otg == FE_BYTES) ? fk_natural_reduce(k, ov, true) : ov;
        if (cf) {
            uint32_t cn; FExpr ch = tr_spine(k, cf, &cn);
            if (fk_node(k, ch)->tag == FE_CONST) {
                const FastDecl *ctor = fk_find_decl(k, fk_node(k, ch)->a);
                if (ctor && ctor->kind == LD_CTOR && ctor->family == sname &&
                    fk_node(k, ch)->extra == ctor->params_count && fidx < ctor->fields &&
                    cn == ctor->num_params + ctor->fields) {
                    FExpr fld = tr_arg_r(k, cf, ctor->fields - fidx - 1u);
                    bool ok = fk_trace_u8(tr, FTR_FIELD) && fk_trace_u8(tr, 0) &&
                              fk_trace_bytes(tr, obuf.data, obuf.len);
                    fk_trace_free(&obuf);
                    if (!ok) tr_memo_rollback(m_proj);
                    return ok ? fld : 0;
                }
            }
        }
        if (!fk_expr_eq(k, ov, obj)) {
            bool ok = fk_trace_u8(tr, FTR_PROJ_STEP) && fk_trace_bytes(tr, obuf.data, obuf.len);
            fk_trace_free(&obuf);
            if (!ok) tr_memo_rollback(m_proj);
            return ok ? fk_mk_proj(k, sname, fidx, ov, 1) : 0;
        }
        fk_trace_free(&obuf);
        tr_memo_rollback(m_proj);
        return 0;
    }
    case FE_APP: {
        uint32_t n;
        FExpr h = tr_spine(k, e, &n);
        FastExpr nh = *fk_node(k, h);
        if (nh.tag == FE_LAM) {
            FExpr local[32] = {0}, *args = n <= 32 ? local : malloc((size_t)n * sizeof(FExpr));
            if (!args) { fk_fail(k, LEAN_RESOURCE, "tr beta"); return 0; }
            tr_collect_args(k, e, args, n);
            FExpr out = fk_open_lambda_prefix_pub(k, h, args, n);
            if (args != local) free(args);
            return (out && fk_trace_u8(tr, FTR_BETA)) ? out : 0;
        }
        if (nh.tag == FE_CONST) {
            const FastDecl *d = fk_find_decl(k, nh.a);
            if (!d) return 0;
            if (d->hidden) k->hidden = true;
            uint32_t earity = tr_elim_arity(d);
            if (earity && n >= earity) {
                FExpr local[32] = {0}, *args = n <= 32 ? local : malloc((size_t)n * sizeof(FExpr));
                if (!args) { fk_fail(k, LEAN_RESOURCE, "tr rec"); return 0; }
                tr_collect_args(k, e, args, n);
                FLevel ibuf; uint32_t uc = 0;
                const FLevel *us = fk_const_levels(k, &nh, &ibuf, &uc);
                uint32_t pending = n - earity;
                FExpr sat = e;
                for (uint32_t j = 0; j < pending; ++j) sat = fk_node(k, sat)->a;
                FastTraceBuf rbuf = {0};
                FExpr r = tr_reduce_recursor(k, sat, d, us, uc, args, earity, &rbuf);
                FExpr out = 0;
                if (r && !rbuf.oom) {
                    if (pending) {
                        if (fk_trace_u8(tr, FTR_HEAD_APP) && fk_trace_uleb(tr, pending) &&
                            fk_trace_bytes(tr, rbuf.data, rbuf.len) && fk_trace_u8(tr, FTR_END))
                            out = fk_apply_spine(k, r, args + earity, pending, 1);
                    } else {
                        if (fk_trace_bytes(tr, rbuf.data, rbuf.len)) out = r;
                    }
                }
                fk_trace_free(&rbuf);
                if (args != local) free(args);
                return out;
            }
            if (!unfold_defs) return 0;
            if (d->name == k->n_nat_succ && d->kind == LD_CTOR && n == 1) {
                const FastExpr *na0 = fk_node(k, nd.b);
                if (na0->tag == FE_NAT || (na0->tag == FE_CONST && na0->extra == 0 && na0->a == k->n_nat_zero)) {
                    FExpr nr = fk_natural_reduce(k, e, false);
                    return (nr && fk_trace_u8(tr, FTR_COMPUTE) && fk_trace_u8(tr, 1) && fk_trace_u8(tr, FTR_END)) ? nr : 0;
                }
                return 0;
            }
            if (d->kind != LD_DEF) return 0;
            if (d->arithmetic == BEQ && n == 2) {
                FExpr yv = fk_whnf(k, nd.b, NULL);
                if (!yv || fk_node(k, yv)->tag == FE_FVAR) return 0;
            }
            FExpr local[32] = {0}, *args = n <= 32 ? local : malloc((size_t)n * sizeof(FExpr));
            if (!args) { fk_fail(k, LEAN_RESOURCE, "tr app"); return 0; }
            tr_collect_args(k, e, args, n);
            if (fk_natural_operation(k, d, n)) {
                /* Fast cached non-tracing oracle: check BOTH operands before tracing! */
                uint32_t m_nat = tr_memo_mark();
                FExpr y_chk = (n == 2) ? fk_whnf(k, args[1], NULL) : 0;
                if (n == 2 && y_chk && fk_node(k, y_chk)->tag == FE_APP &&
                    fk_node(k, fk_node(k, y_chk)->a)->tag == FE_CONST &&
                    fk_node(k, fk_node(k, y_chk)->a)->a == k->n_nat_succ) {
                    FExpr obs = fk_observed_number(k, y_chk);
                    if (obs) y_chk = obs;
                }
                if (n == 1 || (y_chk && ((fk_node(k, y_chk)->tag == FE_NAT && !fk_is_zero_numeral(k, y_chk)) ||
                    (fk_is_zero_numeral(k, y_chk) && (d->name == k->n_byte_get || lean_right_unit_zero(d->arithmetic)))))) {
                    FExpr x_chk = fk_whnf(k, args[0], NULL);
                    if (x_chk && fk_node(k, x_chk)->tag == FE_APP &&
                        fk_node(k, fk_node(k, x_chk)->a)->tag == FE_CONST &&
                        fk_node(k, fk_node(k, x_chk)->a)->a == k->n_nat_succ) {
                        FExpr obs = fk_observed_number(k, x_chk);
                        if (obs) x_chk = obs;
                    }
                    FExpr call_chk = x_chk ? ((n == 2) ? fk_mk_app(k, fk_mk_app(k, h, x_chk, 1), y_chk, 1)
                                                       : fk_mk_app(k, h, x_chk, 1)) : 0;
                    if (call_chk && fk_natural_reduce(k, call_chk, false)) {
                        FastTraceBuf xbuf = {0}, ybuf = {0};
                        FExpr x = tr_operand_head(k, args[0], &xbuf);
                        FExpr y = (x && n == 2) ? tr_operand_head(k, args[1], &ybuf) : 0;
                        if (x && (n == 1 || y)) {
                            FExpr call = (n == 2) ? fk_mk_app(k, fk_mk_app(k, h, x, 1), y, 1) : fk_mk_app(k, h, x, 1);
                            FExpr nr = fk_natural_reduce(k, call, false);
                            if (nr) {
                                bool ok = fk_trace_u8(tr, FTR_COMPUTE) && fk_trace_u8(tr, (uint8_t)n) &&
                                          fk_trace_bytes(tr, xbuf.data, xbuf.len) &&
                                          (n == 1 || fk_trace_bytes(tr, ybuf.data, ybuf.len));
                                fk_trace_free(&xbuf); fk_trace_free(&ybuf);
                                if (args != local) free(args);
                                if (!ok) tr_memo_rollback(m_nat);
                                return ok ? nr : 0;
                            }
                        }
                        fk_trace_free(&xbuf); fk_trace_free(&ybuf);
                        tr_memo_rollback(m_nat);
                    }
                }
                if (d->arithmetic == ADD && n == 2 && y_chk) {
                    uint8_t ytg_c = fk_node(k, y_chk)->tag;
                    FExpr yf_c = (ytg_c == FE_NAT || ytg_c == FE_STR || ytg_c == FE_BYTES) ? fk_natural_reduce(k, y_chk, true) : y_chk;
                    bool off_ok = yf_c && (fk_is_zero_numeral(k, yf_c) ||
                                           (fk_node(k, yf_c)->tag == FE_APP &&
                                            fk_node(k, fk_node(k, yf_c)->a)->tag == FE_CONST &&
                                            fk_node(k, fk_node(k, yf_c)->a)->a == k->n_nat_succ));
                    if (off_ok) {
                        FastTraceBuf ybuf = {0};
                        FExpr y = tr_operand_head(k, args[1], &ybuf);
                        if (y) {
                            uint8_t ytg = fk_node(k, y)->tag;
                            FExpr yf = (ytg == FE_NAT || ytg == FE_STR || ytg == FE_BYTES) ? fk_natural_reduce(k, y, true) : y;
                            if (yf && fk_is_zero_numeral(k, yf)) {
                                bool ok = fk_trace_u8(tr, FTR_OFFSET) && fk_trace_bytes(tr, ybuf.data, ybuf.len);
                                FExpr out = args[0];
                                fk_trace_free(&ybuf);
                                if (args != local) free(args);
                                if (!ok) tr_memo_rollback(m_nat);
                                return ok ? out : 0;
                            }
                            if (yf && fk_node(k, yf)->tag == FE_APP &&
                                fk_node(k, fk_node(k, yf)->a)->tag == FE_CONST &&
                                fk_node(k, fk_node(k, yf)->a)->a == k->n_nat_succ) {
                                bool ok = fk_trace_u8(tr, FTR_OFFSET) && fk_trace_bytes(tr, ybuf.data, ybuf.len);
                                FExpr out = fk_mk_app(k, fk_mk_const(k, k->n_nat_succ, NULL, 0, 1),
                                                      fk_mk_app(k, fk_mk_app(k, h, args[0], 1), fk_node(k, yf)->b, 1), 1);
                                fk_trace_free(&ybuf);
                                if (args != local) free(args);
                                if (!ok) tr_memo_rollback(m_nat);
                                return ok ? out : 0;
                            }
                        }
                        fk_trace_free(&ybuf);
                        tr_memo_rollback(m_nat);
                    }
                }
            }
            FLevel ibuf; uint32_t uc = 0;
            const FLevel *us = fk_const_levels(k, &nh, &ibuf, &uc);
            FExpr out = fk_unfold_def_app_pub(k, d, us, uc, args, n);
            if (args != local) free(args);
            return (out && !fk_expr_eq(k, out, e) && fk_trace_u8(tr, FTR_DELTA)) ? out : 0;
        }
        /* Non-const, non-lam head (FE_LET, FE_FVAR with let-val, FE_PROJ): FTR_HEAD_APP */
        FastTraceBuf hbuf = {0};
        FExpr hv = tr_head_step(k, h, unfold_defs, &hbuf);
        if (!hv || hv == h || hbuf.oom) { fk_trace_free(&hbuf); return 0; }
        FExpr local[32] = {0}, *args = n <= 32 ? local : malloc((size_t)n * sizeof(FExpr));
        if (!args) { fk_trace_free(&hbuf); fk_fail(k, LEAN_RESOURCE, "tr under app"); return 0; }
        tr_collect_args(k, e, args, n);
        bool ok = fk_trace_u8(tr, FTR_HEAD_APP) && fk_trace_uleb(tr, n) &&
                  fk_trace_bytes(tr, hbuf.data, hbuf.len) && fk_trace_u8(tr, FTR_END);
        fk_trace_free(&hbuf);
        FExpr out = ok ? fk_apply_spine(k, hv, args, n, 1) : 0;
        if (args != local) free(args);
        return out;
    }
    default:
        return 0;
    }
}

static FExpr tr_whnf(FastKernel *k, FExpr e, bool unfold_defs, FastTraceBuf *tr) {
    if (!e || !fk_tick(k)) return 0;
    if (unfold_defs && !k->expanding) {
        /* Instant O(1) exit when e is already in WHNF (zero wasted speculative tracing!) */
        FExpr fw = fk_whnf(k, e, NULL);
        if (fw && fk_expr_eq(k, fw, e)) return fk_trace_u8(tr, FTR_END) ? e : 0;
    }
    if (unfold_defs && !k->expanding && g_tm) {
        uint32_t sid; FExpr cached;
        bool is_cl = fk_is_closed(k, e);
        uint32_t ckey = is_cl ? 0u : g_tm->ctx_id;
        if (tr_memo_find(TM_WHNF, ckey, e, 0, &sid, &cached, NULL)) {
            return (fk_trace_u8(tr, FTR_MEMO_REF) && fk_trace_uleb(tr, sid) &&
                    fk_trace_u8(tr, FTR_END)) ? cached : 0;
        }
        size_t mark = tr->len;
        uint32_t m_save = tr_memo_mark();
        uint32_t sc = g_tm->ctx_id;
        if (is_cl) g_tm->ctx_id = 0u;
        FExpr cur = e;
        bool moved = false;
        while (!k->status) {
            size_t sm = tr->len;
            uint32_t ms = tr_memo_mark();
            FExpr nxt = tr_head_step(k, cur, true, tr);
            if (!nxt || fk_expr_eq(k, nxt, cur)) {
                tr->len = sm;
                tr_memo_rollback(ms);
                break;
            }
            cur = nxt;
            moved = true;
        }
        g_tm->ctx_id = sc;
        if (k->status) { tr->len = mark; tr_memo_rollback(m_save); return 0; }
        if (moved) {
            if (!tb_prepend_u8(tr, mark, is_cl ? FTR_MEMO_DEF_CLOSED : FTR_MEMO_DEF) ||
                !fk_trace_u8(tr, FTR_END) || !fk_trace_u8(tr, FTR_END) ||
                !tr_memo_put(TM_WHNF, ckey, e, 0, cur, false)) {
                tr->len = mark; tr_memo_rollback(m_save); return 0;
            }
            return cur;
        }
        if (!fk_trace_u8(tr, FTR_END)) { tr->len = mark; tr_memo_rollback(m_save); return 0; }
        return cur;
    }
    FExpr cur = e;
    while (!k->status) {
        size_t mark = tr->len;
        uint32_t ms = tr_memo_mark();
        FExpr nxt = tr_head_step(k, cur, unfold_defs, tr);
        if (!nxt || fk_expr_eq(k, nxt, cur)) {
            tr->len = mark;
            tr_memo_rollback(ms);
            break;
        }
        cur = nxt;
    }
    if (k->status || !fk_trace_u8(tr, FTR_END)) return 0;
    return cur;
}

/* =========================================================================
 * 2. Elementary Conversion Tracer (FTO_*)
 * ========================================================================= */

static bool tr_def_eq_structural(FastKernel *k, FExpr a, FExpr b, FastTraceBuf *tr) {
    if (fk_expr_eq(k, a, b)) return fk_trace_u8(tr, FTO_REFL);
    size_t mark = tr->len;
    bool saved_back = tr->has_back;
    uint32_t m_save = tr_memo_mark();
    FastExpr na = *fk_node(k, a), nb = *fk_node(k, b);
    if (na.tag != nb.tag) return false;
    switch ((FExprTag)na.tag) {
    case FE_SORT:
        return fk_lvl_eq(k, na.a, nb.a) && fk_trace_u8(tr, FTO_SORT);
    case FE_CONST: {
        if (na.a != nb.a || na.extra != nb.extra) return false;
        if (na.extra == 0u) return fk_trace_u8(tr, FTO_REFL);
        bool eq = (na.extra == 1u ? fk_lvl_eq(k, na.b, nb.b)
                                  : fk_lvls_eq(k, fk_fl_ptr(k, na.b), fk_fl_ptr(k, nb.b), na.extra));
        return eq && fk_trace_u8(tr, FTO_CONST);
    }
    case FE_FVAR: case FE_BVAR:
        return na.a == nb.a && fk_trace_u8(tr, FTO_REFL);
    case FE_NAT: case FE_STR: case FE_BYTES:
        return fk_expr_eq(k, a, b) && fk_trace_u8(tr, FTO_REFL);
    case FE_LAM: case FE_PI: {
        if (!fk_trace_u8(tr, na.tag == FE_PI ? FTO_PI : FTO_LAM)) goto fail;
        if (!tr_def_eq(k, na.a, nb.a, tr)) goto fail;
        uint32_t sc = 0;
        uint32_t fv = tr_push_local(k, na.a, 0, &sc);
        if (fv == UINT32_MAX) goto fail;
        FExpr fve = fk_mk_fvar(k, fv);
        bool ok = tr_def_eq(k, fk_inst1(k, na.b, fve), fk_inst1(k, nb.b, fve), tr);
        tr_pop_local(k, fv, sc);
        if (!ok) goto fail;
        return true;
    }
    case FE_PROJ:
        if (na.a != nb.a || na.b != nb.b) return false;
        if (!fk_trace_u8(tr, FTO_PROJ) || !tr_def_eq(k, na.extra, nb.extra, tr)) goto fail;
        return true;
    case FE_LET: {
        FExpr la = fk_inst1(k, na.extra, na.b);
        FExpr rb = fk_inst1(k, nb.extra, nb.b);
        if (!la || !rb ||
            !fk_trace_u8(tr, FTO_L_REDUCE) || !fk_trace_u8(tr, FTR_ZETA) || !fk_trace_u8(tr, FTR_END) ||
            !tb_emit_r(tr, FTO_R_REDUCE) || !fk_trace_u8(tr, FTR_ZETA) || !fk_trace_u8(tr, FTR_END) ||
            !tr_def_eq(k, la, rb, tr)) goto fail;
        return true;
    }
    case FE_APP: {
        uint32_t ma, mb;
        FExpr ha = tr_spine(k, a, &ma), hb = tr_spine(k, b, &mb);
        if (ma == mb && ma > 1 && ma <= 256 &&
            (fk_expr_eq(k, ha, hb) || (fk_node(k, ha)->tag == FE_CONST && fk_node(k, hb)->tag == FE_CONST &&
                                       fk_node(k, ha)->a == fk_node(k, hb)->a))) {
            FExpr la[256], lb[256];
            tr_collect_args(k, a, la, ma);
            tr_collect_args(k, b, lb, mb);
            if (!fk_trace_u8(tr, FTO_APP_N) || !fk_trace_uleb(tr, ma) ||
                !tr_def_eq_structural(k, ha, hb, tr)) goto fail;
            for (uint32_t i = 0; i < ma; ++i) {
                if (!tr_def_eq(k, la[i], lb[i], tr)) goto fail;
            }
            return true;
        }
        if (!fk_trace_u8(tr, FTO_APP) || !tr_def_eq(k, na.a, nb.a, tr) || !tr_def_eq(k, na.b, nb.b, tr))
            goto fail;
        return true;
    }
    default:
        return false;
    }
fail:
    tr->len = mark;
    tr->has_back = saved_back;
    tr_memo_rollback(m_save);
    return false;
}

static bool tr_is_expanding(FastKernel *k, FExpr a, FExpr b) {
    for (const FastExpansion *e = k->expanding; e; e = e->parent) {
        if ((fk_expr_eq(k, a, e->a) && fk_expr_eq(k, b, e->b)) ||
            (fk_expr_eq(k, a, e->b) && fk_expr_eq(k, b, e->a))) return true;
    }
    return false;
}

static bool tr_try_selection(FastKernel *k, FExpr a, FExpr b, FastTraceBuf *tr) {
    uint32_t ma, mb;
    FExpr u = tr_spine(k, a, &ma), v = tr_spine(k, b, &mb);
    FastExpr nu = *fk_node(k, u), nv = *fk_node(k, v);
    if (ma != mb || ma > 256 || nu.tag != FE_PROJ || nv.tag != FE_PROJ ||
        nu.a != nv.a || nu.b != nv.b) return false;
    size_t mark = tr->len;
    bool saved_back = tr->has_back;
    uint32_t m_sel = tr_memo_mark();
    FExpr x = nu.extra, y = nv.extra;
    FastTraceBuf lred = {0}, rred = {0};
    bool ok = false;
    while (fk_tick(k)) {
        const FastDecl *f = tr_root_decl(k, x), *h = tr_root_decl(k, y);
        FastTraceBuf core = {0};
        bool matched = false;
        if (fk_expr_eq(k, x, y) || (f && f->kind == LD_DEF && fk_node(k, x)->tag == FE_APP && tr_is_similar(k, f, x, h, y))) {
            matched = tr_def_eq_structural(k, x, y, &core);
        } else if (!f && !h) {
            matched = tr_try_selection(k, x, y, &core);
        }
        if (matched && !core.oom && !lred.oom && !rred.oom) {
            FastTraceBuf obj_eq = {0};
            bool b_ok = true;
            if (lred.len) b_ok = b_ok && fk_trace_u8(&obj_eq, FTO_L_REDUCE) &&
                                 fk_trace_bytes(&obj_eq, lred.data, lred.len) && fk_trace_u8(&obj_eq, FTR_END);
            if (rred.len) b_ok = b_ok && tb_emit_r(&obj_eq, FTO_R_REDUCE) &&
                                 fk_trace_bytes(&obj_eq, rred.data, rred.len) && fk_trace_u8(&obj_eq, FTR_END);
            b_ok = b_ok && tb_join(&obj_eq, &core);
            if (b_ok) {
                if (ma == 0) {
                    if (u == v && fexpr_is_exp(u)) ok = fk_trace_u8(tr, FTO_REFL);
                    else ok = fk_trace_u8(tr, FTO_PROJ) && tb_join(tr, &obj_eq);
                } else {
                    FExpr la[256], lb[256];
                    tr_collect_args(k, a, la, ma);
                    tr_collect_args(k, b, lb, mb);
                    ok = fk_trace_u8(tr, FTO_APP_N) && fk_trace_uleb(tr, ma);
                    if (ok) {
                        if (u == v && fexpr_is_exp(u)) ok = fk_trace_u8(tr, FTO_REFL);
                        else ok = fk_trace_u8(tr, FTO_PROJ) && tb_join(tr, &obj_eq);
                    }
                    for (uint32_t i = 0; ok && i < ma; ++i)
                        ok = tr_def_eq(k, la[i], lb[i], tr);
                }
            }
            fk_trace_free(&obj_eq);
            fk_trace_free(&core);
            break;
        }
        fk_trace_free(&core);
        FExpr a_step = 0, b_step = 0;
        if (fk_node(k, x)->tag == FE_FVAR || fk_node(k, x)->tag == FE_LET)
            a_step = tr_head_step(k, x, false, &lred);
        if (fk_node(k, y)->tag == FE_FVAR || fk_node(k, y)->tag == FE_LET)
            b_step = tr_head_step(k, y, false, &rred);
        if (!a_step && !b_step) {
            bool df = (f && f->kind == LD_DEF), dh = (h && h->kind == LD_DEF);
            if (df && (!dh || f->height >= h->height)) {
                a_step = fk_unfold_once(k, x);
                if (a_step && !fk_expr_eq(k, a_step, x)) {
                    if (!fk_trace_u8(&lred, FTR_DELTA)) { a_step = 0; break; }
                } else a_step = 0;
            }
            if (dh && (!df || h->height >= f->height)) {
                b_step = fk_unfold_once(k, y);
                if (b_step && !fk_expr_eq(k, b_step, y)) {
                    if (!fk_trace_u8(&rred, FTR_DELTA)) { b_step = 0; break; }
                } else b_step = 0;
            }
        }
        if (!a_step && !b_step) break;
        if (a_step) x = a_step;
        if (b_step) y = b_step;
    }
    fk_trace_free(&lred);
    fk_trace_free(&rred);
    if (!ok) { tr->len = mark; tr->has_back = saved_back; tr_memo_rollback(m_sel); }
    return ok;
}

static FExpr tr_try_offset(FastKernel *k, FExpr a, FExpr b, FastTraceBuf *ybuf) {
    if (!fk_is_addition(k, a) || tr_same_offset(k, a, b)) return 0;
    if (!fk_expr_eq(k, fk_node(k, fk_node(k, a)->a)->b, b) &&
        !(fk_is_addition(k, b) && !fk_expr_eq(k, fk_node(k, a)->a, fk_node(k, b)->a))) {
        const FastDecl *h = tr_root_decl(k, b);
        if (!h || h->name != k->n_nat_succ) return 0;
    }
    uint32_t m_off = tr_memo_mark();
    FExpr y = tr_whnf(k, fk_node(k, a)->b, true, ybuf);
    if (!y || ybuf->oom) { tr_memo_rollback(m_off); return 0; }
    uint8_t ytg = fk_node(k, y)->tag;
    FExpr yf = (ytg == FE_NAT || ytg == FE_STR || ytg == FE_BYTES) ? fk_natural_reduce(k, y, true) : y;
    if (!yf) { tr_memo_rollback(m_off); return 0; }
    if (fk_is_zero_numeral(k, yf)) return fk_node(k, fk_node(k, a)->a)->b;
    if (fk_node(k, yf)->tag == FE_APP && fk_node(k, fk_node(k, yf)->a)->tag == FE_CONST &&
        fk_node(k, fk_node(k, yf)->a)->a == k->n_nat_succ)
        return fk_mk_app(k, fk_mk_const(k, k->n_nat_succ, NULL, 0, 1),
                         fk_mk_app(k, fk_node(k, a)->a, fk_node(k, yf)->b, 1), 1);
    tr_memo_rollback(m_off);
    return 0;
}

static bool tr_def_eq(FastKernel *k, FExpr a, FExpr b, FastTraceBuf *tr) {
    if (!a || !b || !fk_tick(k)) return false;
    if (fk_expr_eq(k, a, b)) return fk_trace_u8(tr, FTO_REFL);
    if (k->expanding && tr_is_expanding(k, a, b)) return false;

    /* Quick negative oracle via FastKernel (zero search waste on dead branches!) */
    if (!fk_def_eq(k, a, b, NULL)) return false;

    FExpr orig_a = a, orig_b = b;
    bool use_memo = (!k->expanding && g_tm != NULL);
    bool is_cl = use_memo && fk_is_closed(k, orig_a) && fk_is_closed(k, orig_b);
    uint32_t ckey = is_cl ? 0u : (g_tm ? g_tm->ctx_id : 0u);
    if (use_memo) {
        uint32_t sid; bool hback = false;
        if (tr_memo_find(TM_DEFEQ, ckey, orig_a, orig_b, &sid, NULL, &hback)) {
            if (hback) tr->has_back = true;
            return fk_trace_u8(tr, FTO_MEMO_REF) && fk_trace_uleb(tr, sid);
        }
    }

    uint32_t m_deq = tr_memo_mark();
    uint32_t saved_ctx = g_tm ? g_tm->ctx_id : 0u;
    if (use_memo && is_cl) g_tm->ctx_id = 0u;

    FastTraceBuf local = {0};
    bool initial = true;
    bool unasked = true;
    bool ok = false;

    while (fk_tick(k)) {
        if (fk_expr_eq(k, a, b)) {
            ok = tr_def_eq_structural(k, a, b, &local);
            break;
        }
        uint8_t ta = fk_node(k, a)->tag, tb = fk_node(k, b)->tag;
        if (ta == tb) {
            if (ta == FE_SORT && fk_lvl_eq(k, fk_node(k, a)->a, fk_node(k, b)->a)) {
                ok = fk_trace_u8(&local, FTO_SORT); break;
            }
            if (ta == FE_PI) {
                ok = tr_def_eq_structural(k, a, b, &local); break;
            }
            if (ta == FE_CONST) {
                FastExpr va = *fk_node(k, a), vb = *fk_node(k, b);
                if (va.a == vb.a && va.extra == vb.extra) {
                    FLevel ia, ib; uint32_t ca = 0, cb = 0;
                    const FLevel *ua = fk_const_levels(k, &va, &ia, &ca);
                    const FLevel *ub = fk_const_levels(k, &vb, &ib, &cb);
                    if (ca == 0u || (ca == 1u ? fk_lvl_eq(k, ua[0], ub[0])
                                              : fk_lvls_eq(k, ua, ub, ca))) {
                        ok = fk_trace_u8(&local, FTO_CONST); break;
                    }
                }
            }
        }
        uint32_t ma = 0, mb = 0;
        FExpr ha = (ta == FE_APP) ? tr_spine(k, a, &ma) : a;
        FExpr hb_raw = (tb == FE_APP) ? tr_spine(k, b, &mb) : b;
        uint8_t hta = fk_node(k, ha)->tag, htb = fk_node(k, hb_raw)->tag;
        const FastDecl *fa = (hta == FE_CONST) ? fk_find_decl(k, fk_node(k, ha)->a) : NULL;
        const FastDecl *hb = (htb == FE_CONST) ? fk_find_decl(k, fk_node(k, hb_raw)->a) : NULL;
        bool sim = (ta == tb && ta != FE_PROJ && ta != FE_LET) &&
                   (ta != FE_APP || (fa && fa == hb && fa->kind != LD_REC && ma == mb));

        /* 0. Reduce untyped beta/zeta redexes immediately */
        bool red_a = (ta == FE_LET) || (ta == FE_APP && (hta == FE_LAM || hta == FE_LET));
        bool red_b = (tb == FE_LET) || (tb == FE_APP && (htb == FE_LAM || htb == FE_LET));
        if ((red_a || red_b) && !sim) {
            FastTraceBuf sa_tr = {0}, sb_tr = {0};
            FExpr sa = red_a ? tr_head_step(k, a, false, &sa_tr) : 0;
            FExpr sb = red_b ? tr_head_step(k, b, false, &sb_tr) : 0;
            if (sa || sb) {
                bool step_ok = true;
                if (sa) {
                    step_ok = step_ok && fk_trace_u8(&local, FTO_L_REDUCE) &&
                              fk_trace_bytes(&local, sa_tr.data, sa_tr.len) && fk_trace_u8(&local, FTR_END);
                    a = sa;
                }
                if (sb) {
                    step_ok = step_ok && tb_emit_r(&local, FTO_R_REDUCE) &&
                              fk_trace_bytes(&local, sb_tr.data, sb_tr.len) && fk_trace_u8(&local, FTR_END);
                    b = sb;
                }
                fk_trace_free(&sa_tr); fk_trace_free(&sb_tr);
                if (!step_ok) break;
                initial = false; continue;
            }
            fk_trace_free(&sa_tr); fk_trace_free(&sb_tr);
        }

        /* 1. Common 1-step delta + selects_case */
        if (fa && hb && fa->kind == LD_DEF && hb->kind == LD_DEF) {
            FExpr la = fk_unfold_once(k, a);
            if (la && fk_expr_eq(k, la, b)) {
                ok = fk_trace_u8(&local, FTO_L_REDUCE) && fk_trace_u8(&local, FTR_DELTA) &&
                     fk_trace_u8(&local, FTR_END) && tr_def_eq_structural(k, la, b, &local);
                break;
            }
            FExpr rb = fk_unfold_once(k, b);
            if (rb && fk_expr_eq(k, rb, a)) {
                ok = tb_emit_r(&local, FTO_R_REDUCE) && fk_trace_u8(&local, FTR_DELTA) &&
                     fk_trace_u8(&local, FTR_END) && tr_def_eq_structural(k, a, rb, &local);
                break;
            }
            if (la && rb && fk_expr_eq(k, la, rb)) {
                ok = fk_trace_u8(&local, FTO_L_REDUCE) && fk_trace_u8(&local, FTR_DELTA) &&
                     fk_trace_u8(&local, FTR_END) &&
                     tb_emit_r(&local, FTO_R_REDUCE) && fk_trace_u8(&local, FTR_DELTA) &&
                     fk_trace_u8(&local, FTR_END) && tr_def_eq_structural(k, la, rb, &local);
                break;
            }
            if (sim && fa == hb && la && rb && tr_selects_case(k, la, rb)) sim = false;
        }

        /* 2. Ground call-by-need observation */
        if (initial) {
            if (ta == FE_APP && (tb == FE_NAT || (tb == FE_CONST && hb && hb->family == k->n_bool)) &&
                !fk_power_nonzero(k, a, b) && fk_observe(k, a, b)) {
                ok = fk_trace_u8(&local, FTO_COMPUTE); break;
            }
            if (tb == FE_APP && (ta == FE_NAT || (ta == FE_CONST && fa && fa->family == k->n_bool)) &&
                !fk_power_nonzero(k, b, a) && fk_observe(k, b, a)) {
                ok = tb_emit_r(&local, FTO_SYMM) && fk_trace_u8(&local, FTO_COMPUTE); break;
            }
        }

        /* 3. Proof irrelevance (exact untyped_redex guard!) */
        if (unasked && !red_a && !red_b) {
            unasked = false;
            if (sim && tr_def_eq_structural(k, a, b, &local)) { ok = true; break; }
            if (tr_proof_eq(k, a, b, &local)) { ok = true; break; }
        }

        /* 4. Same receiver (projections + applied projections) & visible field of constructor */
        if (hta == FE_PROJ && htb == FE_PROJ && ma == mb &&
            fk_node(k, ha)->a == fk_node(k, hb_raw)->a &&
            fk_node(k, ha)->b == fk_node(k, hb_raw)->b &&
            tr_try_selection(k, a, b, &local)) {
            ok = true; break;
        }
        if (ta == FE_PROJ) {
            FExpr obj = fk_node(k, a)->extra;
            while (fk_node(k, obj)->tag == FE_PROJ) obj = fk_node(k, obj)->extra;
            const FastDecl *cd = tr_root_decl(k, obj);
            if (cd && cd->kind == LD_CTOR) {
                uint32_t m_vf = tr_memo_mark();
                FastTraceBuf sb = {0};
                FExpr val = tr_head_step(k, a, false, &sb);
                if (val && !fk_expr_eq(k, val, a) && !sb.oom && fk_def_eq(k, val, b, NULL)) {
                    bool step_ok = fk_trace_u8(&local, FTO_L_REDUCE) &&
                                   fk_trace_bytes(&local, sb.data, sb.len) && fk_trace_u8(&local, FTR_END);
                    fk_trace_free(&sb);
                    if (!step_ok) break;
                    a = val; initial = false; continue;
                }
                fk_trace_free(&sb);
                tr_memo_rollback(m_vf);
            }
        }
        if (tb == FE_PROJ) {
            FExpr obj = fk_node(k, b)->extra;
            while (fk_node(k, obj)->tag == FE_PROJ) obj = fk_node(k, obj)->extra;
            const FastDecl *cd = tr_root_decl(k, obj);
            if (cd && cd->kind == LD_CTOR) {
                uint32_t m_vf = tr_memo_mark();
                FastTraceBuf sb = {0};
                FExpr val = tr_head_step(k, b, false, &sb);
                if (val && !fk_expr_eq(k, val, b) && !sb.oom && fk_def_eq(k, a, val, NULL)) {
                    bool step_ok = tb_emit_r(&local, FTO_R_REDUCE) &&
                                   fk_trace_bytes(&local, sb.data, sb.len) && fk_trace_u8(&local, FTR_END);
                    fk_trace_free(&sb);
                    if (!step_ok) break;
                    b = val; initial = false; continue;
                }
                fk_trace_free(&sb);
                tr_memo_rollback(m_vf);
            }
        }

        /* 5. Similar-head structural congruence */
        if (sim && tr_def_eq_structural(k, a, b, &local)) { ok = true; break; }

        /* 6. Nat.add offset peeling */
        {
            FastTraceBuf ya_buf = {0}, yb_buf = {0};
            FExpr oa = (fa && fa->arithmetic == ADD) ? tr_try_offset(k, a, b, &ya_buf) : 0;
            FExpr ob = (hb && hb->arithmetic == ADD) ? tr_try_offset(k, b, a, &yb_buf) : 0;
            if (oa || ob) {
                bool step_ok = true;
                if (oa) {
                    step_ok = step_ok && fk_trace_u8(&local, FTO_L_REDUCE) && fk_trace_u8(&local, FTR_OFFSET) &&
                              fk_trace_bytes(&local, ya_buf.data, ya_buf.len) && fk_trace_u8(&local, FTR_END);
                    a = oa;
                }
                if (ob) {
                    step_ok = step_ok && tb_emit_r(&local, FTO_R_REDUCE) && fk_trace_u8(&local, FTR_OFFSET) &&
                              fk_trace_bytes(&local, yb_buf.data, yb_buf.len) && fk_trace_u8(&local, FTR_END);
                    b = ob;
                }
                fk_trace_free(&ya_buf); fk_trace_free(&yb_buf);
                if (!step_ok) break;
                initial = false; continue;
            }
            fk_trace_free(&ya_buf); fk_trace_free(&yb_buf);
        }

        /* 7. String/Bytes literal unpacking */
        if ((ta == FE_STR || ta == FE_BYTES) && tb != ta) {
            FExpr exp = fk_natural_reduce(k, a, true);
            if (exp && fk_def_eq(k, exp, b, NULL)) {
                if (!fk_trace_u8(&local, FTO_L_REDUCE) || !fk_trace_u8(&local, FTR_LITERAL) ||
                    !fk_trace_u8(&local, FTR_END)) break;
                a = exp; initial = false; continue;
            }
        }
        if ((tb == FE_STR || tb == FE_BYTES) && ta != tb) {
            FExpr exp = fk_natural_reduce(k, b, true);
            if (exp && fk_def_eq(k, a, exp, NULL)) {
                if (!tb_emit_r(&local, FTO_R_REDUCE) || !fk_trace_u8(&local, FTR_LITERAL) ||
                    !fk_trace_u8(&local, FTR_END)) break;
                b = exp; initial = false; continue;
            }
        }

        /* 8. Non-delta head step on either side */
        FastTraceBuf sa_tr = {0}, sb_tr = {0};
        FExpr sa = tr_head_step(k, a, false, &sa_tr);
        FExpr sb = tr_head_step(k, b, false, &sb_tr);
        if (sa || sb) {
            bool step_ok = true;
            if (sa) {
                step_ok = step_ok && fk_trace_u8(&local, FTO_L_REDUCE) &&
                          fk_trace_bytes(&local, sa_tr.data, sa_tr.len) && fk_trace_u8(&local, FTR_END);
                a = sa;
            }
            if (sb) {
                step_ok = step_ok && tb_emit_r(&local, FTO_R_REDUCE) &&
                          fk_trace_bytes(&local, sb_tr.data, sb_tr.len) && fk_trace_u8(&local, FTR_END);
                b = sb;
            }
            fk_trace_free(&sa_tr); fk_trace_free(&sb_tr);
            if (!step_ok) break;
            initial = false; continue;
        }
        fk_trace_free(&sa_tr); fk_trace_free(&sb_tr);

        /* 9. Delta / arithmetic head step (exact argument_of + height order!) */
        bool def_a = (fa && fa->kind == LD_DEF), def_b = (hb && hb->kind == LD_DEF);
        bool ua = false, ub = false;
        if (def_a && def_b) {
            if (fa->height > hb->height && !fa->arithmetic) {
                if (tb == FE_APP && tr_argument_of(k, a, b)) ub = true; else ua = true;
            } else if (hb->height > fa->height && !hb->arithmetic) {
                if (ta == FE_APP && tr_argument_of(k, b, a)) ua = true; else ub = true;
            } else if (ta == FE_APP && tr_argument_of(k, b, a)) {
                ua = true;
            } else if (tb == FE_APP && tr_argument_of(k, a, b)) {
                ub = true;
            } else if (!!fa->arithmetic != !!hb->arithmetic) {
                ua = !fa->arithmetic; ub = !hb->arithmetic;
            } else {
                ua = (fa->height >= hb->height); ub = (hb->height >= fa->height);
            }
        } else { ua = def_a; ub = def_b; }
        FastTraceBuf pa_tr = {0}, pb_tr = {0};
        FExpr pa = ua ? tr_head_step(k, a, true, &pa_tr) : 0;
        FExpr pb = ub ? tr_head_step(k, b, true, &pb_tr) : 0;
        if (pa || pb) {
            bool step_ok = true;
            if (pa) {
                step_ok = step_ok && fk_trace_u8(&local, FTO_L_REDUCE) &&
                          fk_trace_bytes(&local, pa_tr.data, pa_tr.len) && fk_trace_u8(&local, FTR_END);
                a = pa;
            }
            if (pb) {
                step_ok = step_ok && tb_emit_r(&local, FTO_R_REDUCE) &&
                          fk_trace_bytes(&local, pb_tr.data, pb_tr.len) && fk_trace_u8(&local, FTR_END);
                b = pb;
            }
            fk_trace_free(&pa_tr); fk_trace_free(&pb_tr);
            if (!step_ok) break;
            initial = false; continue;
        }
        fk_trace_free(&pa_tr); fk_trace_free(&pb_tr);

        /* 10. Dissimilar structural fallback */
        if (!sim && tr_def_eq_structural(k, a, b, &local)) { ok = true; break; }

        /* 11. One-sided function & structure eta */
        if (ta != FE_LAM && (tb == FE_LAM || (hb && hb->kind == LD_CTOR))) {
            uint32_t m_e1 = tr_memo_mark();
            FastTraceBuf tbuf = {0}, sbuf = {0};
            FExpr tya = tr_infer_whnf(k, a, &tbuf);
            FExpr ea = 0;
            uint8_t eop = 0;
            if (tb == FE_LAM && tya && fk_node(k, tya)->tag == FE_PI) {
                ea = fk_mk_lam(k, fk_node(k, tya)->a, fk_mk_app(k, a, fk_mk_bvar(k, 0, 1), 1), 1);
                eop = FTR_ETA;
            } else if (tb != FE_LAM && tya) {
                ea = fk_struct_eta_pub(k, a, tya);
                eop = FTR_STRUCT;
            }
            if (ea && tr_def_eq_structural(k, ea, b, &sbuf)) {
                ok = fk_trace_u8(&local, FTO_L_REDUCE) && fk_trace_u8(&local, eop) &&
                     fk_trace_bytes(&local, tbuf.data, tbuf.len) && fk_trace_u8(&local, FTR_END) &&
                     tb_join(&local, &sbuf);
                fk_trace_free(&tbuf); fk_trace_free(&sbuf);
                break;
            }
            fk_trace_free(&tbuf); fk_trace_free(&sbuf);
            tr_memo_rollback(m_e1);
        }
        if (tb != FE_LAM && (ta == FE_LAM || (fa && fa->kind == LD_CTOR))) {
            uint32_t m_e1 = tr_memo_mark();
            FastTraceBuf tbuf = {0}, sbuf = {0};
            FExpr tyb = tr_infer_whnf(k, b, &tbuf);
            FExpr eb = 0;
            uint8_t eop = 0;
            if (ta == FE_LAM && tyb && fk_node(k, tyb)->tag == FE_PI) {
                eb = fk_mk_lam(k, fk_node(k, tyb)->a, fk_mk_app(k, b, fk_mk_bvar(k, 0, 1), 1), 1);
                eop = FTR_ETA;
            } else if (ta != FE_LAM && tyb) {
                eb = fk_struct_eta_pub(k, b, tyb);
                eop = FTR_STRUCT;
            }
            if (eb && tr_def_eq_structural(k, a, eb, &sbuf)) {
                ok = fk_trace_u8(&local, FTO_R_REDUCE) && fk_trace_u8(&local, eop) &&
                     fk_trace_bytes(&local, tbuf.data, tbuf.len) && fk_trace_u8(&local, FTR_END) &&
                     tb_join(&local, &sbuf);
                fk_trace_free(&tbuf); fk_trace_free(&sbuf);
                break;
            }
            fk_trace_free(&tbuf); fk_trace_free(&sbuf);
            tr_memo_rollback(m_e1);
        }

        /* 12. Two-sided eta / unit-like eta */
        if (ta != FE_PI && ta != FE_SORT && tb != FE_PI && tb != FE_SORT) {
            uint32_t m_eta = tr_memo_mark();
            FastTraceBuf ta_buf = {0}, tb_buf = {0}, sbuf = {0};
            FExpr tya = tr_infer_whnf(k, a, &ta_buf);
            if (tya) {
                if (k->version->extended_eta && tr_single_valued(k, tya) &&
                    !(ta == FE_FVAR && tb == FE_FVAR &&
                      fk_expr_eq(k, k->lctx[fk_node(k, a)->a].type, tya) &&
                      fk_expr_eq(k, k->lctx[fk_node(k, b)->a].type, tya))) {
                    uint32_t m_u = tr_memo_mark();
                    FastTraceBuf cb = {0}, sb2 = {0};
                    /* Exact emission order: ta_buf -> cb -> sb2! */
                    if (tr_check(k, b, tya, &cb)) {
                        uint32_t sc1 = 0, sc2 = 0;
                        uint32_t fv1 = tr_push_local(k, tya, 0, &sc1);
                        uint32_t fv2 = (fv1 != UINT32_MAX) ? tr_push_local(k, tya, 0, &sc2) : UINT32_MAX;
                        bool uok = (fv1 != UINT32_MAX && fv2 != UINT32_MAX) &&
                                   tr_def_eq(k, fk_mk_fvar(k, fv1), fk_mk_fvar(k, fv2), &sb2);
                        if (fv2 != UINT32_MAX) tr_pop_local(k, fv2, sc2);
                        if (fv1 != UINT32_MAX) tr_pop_local(k, fv1, sc1);
                        if (uok) {
                            ok = fk_trace_u8(&local, FTO_UNIQUE) &&
                                 fk_trace_bytes(&local, ta_buf.data, ta_buf.len) &&
                                 fk_trace_bytes(&local, cb.data, cb.len) &&
                                 fk_trace_bytes(&local, sb2.data, sb2.len);
                            fk_trace_free(&cb); fk_trace_free(&sb2);
                            fk_trace_free(&ta_buf); fk_trace_free(&tb_buf); fk_trace_free(&sbuf);
                            break;
                        }
                    }
                    fk_trace_free(&cb); fk_trace_free(&sb2);
                    tr_memo_rollback(m_u);
                }
                FExpr tyb = tr_infer_whnf(k, b, &tb_buf);
                if (tyb) {
                    bool is_pi = (fk_node(k, tya)->tag == FE_PI && fk_node(k, tyb)->tag == FE_PI);
                    FExpr ea = is_pi ? fk_mk_lam(k, fk_node(k, tya)->a, fk_mk_app(k, a, fk_mk_bvar(k, 0, 1), 1), 1)
                                     : fk_struct_eta_pub(k, a, tya);
                    FExpr eb = is_pi ? fk_mk_lam(k, fk_node(k, tyb)->a, fk_mk_app(k, b, fk_mk_bvar(k, 0, 1), 1), 1)
                                     : fk_struct_eta_pub(k, b, tyb);
                    uint8_t eop = is_pi ? FTR_ETA : FTR_STRUCT;
                    if (ea && eb) {
                        FastExpansion exp = {a, b, k->expanding};
                        k->expanding = &exp;
                        bool pok = tr_def_eq_structural(k, ea, eb, &sbuf);
                        k->expanding = exp.parent;
                        if (pok) {
                            ok = fk_trace_u8(&local, FTO_L_REDUCE) && fk_trace_u8(&local, eop) &&
                                 fk_trace_bytes(&local, ta_buf.data, ta_buf.len) && fk_trace_u8(&local, FTR_END) &&
                                 fk_trace_u8(&local, FTO_R_REDUCE) && fk_trace_u8(&local, eop) &&
                                 fk_trace_bytes(&local, tb_buf.data, tb_buf.len) && fk_trace_u8(&local, FTR_END) &&
                                 tb_join(&local, &sbuf);
                            fk_trace_free(&ta_buf); fk_trace_free(&tb_buf); fk_trace_free(&sbuf);
                            break;
                        }
                    }
                }
            }
            fk_trace_free(&ta_buf); fk_trace_free(&tb_buf); fk_trace_free(&sbuf);
            tr_memo_rollback(m_eta);
        }

        /* 13. Nat literal unpacking against Nat.zero/Nat.succ */
        if (ta == FE_NAT && hb && hb->kind == LD_CTOR && hb->family == k->n_nat) {
            FExpr exp = fk_natural_reduce(k, a, true);
            if (exp) {
                if (!fk_trace_u8(&local, FTO_L_REDUCE) || !fk_trace_u8(&local, FTR_LITERAL) ||
                    !fk_trace_u8(&local, FTR_END)) break;
                ok = tr_def_eq_structural(k, exp, b, &local);
                break;
            }
        }
        if (tb == FE_NAT && fa && fa->kind == LD_CTOR && fa->family == k->n_nat) {
            FExpr exp = fk_natural_reduce(k, b, true);
            if (exp) {
                if (!tb_emit_r(&local, FTO_R_REDUCE) || !fk_trace_u8(&local, FTR_LITERAL) ||
                    !fk_trace_u8(&local, FTR_END)) break;
                ok = tr_def_eq_structural(k, a, exp, &local);
                break;
            }
        }
        break;
    }

    if (use_memo && is_cl) g_tm->ctx_id = saved_ctx;
    if (ok && !local.oom) {
        if (use_memo && local.len > 3u) {
            ok = fk_trace_u8(tr, is_cl ? FTO_MEMO_DEF_CLOSED : FTO_MEMO_DEF) &&
                 tb_join(tr, &local) &&
                 tr_memo_put(TM_DEFEQ, ckey, orig_a, orig_b, 0, local.has_back);
        } else {
            ok = tb_join(tr, &local);
        }
    }
    if (!ok) tr_memo_rollback(m_deq);
    fk_trace_free(&local);
    return ok;
}

/* =========================================================================
 * 3. Elementary Typing Tracer (FTT_* / FTC_*)
 * ========================================================================= */

static FExpr tr_infer(FastKernel *k, FExpr e, FastTraceBuf *tr) {
    if (!e || !fk_tick(k)) return 0;
    FastExpr nd = *fk_node(k, e);
    size_t mark = tr->len;

    switch ((FExprTag)nd.tag) {
    case FE_FVAR: {
        uint32_t fv = nd.a;
        if (fv >= k->next_fvar || !k->lctx[fv].active) return 0;
        return fk_trace_u8(tr, FTT_VAR) ? k->lctx[fv].type : 0;
    }
    case FE_SORT:
        return fk_trace_u8(tr, FTT_SORT) ? fk_mk_sort(k, fk_lvl_succ(k, nd.a), 1) : 0;
    case FE_CONST: {
        const FastDecl *d = tr_ref_decl(k, nd.a);
        FLevel ibuf; uint32_t uc = 0;
        const FLevel *us = fk_const_levels(k, &nd, &ibuf, &uc);
        if (!d || uc != d->params_count) return 0;
        if (!fk_trace_u8(tr, FTT_CONST)) return 0;
        return uc ? fk_inst_levels(k, d->type, &k->fn_pool[d->params_off], us, uc) : d->type;
    }
    case FE_NAT: case FE_STR: case FE_BYTES: {
        FExpr lt = fk_literal_type(k, e);
        return (lt && fk_trace_u8(tr, FTT_LIT)) ? lt : 0;
    }
    default:
        break;
    }

    /* Compound expression (FE_APP / FE_LAM / FE_PI / FE_LET / FE_PROJ): explicit proof-DAG memo!
     * Raw level substitution under emit_trace guarantees exact 1-to-1 bijection with stock TcTerms. */
    bool use_memo = (g_tm != NULL);
    bool is_cl = use_memo && fk_is_closed(k, e);
    uint32_t ckey = is_cl ? 0u : (g_tm ? g_tm->ctx_id : 0u);
    if (use_memo) {
        uint32_t sid; FExpr cached;
        if (tr_memo_find(TM_INFER, ckey, e, 0, &sid, &cached, NULL)) {
            return (fk_trace_u8(tr, FTT_MEMO_REF) && fk_trace_uleb(tr, sid)) ? cached : 0;
        }
    }
    uint32_t m_inf = tr_memo_mark();
    uint32_t saved_ctx = g_tm ? g_tm->ctx_id : 0u;
    if (use_memo) {
        if (!fk_trace_u8(tr, is_cl ? FTT_MEMO_DEF_CLOSED : FTT_MEMO_DEF)) { tr->len = mark; return 0; }
        if (is_cl) g_tm->ctx_id = 0u;
    }
    FExpr res = 0;

    switch ((FExprTag)nd.tag) {
    case FE_APP: {
        uint32_t n;
        FExpr h = tr_spine(k, e, &n);
        FExpr local[32] = {0}, *args = n <= 32 ? local : malloc((size_t)n * sizeof(FExpr));
        if (!args) { fk_fail(k, LEAN_RESOURCE, "tr infer app"); break; }
        tr_collect_args(k, e, args, n);
        FastTraceBuf sub = {0};
        FExpr fty = tr_infer(k, h, &sub);
        uint32_t pos = 0;
        while (fty && pos < n) {
            if (fk_node(k, fty)->tag != FE_PI) {
                FastTraceBuf rbuf = {0};
                FExpr w = tr_whnf(k, fty, true, &rbuf);
                if (!w || fk_node(k, w)->tag != FE_PI || rbuf.oom ||
                    !tb_prepend_u8(&sub, 0, FTT_CONV_RED) || !fk_trace_bytes(&sub, rbuf.data, rbuf.len)) {
                    fk_trace_free(&rbuf); fty = 0; break;
                }
                fk_trace_free(&rbuf);
                fty = w;
            }
            uint32_t chunk = 0;
            FExpr cur_pi = fty;
            while (pos + chunk < n && chunk < TR_MAX_SPINE && fk_node(k, cur_pi)->tag == FE_PI) {
                cur_pi = fk_node(k, cur_pi)->b;
                ++chunk;
            }
            FastTraceBuf next = {0};
            if (!fk_trace_u8(&next, FTT_APP) || !fk_trace_uleb(&next, chunk) ||
                !fk_trace_bytes(&next, sub.data, sub.len)) {
                fk_trace_free(&next); fty = 0; break;
            }
            cur_pi = fty;
            for (uint32_t j = 0; j < chunk; ++j) {
                FExpr dom = fk_node(k, cur_pi)->a;
                if (j > 0) dom = fk_inst_rev(k, dom, args + pos, j);
                if (!dom || !tr_check(k, args[pos + j], dom, &next)) { fty = 0; break; }
                cur_pi = fk_node(k, cur_pi)->b;
            }
            fk_trace_free(&sub);
            sub = next;
            if (!fty || sub.oom) { fty = 0; break; }
            fty = fk_inst_rev(k, cur_pi, args + pos, chunk);
            pos += chunk;
        }
        bool ok = fty && !sub.oom && fk_trace_bytes(tr, sub.data, sub.len);
        fk_trace_free(&sub);
        if (args != local) free(args);
        if (ok) res = fty;
        break;
    }
    case FE_LAM: {
        if (!fk_trace_u8(tr, FTT_LAM) || !tr_infer_as_sort(k, nd.a, tr)) break;
        uint32_t sc = 0;
        uint32_t fv = tr_push_local(k, nd.a, 0, &sc);
        if (fv == UINT32_MAX) break;
        FExpr body = fk_inst1(k, nd.b, fk_mk_fvar(k, fv));
        FExpr bty = tr_infer(k, body, tr);
        tr_pop_local(k, fv, sc);
        if (bty) res = fk_mk_pi(k, nd.a, fk_abstract(k, bty, &fv, 1), 1);
        break;
    }
    case FE_PI: {
        if (!fk_trace_u8(tr, FTT_PI)) break;
        FExpr dty = tr_infer_as_sort(k, nd.a, tr);
        if (!dty) break;
        FLevel u = fk_node(k, dty)->a;
        uint32_t sc = 0;
        uint32_t fv = tr_push_local(k, nd.a, 0, &sc);
        if (fv == UINT32_MAX) break;
        FExpr body = fk_inst1(k, nd.b, fk_mk_fvar(k, fv));
        FExpr bty = tr_infer_as_sort(k, body, tr);
        tr_pop_local(k, fv, sc);
        if (bty) res = fk_mk_sort(k, fk_lvl_product(k, u, fk_node(k, bty)->a), 1);
        break;
    }
    case FE_LET: {
        if (!fk_trace_u8(tr, FTT_LET) || !tr_infer_as_sort(k, nd.a, tr) ||
            !tr_check(k, nd.b, nd.a, tr)) break;
        uint32_t sc = 0;
        uint32_t fv = tr_push_local(k, nd.a, nd.b, &sc);
        if (fv == UINT32_MAX) break;
        FExpr body = fk_inst1(k, nd.extra, fk_mk_fvar(k, fv));
        FExpr bty = tr_infer(k, body, tr);
        tr_pop_local(k, fv, sc);
        if (bty) res = fk_subst_fvars_pub(k, bty, &fv, &nd.b, 1u);
        break;
    }
    case FE_PROJ: {
        FastTraceBuf pbuf = {0}, qbuf = {0}, rbuf = {0}, tbuf = {0};
        FExpr obj_ty = tr_infer_whnf(k, nd.extra, &pbuf);
        if (!obj_ty) goto proj_fail;
        FExpr sort_ty = tr_infer_as_sort(k, obj_ty, &qbuf);
        if (!sort_ty) goto proj_fail;
        bool proof = fk_gives_proofs_only_pub(k, fk_node(k, sort_ty)->a);
        uint32_t dep = UINT32_MAX;
        FExpr fty = fk_field_type_pub(k, nd.extra, obj_ty, nd.a, nd.b, proof ? &dep : NULL);
        if (!fty) goto proj_fail;
        uint8_t flags = 0;
        if (proof) {
            flags |= 1u;
            if (!fk_trace_u8(&rbuf, FTC_EXACT) || !tr_infer_as_prop(k, fty, &rbuf)) goto proj_fail;
            if (dep != UINT32_MAX) {
                flags |= 2u;
                if (!tr_infer(k, fk_mk_proj(k, nd.a, dep, nd.extra, 1), &tbuf)) goto proj_fail;
            }
        }
        if (pbuf.oom || qbuf.oom || rbuf.oom || tbuf.oom ||
            !fk_trace_u8(tr, FTT_PROJ) || !fk_trace_u8(tr, flags) ||
            !fk_trace_bytes(tr, pbuf.data, pbuf.len) ||
            !fk_trace_bytes(tr, qbuf.data, qbuf.len) ||
            !fk_trace_bytes(tr, rbuf.data, rbuf.len) ||
            !fk_trace_bytes(tr, tbuf.data, tbuf.len)) goto proj_fail;
        res = fty;
    proj_fail:
        fk_trace_free(&pbuf); fk_trace_free(&qbuf); fk_trace_free(&rbuf); fk_trace_free(&tbuf);
        break;
    }
    default:
        break;
    }

    if (use_memo && is_cl) g_tm->ctx_id = saved_ctx;
    if (res && use_memo) {
        if (!tr_memo_put(TM_INFER, ckey, e, 0, res, false)) res = 0;
    }
    if (!res) {
        tr->len = mark;
        tr_memo_rollback(m_inf);
    }
    return res;
}

static bool tr_check(FastKernel *k, FExpr e, FExpr expected, FastTraceBuf *tr) {
    if (!e || !expected || !fk_tick(k)) return false;
    size_t mark = tr->len;
    uint32_t m_chk = tr_memo_mark();
    FastTraceBuf tbuf = {0};
    FExpr ty = tr_infer(k, e, &tbuf);
    if (!ty || tbuf.oom) { fk_trace_free(&tbuf); tr_memo_rollback(m_chk); return false; }
    if (fk_expr_eq(k, ty, expected)) {
        bool ok = fk_trace_u8(tr, FTC_EXACT) && fk_trace_bytes(tr, tbuf.data, tbuf.len);
        fk_trace_free(&tbuf);
        if (!ok) { tr->len = mark; tr_memo_rollback(m_chk); }
        return ok;
    }
    FastTraceBuf cbuf = {0};
    bool eq_ok = tr_def_eq(k, ty, expected, &cbuf);
    if (!eq_ok || cbuf.oom) {
        fk_trace_free(&tbuf); fk_trace_free(&cbuf);
        tr_memo_rollback(m_chk);
        return false;
    }
    if (!cbuf.has_back) {
        bool ok = fk_trace_u8(tr, FTC_CONV) && fk_trace_u8(tr, 0) &&
                  fk_trace_bytes(tr, tbuf.data, tbuf.len) &&
                  fk_trace_bytes(tr, cbuf.data, cbuf.len);
        fk_trace_free(&tbuf); fk_trace_free(&cbuf);
        if (!ok) { tr->len = mark; tr_memo_rollback(m_chk); }
        return ok;
    }
    FastTraceBuf fbuf = {0};
    bool ok = tr_infer_as_sort(k, expected, &fbuf) && !fbuf.oom &&
              fk_trace_u8(tr, FTC_CONV) && fk_trace_u8(tr, 1) &&
              fk_trace_bytes(tr, tbuf.data, tbuf.len) &&
              fk_trace_bytes(tr, cbuf.data, cbuf.len) &&
              fk_trace_bytes(tr, fbuf.data, fbuf.len);
    fk_trace_free(&tbuf); fk_trace_free(&cbuf); fk_trace_free(&fbuf);
    if (!ok) { tr->len = mark; tr_memo_rollback(m_chk); }
    return ok;
}

bool fk_admit_decl_traced(FastKernel *k, FastDecl *d) {
    if (fk_find_decl(k, d->name)) return fk_fail(k, LEAN_REFUSE, "duplicate declaration");
    if (fk_is_quot_name(k, d->name)) return fk_fail(k, LEAN_REFUSE, "reserved quotient name");
    fk_begin_decl(k, d->params_off, d->params_count);

    TrMemo tm;
    if (!tr_memo_init(&tm)) return fk_fail(k, LEAN_RESOURCE, "trace memo");
    TrMemo *prev_tm = g_tm;
    g_tm = &tm;

    bool ok = true;
    if (!fk_closed_check(k, d->type)) { ok = false; goto cleanup; }
    FExpr sort_ty = tr_infer_as_sort(k, d->type, &k->trace_type);
    if (!sort_ty || k->trace_type.oom || tm.oom) {
        ok = fk_fail(k, LEAN_REFUSE, "ill-formed declaration type");
        goto cleanup;
    }
    FLevel lvl = fk_node(k, sort_ty)->a;
    if (d->kind == LD_AXIOM && !fk_axiom_allowed_pub(k, d)) {
        ok = fk_fail(k, LEAN_DECLINE, "axiom policy or statement");
        goto cleanup;
    }
    if (d->kind == LD_THM && !fk_lvl_eq(k, lvl, 0)) {
        ok = fk_fail(k, LEAN_REFUSE, "theorem outside Prop");
        goto cleanup;
    }
    if (d->kind != LD_AXIOM) {
        if (!fk_closed_check(k, d->value)) { ok = false; goto cleanup; }
        tr_memo_reset(&tm);
        if (!tr_check(k, d->value, d->type, &k->trace_val) || k->trace_val.oom || tm.oom) {
            ok = fk_fail(k, LEAN_REFUSE, "type mismatch");
            goto cleanup;
        }
    }
cleanup:
    g_tm = prev_tm;
    tr_memo_free(&tm);
    if (!ok) return false;

    k->stats.trace_bytes_total += k->trace_type.len + k->trace_val.len;
    ++k->stats.trace_decls;
    if (k->audit_fn && !k->audit_fn(k->audit_ctx, k->decl_count, d,
                                    k->trace_type.data, k->trace_type.len,
                                    k->trace_val.data, k->trace_val.len))
        return fk_fail(k, LEAN_FAULT, "independent replay audit failed");
    if (!fk_install_decl(k, d)) return false;
    if (d->kind == LD_DEF) {
        FastDecl *inst = &k->decls[k->decl_count - 1u];
        fk_recognize_arithmetic(k, inst);
        fk_recognize_lookup(k, inst);
    }
    fk_begin_decl(k, 0, 0);
    return k->status == LEAN_ACCEPT;
}
