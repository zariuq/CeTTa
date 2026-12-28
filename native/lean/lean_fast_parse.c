/* Single-Pass Streaming NDJSON & LEANB001 Parser + Parallel Theorem Wave Driver:
 * - Fast zero-allocation compact NDJSON parser for >99.5% of lean4export lines
 *   (app, lam, forallE, const, bvar, sort, letE, proj, natVal, in str/num,
 *    il param/succ/max/imax, thm, def).
 * - Exact cetta_json_direct_v1_parse fallback for all remaining lines (meta,
 *   inductive, axiom, opaque, quot, mdata, byteArrayVal, escaped/NUL strings,
 *   big numeric components, whitespace, reordered keys, wide indices, malformed).
 * - Direct LEANB001 compact binary stream reader built on native/mam/cetta_qdag_*.h.
 * - Adaptive 3-tier ID index via native/mam/cetta_mam_id_table.h.
 * - Optional multi-threaded theorem-body wave checking via
 *   native/mam/cetta_mam_parallel_prefix.h with exact earliest-line determinism. */
#define _GNU_SOURCE
#include "lean_fast.h"
#include "lean_json.h"
#include "deep_call.h"
#include "eval.h"
#include "native_sha256.h"
#include "native/json_direct_v1.h"
#include "native/mam/cetta_qdag_bank.h"
#include "scalar_trie.h"
#include "symbol.h"
#include <inttypes.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef struct {
    uint32_t decl_idx;
    size_t   line;
    size_t   before_checked;
    uint32_t before_roots;
    bool     drop_val;
} ThmJob;

typedef struct {
    LeanVerdict status;
    LeanLimit   limit;
    const char *reason;
} ThmResult;

typedef struct {
    FastKernel *k;
    FastIdTable names, levels, exprs;
    bool        meta;
    bool        unsupported_header;
    bool        explicit_safety;
    bool        outside;
    bool        allow_parallel;
    uint8_t     pending_quot;
    /* First skipped unsafe/partial declaration (preserved unless a later refusal wins) */
    struct {
        const char *reason;
        FName       attempted;
        size_t      line;
        uint32_t    count;
        size_t      checked;
        uint32_t    roots;
        uint8_t     quot;
    } doubt;
    /* Pending parallel theorem wave */
    ThmJob               *wave_jobs;
    ThmResult            *wave_results;
    uint32_t              wave_len, wave_cap;
    CettaMamParallelPool *pool;
} FastReader;

enum { FK_WAVE_BATCH = 4096u, FK_WAVE_PAR_MIN = 16u };

static bool bad(FastReader *r) {
    return fk_fail(r->k, LEAN_REFUSE, "malformed export");
}

static bool record_root(FastKernel *k, FName name, uint64_t before_work, uint64_t before_proofs) {
    if (k->root_count == k->root_cap) {
        uint32_t ncap = k->root_cap ? k->root_cap * 2u : 64u;
        FName *nr = realloc(k->roots, (size_t)ncap * sizeof(*nr));
        if (!nr) return fk_fail(k, LEAN_RESOURCE, "root table");
        k->roots = nr;
        k->root_cap = ncap;
    }
    k->roots[k->root_count++] = name;
    uint64_t dw = k->work - before_work;
    uint64_t dp = fk_proof_steps(k) - before_proofs;
    if (dw > k->stats.max_work) {
        k->stats.max_work = dw;
        k->stats.max_work_line = k->line;
        k->stats.max_work_name = name;
    }
    if (dp > k->stats.max_proofs) {
        k->stats.max_proofs = dp;
        k->stats.max_proofs_line = k->line;
    }
    size_t terms = (size_t)k->exp_len + (size_t)k->pers_len + (size_t)k->eph_len;
    if (terms > k->stats.peak_terms) k->stats.peak_terms = terms;
    return true;
}

static bool unchecked(FastReader *r, FName name) {
    FastKernel *k = r->k;
    if (name == k->n_nat) k->skipped_literals |= 1u << L_NAT;
    if (name == k->n_string) k->skipped_literals |= 1u << L_STRING;
    if (name == k->n_byte_array) k->skipped_literals |= 1u << L_BYTES;
    if (!r->doubt.reason) {
        r->doubt.reason = "unsafe or partial declaration";
        r->doubt.attempted = name;
        r->doubt.line = k->line;
        r->doubt.count = k->decl_count;
        r->doubt.checked = k->checked;
        r->doubt.roots = k->root_count;
        r->doubt.quot = k->quot_seen;
    }
    if (!k->doubt) k->doubt = "unsafe or partial declaration";
    r->outside = true;
    return false;
}

static bool skipped(FastReader *r) {
    bool skip = r->outside;
    r->outside = false;
    if (skip) ++r->k->stats.decls_skipped;
    return skip && !r->k->status;
}

static bool fields_ok(FastReader *r, Atom *a, const char *allowed) {
    int valid = lean_json_fields(a, allowed);
    return valid > 0 || (valid < 0 ? bad(r) : fk_fail(r->k, LEAN_DECLINE, "unknown field"));
}

static bool object_fields(FastReader *r, Atom *a, const char *required, const char *allowed) {
    return lean_json_has_all(a, required) ? fields_ok(r, a, allowed) : bad(r);
}

/* =========================================================================
 * Parallel Read-Only-Prefix Theorem Wave Execution
 * ========================================================================= */

static bool wave_worker_init(uint32_t worker_id, void *shared_ctx, void **out_worker_ctx) {
    (void)worker_id;
    const FastKernel *master = (const FastKernel *)shared_ctx;
    FastKernel *w = calloc(1u, sizeof(*w));
    if (!w) return false;
    if (!fk_worker_init(w, master)) {
        fk_worker_destroy(w);
        free(w);
        return false;
    }
    *out_worker_ctx = w;
    return true;
}

static void wave_worker_fini(uint32_t worker_id, void *shared_ctx, void *worker_ctx) {
    (void)worker_id; (void)shared_ctx;
    FastKernel *w = (FastKernel *)worker_ctx;
    if (!w) return;
    fk_worker_destroy(w);
    free(w);
}

typedef struct {
    const FastKernel     *master;
    const ThmJob         *jobs;
    ThmResult            *results;
    uint64_t              budget;
    const _Atomic size_t *first_fail;
} WaveRunCtx;

static bool wave_run_job(void *worker_ctx, void *wave_ctx, size_t idx) {
    FastKernel *w = (FastKernel *)worker_ctx;
    WaveRunCtx *wc = (WaveRunCtx *)wave_ctx;
    ThmJob job = wc->jobs[idx];
    const FastDecl *d = &wc->master->decls[job.decl_idx];
    w->wave_first_fail = wc->first_fail;
    w->wave_job_idx = idx;
    bool ok = fk_check_thm_decl(w, d, job.decl_idx, wc->budget);
    w->wave_first_fail = NULL;
    if (!ok) {
        wc->results[idx] = (ThmResult){
            .status = w->status != LEAN_ACCEPT ? w->status : LEAN_REFUSE,
            .limit  = w->limit,
            .reason = w->reason ? w->reason : "type mismatch"
        };
    }
    return ok;
}

static bool flush_thm_wave(FastReader *r) {
    FastKernel *k = r->k;
    uint32_t n = r->wave_len;
    if (!n) return true;
    r->wave_len = 0;

    /* Preserve any later main-thread error so an earlier failing declaration in
     * the wave still reports the exact earliest failing line! */
    LeanVerdict saved_st = k->status;
    LeanLimit saved_lim = k->limit;
    const char *saved_rs = k->reason;
    size_t saved_line = k->line;
    FName saved_attempted = k->attempted_name;
    FExpr saved_dl = k->diag_lhs, saved_dr = k->diag_rhs;
    k->status = LEAN_ACCEPT;
    k->limit = LEAN_NO_LIMIT;
    k->reason = NULL;
    k->attempted_name = FNAME_NONE;

    uint64_t budget = k->strat.per_declaration ? k->strat.max_work : k->remaining;
    bool wave_ok = true;
    LeanVerdict fail_st = LEAN_ACCEPT;
    LeanLimit fail_lim = LEAN_NO_LIMIT;
    const char *fail_rs = NULL;
    size_t fail_line = 0;
    size_t fail_checked = 0;
    uint32_t fail_roots = 0;
    FName fail_attempted = FNAME_NONE;
    uint32_t fail_decl_idx = 0;
    bool fail_from_worker = false;

    if (k->strat.num_threads <= 1u || n < FK_WAVE_PAR_MIN) {
        uint32_t saved_limit = k->decl_limit;
        for (uint32_t i = 0; i < n; ++i) {
            ThmJob job = r->wave_jobs[i];
            uint64_t bw = k->work, bp = fk_proof_steps(k);
            k->diag_recording = k->strat.hash_input;
            k->diag_lhs = k->diag_rhs = FEXPR_NONE;
            bool ok = fk_check_thm_decl(k, &k->decls[job.decl_idx], job.decl_idx, budget);
            k->diag_recording = false;
            if (!ok) {
                wave_ok = false;
                fail_st = k->status != LEAN_ACCEPT ? k->status : LEAN_REFUSE;
                fail_lim = k->limit;
                fail_rs = k->reason ? k->reason : "type mismatch";
                fail_line = job.line;
                fail_checked = job.before_checked;
                fail_roots = job.before_roots;
                fail_decl_idx = job.decl_idx;
                fail_attempted = k->decls[job.decl_idx].name;
                break;
            }
            uint64_t dw = k->work - bw, dp = fk_proof_steps(k) - bp;
            if (dw > k->stats.max_work) {
                k->stats.max_work = dw;
                k->stats.max_work_line = job.line;
                k->stats.max_work_name = k->decls[job.decl_idx].name;
            }
            if (dp > k->stats.max_proofs) {
                k->stats.max_proofs = dp;
                k->stats.max_proofs_line = job.line;
            }
        }
        k->decl_limit = saved_limit;
    } else {
        if (!r->pool) {
            r->pool = cetta_mam_parallel_pool_create(
                k->strat.num_threads, cetta_deep_call_stack(), k,
                wave_worker_init, wave_worker_fini);
        }
        if (!r->pool) {
            /* Graceful serial fallback if thread creation fails */
            uint32_t saved_limit = k->decl_limit;
            for (uint32_t i = 0; i < n; ++i) {
                ThmJob job = r->wave_jobs[i];
                k->diag_recording = k->strat.hash_input;
                k->diag_lhs = k->diag_rhs = FEXPR_NONE;
                bool ok = fk_check_thm_decl(k, &k->decls[job.decl_idx], job.decl_idx, budget);
                k->diag_recording = false;
                if (!ok) {
                    wave_ok = false;
                    fail_st = k->status != LEAN_ACCEPT ? k->status : LEAN_REFUSE;
                    fail_lim = k->limit;
                    fail_rs = k->reason ? k->reason : "type mismatch";
                    fail_line = job.line;
                    fail_checked = job.before_checked;
                    fail_roots = job.before_roots;
                    fail_decl_idx = job.decl_idx;
                    fail_attempted = k->decls[job.decl_idx].name;
                    break;
                }
            }
            k->decl_limit = saved_limit;
        } else {
            uint32_t nw = cetta_mam_parallel_pool_size(r->pool);
            bool sync_ok = true;
            for (uint32_t i = 0; i < nw; ++i) {
                FastKernel *w = (FastKernel *)cetta_mam_parallel_pool_worker_ctx(r->pool, i);
                if (!fk_worker_sync_wave(w, k)) {
                    sync_ok = false;
                    fail_st = LEAN_RESOURCE;
                    fail_lim = LEAN_NO_LIMIT;
                    fail_rs = "worker wave sync";
                    fail_line = r->wave_jobs[0].line;
                    fail_checked = r->wave_jobs[0].before_checked;
                    fail_roots = r->wave_jobs[0].before_roots;
                    fail_decl_idx = r->wave_jobs[0].decl_idx;
                    fail_attempted = k->decls[fail_decl_idx].name;
                    break;
                }
            }
            if (!sync_ok) {
                wave_ok = false;
            } else {
                WaveRunCtx wc = {
                    .master = k, .jobs = r->wave_jobs, .results = r->wave_results,
                    .budget = budget, .first_fail = cetta_mam_parallel_pool_fail_ptr(r->pool)
                };
                size_t fidx = cetta_mam_parallel_wave_run(r->pool, n, &wc, wave_run_job);
                for (uint32_t i = 0; i < nw; ++i) {
                    FastKernel *w = (FastKernel *)cetta_mam_parallel_pool_worker_ctx(r->pool, i);
                    k->work += w->work; w->work = 0;
                    k->stats.infer_calls += w->stats.infer_calls; w->stats.infer_calls = 0;
                    k->stats.defeq_calls += w->stats.defeq_calls; w->stats.defeq_calls = 0;
                    k->stats.whnf_calls  += w->stats.whnf_calls;  w->stats.whnf_calls  = 0;
                }
                if (fidx != SIZE_MAX) {
                    wave_ok = false;
                    fail_st = r->wave_results[fidx].status;
                    fail_lim = r->wave_results[fidx].limit;
                    fail_rs = r->wave_results[fidx].reason;
                    fail_line = r->wave_jobs[fidx].line;
                    fail_checked = r->wave_jobs[fidx].before_checked;
                    fail_roots = r->wave_jobs[fidx].before_roots;
                    fail_decl_idx = r->wave_jobs[fidx].decl_idx;
                    fail_attempted = k->decls[fail_decl_idx].name;
                    fail_from_worker = true;
                }
            }
        }
    }

    if (k->strat.per_declaration) k->remaining = k->strat.max_work;

    if (!wave_ok && (saved_st == LEAN_ACCEPT || fail_line < saved_line)) {
        if (fail_from_worker && k->strat.hash_input && fail_st == LEAN_REFUSE) {
            /* Re-run the single earliest failing declaration on master so --explain
             * captures live comparison_heads in master's ephemeral slab. */
            uint32_t saved_limit = k->decl_limit;
            k->diag_recording = true;
            k->diag_lhs = k->diag_rhs = FEXPR_NONE;
            (void)fk_check_thm_decl(k, &k->decls[fail_decl_idx], fail_decl_idx, budget);
            k->diag_recording = false;
            k->decl_limit = saved_limit;
        }
        fk_restore(k, fail_decl_idx, k->quot_seen);
        k->checked = fail_checked;
        k->root_count = fail_roots;
        k->status = fail_st;
        k->limit = fail_lim;
        k->reason = fail_rs;
        k->line = fail_line;
        k->attempted_name = fail_attempted;
        return false;
    }
    if (wave_ok && !k->strat.hash_input) {
        for (uint32_t i = 0; i < n; ++i)
            if (r->wave_jobs[i].drop_val)
                k->decls[r->wave_jobs[i].decl_idx].value = 0;
    }
    if (saved_st != LEAN_ACCEPT) {
        k->status = saved_st;
        k->limit = saved_lim;
        k->reason = saved_rs;
        k->line = saved_line;
        k->attempted_name = saved_attempted;
        k->diag_lhs = saved_dl;
        k->diag_rhs = saved_dr;
        return false;
    }
    return true;
}

static bool is_lookup_candidate(const FastKernel *k, FExpr ty) {
    if (!ty || fk_node(k, ty)->tag != FE_PI) return false;
    uint32_t arity = 0;
    while (fk_node(k, ty)->tag == FE_PI) { ty = fk_node(k, ty)->b; ++arity; }
    return arity >= 3u && fk_node(k, ty)->tag == FE_BVAR;
}

static bool enqueue_thm_wave(FastReader *r, FastDecl *decl) {
    FastKernel *k = r->k;
    if (fk_find_decl(k, decl->name)) {
        k->attempted_name = decl->name;
        return fk_fail(k, LEAN_REFUSE, "duplicate declaration");
    }
    if (fk_is_quot_name(k, decl->name)) {
        k->attempted_name = decl->name;
        return fk_fail(k, LEAN_REFUSE, "reserved quotient name");
    }
    fk_set_params(k, decl->params_off, decl->params_count);
    if (!fk_closed_check(k, decl->type) || !fk_closed_check(k, decl->value)) {
        k->attempted_name = decl->name;
        return false;
    }

    if (r->wave_len == r->wave_cap) {
        uint32_t ncap = r->wave_cap ? r->wave_cap * 2u : 512u;
        ThmJob *nj = realloc(r->wave_jobs, (size_t)ncap * sizeof(*nj));
        ThmResult *nr = realloc(r->wave_results, (size_t)ncap * sizeof(*nr));
        if (!nj || !nr) {
            if (nj) r->wave_jobs = nj;
            if (nr) r->wave_results = nr;
            return fk_fail(k, LEAN_RESOURCE, "theorem wave");
        }
        r->wave_jobs = nj;
        r->wave_results = nr;
        r->wave_cap = ncap;
    }

    uint32_t idx = k->decl_count;
    size_t before_checked = k->checked;
    uint32_t before_roots = k->root_count;
    bool drop_val = (decl->kind == LD_OPAQUE) ||
                    (decl->kind == LD_THM && (!k->version->reveals_theorems || decl->unmentioned));
    if (!fk_install_decl(k, decl)) { k->attempted_name = decl->name; return false; }
    ++k->checked;
    if (!record_root(k, decl->name, k->work, fk_proof_steps(k))) return false;
    r->wave_jobs[r->wave_len++] = (ThmJob){
        .decl_idx = idx, .line = k->line,
        .before_checked = before_checked, .before_roots = before_roots,
        .drop_val = drop_val
    };
    if (r->wave_len >= FK_WAVE_BATCH) return flush_thm_wave(r);
    return true;
}

/* =========================================================================
 * Hot ID Table Lookups (native/mam/cetta_mam_id_table.h)
 * ========================================================================= */

static inline __attribute__((always_inline)) bool lookup_name(FastReader *r, uint64_t id, FName *out) {
    if (__builtin_expect(cetta_mam_id_table_get(&r->names, id, out), 1)) return true;
    return fk_fail(r->k, LEAN_REFUSE, "unknown or forward reference");
}

static inline __attribute__((always_inline)) bool lookup_level(FastReader *r, uint64_t id, FLevel *out) {
    if (__builtin_expect(cetta_mam_id_table_get(&r->levels, id, out), 1)) return true;
    return fk_fail(r->k, LEAN_REFUSE, "unknown or forward reference");
}

static inline __attribute__((always_inline)) bool lookup_expr(FastReader *r, uint64_t id, FExpr *out) {
    const FastIdTable *t = &r->exprs;
    if (__builtin_expect(t->identity_plus1, 1)) {
        if (__builtin_expect(id >= t->count, 0))
            return fk_fail(r->k, LEAN_REFUSE, "unknown or forward reference");
        *out = (uint32_t)id + 1u;
        return true;
    }
    if (__builtin_expect(cetta_mam_id_table_get(t, id, out), 1)) return true;
    return fk_fail(r->k, LEAN_REFUSE, "unknown or forward reference");
}

static inline __attribute__((always_inline)) bool append_id_fast(FastKernel *k, FastIdTable *t, uint32_t id, uint32_t val) {
    CettaMamIdStatus st = cetta_mam_id_table_append_u32_fast(t, id, val, k->strat.use_hugepages);
    if (__builtin_expect(st == CETTA_MAM_ID_OK, 1)) return true;
    if (st == CETTA_MAM_ID_DUPLICATE) return fk_fail(k, LEAN_REFUSE, "duplicate export index");
    return fk_fail(k, LEAN_RESOURCE, "export index");
}

static inline __attribute__((always_inline)) uint32_t p_fast_hash2(uint32_t tag, uint32_t a, uint32_t b) {
    uint32_t h = (tag * 0x9e3779b1u) ^ (a * 0x85ebca77u) ^ (b * 0xc2b2ae3du);
    return h ^ (h >> 16);
}

static inline __attribute__((always_inline)) uint32_t p_fast_hash3(uint32_t tag, uint32_t a, uint32_t b, uint32_t c) {
    uint32_t h = (tag * 0x9e3779b1u) ^ (a * 0x85ebca77u) ^ (b * 0xc2b2ae3du) ^ (c * 0x27d4eb2fu);
    return h ^ (h >> 16);
}

static inline __attribute__((always_inline)) uint32_t p_node_hash(const FastKernel *k, const FastExpr *n) {
    if (__builtin_expect(((1u << n->tag) & ((1u << FE_CONST) | (1u << FE_LET) | (1u << FE_PROJ))) == 0u, 1))
        return n->extra;
    if (n->tag == FE_CONST && n->extra <= 1u)
        return n->extra == 0u ? p_fast_hash2(FE_CONST, n->a, 0u) : p_fast_hash3(FE_CONST, n->a, 1u, n->b);
    return fk_expr_hash(k, (FExpr)(n - k->exp_exprs));
}

static inline __attribute__((always_inline)) FExpr exp_mk_binop(FastKernel *k, FExprTag tag, FExpr a, FExpr b) {
#ifdef CETTA_MAM_STRESS_MOVING_SLABS
    return tag == FE_APP ? fk_mk_app(k, a, b, 0) :
           tag == FE_LAM ? fk_mk_lam(k, a, b, 0) : fk_mk_pi(k, a, b, 0);
#else
    FastExpr *exp = k->exp_exprs;
    FastExpr *na = &exp[a], *nb = &exp[b];
    uint8_t fa = na->flags;
    if (!(fa & FE_F_SHARED)) {
        uint32_t s = fa & FE_F_SEEN;
        na->flags = (uint8_t)(fa | FE_F_SEEN | (s << 1) | (s << 3));
    }
    uint8_t fb = nb->flags;
    if (!(fb & FE_F_SHARED)) {
        uint32_t s = fb & FE_F_SEEN;
        nb->flags = (uint8_t)(fb | FE_F_SEEN | (s << 1) | (s << 3));
    }
    if (__builtin_expect(k->exp_len >= k->exp_cap, 0)) {
        return tag == FE_APP ? fk_mk_app(k, a, b, 0) :
               tag == FE_LAM ? fk_mk_lam(k, a, b, 0) : fk_mk_pi(k, a, b, 0);
    }
    uint16_t nb_lbb = nb->lbb;
    if (tag != FE_APP && nb_lbb > 0 && nb_lbb < 65535u) --nb_lbb;
    uint16_t lbb = na->lbb > nb_lbb ? na->lbb : nb_lbb;
    uint8_t fl = (uint8_t)((fa | fb) & FE_F_HAS_PARAM);
    uint32_t h = p_fast_hash2((uint32_t)tag, p_node_hash(k, na), p_node_hash(k, nb));
    uint32_t id = k->exp_len++;
    exp[id] = (FastExpr){a, b, h, lbb, (uint8_t)tag, fl};
    return id;
#endif
}

static inline __attribute__((always_inline)) FExpr exp_mk_const_fast(FastKernel *k, FName nm, const FLevel *us, uint32_t uc) {
#ifndef CETTA_MAM_STRESS_MOVING_SLABS
    if (__builtin_expect(k->exp_len < k->exp_cap, 1)) {
        if (uc <= 1u) {
            uint8_t fl = (uc == 1u && (k->levels[us[0]].flags & 1u)) ? FE_F_HAS_PARAM : 0u;
            uint32_t id = k->exp_len++;
            k->exp_exprs[id] = (FastExpr){nm, uc == 1u ? us[0] : 0u, uc, 0, FE_CONST, fl};
            return id;
        }
        if (__builtin_expect(k->fl_pool_len + uc <= k->fl_pool_cap, 1)) {
            uint8_t fl = 0u;
            uint32_t off = k->fl_pool_len;
            FLevel *dst = &k->fl_pool[off];
            for (uint32_t i = 0; i < uc; ++i) {
                FLevel u = us[i];
                dst[i] = u;
                if (k->levels[u].flags & 1u) fl |= FE_F_HAS_PARAM;
            }
            k->fl_pool_len = off + uc;
            uint32_t id = k->exp_len++;
            k->exp_exprs[id] = (FastExpr){nm, off, uc, 0, FE_CONST, fl};
            return id;
        }
    }
#endif
    return fk_mk_const(k, nm, us, uc, 0);
}

static inline __attribute__((always_inline)) FExpr exp_mk_proj_fast(FastKernel *k, FName sname, uint32_t idx, FExpr obj) {
#ifndef CETTA_MAM_STRESS_MOVING_SLABS
    if (__builtin_expect(k->exp_len < k->exp_cap, 1)) {
        FastExpr *exp = k->exp_exprs;
        FastExpr *no = &exp[obj];
        if (!(no->flags & FE_F_SHARED)) {
            if (no->flags & FE_F_SEEN) no->flags |= (FE_F_SHARED | FE_F_DAG); else no->flags |= FE_F_SEEN;
        }
        uint8_t fl = (uint8_t)(no->flags & (FE_F_HAS_FVAR | FE_F_HAS_PARAM | FE_F_LET_FVAR));
        uint32_t id = k->exp_len++;
        exp[id] = (FastExpr){sname, idx, obj, no->lbb, FE_PROJ, fl};
        return id;
    }
#endif
    return fk_mk_proj(k, sname, idx, obj, 0);
}

static inline __attribute__((always_inline)) FExpr exp_mk_let_fast(FastKernel *k, FExpr ty, FExpr val, FExpr bd) {
#ifndef CETTA_MAM_STRESS_MOVING_SLABS
    if (__builtin_expect(k->exp_len < k->exp_cap, 1)) {
        FastExpr *exp = k->exp_exprs;
        FastExpr *nt = &exp[ty], *nv = &exp[val], *nb = &exp[bd];
        if (!(nt->flags & FE_F_SHARED)) {
            if (nt->flags & FE_F_SEEN) nt->flags |= (FE_F_SHARED | FE_F_DAG); else nt->flags |= FE_F_SEEN;
        }
        if (!(nv->flags & FE_F_SHARED)) {
            if (nv->flags & FE_F_SEEN) nv->flags |= (FE_F_SHARED | FE_F_DAG); else nv->flags |= FE_F_SEEN;
        }
        if (!(nb->flags & FE_F_SHARED)) {
            if (nb->flags & FE_F_SEEN) nb->flags |= (FE_F_SHARED | FE_F_DAG); else nb->flags |= FE_F_SEEN;
        }
        uint16_t lbb = nt->lbb > nv->lbb ? nt->lbb : nv->lbb;
        uint16_t nb_lbb = nb->lbb;
        if (nb_lbb > 0 && nb_lbb < 65535u) --nb_lbb;
        if (nb_lbb > lbb) lbb = nb_lbb;
        uint8_t fl = (uint8_t)((nt->flags | nv->flags | nb->flags) & (FE_F_HAS_FVAR | FE_F_HAS_PARAM | FE_F_LET_FVAR));
        uint32_t id = k->exp_len++;
        exp[id] = (FastExpr){ty, val, bd, lbb, FE_LET, fl};
        return id;
    }
#endif
    return fk_mk_let(k, ty, val, bd, 0);
}

static inline __attribute__((always_inline)) FExpr exp_mk_bvar_fast(FastKernel *k, uint32_t idx) {
#ifndef CETTA_MAM_STRESS_MOVING_SLABS
    if (__builtin_expect(k->exp_len < k->exp_cap, 1)) {
        uint16_t lbb = idx + 1u > 65535u ? 65535u : (uint16_t)(idx + 1u);
        uint32_t id = k->exp_len++;
        k->exp_exprs[id] = (FastExpr){idx, 0, p_fast_hash2(FE_BVAR, idx, 0), lbb, FE_BVAR, 0};
        return id;
    }
#endif
    return fk_mk_bvar(k, idx, 0);
}

static inline __attribute__((always_inline)) FExpr exp_mk_sort_fast(FastKernel *k, FLevel lv) {
#ifndef CETTA_MAM_STRESS_MOVING_SLABS
    if (__builtin_expect(k->exp_len < k->exp_cap, 1)) {
        uint8_t fl = (k->levels[lv].flags & 1u) ? FE_F_HAS_PARAM : 0u;
        uint32_t id = k->exp_len++;
        k->exp_exprs[id] = (FastExpr){lv, 0, p_fast_hash2(FE_SORT, lv, 0), 0, FE_SORT, fl};
        return id;
    }
#endif
    return fk_mk_sort(k, lv, 0);
}

/* =========================================================================
 * General JSON Record Parser (Full Dec 26 NDJSON Parity)
 * ========================================================================= */

static bool atom_name_at(FastReader *r, Atom *a, FName *out) {
    uint64_t key;
    if (!natural(a, &key)) return fk_fail(r->k, LEAN_REFUSE, "unknown or forward reference");
    return lookup_name(r, key, out);
}

static bool atom_level_at(FastReader *r, Atom *a, FLevel *out) {
    uint64_t key;
    if (!natural(a, &key)) return fk_fail(r->k, LEAN_REFUSE, "unknown or forward reference");
    return lookup_level(r, key, out);
}

static bool atom_expr_at(FastReader *r, Atom *a, FExpr *out) {
    uint64_t key;
    if (!natural(a, &key)) return fk_fail(r->k, LEAN_REFUSE, "unknown or forward reference");
    return lookup_expr(r, key, out);
}

static bool small_nat(FastReader *r, Atom *a, uint32_t *out) {
    uint64_t n;
    if (!natural(a, &n) || n >= UINT32_MAX) return bad(r);
    *out = (uint32_t)n;
    return true;
}

static bool read_name_vec(FastReader *r, Atom *v, uint32_t *out_off, uint32_t *out_cnt) {
    Atom *list = array(v);
    if (!list || list->expr.len > UINT32_MAX) return bad(r);
    uint32_t n = (uint32_t)list->expr.len;
    *out_off = 0; *out_cnt = n;
    if (!n) return true;
    FName local[16];
    FName *items = n <= 16 ? local : malloc((size_t)n * sizeof(FName));
    if (!items) return fk_fail(r->k, LEAN_RESOURCE, "name vector");
    bool ok = true;
    for (uint32_t i = 0; ok && i < n; ++i) ok = atom_name_at(r, list->expr.elems[i], &items[i]);
    if (ok) *out_off = fk_push_names(r->k, items, n);
    if (items != local) free(items);
    return ok && !r->k->status;
}

static bool read_level_vec(FastReader *r, Atom *v, FLevel *local, FLevel **out_ptr, uint32_t *out_cnt) {
    Atom *list = array(v);
    if (!list || list->expr.len > UINT32_MAX) return bad(r);
    uint32_t n = (uint32_t)list->expr.len;
    *out_cnt = n;
    *out_ptr = n <= 16 ? local : (n ? malloc((size_t)n * sizeof(FLevel)) : NULL);
    if (n > 16 && !*out_ptr) return fk_fail(r->k, LEAN_RESOURCE, "level vector");
    for (uint32_t i = 0; i < n; ++i) {
        if (!atom_level_at(r, list->expr.elems[i], &(*out_ptr)[i])) {
            if (*out_ptr != local) free(*out_ptr);
            *out_ptr = NULL;
            return false;
        }
    }
    return true;
}

static bool read_name_atom(FastReader *r, Atom *a, FName *out) {
    Atom *s = field(a, "str");
    Atom *v = s ? s : field(a, "num");
    const char *req = s ? "pre str" : "pre i";
    if (!object_fields(r, v, req, req)) return false;
    FName pre;
    if (!atom_name_at(r, field(v, "pre"), &pre)) return false;
    Atom *comp = field(v, s ? "str" : "i");
    if (s) {
        if (!comp || comp->kind != ATOM_GROUNDED || comp->ground.gkind != GV_STRING) return bad(r);
        *out = fk_name_str(r->k, pre, comp->ground.sval, atom_string_len(comp));
        return !r->k->status;
    }
    char numbuf[24];
    const char *digits = natural_digits(comp, numbuf);
    if (!digits) return bad(r);
    *out = fk_name_bignum(r->k, pre, digits, strlen(digits));
    return !r->k->status;
}

static bool read_level_atom(FastReader *r, Atom *a, FLevel *out) {
    Atom *v = field(a, "param");
    if (v) {
        FName nm;
        if (!atom_name_at(r, v, &nm)) return false;
        *out = fk_lvl_param(r->k, nm);
        return !r->k->status;
    }
    if ((v = field(a, "succ"))) {
        FLevel sub;
        if (!atom_level_at(r, v, &sub)) return false;
        *out = fk_lvl_succ(r->k, sub);
        return !r->k->status;
    }
    bool ordinary = field(a, "max") != NULL;
    v = array(field(a, ordinary ? "max" : "imax"));
    if (!v || v->expr.len != 2u) return bad(r);
    FLevel la, lb;
    if (!atom_level_at(r, v->expr.elems[0], &la) || !atom_level_at(r, v->expr.elems[1], &lb))
        return false;
    *out = ordinary ? fk_lvl_max(r->k, la, lb) : fk_lvl_imax(r->k, la, lb);
    return !r->k->status;
}

static bool read_bytes_atom(FastReader *r, Atom *v, FExpr *out) {
    if (!v || v->kind != ATOM_GROUNDED || v->ground.gkind != GV_STRING || atom_string_len(v) % 2)
        return bad(r);
    if (!r->k->version->has_byte_arrays)
        return fk_fail(r->k, LEAN_DECLINE, "byte array literal");
    const char *s = v->ground.sval;
    size_t n = atom_string_len(v) / 2u;
    uint8_t *buf = malloc(n + 1u);
    if (!buf) return fk_fail(r->k, LEAN_RESOURCE, "byte array");
    bool ok = true;
    for (size_t i = 0; i < n; ++i) {
        if (!lean_json_byte(s + 2 * i, &buf[i])) { ok = bad(r); break; }
    }
    if (ok) *out = fk_mk_bytes(r->k, buf, n, 0);
    free(buf);
    return ok && !r->k->status;
}

static bool read_expr_atom(FastReader *r, Atom *a, FExpr *out) {
    FastKernel *k = r->k;
    Atom *v;
    uint32_t idx = 0;
    if ((v = field(a, "bvar"))) {
        if (!small_nat(r, v, &idx)) return false;
        *out = fk_mk_bvar(k, idx, 0);
        return !k->status;
    }
    if ((v = field(a, "sort"))) {
        FLevel u;
        if (!atom_level_at(r, v, &u)) return false;
        *out = fk_mk_sort(k, u, 0);
        return !k->status;
    }
    if ((v = field(a, "const"))) {
        if (!object_fields(r, v, "name us", "name us")) return false;
        FName nm;
        if (!atom_name_at(r, field(v, "name"), &nm)) return false;
        FLevel local[16], *us = NULL;
        uint32_t cnt = 0;
        if (!read_level_vec(r, field(v, "us"), local, &us, &cnt)) return false;
        *out = fk_mk_const(k, nm, us, cnt, 0);
        if (us != local) free(us);
        return !k->status;
    }
    if ((v = field(a, "app"))) {
        if (!object_fields(r, v, "fn arg", "fn arg")) return false;
        FExpr fn, arg;
        if (!atom_expr_at(r, field(v, "fn"), &fn) || !atom_expr_at(r, field(v, "arg"), &arg))
            return false;
        *out = fk_mk_app(k, fn, arg, 0);
        return !k->status;
    }
    if ((v = field(a, "proj"))) {
        if (!object_fields(r, v, "typeName idx struct", "typeName idx struct") ||
            !small_nat(r, field(v, "idx"), &idx))
            return false;
        FName tn; FExpr obj;
        if (!atom_name_at(r, field(v, "typeName"), &tn) || !atom_expr_at(r, field(v, "struct"), &obj))
            return false;
        *out = fk_mk_proj(k, tn, idx, obj, 0);
        return !k->status;
    }
    if ((v = field(a, "mdata"))) {
        if (!object_fields(r, v, "data expr", "data expr")) return false;
        if (!body(field(v, "data"), "JsonObject")) return bad(r);
        FExpr inner = 0;
        if (!atom_expr_at(r, field(v, "expr"), &inner)) return false;
        FastExpr nd = *fk_node(k, inner);
        switch ((FExprTag)nd.tag) {
        case FE_APP: case FE_LAM: case FE_PI:
            fk_mark_exp_ref(k, nd.a); fk_mark_exp_ref(k, nd.b); break;
        case FE_LET:
            fk_mark_exp_ref(k, nd.a); fk_mark_exp_ref(k, nd.b); fk_mark_exp_ref(k, nd.extra); break;
        case FE_PROJ:
            fk_mark_exp_ref(k, nd.extra); break;
        default: break;
        }
        *out = inner;
        return true;
    }
    if ((v = field(a, "natVal"))) {
        const char *s = string(v);
        if (!s || !*s || s[strspn(s, "0123456789")]) return bad(r);
        *out = fk_mk_nat_str(k, s, strlen(s), 0);
        return !k->status;
    }
    if ((v = field(a, "strVal"))) {
        if (v->kind != ATOM_GROUNDED || v->ground.gkind != GV_STRING) return bad(r);
        *out = fk_mk_str(k, v->ground.sval, atom_string_len(v), 0);
        return !k->status;
    }
    if ((v = field(a, "byteArrayVal"))) return read_bytes_atom(r, v, out);

    bool is_let = field(a, "letE") != NULL;
    bool is_lam = field(a, "lam") != NULL;
    v = field(a, is_let ? "letE" : is_lam ? "lam" : "forallE");
    const char *req = is_let ? "name type value body nondep" : "name type body binderInfo";
    if (!object_fields(r, v, req, req)) return false;
    Atom *info = field(v, "binderInfo");
    bool nondep = false;
    if (is_let ? !boolean(field(v, "nondep"), &nondep) :
        (!is(info, "default") && !is(info, "implicit") && !is(info, "strictImplicit") && !is(info, "instImplicit")))
        return bad(r);
    FName dummy_nm;
    FExpr ty = 0, bd = 0, val = 0;
    if (!atom_name_at(r, field(v, "name"), &dummy_nm) ||
        !atom_expr_at(r, field(v, "type"), &ty) ||
        !atom_expr_at(r, field(v, "body"), &bd) ||
        (is_let && !atom_expr_at(r, field(v, "value"), &val)))
        return false;
    *out = is_let ? fk_mk_let(k, ty, val, bd, 0) :
           is_lam ? fk_mk_lam(k, ty, bd, 0) : fk_mk_pi(k, ty, bd, 0);
    return !k->status;
}

static const struct { const char *key; unsigned feature; } g_declared[] = {
    {"isImpredicative", LEAN_IMPREDICATIVE}, {"isK", LEAN_K}, {"hasProjections", LEAN_PROJECTIONS},
    {"hasEta", LEAN_ETA}, {"hasLargeElim", LEAN_LARGE}
};

static bool check_params_valid(FastReader *r, FName decl_name, uint32_t off, uint32_t cnt) {
    const FName *ps = cnt ? &r->k->fn_pool[off] : NULL;
    for (uint32_t i = 0; i < cnt; ++i) {
        for (uint32_t j = 0; j < i; ++j)
            if (ps[j] == ps[i]) {
                r->k->attempted_name = decl_name;
                return fk_fail(r->k, LEAN_REFUSE, "duplicate universe parameter");
            }
    }
    return true;
}

static bool read_decl_atom(FastReader *r, FastDecl *decl, LeanDeclKind kind, Atom *obj) {
    static const char *const keys[] = {
        [LD_DEF] = "name levelParams type value safety hints all",
        [LD_THM] = "name levelParams type value all",
        [LD_OPAQUE] = "name levelParams type value isUnsafe all",
        [LD_AXIOM] = "name levelParams type isUnsafe",
        [LD_FAMILY] = "name levelParams type isUnsafe numParams numIndices numNested all ctors isRec isReflexive",
        [LD_CTOR] = "name levelParams type isUnsafe numParams cidx numFields induct",
        [LD_REC] = "name levelParams type isUnsafe numParams numIndices numMotives numMinors all rules k",
        [LD_QUOT] = "name levelParams type kind"
    };
    static const char *const required_keys[] = {
        [LD_DEF] = "name levelParams type value safety hints all",
        [LD_THM] = "name levelParams type value all",
        [LD_OPAQUE] = "name levelParams type value all",
        [LD_AXIOM] = "name levelParams type isUnsafe",
        [LD_FAMILY] = "name levelParams type isUnsafe numParams numIndices numNested all ctors isRec",
        [LD_CTOR] = "name levelParams type isUnsafe numParams cidx numFields induct",
        [LD_REC] = "name levelParams type isUnsafe numParams numIndices numMotives numMinors all rules k",
        [LD_QUOT] = "name levelParams type kind"
    };
    FastKernel *k = r->k;
    bool declares = false;
    if (kind == LD_FAMILY) {
        size_t count = 0, req = sizeof g_declared / sizeof *g_declared;
        for (size_t i = 0; i < req; ++i) count += field(obj, g_declared[i].key) != NULL;
        if (count && (count != req || field(obj, "isReflexive"))) return bad(r);
        declares = (count != 0);
        if (declares) r->explicit_safety = true;
        if (declares && !k->version->declares_features) {
            if (k->decl_count) return fk_fail(k, LEAN_REFUSE, "mixed inductive features");
            k->version = lean_version("3.2.0");
        } else if (!declares && k->version->declares_features) {
            return fk_fail(k, LEAN_REFUSE, "missing inductive features");
        }
    }
    const char *required = (kind == LD_OPAQUE && r->explicit_safety)
        ? "name levelParams type value all isUnsafe" : required_keys[kind];
    bool features = (kind == LD_FAMILY && declares);
    if (!object_fields(r, obj, required,
                       features ? "name levelParams type isUnsafe numParams numIndices numNested all ctors isRec "
                                  "isImpredicative isK hasProjections hasEta hasLargeElim" : keys[kind]))
        return false;
    *decl = (FastDecl){.kind = kind};
    if (!atom_name_at(r, field(obj, "name"), &decl->name) ||
        !read_name_vec(r, field(obj, "levelParams"), &decl->params_off, &decl->params_count) ||
        !atom_expr_at(r, field(obj, "type"), &decl->type))
        return false;

    if (kind == LD_QUOT) {
        const char *qnames[] = {"type", "ctor", "lift", "ind"};
        for (uint32_t i = 0; i < 4; ++i) {
            if (is(field(obj, "kind"), qnames[i])) {
                decl->ordinal = i;
                return check_params_valid(r, decl->name, decl->params_off, decl->params_count);
            }
        }
        return bad(r);
    }
    if (kind == LD_DEF) {
        Atom *safety = field(obj, "safety");
        if (!string(safety)) return bad(r);
        if (is(safety, "unsafe") || is(safety, "partial")) return unchecked(r, decl->name);
        if (!is(safety, "safe")) return bad(r);
        Atom *hints = field(obj, "hints");
        if (is(hints, "abbrev")) decl->height = LEAN_ABBREVIATION;
        else if (!is(hints, "opaque")) {
            uint64_t hv = 0;
            if (!object_fields(r, hints, "regular", "regular") || !height(field(hints, "regular"), &hv))
                return bad(r);
            decl->height = hv;
        }
    } else if (kind != LD_THM) {
        Atom *flag = field(obj, "isUnsafe");
        bool is_unsafe = false;
        if ((flag || kind != LD_OPAQUE) && !boolean(flag, &is_unsafe)) return bad(r);
        if (is_unsafe) return unchecked(r, decl->name);
    }
    if (!check_params_valid(r, decl->name, decl->params_off, decl->params_count)) return false;
    if (kind == LD_AXIOM) return true;
    if (kind != LD_CTOR && !read_name_vec(r, field(obj, "all"), &decl->members_off, &decl->members_count))
        return false;
    if (kind <= LD_OPAQUE) {
        return atom_expr_at(r, field(obj, "value"), &decl->value);
    }
    if (!small_nat(r, field(obj, "numParams"), &decl->num_params)) return false;
    if (kind == LD_CTOR) {
        return atom_name_at(r, field(obj, "induct"), &decl->family) &&
               small_nat(r, field(obj, "cidx"), &decl->ordinal) &&
               small_nat(r, field(obj, "numFields"), &decl->fields);
    }
    if (!small_nat(r, field(obj, "numIndices"), &decl->indices)) return false;
    if (kind == LD_FAMILY) {
        if (!read_name_vec(r, field(obj, "ctors"), &decl->ctors_off, &decl->ctors_count) ||
            !small_nat(r, field(obj, "numNested"), &decl->nested) ||
            !boolean(field(obj, "isRec"), &decl->recursive))
            return false;
        if (!features) return boolean(field(obj, "isReflexive"), &decl->reflexive) || bad(r);
        for (size_t i = 0; i < sizeof g_declared / sizeof *g_declared; ++i) {
            bool holds = false;
            if (!boolean(field(obj, g_declared[i].key), &holds)) return bad(r);
            if (holds) decl->features |= g_declared[i].feature;
        }
        return true;
    }
    /* LD_REC */
    Atom *rules = array(field(obj, "rules"));
    if (!rules || rules->expr.len > UINT32_MAX || !boolean(field(obj, "k"), &decl->singleton) ||
        !small_nat(r, field(obj, "numMotives"), &decl->motives) ||
        !small_nat(r, field(obj, "numMinors"), &decl->minors))
        return bad(r);
    decl->rule_count = (uint32_t)rules->expr.len;
    if (decl->rule_count) {
        decl->rules = calloc(decl->rule_count, sizeof(*decl->rules));
        if (!decl->rules) return fk_fail(k, LEAN_RESOURCE, "recursor rules");
    }
    for (uint32_t i = 0; i < decl->rule_count; ++i) {
        Atom *row = rules->expr.elems[i];
        FastEquation *eq = &decl->rules[i];
        if (!object_fields(r, row, "ctor nfields rhs", "ctor nfields rhs") ||
            !small_nat(r, field(row, "nfields"), &eq->fields) ||
            !atom_name_at(r, field(row, "ctor"), &eq->constructor) ||
            !atom_expr_at(r, field(row, "rhs"), &eq->value))
            return false;
    }
    return !k->status;
}

static bool dispatch_single_decl(FastReader *r, FastDecl *decl) {
    FastKernel *k = r->k;
    fk_mark_exp_ref(k, decl->type);
    if (decl->value) fk_mark_exp_ref(k, decl->value);
    if (k->strat.decode_only) {
        ++k->checked;
        ++k->stats.decls_admitted;
        return true;
    }
    if (r->allow_parallel && !r->doubt.reason) {
        bool par_ok = (decl->kind == LD_THM || decl->kind == LD_OPAQUE);
        if (decl->kind == LD_DEF) {
            bool nat_op = (decl->params_count == 0u && decl->name < k->names_len &&
                           k->names[decl->name].parent == k->n_nat);
            bool lookup_op = (decl->params_count <= 1u && is_lookup_candidate(k, decl->type));
            par_ok = !nat_op && !lookup_op;
        }
        if (par_ok) return enqueue_thm_wave(r, decl);
    }
    if (decl->kind == LD_QUOT && r->wave_len && !flush_thm_wave(r)) return false;
    if (decl->kind == LD_QUOT && decl->ordinal) {
        uint8_t bit = (uint8_t)(1u << decl->ordinal);
        if (r->pending_quot & bit) {
            k->attempted_name = decl->name;
            return fk_fail(k, LEAN_REFUSE, "duplicate quotient record");
        }
        if (!fk_quot_record(k, decl)) { k->attempted_name = decl->name; return false; }
        if (k->quot_seen) k->quot_seen |= bit;
        else r->pending_quot |= bit;
        if (k->strat.per_declaration) k->remaining = k->strat.max_work;
        return true;
    }
    uint32_t before = k->decl_count;
    uint8_t before_quot = k->quot_seen;
    uint64_t before_work = k->work;
    uint64_t before_proofs = fk_proof_steps(k);
    k->diag_recording = k->strat.hash_input;
    k->diag_lhs = k->diag_rhs = FEXPR_NONE;
    bool ok = (decl->kind == LD_QUOT) ? fk_admit_quot(k, decl) : fk_admit_decl(k, decl);
    k->diag_recording = false;
    if (!ok) {
        k->attempted_name = decl->name;
        fk_restore(k, before, before_quot);
        return false;
    }
    if (decl->kind == LD_QUOT) {
        k->quot_seen |= r->pending_quot;
        r->pending_quot = 0;
    }
    if (k->decl_count > before) {
        ++k->checked;
        if (!record_root(k, decl->name, before_work, before_proofs)) return false;
        if (!k->strat.hash_input) {
            FastDecl *entry = &k->decls[before];
            if (entry->kind == LD_OPAQUE ||
                (entry->kind == LD_THM && (!k->version->reveals_theorems || decl->unmentioned)))
                entry->value = 0;
        }
    }
    if (k->strat.per_declaration) k->remaining = k->strat.max_work;
    return true;
}

static bool read_block_atom(FastReader *r, const char *kind, Atom *value) {
    LeanDeclKind dk;
    if (!strcmp(kind, "def")) dk = LD_DEF;
    else if (!strcmp(kind, "thm")) dk = LD_THM;
    else if (!strcmp(kind, "opaque")) dk = LD_OPAQUE;
    else if (!strcmp(kind, "axiom")) dk = LD_AXIOM;
    else if (!strcmp(kind, "quot")) dk = LD_QUOT;
    else if (!strcmp(kind, "inductive")) dk = LD_FAMILY;
    else return bad(r);

    if (dk != LD_FAMILY) {
        FastDecl decl;
        if (!read_decl_atom(r, &decl, dk, value)) {
            if (r->outside && r->wave_len && !flush_thm_wave(r)) return false;
            return skipped(r);
        }
        return dispatch_single_decl(r, &decl);
    }
    if (!object_fields(r, value, "types ctors recs", "types ctors recs")) return false;
    Atom *parts[3] = {array(field(value, "types")), array(field(value, "ctors")), array(field(value, "recs"))};
    size_t n = 0;
    for (size_t i = 0; i < 3; ++i) {
        if (!parts[i] || parts[i]->expr.len > UINT32_MAX - n) return bad(r);
        n += parts[i]->expr.len;
    }
    if (!parts[0]->expr.len || !parts[2]->expr.len) return bad(r);
    FastDecl *ds = calloc(n, sizeof(*ds));
    if (!ds) return fk_fail(r->k, LEAN_RESOURCE, "inductive block");
    uint32_t pos = 0;
    bool ok = true;
    for (uint32_t i = 0; ok && i < 3; ++i)
        for (uint32_t j = 0; ok && j < parts[i]->expr.len; ++j)
            ok = read_decl_atom(r, &ds[pos++], (LeanDeclKind)(LD_FAMILY + i), parts[i]->expr.elems[j]);
    if (ok) {
        if (r->k->strat.decode_only) {
            ++r->k->checked;
            r->k->stats.decls_admitted += n;
        } else {
            uint32_t before = r->k->decl_count;
            uint8_t before_quot = r->k->quot_seen;
            uint64_t before_work = r->k->work;
            uint64_t before_proofs = fk_proof_steps(r->k);
            r->k->diag_recording = r->k->strat.hash_input;
            r->k->diag_lhs = r->k->diag_rhs = FEXPR_NONE;
            ok = fk_admit_inductive(r->k, ds, (uint32_t)parts[0]->expr.len,
                                    (uint32_t)parts[1]->expr.len, (uint32_t)parts[2]->expr.len);
            r->k->diag_recording = false;
            if (!ok) {
                r->k->attempted_name = ds[0].name;
                fk_restore(r->k, before, before_quot);
            } else {
                if (r->k->decl_count > before) {
                    ++r->k->checked;
                    ok = record_root(r->k, ds[0].name, before_work, before_proofs);
                }
                if (ok && r->k->strat.per_declaration) r->k->remaining = r->k->strat.max_work;
            }
        }
    } else {
        if (r->outside && r->wave_len && !flush_thm_wave(r)) ok = false;
        else ok = skipped(r);
    }
    for (uint32_t i = 0; i < pos; ++i) free(ds[i].rules);
    free(ds);
    return ok;
}

static bool consume_atom(FastReader *r, Atom *a, size_t line) {
    FastKernel *k = r->k;
    k->line = line;
    Atom *obj = body(a, "JsonObject");
    if (r->unsupported_header) {
        if (field(a, "meta")) return bad(r);
        k->line = 1;
        return fk_fail(k, LEAN_DECLINE, "export version");
    }
    if (!obj || !obj->expr.len || obj->expr.len > 2) return bad(r);
    if (!r->meta) {
        if (obj->expr.len != 1 || !field(a, "meta")) return bad(r);
        const char *release = NULL;
        const LeanVersion *v = header_version(field(a, "meta"), &release);
        /* Even an unsupported edition has only one header. Preserve its
         * decline unless the next record contradicts that framing. */
        if (!v) { r->unsupported_header = true; return true; }
        if (k->decl_count && v != k->version)
            return fk_fail(k, LEAN_DECLINE, "export version");
        k->version = v;
        r->meta = true;
        r->explicit_safety = v->declares_features;
        return true;
    }
    if (obj->expr.len == 1) {
        Atom **kv = obj->expr.elems[0]->expr.elems;
        const char *kind = string(kv[1]);
        if (!kind || !strcmp(kind, "meta") || !strcmp(kind, "in") ||
            !strcmp(kind, "il") || !strcmp(kind, "ie"))
            return bad(r);
        return read_block_atom(r, kind, kv[2]) && !k->status;
    }
    if (!lean_json_entry(a)) return bad(r);
    uint64_t id;
    if (natural(field(a, "in"), &id)) {
        FName nm = 0;
        if (!read_name_atom(r, a, &nm)) return false;
        ++k->stats.names_read;
        return fk_id_table_append(k, &r->names, id, nm);
    }
    if (natural(field(a, "il"), &id)) {
        FLevel lv = 0;
        if (!read_level_atom(r, a, &lv)) return false;
        ++k->stats.levels_read;
        return fk_id_table_append(k, &r->levels, id, lv);
    }
    if (natural(field(a, "ie"), &id)) {
        FExpr ex = 0;
        if (!read_expr_atom(r, a, &ex))
            return false;
        ++k->stats.exprs_read;
        return fk_id_table_append(k, &r->exprs, id, ex);
    }
    return bad(r);
}

/* =========================================================================
 * Fast Single-Pass Compact Line Parser (>99.5% of Mathlib lines!)
 * ========================================================================= */

typedef struct { const uint8_t *p, *end; } Cur;

static inline __attribute__((always_inline)) bool c_lit(Cur *c, const char *s, size_t n) {
    if ((size_t)(c->end - c->p) < n || __builtin_memcmp(c->p, s, n)) return false;
    c->p += n;
    return true;
}

static inline __attribute__((always_inline)) bool c_u32(Cur *c, uint32_t *out) {
    const uint8_t *p = c->p, *end = c->end;
    if (__builtin_expect(p >= end, 0)) return false;
    uint32_t d0 = (uint32_t)(*p - '0');
    if (__builtin_expect(d0 > 9u, 0)) return false;
    ++p;
    if (d0 == 0u) {
        c->p = p;
        *out = 0u;
        return true;
    }
    uint32_t v = d0;
    const uint8_t *lim = p + 8 < end ? p + 8 : end;
    while (p < lim) {
        uint32_t d = (uint32_t)(*p - '0');
        if (d > 9u) { c->p = p; *out = v; return true; }
        v = v * 10u + d;
        ++p;
    }
    uint64_t v64 = v;
    while (p < end) {
        uint32_t d = (uint32_t)(*p - '0');
        if (d > 9u) break;
        v64 = v64 * 10u + d;
        if (v64 > UINT32_MAX) return false;
        ++p;
    }
    c->p = p;
    *out = (uint32_t)v64;
    return true;
}

static inline bool c_u64(Cur *c, uint64_t *out) {
    const uint8_t *p = c->p, *end = c->end;
    if (p >= end || (unsigned)(*p - '0') > 9u) return false;
    uint64_t v = (uint64_t)(*p++ - '0');
    if (v) {
        while (p < end && (unsigned)(*p - '0') <= 9u) {
            uint64_t dg = (uint64_t)(*p++ - '0');
            if (v > (UINT64_MAX - dg) / 10u) return false;
            v = v * 10u + dg;
        }
    }
    c->p = p;
    *out = v;
    return true;
}

static inline bool c_binder_info(Cur *c) {
    if (c->p >= c->end) return false;
    if (*c->p == 'd') return c_lit(c, "default", 7);
    if (*c->p == 's') return c_lit(c, "strictImplicit", 14);
    if (*c->p == 'i') return c_lit(c, "implicit", 8) || c_lit(c, "instImplicit", 12);
    return false;
}

#define LIT(s) c_lit(&c, (s), sizeof(s) - 1u)

static bool try_compact_line(FastReader *r, const uint8_t *line, size_t len, size_t line_no, bool *handled) {
    *handled = false;
    if (!r->meta || len < 14 || line[0] != '{' || line[1] != '"') return true;
    FastKernel *k = r->k;
    Cur c = {line, line + len};
    uint8_t c2 = line[2];

    /* 1. {"app":{"arg":A,"fn":F},"ie":ID} */
    if (c2 == 'a' && LIT("{\"app\":{\"arg\":")) {
        uint32_t arg_id, fn_id, ie_id;
        if (c_u32(&c, &arg_id) && LIT(",\"fn\":") && c_u32(&c, &fn_id) &&
            LIT("},\"ie\":") && c_u32(&c, &ie_id) && c.p + 1 == c.end && *c.p == '}') {
            *handled = true;
            k->line = line_no;
            FExpr fn, arg;
            if (!lookup_expr(r, fn_id, &fn) || !lookup_expr(r, arg_id, &arg)) return false;
            FExpr ex = exp_mk_binop(k, FE_APP, fn, arg);
            ++k->stats.exprs_read;
            return ex && append_id_fast(k, &r->exprs, ie_id, ex);
        }
        return true;
    }

    /* 2. {"forallE":{"binderInfo":"...","body":B,"name":N,"type":T},"ie":ID} */
    if (c2 == 'f' && LIT("{\"forallE\":{\"binderInfo\":\"")) {
        uint32_t bd_id, nm_id, ty_id, ie_id;
        if (c_binder_info(&c) && LIT("\",\"body\":") && c_u32(&c, &bd_id) &&
            LIT(",\"name\":") && c_u32(&c, &nm_id) &&
            LIT(",\"type\":") && c_u32(&c, &ty_id) &&
            LIT("},\"ie\":") && c_u32(&c, &ie_id) && c.p + 1 == c.end && *c.p == '}') {
            *handled = true;
            k->line = line_no;
            FName nm; FExpr ty, bd;
            if (!lookup_name(r, nm_id, &nm) || !lookup_expr(r, ty_id, &ty) || !lookup_expr(r, bd_id, &bd))
                return false;
            FExpr ex = exp_mk_binop(k, FE_PI, ty, bd);
            ++k->stats.exprs_read;
            return ex && append_id_fast(k, &r->exprs, ie_id, ex);
        }
        return true;
    }

    /* 3. {"const":{"name":N,"us":[...]},"ie":ID} */
    if (c2 == 'c' && LIT("{\"const\":{\"name\":")) {
        uint32_t nm_id, ie_id, us_ids[8], uc = 0;
        if (c_u32(&c, &nm_id) && LIT(",\"us\":[")) {
            bool ok = true;
            if (!LIT("]")) {
                for (;;) {
                    if (uc >= 8 || !c_u32(&c, &us_ids[uc++])) { ok = false; break; }
                    if (LIT("]")) break;
                    if (!LIT(",")) { ok = false; break; }
                }
            }
            if (ok && LIT("},\"ie\":") && c_u32(&c, &ie_id) && c.p + 1 == c.end && *c.p == '}') {
                *handled = true;
                k->line = line_no;
                FName nm;
                if (!lookup_name(r, nm_id, &nm)) return false;
                FLevel us[8];
                for (uint32_t i = 0; i < uc; ++i)
                    if (!lookup_level(r, us_ids[i], &us[i])) return false;
                FExpr ex = exp_mk_const_fast(k, nm, us, uc);
                ++k->stats.exprs_read;
                return ex && append_id_fast(k, &r->exprs, ie_id, ex);
            }
        }
        return true;
    }

    /* 4. {"bvar":I,"ie":ID} */
    if (c2 == 'b' && LIT("{\"bvar\":")) {
        uint32_t idx, ie_id;
        if (c_u32(&c, &idx) && idx < UINT32_MAX && LIT(",\"ie\":") && c_u32(&c, &ie_id) &&
            c.p + 1 == c.end && *c.p == '}') {
            *handled = true;
            k->line = line_no;
            FExpr ex = exp_mk_bvar_fast(k, idx);
            ++k->stats.exprs_read;
            return ex && append_id_fast(k, &r->exprs, ie_id, ex);
        }
        return true;
    }

    /* 5. {"ie":ID, ...} -> lam, sort, letE, proj, natVal */
    if (c2 == 'i' && line[3] == 'e' && LIT("{\"ie\":")) {
        uint32_t ie_id;
        if (!c_u32(&c, &ie_id)) return true;
        if (LIT(",\"lam\":{\"binderInfo\":\"")) {
            uint32_t bd_id, nm_id, ty_id;
            if (c_binder_info(&c) && LIT("\",\"body\":") && c_u32(&c, &bd_id) &&
                LIT(",\"name\":") && c_u32(&c, &nm_id) &&
                LIT(",\"type\":") && c_u32(&c, &ty_id) && LIT("}}") && c.p == c.end) {
                *handled = true;
                k->line = line_no;
                FName nm; FExpr ty, bd;
                if (!lookup_name(r, nm_id, &nm) || !lookup_expr(r, ty_id, &ty) || !lookup_expr(r, bd_id, &bd))
                    return false;
                FExpr ex = exp_mk_binop(k, FE_LAM, ty, bd);
                ++k->stats.exprs_read;
                return ex && append_id_fast(k, &r->exprs, ie_id, ex);
            }
            return true;
        }
        if (LIT(",\"sort\":")) {
            uint32_t lv_id;
            if (c_u32(&c, &lv_id) && c.p + 1 == c.end && *c.p == '}') {
                *handled = true;
                k->line = line_no;
                FLevel lv;
                if (!lookup_level(r, lv_id, &lv)) return false;
                FExpr ex = exp_mk_sort_fast(k, lv);
                ++k->stats.exprs_read;
                return ex && append_id_fast(k, &r->exprs, ie_id, ex);
            }
            return true;
        }
        if (LIT(",\"proj\":{\"idx\":")) {
            uint32_t idx, obj_id, tn_id;
            if (c_u32(&c, &idx) && idx < UINT32_MAX && LIT(",\"struct\":") && c_u32(&c, &obj_id) &&
                LIT(",\"typeName\":") && c_u32(&c, &tn_id) && LIT("}}") && c.p == c.end) {
                *handled = true;
                k->line = line_no;
                FName tn; FExpr obj;
                if (!lookup_name(r, tn_id, &tn) || !lookup_expr(r, obj_id, &obj)) return false;
                FExpr ex = exp_mk_proj_fast(k, tn, idx, obj);
                ++k->stats.exprs_read;
                return ex && append_id_fast(k, &r->exprs, ie_id, ex);
            }
            return true;
        }
        if (LIT(",\"letE\":{\"body\":")) {
            uint32_t bd_id, nm_id, ty_id, val_id;
            if (c_u32(&c, &bd_id) && LIT(",\"name\":") && c_u32(&c, &nm_id) &&
                LIT(",\"nondep\":") && (LIT("false") || LIT("true")) &&
                LIT(",\"type\":") && c_u32(&c, &ty_id) &&
                LIT(",\"value\":") && c_u32(&c, &val_id) && LIT("}}") && c.p == c.end) {
                *handled = true;
                k->line = line_no;
                FName nm; FExpr ty, val, bd;
                if (!lookup_name(r, nm_id, &nm) || !lookup_expr(r, ty_id, &ty) ||
                    !lookup_expr(r, val_id, &val) || !lookup_expr(r, bd_id, &bd))
                    return false;
                FExpr ex = exp_mk_let_fast(k, ty, val, bd);
                ++k->stats.exprs_read;
                return ex && append_id_fast(k, &r->exprs, ie_id, ex);
            }
            return true;
        }
        if (LIT(",\"natVal\":\"")) {
            const uint8_t *start = c.p;
            while (c.p < c.end && (unsigned)(*c.p - '0') <= 9u) ++c.p;
            size_t dlen = (size_t)(c.p - start);
            if (dlen > 0 && c.p + 2 == c.end && c.p[0] == '"' && c.p[1] == '}') {
                *handled = true;
                k->line = line_no;
                FExpr ex = fk_mk_nat_str(k, (const char *)start, dlen, 0);
                ++k->stats.exprs_read;
                return ex && append_id_fast(k, &r->exprs, ie_id, ex);
            }
            return true;
        }
        return true;
    }

    /* 6. {"in":ID,"str":{"pre":P,"str":"..."}} / {"in":ID,"num":{"i":I,"pre":P}} */
    if (c2 == 'i' && line[3] == 'n' && LIT("{\"in\":")) {
        uint32_t id, pre;
        if (!c_u32(&c, &id)) return true;
        if (LIT(",\"str\":{\"pre\":")) {
            if (c_u32(&c, &pre) && LIT(",\"str\":\"")) {
                const uint8_t *start = c.p;
                while (c.p < c.end && *c.p != '"') {
                    uint8_t ch = *c.p;
                    if (ch == '\\' || ch < 32 || ch >= 127) return true;
                    ++c.p;
                }
                size_t slen = (size_t)(c.p - start);
                if (c.p + 3 == c.end && c.p[0] == '"' && c.p[1] == '}' && c.p[2] == '}') {
                    *handled = true;
                    k->line = line_no;
                    FName pnm;
                    if (!lookup_name(r, pre, &pnm)) return false;
                    FName nm = fk_name_str(k, pnm, (const char *)start, slen);
                    ++k->stats.names_read;
                    return !k->status && append_id_fast(k, &r->names, id, nm);
                }
            }
            return true;
        }
        if (LIT(",\"num\":{\"i\":")) {
            uint64_t nv;
            if (c_u64(&c, &nv) && nv <= (uint64_t)INT64_MAX &&
                LIT(",\"pre\":") && c_u32(&c, &pre) && LIT("}}") && c.p == c.end) {
                *handled = true;
                k->line = line_no;
                FName pnm;
                if (!lookup_name(r, pre, &pnm)) return false;
                FName nm = fk_name_num(k, pnm, nv);
                ++k->stats.names_read;
                return !k->status && append_id_fast(k, &r->names, id, nm);
            }
            return true;
        }
        return true;
    }

    /* 7. {"il":ID,"param":N} / succ / max / imax */
    if (c2 == 'i' && line[3] == 'l' && LIT("{\"il\":")) {
        uint32_t id;
        if (!c_u32(&c, &id)) return true;
        if (LIT(",\"param\":")) {
            uint32_t nid;
            if (c_u32(&c, &nid) && c.p + 1 == c.end && *c.p == '}') {
                *handled = true;
                k->line = line_no;
                FName nm;
                if (!lookup_name(r, nid, &nm)) return false;
                FLevel lv = fk_lvl_param(k, nm);
                ++k->stats.levels_read;
                return !k->status && append_id_fast(k, &r->levels, id, lv);
            }
            return true;
        }
        if (LIT(",\"succ\":")) {
            uint32_t lid;
            if (c_u32(&c, &lid) && c.p + 1 == c.end && *c.p == '}') {
                *handled = true;
                k->line = line_no;
                FLevel sub;
                if (!lookup_level(r, lid, &sub)) return false;
                FLevel lv = fk_lvl_succ(k, sub);
                ++k->stats.levels_read;
                return !k->status && append_id_fast(k, &r->levels, id, lv);
            }
            return true;
        }
        bool is_max = LIT(",\"max\":[");
        if (is_max || LIT(",\"imax\":[")) {
            uint32_t a_id, b_id;
            if (c_u32(&c, &a_id) && LIT(",") && c_u32(&c, &b_id) && LIT("]}") && c.p == c.end) {
                *handled = true;
                k->line = line_no;
                FLevel la, lb;
                if (!lookup_level(r, a_id, &la) || !lookup_level(r, b_id, &lb)) return false;
                FLevel lv = is_max ? fk_lvl_max(k, la, lb) : fk_lvl_imax(k, la, lb);
                ++k->stats.levels_read;
                return !k->status && append_id_fast(k, &r->levels, id, lv);
            }
        }
        return true;
    }

    /* 8. Compact {"thm":{"all":[...],"levelParams":[...],"name":N,"type":T,"value":V}} */
    if (c2 == 't' && LIT("{\"thm\":{\"all\":[")) {
        uint32_t all_ids[4], ac = 0, lp_ids[8], lc = 0, nm_id, ty_id, val_id;
        bool ok = true;
        if (!LIT("]")) {
            for (;;) {
                if (ac >= 4 || !c_u32(&c, &all_ids[ac++])) { ok = false; break; }
                if (LIT("]")) break;
                if (!LIT(",")) { ok = false; break; }
            }
        }
        if (ok && LIT(",\"levelParams\":[")) {
            if (!LIT("]")) {
                for (;;) {
                    if (lc >= 8 || !c_u32(&c, &lp_ids[lc++])) { ok = false; break; }
                    if (LIT("]")) break;
                    if (!LIT(",")) { ok = false; break; }
                }
            }
            if (ok && LIT(",\"name\":") && c_u32(&c, &nm_id) &&
                LIT(",\"type\":") && c_u32(&c, &ty_id) &&
                LIT(",\"value\":") && c_u32(&c, &val_id) && LIT("}}") && c.p == c.end) {
                *handled = true;
                k->line = line_no;
                FastDecl decl = {.kind = LD_THM};
                FName all_nm[4], lp_nm[8];
                if (!lookup_name(r, nm_id, &decl.name) ||
                    !lookup_expr(r, ty_id, &decl.type) ||
                    !lookup_expr(r, val_id, &decl.value))
                    return false;
                for (uint32_t i = 0; i < ac; ++i)
                    if (!lookup_name(r, all_ids[i], &all_nm[i])) return false;
                for (uint32_t i = 0; i < lc; ++i)
                    if (!lookup_name(r, lp_ids[i], &lp_nm[i])) return false;
                decl.params_count = lc;
                decl.params_off = lc ? fk_push_names(k, lp_nm, lc) : 0;
                decl.members_count = ac;
                decl.members_off = ac ? fk_push_names(k, all_nm, ac) : 0;
                if (k->status || !check_params_valid(r, decl.name, decl.params_off, decl.params_count)) return false;
                return dispatch_single_decl(r, &decl);
            }
        }
        return true;
    }

    /* 9. Compact {"def":{"all":[...],"hints":...,"levelParams":[...],"name":N,"safety":"safe","type":T,"value":V}} */
    if (c2 == 'd' && LIT("{\"def\":{\"all\":[")) {
        uint32_t all_ids[4], ac = 0, lp_ids[8], lc = 0, nm_id, ty_id, val_id, rh = 0;
        uint64_t height_v = 0;
        bool ok = true;
        if (!LIT("]")) {
            for (;;) {
                if (ac >= 4 || !c_u32(&c, &all_ids[ac++])) { ok = false; break; }
                if (LIT("]")) break;
                if (!LIT(",")) { ok = false; break; }
            }
        }
        if (ok && LIT(",\"hints\":")) {
            if (LIT("\"abbrev\"")) height_v = LEAN_ABBREVIATION;
            else if (LIT("\"opaque\"")) height_v = 0;
            else if (LIT("{\"regular\":") && c_u32(&c, &rh) && LIT("}")) height_v = rh;
            else ok = false;
        } else {
            ok = false;
        }
        if (ok && LIT(",\"levelParams\":[")) {
            if (!LIT("]")) {
                for (;;) {
                    if (lc >= 8 || !c_u32(&c, &lp_ids[lc++])) { ok = false; break; }
                    if (LIT("]")) break;
                    if (!LIT(",")) { ok = false; break; }
                }
            }
            if (ok && LIT(",\"name\":") && c_u32(&c, &nm_id) &&
                LIT(",\"safety\":\"safe\",\"type\":") && c_u32(&c, &ty_id) &&
                LIT(",\"value\":") && c_u32(&c, &val_id) && LIT("}}") && c.p == c.end) {
                *handled = true;
                k->line = line_no;
                FastDecl decl = {.kind = LD_DEF, .height = height_v};
                FName all_nm[4], lp_nm[8];
                if (!lookup_name(r, nm_id, &decl.name) ||
                    !lookup_expr(r, ty_id, &decl.type) ||
                    !lookup_expr(r, val_id, &decl.value))
                    return false;
                for (uint32_t i = 0; i < ac; ++i)
                    if (!lookup_name(r, all_ids[i], &all_nm[i])) return false;
                for (uint32_t i = 0; i < lc; ++i)
                    if (!lookup_name(r, lp_ids[i], &lp_nm[i])) return false;
                decl.params_count = lc;
                decl.params_off = lc ? fk_push_names(k, lp_nm, lc) : 0;
                decl.members_count = ac;
                decl.members_off = ac ? fk_push_names(k, all_nm, ac) : 0;
                if (k->status || !check_params_valid(r, decl.name, decl.params_off, decl.params_count)) return false;
                return dispatch_single_decl(r, &decl);
            }
        }
        return true;
    }

    return true;
}
#undef LIT

/* =========================================================================
 * Zero-memchr Single-Pass Direct-Buffer Streaming Fast Path (>99% of lines!)
 * ========================================================================= */
static inline __attribute__((always_inline)) bool s_lit(const uint8_t **pp, const char *s, size_t n) {
    if (__builtin_memcmp(*pp, s, n)) return false;
    *pp += n;
    return true;
}

static inline __attribute__((always_inline)) bool s_u32(const uint8_t **pp, uint32_t *out) {
    const uint8_t *p = *pp;
    uint32_t d0 = (uint32_t)(*p - '0');
    if (__builtin_expect(d0 > 9u, 0)) return false;
    if (__builtin_expect(d0 == 0u, 0)) {
        if (__builtin_expect((uint32_t)(p[1] - '0') <= 9u, 0)) return false;
        *pp = p + 1; *out = 0u; return true;
    }
#if defined(__BYTE_ORDER__) && __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__
    uint32_t w0;
    memcpy(&w0, p, 4);
    if (((w0 & 0xF0F0F0F0u) == 0x30303030u) && (((w0 + 0x06060606u) & 0x40404040u) == 0u)) {
        uint32_t d = w0 & 0x0F0F0F0Fu;
        d = (d & 0x00FF00FFu) * 10u + ((d >> 8) & 0x00FF00FFu);
        uint32_t v = (d & 0xFFFFu) * 100u + (d >> 16);
        p += 4;
        uint32_t w1;
        memcpy(&w1, p, 4);
        if (((w1 & 0xF0F0F0F0u) == 0x30303030u) && (((w1 + 0x06060606u) & 0x40404040u) == 0u)) {
            uint32_t d2 = w1 & 0x0F0F0F0Fu;
            d2 = (d2 & 0x00FF00FFu) * 10u + ((d2 >> 8) & 0x00FF00FFu);
            v = v * 10000u + ((d2 & 0xFFFFu) * 100u + (d2 >> 16));
            p += 4;
            uint32_t dx = (uint32_t)(*p - '0');
            if (dx <= 9u) {
                v = v * 10u + dx;
                ++p;
                if (__builtin_expect((uint32_t)(*p - '0') <= 9u, 0)) return false;
            }
            *pp = p; *out = v; return true;
        }
        uint32_t dx = (uint32_t)(*p - '0');
        if (dx <= 9u) {
            v = v * 10u + dx; ++p;
            dx = (uint32_t)(*p - '0');
            if (dx <= 9u) {
                v = v * 10u + dx; ++p;
                dx = (uint32_t)(*p - '0');
                if (dx <= 9u) { v = v * 10u + dx; ++p; }
            }
        }
        *pp = p; *out = v; return true;
    }
    uint32_t v = d0;
    ++p;
    uint32_t dx = (uint32_t)(*p - '0');
    if (dx <= 9u) {
        v = v * 10u + dx; ++p;
        dx = (uint32_t)(*p - '0');
        if (dx <= 9u) { v = v * 10u + dx; ++p; }
    }
    *pp = p; *out = v; return true;
#else
    ++p;
    uint32_t v = d0;
    for (int i = 0; i < 8; ++i) {
        uint32_t d = (uint32_t)(*p - '0');
        if (d > 9u) { *pp = p; *out = v; return true; }
        v = v * 10u + d;
        ++p;
    }
    if (__builtin_expect((uint32_t)(*p - '0') <= 9u, 0)) return false;
    *pp = p; *out = v; return true;
#endif
}

static inline __attribute__((always_inline)) bool s_binder_info(const uint8_t **pp) {
    uint8_t c = **pp;
    if (c == 'd') return s_lit(pp, "default", 7);
    if (c == 'i') return s_lit(pp, "implicit", 8) || s_lit(pp, "instImplicit", 12);
    if (c == 's') return s_lit(pp, "strictImplicit", 14);
    return false;
}

#define SLIT(s) s_lit(&p, (s), sizeof(s) - 1u)

static __attribute__((noinline)) const uint8_t *stream_const_multi(
        FastReader *r, const uint8_t *p, uint32_t nm_id, uint32_t u0_id, size_t line_no, bool *ok_out) {
    FastKernel *k = r->k;
    uint32_t us_ids[6], uc = 1u;
    us_ids[0] = u0_id;
    for (;;) {
        if (uc >= 6u || !s_u32(&p, &us_ids[uc++])) return NULL;
        if (*p == ']') { ++p; break; }
        if (*p != ',') return NULL;
        ++p;
    }
    uint32_t ie_id;
    if (s_lit(&p, "},\"ie\":", 7) && s_u32(&p, &ie_id) && p[0] == '}' && p[1] == '\n') {
        k->line = line_no;
        FName nm = 0;
        if (!lookup_name(r, nm_id, &nm)) { *ok_out = false; return NULL; }
        FLevel us[6];
        for (uint32_t i = 0; i < uc; ++i)
            if (!lookup_level(r, us_ids[i], &us[i])) { *ok_out = false; return NULL; }
        FExpr ex = exp_mk_const_fast(k, nm, us, uc);
        ++k->stats.exprs_read;
        if (!ex || !append_id_fast(k, &r->exprs, ie_id, ex)) { *ok_out = false; return NULL; }
        return p + 2;
    }
    return NULL;
}

static const uint8_t *try_compact_stream(FastReader *r, const uint8_t *p, size_t line_no, bool *ok_out) {
    if (__builtin_expect(p[0] != '{' || p[1] != '"' || !r->k->remaining, 0)) return NULL;
    FastKernel *k = r->k;
    uint8_t c2 = p[2];

    if (c2 == 'a' && (p += 3, SLIT("pp\":{\"arg\":"))) {
        uint32_t arg_id, fn_id, ie_id;
        if (s_u32(&p, &arg_id) && SLIT(",\"fn\":") && s_u32(&p, &fn_id) &&
            SLIT("},\"ie\":") && s_u32(&p, &ie_id) && p[0] == '}' && p[1] == '\n') {
            k->line = line_no;
            FExpr fn = 0, arg = 0;
            if (!lookup_expr(r, fn_id, &fn) || !lookup_expr(r, arg_id, &arg)) { *ok_out = false; return NULL; }
            FExpr ex = exp_mk_binop(k, FE_APP, fn, arg);
            ++k->stats.exprs_read;
            if (!ex || !append_id_fast(k, &r->exprs, ie_id, ex)) { *ok_out = false; return NULL; }
            return p + 2;
        }
        return NULL;
    }

    if (c2 == 'c' && (p += 3, SLIT("onst\":{\"name\":"))) {
        uint32_t nm_id, ie_id;
        if (s_u32(&p, &nm_id) && SLIT(",\"us\":[")) {
            if (*p == ']') {
                ++p;
                if (SLIT("},\"ie\":") && s_u32(&p, &ie_id) && p[0] == '}' && p[1] == '\n') {
                    k->line = line_no;
                    FName nm = 0;
                    if (!lookup_name(r, nm_id, &nm)) { *ok_out = false; return NULL; }
                    FExpr ex = exp_mk_const_fast(k, nm, NULL, 0u);
                    ++k->stats.exprs_read;
                    if (!ex || !append_id_fast(k, &r->exprs, ie_id, ex)) { *ok_out = false; return NULL; }
                    return p + 2;
                }
                return NULL;
            }
            uint32_t u0_id;
            if (!s_u32(&p, &u0_id)) return NULL;
            if (*p == ']') {
                ++p;
                if (SLIT("},\"ie\":") && s_u32(&p, &ie_id) && p[0] == '}' && p[1] == '\n') {
                    k->line = line_no;
                    FName nm = 0; FLevel u0 = 0;
                    if (!lookup_name(r, nm_id, &nm) || !lookup_level(r, u0_id, &u0)) { *ok_out = false; return NULL; }
                    FExpr ex = exp_mk_const_fast(k, nm, &u0, 1u);
                    ++k->stats.exprs_read;
                    if (!ex || !append_id_fast(k, &r->exprs, ie_id, ex)) { *ok_out = false; return NULL; }
                    return p + 2;
                }
                return NULL;
            }
            if (*p == ',') return stream_const_multi(r, p + 1, nm_id, u0_id, line_no, ok_out);
        }
        return NULL;
    }

    if (c2 == 'f' && (p += 3, SLIT("orallE\":{\"binderInfo\":\""))) {
        uint32_t bd_id, nm_id, ty_id, ie_id;
        if (s_binder_info(&p) && SLIT("\",\"body\":") && s_u32(&p, &bd_id) &&
            SLIT(",\"name\":") && s_u32(&p, &nm_id) &&
            SLIT(",\"type\":") && s_u32(&p, &ty_id) &&
            SLIT("},\"ie\":") && s_u32(&p, &ie_id) && p[0] == '}' && p[1] == '\n') {
            k->line = line_no;
            FName nm; FExpr ty, bd;
            if (!lookup_name(r, nm_id, &nm) || !lookup_expr(r, ty_id, &ty) || !lookup_expr(r, bd_id, &bd)) {
                *ok_out = false; return NULL;
            }
            FExpr ex = exp_mk_binop(k, FE_PI, ty, bd);
            ++k->stats.exprs_read;
            if (!ex || !append_id_fast(k, &r->exprs, ie_id, ex)) { *ok_out = false; return NULL; }
            return p + 2;
        }
        return NULL;
    }

    if (c2 == 'i' && p[3] == 'e' && SLIT("{\"ie\":")) {
        uint32_t ie_id;
        if (!s_u32(&p, &ie_id)) return NULL;
        if (SLIT(",\"lam\":{\"binderInfo\":\"")) {
            uint32_t bd_id, nm_id, ty_id;
            if (s_binder_info(&p) && SLIT("\",\"body\":") && s_u32(&p, &bd_id) &&
                SLIT(",\"name\":") && s_u32(&p, &nm_id) &&
                SLIT(",\"type\":") && s_u32(&p, &ty_id) && p[0] == '}' && p[1] == '}' && p[2] == '\n') {
                k->line = line_no;
                FName nm; FExpr ty, bd;
                if (!lookup_name(r, nm_id, &nm) || !lookup_expr(r, ty_id, &ty) || !lookup_expr(r, bd_id, &bd)) {
                    *ok_out = false; return NULL;
                }
                FExpr ex = exp_mk_binop(k, FE_LAM, ty, bd);
                ++k->stats.exprs_read;
                if (!ex || !append_id_fast(k, &r->exprs, ie_id, ex)) { *ok_out = false; return NULL; }
                return p + 3;
            }
            return NULL;
        }
        if (SLIT(",\"sort\":")) {
            uint32_t lv_id;
            if (s_u32(&p, &lv_id) && p[0] == '}' && p[1] == '\n') {
                k->line = line_no;
                FLevel lv = 0;
                if (!lookup_level(r, lv_id, &lv)) { *ok_out = false; return NULL; }
                FExpr ex = exp_mk_sort_fast(k, lv);
                ++k->stats.exprs_read;
                if (!ex || !append_id_fast(k, &r->exprs, ie_id, ex)) { *ok_out = false; return NULL; }
                return p + 2;
            }
            return NULL;
        }
        if (SLIT(",\"proj\":{\"idx\":")) {
            uint32_t idx, obj_id, tn_id;
            if (s_u32(&p, &idx) && SLIT(",\"struct\":") && s_u32(&p, &obj_id) &&
                SLIT(",\"typeName\":") && s_u32(&p, &tn_id) && p[0] == '}' && p[1] == '}' && p[2] == '\n') {
                k->line = line_no;
                FName tn; FExpr obj;
                if (!lookup_name(r, tn_id, &tn) || !lookup_expr(r, obj_id, &obj)) { *ok_out = false; return NULL; }
                FExpr ex = exp_mk_proj_fast(k, tn, idx, obj);
                ++k->stats.exprs_read;
                if (!ex || !append_id_fast(k, &r->exprs, ie_id, ex)) { *ok_out = false; return NULL; }
                return p + 3;
            }
            return NULL;
        }
        if (SLIT(",\"letE\":{\"body\":")) {
            uint32_t bd_id, nm_id, ty_id, val_id;
            if (s_u32(&p, &bd_id) && SLIT(",\"name\":") && s_u32(&p, &nm_id) &&
                SLIT(",\"nondep\":") && (SLIT("false") || SLIT("true")) &&
                SLIT(",\"type\":") && s_u32(&p, &ty_id) &&
                SLIT(",\"value\":") && s_u32(&p, &val_id) && p[0] == '}' && p[1] == '}' && p[2] == '\n') {
                k->line = line_no;
                FName nm; FExpr ty, val, bd;
                if (!lookup_name(r, nm_id, &nm) || !lookup_expr(r, ty_id, &ty) ||
                    !lookup_expr(r, val_id, &val) || !lookup_expr(r, bd_id, &bd)) {
                    *ok_out = false; return NULL;
                }
                FExpr ex = exp_mk_let_fast(k, ty, val, bd);
                ++k->stats.exprs_read;
                if (!ex || !append_id_fast(k, &r->exprs, ie_id, ex)) { *ok_out = false; return NULL; }
                return p + 3;
            }
            return NULL;
        }
        return NULL;
    }

    if (c2 == 'b' && SLIT("{\"bvar\":")) {
        uint32_t idx, ie_id;
        if (s_u32(&p, &idx) && SLIT(",\"ie\":") && s_u32(&p, &ie_id) && p[0] == '}' && p[1] == '\n') {
            k->line = line_no;
            FExpr ex = exp_mk_bvar_fast(k, idx);
            ++k->stats.exprs_read;
            if (!ex || !append_id_fast(k, &r->exprs, ie_id, ex)) { *ok_out = false; return NULL; }
            return p + 2;
        }
        return NULL;
    }

    if (c2 == 'i' && p[3] == 'n' && SLIT("{\"in\":")) {
        uint32_t id, pre;
        if (!s_u32(&p, &id)) return NULL;
        if (SLIT(",\"str\":{\"pre\":") && s_u32(&p, &pre) && SLIT(",\"str\":\"")) {
            const uint8_t *start = p, *lim = p + 64;
            while (p < lim && *p != '"') {
                uint8_t ch = *p;
                if (ch == '\\' || ch < 32 || ch >= 127) return NULL;
                ++p;
            }
            if (p < lim && p[0] == '"' && p[1] == '}' && p[2] == '}' && p[3] == '\n') {
                k->line = line_no;
                FName pnm;
                if (!lookup_name(r, pre, &pnm)) { *ok_out = false; return NULL; }
                FName nm = fk_name_str(k, pnm, (const char *)start, (size_t)(p - start));
                ++k->stats.names_read;
                if (k->status || !append_id_fast(k, &r->names, id, nm)) { *ok_out = false; return NULL; }
                return p + 4;
            }
        }
        return NULL;
    }

    if (c2 == 'i' && p[3] == 'l' && SLIT("{\"il\":")) {
        uint32_t id;
        if (!s_u32(&p, &id)) return NULL;
        if (SLIT(",\"param\":")) {
            uint32_t nid;
            if (s_u32(&p, &nid) && p[0] == '}' && p[1] == '\n') {
                k->line = line_no;
                FName nm = 0;
                if (!lookup_name(r, nid, &nm)) { *ok_out = false; return NULL; }
                FLevel lv = fk_lvl_param(k, nm);
                ++k->stats.levels_read;
                if (k->status || !append_id_fast(k, &r->levels, id, lv)) { *ok_out = false; return NULL; }
                return p + 2;
            }
            return NULL;
        }
        if (SLIT(",\"succ\":")) {
            uint32_t lid;
            if (s_u32(&p, &lid) && p[0] == '}' && p[1] == '\n') {
                k->line = line_no;
                FLevel sub = 0;
                if (!lookup_level(r, lid, &sub)) { *ok_out = false; return NULL; }
                FLevel lv = fk_lvl_succ(k, sub);
                ++k->stats.levels_read;
                if (k->status || !append_id_fast(k, &r->levels, id, lv)) { *ok_out = false; return NULL; }
                return p + 2;
            }
            return NULL;
        }
        bool is_max = SLIT(",\"max\":[");
        if (is_max || SLIT(",\"imax\":[")) {
            uint32_t a_id, b_id;
            if (s_u32(&p, &a_id) && *p == ',' && (++p, s_u32(&p, &b_id)) &&
                p[0] == ']' && p[1] == '}' && p[2] == '\n') {
                k->line = line_no;
                FLevel la, lb;
                if (!lookup_level(r, a_id, &la) || !lookup_level(r, b_id, &lb)) { *ok_out = false; return NULL; }
                FLevel lv = is_max ? fk_lvl_max(k, la, lb) : fk_lvl_imax(k, la, lb);
                ++k->stats.levels_read;
                if (k->status || !append_id_fast(k, &r->levels, id, lv)) { *ok_out = false; return NULL; }
                return p + 3;
            }
        }
        return NULL;
    }

    return NULL;
}
#undef SLIT

static bool process_line(FastReader *r, const uint8_t *raw, size_t len, size_t line_no) {
    r->k->line = line_no;
    if (!fk_tick(r->k)) return false;
    while (len && (raw[len - 1] == '\n' || raw[len - 1] == '\r')) --len;
    bool handled = false;
    if (!try_compact_line(r, raw, len, line_no, &handled)) return false;
    if (handled) return true;
    Arena arena;
    arena_init(&arena);
    Atom *val = NULL;
    CettaJsonRuntimeV1Status st = CETTA_JSON_RUNTIME_V1_OK;
    bool ok = cetta_json_direct_v1_parse(&arena, raw, len, true, false, 0, &val, &st, NULL, 0);
    if (ok) ok = consume_atom(r, val, line_no);
    else if (r->unsupported_header && st != CETTA_JSON_RUNTIME_V1_ALLOCATION_FAILURE) {
        r->k->line = 1;
        fk_fail(r->k, LEAN_DECLINE, "export version");
    }
    arena_free(&arena);
    if (!ok && !r->k->status) {
        r->k->line = line_no;
        if (st == CETTA_JSON_RUNTIME_V1_ALLOCATION_FAILURE) fk_fail(r->k, LEAN_RESOURCE, "read input");
        else fk_fail(r->k, LEAN_REFUSE, "malformed JSON");
    }
    return ok;
}

/* =========================================================================
 * Direct LEANB001 Compact Binary Reader (native/mam/cetta_qdag_{frame,bank}.h)
 * ========================================================================= */

#define FK_LEANB_PROFILE "LEANB001"
enum { FK_Q_NAMES = 0, FK_Q_LEVELS = 1, FK_Q_EXPRS = 2, FK_Q_SORTS = 3 };
enum {
    QR_END = 0x00, QR_NAME, QR_NUMBER, QR_PARAM, QR_SUCC, QR_MAX, QR_IMAX, QR_VAR,
    QR_SORT, QR_CONST, QR_LET, QR_NAT, QR_STRING, QR_BYTES, QR_LARGE_NUMBER, QR_LATER_ENTRY,
    QR_APP = 0x20, QR_LAM = 0x28, QR_PI = 0x30, QR_PROJ = 0x38, QR_SMALL_VAR = 0x3C,
    QR_META = 0x40, QR_DEF, QR_THM, QR_OPAQUE, QR_AXIOM, QR_QUOT, QR_INDUCTIVE, QR_LATER_BLOCK,
    QR_NONE = 0x50, QR_SAVE = 0x80
};

typedef struct {
    FastReader           *r;
    FILE                 *input;
    CettaNativeSha256    *digest;
    CettaQdagFrameReader  frames;
    CettaQdagSort         sorts[FK_Q_SORTS];
    char                 *text;
    size_t                room;
} FastCompact;

/* Store non-zero handles in QDAG bank/stack (levels encoded as lv + 1). */
static inline void *q_held(uint32_t x) { return (void *)(uintptr_t)x; }
static inline uint32_t q_val(const void *p) { return (uint32_t)(uintptr_t)p; }

static bool q_open_sorts(FastCompact *c) {
    const CettaQdagHeader *h = &c->frames.hdr;
    FastKernel *k = c->r->k;
    static const uint8_t prof[sizeof h->profile_id] = FK_LEANB_PROFILE;
    if (memcmp(h->profile_id, prof, sizeof prof))
        return memcmp(h->profile_id, FK_LEANB_PROFILE, 5) ? bad(c->r) : fk_fail(k, LEAN_DECLINE, "export version");
    if (h->policy || h->flags) return fk_fail(k, LEAN_DECLINE, "export version");
    if (h->nsorts != FK_Q_SORTS) return bad(c->r);
    cetta_qdag_sorts_init(c->sorts, h);
    return (cetta_qdag_bank_save(&c->sorts[FK_Q_NAMES], q_held(FNAME_ANON), NULL) &&
            cetta_qdag_bank_save(&c->sorts[FK_Q_LEVELS], q_held(1u), NULL)) ||
        fk_fail(k, LEAN_RESOURCE, "export record");
}

static bool q_fetch(FastCompact *c) {
    CettaQdagFrameReader *f = &c->frames;
    FastKernel *k = c->r->k;
    uint8_t bytes[16384];
    size_t want = cetta_qdag_fr_wanted(f);
    if (want > sizeof bytes) want = sizeof bytes;
    size_t got = fread(bytes, 1, want, c->input);
    if (got < want && ferror(c->input)) return fk_fail(k, LEAN_FAULT, "read input");
    if (c->digest) cetta_native_sha256_update(c->digest, bytes, got);
    bool opened = f->header_done;
    CettaQdagFrameStatus st = cetta_qdag_fr_feed(f, bytes, got, got < want);
    if (st == CETTA_QDAG_FR_OK) st = cetta_qdag_fr_pump(f);
    switch (st) {
    case CETTA_QDAG_FR_OK: case CETTA_QDAG_FR_NEED_INPUT: case CETTA_QDAG_FR_DONE:
        return opened || !f->header_done || q_open_sorts(c);
    case CETTA_QDAG_FR_ERR_VERSION: case CETTA_QDAG_FR_ERR_OPTIONS:
        return fk_fail(k, LEAN_DECLINE, "export version");
    case CETTA_QDAG_FR_ERR_NOMEM: return fk_fail(k, LEAN_RESOURCE, "export record");
    default: return bad(c->r);
    }
}

static bool q_more(FastCompact *c) {
    const CettaQdagFrameReader *f = &c->frames;
    while (f->pay_pos == f->pay_len)
        if (f->trailer_done || !q_fetch(c)) return bad(c->r);
    return true;
}

static inline bool q_byte(FastCompact *c, uint8_t *out) {
    CettaQdagFrameReader *f = &c->frames;
    if (__builtin_expect(f->pay_pos == f->pay_len, 0) && !q_more(c)) return false;
    *out = f->pay_buf[f->pay_pos++];
    return true;
}

static bool q_wide_num(FastCompact *c, uint64_t *out) {
    CettaQdagFrameReader *f = &c->frames;
    uint8_t bytes[9];
    const uint8_t *p = bytes, *end = bytes;
    if (__builtin_expect(f->pay_len - f->pay_pos >= sizeof bytes, 1)) {
        p = f->pay_buf + f->pay_pos;
        end = p + sizeof bytes;
    } else {
        size_t n = 0;
        do if (!q_byte(c, &bytes[n])) return false;
        while (bytes[n++] & 0x80 && n < sizeof bytes);
        end = bytes + n;
    }
    const uint8_t *start = p;
    if (cetta_qdag_get_uleb63(&p, end, true, out)) return bad(c->r);
    if (start != bytes) f->pay_pos += (size_t)(p - start);
    return true;
}

static inline bool q_num(FastCompact *c, uint64_t *out) {
    CettaQdagFrameReader *f = &c->frames;
    if (__builtin_expect(f->pay_pos < f->pay_len && f->pay_buf[f->pay_pos] < 0x80, 1)) {
        *out = f->pay_buf[f->pay_pos++];
        return true;
    }
    return q_wide_num(c, out);
}

static bool q_small_num(FastCompact *c, uint32_t *out) {
    uint64_t n;
    if (!q_num(c, &n)) return false;
    if (n >= UINT32_MAX) return bad(c->r);
    *out = (uint32_t)n;
    return true;
}

static uint32_t q_ref(FastCompact *c, unsigned sort) {
    CettaQdagSort *s = &c->sorts[sort];
    uint64_t code; uint32_t slot; bool last; void *x;
    if (!q_num(c, &code)) return 0;
    if (!cetta_qdag_ref_of(s, code, &slot, &last) || !cetta_qdag_bank_peek(s, slot, &x)) {
        fk_fail(c->r->k, LEAN_REFUSE, "unknown or forward reference");
        return 0;
    }
    if (last && !slot && sort != FK_Q_EXPRS) {
        bad(c->r);
        return 0;
    }
    cetta_qdag_bank_commit_access(s, slot, last);
    return q_val(x);
}

static inline FName q_name_ref(FastCompact *c) { return q_ref(c, FK_Q_NAMES); }
static inline bool q_level_ref(FastCompact *c, FLevel *out) {
    uint32_t v = q_ref(c, FK_Q_LEVELS);
    if (!v) return false;
    *out = v - 1u;
    return true;
}

static FExpr q_expr_op(FastCompact *c, bool bank) {
    void *x;
    if (bank) return q_ref(c, FK_Q_EXPRS);
    if (cetta_qdag_pop(&c->sorts[FK_Q_EXPRS], &x)) return q_val(x);
    bad(c->r);
    return 0;
}

static bool q_expr_pair(FastCompact *c, uint8_t from, FExpr *left, FExpr *right) {
    if (from & 3u) return (*left = q_expr_op(c, (from & 2u) != 0)) && (*right = q_expr_op(c, (from & 1u) != 0));
    return (*right = q_expr_op(c, false)) && (*left = q_expr_op(c, false));
}

static bool q_text(FastCompact *c, const char **out, size_t *len) {
    CettaQdagFrameReader *f = &c->frames;
    uint64_t n; size_t have = 0;
    if (!q_num(c, &n)) return false;
    while (have < n) {
        if (f->pay_pos == f->pay_len && !q_more(c)) return false;
        size_t part = f->pay_len - f->pay_pos;
        if (part > n - have) part = (size_t)(n - have);
        if (have + part > c->room) {
            size_t ncap = c->room ? c->room * 2u : 256u;
            while (ncap < have + part) ncap *= 2u;
            char *nb = realloc(c->text, ncap);
            if (!nb) return fk_fail(c->r->k, LEAN_RESOURCE, "compact text");
            c->text = nb; c->room = ncap;
        }
        memcpy(c->text + have, f->pay_buf + f->pay_pos, part);
        f->pay_pos += part;
        have += part;
    }
    *out = c->text ? c->text : "";
    *len = have;
    return true;
}

static bool q_digits_ok(FastCompact *c, const char *s, size_t n) {
    bool ok = n > 0;
    for (size_t i = 0; ok && i < n; ++i) ok = (unsigned)(s[i] - '0') <= 9u;
    return ok || bad(c->r);
}

static bool q_name_vec(FastCompact *c, uint32_t *off, uint32_t *cnt) {
    uint64_t n;
    if (!q_num(c, &n)) return false;
    if (n > UINT32_MAX) return bad(c->r);
    *off = 0; *cnt = (uint32_t)n;
    if (!n) return true;
    FName local[16], *items = local;
    uint32_t cap = 16u;
    bool ok = true;
    for (uint32_t i = 0; ok && i < (uint32_t)n; ++i) {
        FName nm = q_name_ref(c);
        if (!nm) { ok = false; break; }
        if (i == cap) {
            uint32_t ncap = cap * 2u;
            FName *ni = (items == local) ? malloc((size_t)ncap * sizeof(FName))
                                         : realloc(items, (size_t)ncap * sizeof(FName));
            if (!ni) { ok = fk_fail(c->r->k, LEAN_RESOURCE, "compact names"); break; }
            if (items == local) memcpy(ni, local, sizeof(local));
            items = ni; cap = ncap;
        }
        items[i] = nm;
    }
    if (ok) *off = fk_push_names(c->r->k, items, (uint32_t)n);
    if (items != local) free(items);
    return ok && !c->r->k->status;
}

static bool q_read_entry(FastCompact *c, uint8_t op) {
    FastKernel *k = c->r->k;
    unsigned sort = FK_Q_EXPRS;
    bool save = false;
    uint32_t val = 0;
    if (op >= QR_APP && op < QR_META) {
        save = (op & (op < QR_PROJ ? 4u : 2u)) != 0;
        if (op < QR_LAM) {
            FExpr fn = 0, arg = 0;
            if (q_expr_pair(c, op, &fn, &arg)) val = exp_mk_binop(k, FE_APP, fn, arg);
            ++k->stats.exprs_read;
        } else if (op < QR_PROJ) {
            uint8_t binfo = 0; FName nm = 0; FExpr ty = 0, bd = 0;
            if (q_byte(c, &binfo) && (binfo < 4u || bad(c->r)) && (nm = q_name_ref(c)) != 0 &&
                q_expr_pair(c, op, &ty, &bd))
                val = exp_mk_binop(k, op < QR_PI ? FE_LAM : FE_PI, ty, bd);
            ++k->stats.exprs_read;
        } else if (op < QR_SMALL_VAR) {
            FName tn = 0; uint32_t idx = 0; FExpr obj = 0;
            if ((tn = q_name_ref(c)) != 0 && q_small_num(c, &idx) && (obj = q_expr_op(c, (op & 1u) != 0)) != 0)
                val = exp_mk_proj_fast(k, tn, idx, obj);
            ++k->stats.exprs_read;
        } else {
            val = exp_mk_bvar_fast(k, op & 1u);
            ++k->stats.exprs_read;
        }
    } else {
        save = (op & QR_SAVE) != 0;
        op &= (uint8_t)~QR_SAVE;
        if (op == QR_END) return bad(c->r);
        if (op >= QR_LATER_ENTRY && op < QR_APP) return fk_fail(k, LEAN_DECLINE, "export version");
        if (op < QR_PARAM || op == QR_LARGE_NUMBER) {
            sort = FK_Q_NAMES;
            if (!save) return bad(c->r);
            FName pre = q_name_ref(c);
            if (!pre) return false;
            if (op == QR_NAME) {
                const char *s; size_t n;
                if (!q_text(c, &s, &n)) return false;
                if (n && !cetta_scalar_trie_valid_utf8((const uint8_t *)s, n)) return bad(c->r);
                val = fk_name_str(k, pre, s, n);
            } else if (op == QR_NUMBER) {
                uint64_t nv;
                if (!q_num(c, &nv)) return false;
                val = fk_name_num(k, pre, nv);
            } else {
                const char *s; size_t n; int64_t sm;
                if (!q_text(c, &s, &n) || !q_digits_ok(c, s, n)) return false;
                if (*s == '0' || tc_number_kind(s, n, &sm) != TC_BIG_INTEGER) return bad(c->r);
                val = fk_name_bignum(k, pre, s, n);
            }
            ++k->stats.names_read;
        } else if (op < QR_VAR) {
            sort = FK_Q_LEVELS;
            if (!save) return bad(c->r);
            FLevel lv = 0;
            bool ok = false;
            if (op == QR_PARAM) {
                FName nm = q_name_ref(c);
                if (nm) { lv = fk_lvl_param(k, nm); ok = !k->status; }
            } else if (op == QR_SUCC) {
                FLevel sub;
                if (q_level_ref(c, &sub)) { lv = fk_lvl_succ(k, sub); ok = !k->status; }
            } else {
                FLevel la, lb;
                if (q_level_ref(c, &la) && q_level_ref(c, &lb)) {
                    lv = (op == QR_MAX) ? fk_lvl_max(k, la, lb) : fk_lvl_imax(k, la, lb);
                    ok = !k->status;
                }
            }
            if (ok) val = lv + 1u;
            ++k->stats.levels_read;
        } else {
            switch (op) {
            case QR_VAR: {
                uint32_t idx = 0;
                if (q_small_num(c, &idx)) val = exp_mk_bvar_fast(k, idx);
                break;
            }
            case QR_SORT: {
                FLevel lv = 0;
                if (q_level_ref(c, &lv)) val = exp_mk_sort_fast(k, lv);
                break;
            }
            case QR_CONST: {
                FName nm = q_name_ref(c);
                uint64_t cnt = 0;
                if (!nm || !q_num(c, &cnt)) break;
                if (cnt > UINT32_MAX) { bad(c->r); break; }
                FLevel local[16], *us = local;
                uint32_t ucap = 16u;
                bool ok = true;
                for (uint32_t i = 0; ok && i < (uint32_t)cnt; ++i) {
                    FLevel lv = 0;
                    if (!q_level_ref(c, &lv)) { ok = false; break; }
                    if (i == ucap) {
                        uint32_t ncap = ucap * 2u;
                        FLevel *nu = (us == local) ? malloc((size_t)ncap * sizeof(FLevel))
                                                   : realloc(us, (size_t)ncap * sizeof(FLevel));
                        if (!nu) { ok = fk_fail(k, LEAN_RESOURCE, "compact levels"); break; }
                        if (us == local) memcpy(nu, local, sizeof(local));
                        us = nu; ucap = ncap;
                    }
                    us[i] = lv;
                }
                if (ok) val = exp_mk_const_fast(k, nm, us, (uint32_t)cnt);
                if (us != local) free(us);
                break;
            }
            case QR_LET: {
                uint8_t from = 0; FName nm = 0; FExpr ty = 0, lv = 0, bd = 0;
                if (!q_byte(c, &from) || (from > 15u && !bad(c->r)) || !(nm = q_name_ref(c))) break;
                bool ok = ((from & 8u) || (bd = q_expr_op(c, false)) != 0) &&
                          ((from & 4u) || (lv = q_expr_op(c, false)) != 0) &&
                          ((ty = q_expr_op(c, (from & 2u) != 0)) != 0) &&
                          (!(from & 4u) || (lv = q_expr_op(c, true)) != 0) &&
                          (!(from & 8u) || (bd = q_expr_op(c, true)) != 0);
                if (ok) val = exp_mk_let_fast(k, ty, lv, bd);
                break;
            }
            case QR_NAT: {
                const char *s; size_t n;
                if (q_text(c, &s, &n) && q_digits_ok(c, s, n)) val = fk_mk_nat_str(k, s, n, 0);
                break;
            }
            case QR_STRING: {
                const char *s; size_t n;
                if (q_text(c, &s, &n)) {
                    if (n && !cetta_scalar_trie_valid_utf8((const uint8_t *)s, n)) { bad(c->r); break; }
                    val = fk_mk_str(k, s, n, 0);
                }
                break;
            }
            case QR_BYTES: {
                const char *s; size_t n;
                if (q_text(c, &s, &n)) {
                    if (!k->version->has_byte_arrays) { fk_fail(k, LEAN_DECLINE, "byte array literal"); break; }
                    val = fk_mk_bytes(k, (const uint8_t *)s, n, 0);
                }
                break;
            }
            default:
                bad(c->r);
                break;
            }
            ++k->stats.exprs_read;
        }
    }
    if (!val || k->status) return false;
    CettaQdagSort *to = &c->sorts[sort];
    if (save ? cetta_qdag_bank_save(to, q_held(val), NULL) : cetta_qdag_push(to, q_held(val))) return true;
    bool over = save ? to->max_slots && to->next_fresh >= to->max_slots : to->max_stk && to->sp >= to->max_stk;
    return over ? bad(c->r) : fk_fail(k, LEAN_RESOURCE, "export record");
}

static bool q_read_decl(FastCompact *c, FastDecl *d, LeanDeclKind kind, bool skip_checks) {
    static const uint8_t max_flags[] = {
        [LD_DEF]=15, [LD_THM]=1, [LD_OPAQUE]=1, [LD_AXIOM]=1,
        [LD_FAMILY]=15, [LD_CTOR]=1, [LD_REC]=3, [LD_QUOT]=3
    };
    FastKernel *k = c->r->k;
    *d = (FastDecl){.kind = kind};
    uint8_t flag = 0;
    if (!q_byte(c, &flag) || flag > max_flags[kind]) return bad(c->r);
    bool is_unsafe = false;
    if (kind == LD_QUOT) d->ordinal = flag;
    else if (kind == LD_DEF) {
        if ((flag & 3u) == 3u) return fk_fail(k, LEAN_DECLINE, "unknown definition safety");
        is_unsafe = (flag & 3u) != 0u;
        if ((flag >> 2) == 1u) d->height = LEAN_ABBREVIATION;
        else if ((flag >> 2) == 2u) {
            uint64_t hv = 0;
            if (!q_num(c, &hv) || hv > UINT32_MAX) return bad(c->r);
            d->height = hv;
        } else if ((flag >> 2) == 3u) return bad(c->r);
    } else if (kind == LD_THM) {
        d->unmentioned = (flag & 1u) == 0u;
    } else {
        is_unsafe = (flag & 1u) != 0u;
    }
    if (kind == LD_FAMILY) {
        d->recursive = (flag & 2u) != 0;
        bool declares = (flag & 4u) != 0;
        d->reflexive = (flag & 8u) != 0;
        uint8_t feat = 0;
        if (declares && (d->reflexive || !q_byte(c, &feat) || feat > 31u)) return bad(c->r);
        d->features = feat;
        if (declares && !k->version->declares_features) {
            if (k->decl_count) return fk_fail(k, LEAN_REFUSE, "mixed inductive features");
            k->version = lean_version("3.2.0");
        } else if (!declares && k->version->declares_features) {
            return fk_fail(k, LEAN_REFUSE, "missing inductive features");
        }
        if (!q_small_num(c, &d->num_params) || !q_small_num(c, &d->indices) || !q_small_num(c, &d->nested))
            return false;
    } else if (kind == LD_CTOR) {
        if (!q_small_num(c, &d->num_params) || !q_small_num(c, &d->ordinal) || !q_small_num(c, &d->fields))
            return false;
    } else if (kind == LD_REC) {
        d->singleton = (flag & 2u) != 0;
        if (!q_small_num(c, &d->num_params) || !q_small_num(c, &d->indices) ||
            !q_small_num(c, &d->motives) || !q_small_num(c, &d->minors))
            return false;
    }
    if (!(d->name = q_name_ref(c)) || !q_name_vec(c, &d->params_off, &d->params_count) ||
        !(d->type = q_expr_op(c, true)))
        return false;
    if (kind != LD_AXIOM && kind != LD_QUOT) {
        if (kind == LD_CTOR) {
            if (!(d->family = q_name_ref(c))) return false;
        } else {
            if (kind <= LD_OPAQUE && !(d->value = q_expr_op(c, true))) return false;
            if (!q_name_vec(c, &d->members_off, &d->members_count)) return false;
            if (kind == LD_FAMILY && !q_name_vec(c, &d->ctors_off, &d->ctors_count)) return false;
            if (kind == LD_REC) {
                uint64_t rcnt = 0;
                if (!q_num(c, &rcnt)) return false;
                if (rcnt > UINT32_MAX) return bad(c->r);
                uint32_t rcap = 0;
                for (uint32_t i = 0; i < (uint32_t)rcnt; ++i) {
                    FName rctor = q_name_ref(c);
                    uint32_t rfields = 0;
                    FExpr rval = 0;
                    if (!rctor || !q_small_num(c, &rfields) || !(rval = q_expr_op(c, true)))
                        return false;
                    if (d->rule_count == rcap) {
                        uint32_t ncap = rcap ? rcap * 2u : 8u;
                        FastEquation *nr = realloc(d->rules, (size_t)ncap * sizeof(*nr));
                        if (!nr) return fk_fail(k, LEAN_RESOURCE, "compact rules");
                        d->rules = nr; rcap = ncap;
                    }
                    d->rules[d->rule_count++] = (FastEquation){.constructor = rctor, .value = rval, .fields = rfields};
                }
            }
        }
    }
    if (skip_checks) return true;
    if (is_unsafe) return unchecked(c->r, d->name);
    return check_params_valid(c->r, d->name, d->params_off, d->params_count);
}

static bool q_read_block(FastCompact *c, uint8_t op) {
    static const LeanDeclKind kinds[] = {
        [QR_DEF - QR_META]=LD_DEF, [QR_THM - QR_META]=LD_THM,
        [QR_OPAQUE - QR_META]=LD_OPAQUE, [QR_AXIOM - QR_META]=LD_AXIOM, [QR_QUOT - QR_META]=LD_QUOT
    };
    FastReader *r = c->r;
    if (op != QR_INDUCTIVE) {
        FastDecl decl;
        if (!q_read_decl(c, &decl, kinds[op - QR_META], false)) {
            if (r->outside && r->wave_len && !flush_thm_wave(r)) return false;
            return skipped(r);
        }
        return dispatch_single_decl(r, &decl);
    }
    uint32_t parts[3] = {0};
    for (int i = 0; i < 3; ++i) if (!q_small_num(c, &parts[i])) return false;
    if (!parts[0] || !parts[2] || (uint64_t)parts[0] + parts[1] + parts[2] > UINT32_MAX) return bad(r);
    size_t n = (size_t)parts[0] + parts[1] + parts[2];
    FastDecl *ds = NULL;
    uint32_t pos = 0, dcap = 0;
    bool ok = true, any_unsafe = false;
    for (uint32_t i = 0; ok && i < 3; ++i) {
        for (uint32_t j = 0; ok && j < parts[i]; ++j) {
            FastDecl tmp;
            if (!q_read_decl(c, &tmp, (LeanDeclKind)(LD_FAMILY + i), any_unsafe)) {
                free(tmp.rules);
                if (!any_unsafe && r->outside && !r->k->status) {
                    any_unsafe = true;
                    r->outside = false;
                    continue;
                }
                ok = false;
                break;
            }
            if (any_unsafe) {
                free(tmp.rules);
                continue;
            }
            if (pos == dcap) {
                uint32_t ncap = dcap ? dcap * 2u : 8u;
                FastDecl *nd = realloc(ds, (size_t)ncap * sizeof(*nd));
                if (!nd) {
                    free(tmp.rules);
                    ok = fk_fail(r->k, LEAN_RESOURCE, "inductive block");
                    break;
                }
                ds = nd; dcap = ncap;
            }
            ds[pos++] = tmp;
        }
    }
    if (ok && any_unsafe) {
        r->outside = true;
        ok = false;
    }
    if (ok) {
        if (r->k->strat.decode_only) {
            ++r->k->checked;
            r->k->stats.decls_admitted += n;
        } else {
            uint32_t before = r->k->decl_count;
            uint8_t before_quot = r->k->quot_seen;
            uint64_t before_work = r->k->work;
            uint64_t before_proofs = fk_proof_steps(r->k);
            r->k->diag_recording = r->k->strat.hash_input;
            r->k->diag_lhs = r->k->diag_rhs = FEXPR_NONE;
            ok = fk_admit_inductive(r->k, ds, parts[0], parts[1], parts[2]);
            r->k->diag_recording = false;
            if (!ok) {
                r->k->attempted_name = ds[0].name;
                fk_restore(r->k, before, before_quot);
            } else {
                if (r->k->decl_count > before) {
                    ++r->k->checked;
                    ok = record_root(r->k, ds[0].name, before_work, before_proofs);
                }
                if (ok && r->k->strat.per_declaration) r->k->remaining = r->k->strat.max_work;
            }
        }
    } else {
        if (r->outside && r->wave_len && !flush_thm_wave(r)) ok = false;
        else ok = skipped(r);
    }
    for (uint32_t i = 0; i < pos; ++i) free(ds[i].rules);
    free(ds);
    return ok;
}

static bool q_read_header(FastCompact *c) {
    FastKernel *k = c->r->k;
    const char *bytes;
    char *texts[2] = {NULL, NULL};
    bool ok = true, whole = true;
    for (int i = 0; ok && i < 2; ++i) {
        size_t n;
        if (!(ok = q_text(c, &bytes, &n)) || !n) continue;
        whole = whole && !memchr(bytes, 0, n);
        if (!(texts[i] = strndup(bytes, n))) ok = fk_fail(k, LEAN_RESOURCE, "export record");
    }
    if (ok) {
        const LeanVersion *v = whole ? lean_export_version(texts[0], texts[1]) : NULL;
        if (!v || (k->decl_count && v != k->version)) ok = fk_fail(k, LEAN_DECLINE, "export version");
        else { k->version = v; c->r->meta = true; c->r->explicit_safety = v->declares_features; }
    }
    free(texts[0]); free(texts[1]);
    return ok;
}

static bool read_leanb_stream(FastReader *r, FILE *input, CettaNativeSha256 *digest) {
    FastKernel *k = r->k;
    FastCompact c = {.r = r, .input = input, .digest = digest};
    cetta_qdag_fr_init(&c.frames, 0);
    bool ok = false;
    for (;;) {
        uint8_t op = 0;
        if (!q_byte(&c, &op)) break;
        if (op == QR_END) {
            while (!c.frames.trailer_done && c.frames.pay_pos == c.frames.pay_len)
                if (!q_fetch(&c)) goto done;
            if (c.frames.pay_pos != c.frames.pay_len || c.sorts[FK_Q_EXPRS].sp ||
                c.frames.trailer_records != k->line) {
                bad(r);
                goto done;
            }
            if (getc(input) != EOF) { bad(r); goto done; }
            if (ferror(input)) { fk_fail(k, LEAN_FAULT, "read input"); goto done; }
            ok = true;
            goto done;
        }
        k->line += 1u;
        if (!fk_tick(k)) break;
        bool step_ok = !r->meta ? (op == QR_META && q_read_header(&c)) :
            (op > QR_META && op < QR_LATER_BLOCK) ? q_read_block(&c, op) :
            (op >= QR_LATER_BLOCK && op < QR_NONE) ? fk_fail(k, LEAN_DECLINE, "declaration kind") :
            (op != QR_META && q_read_entry(&c, op));
        if (!step_ok) {
            if (!k->status) bad(r);
            break;
        }
    }
done:
    for (int i = 0; i < FK_Q_SORTS; ++i) cetta_qdag_sort_free(&c.sorts[i]);
    cetta_qdag_fr_free(&c.frames);
    free(c.text);
    return ok;
}

/* =========================================================================
 * File Driver (Deep Stack + NDJSON / LEANB001 Auto-Dispatch + Wave Flush)
 * ========================================================================= */

static void check_stream_inner(FastKernel *k, FILE *f) {
    struct timespec t0 = {0}, t1 = {0};
    clock_gettime(CLOCK_MONOTONIC, &t0);

    CettaEvalCStackBoundary stack;
    eval_c_stack_boundary_capture(&stack);
    size_t large = cetta_deep_call_stack();
    k->stack_anchor = stack.anchor;
    k->stack_budget = large ? large - (large >> 4) : stack.budget_bytes;

    SymbolTable symbols;
    SymbolTable *prior_symbols = g_symbols;
    if (!prior_symbols) {
        symbol_table_init(&symbols);
        symbol_table_init_builtins(&symbols, &g_builtin_syms);
        g_symbols = &symbols;
    }

    FastReader r = {.k = k};
    r.allow_parallel = (k->strat.num_threads > 1u && !k->strat.emit_trace &&
                        !k->strat.decode_only && k->strat.per_declaration);

    /* Seed in=0 -> FNAME_ANON (1) and il=0 -> level 0 */
    if (!fk_id_table_append(k, &r.names, 0, FNAME_ANON) || !fk_id_table_append(k, &r.levels, 0, 0))
        goto cleanup_file;

    CettaNativeSha256 sha;
    if (k->strat.hash_input) cetta_native_sha256_init(&sha);

    int first = fgetc(f);
    if (first != EOF) ungetc(first, f);
    bool ok = true;

    if (first == 'Q') {
        ok = read_leanb_stream(&r, f, k->strat.hash_input ? &sha : NULL);
    } else if (f == stdin) {
        char *line = NULL;
        size_t lcap = 0, line_no = 0;
        ssize_t got;
        while (ok && (got = getline(&line, &lcap, f)) > 0) {
            if (k->strat.hash_input) cetta_native_sha256_update(&sha, (const uint8_t *)line, (size_t)got);
            ++line_no;
            if (!process_line(&r, (const uint8_t *)line, (size_t)got, line_no)) { ok = false; break; }
        }
        if (ok && ferror(f)) ok = fk_fail(k, LEAN_FAULT, "read error");
        free(line);
    } else {
        enum { RBUF_SZ = 262144 };
        uint8_t *rbuf = malloc(RBUF_SZ);
        uint8_t *carry = NULL;
        size_t carry_len = 0, carry_cap = 0, line_no = 0;
        ok = (rbuf != NULL);
        if (!ok) fk_fail(k, LEAN_RESOURCE, "read buffer");

        while (ok) {
            size_t got = fread(rbuf, 1, RBUF_SZ, f);
            if (!got) break;
            if (k->strat.hash_input) cetta_native_sha256_update(&sha, rbuf, got);
            const uint8_t *p = rbuf, *end = rbuf + got;
            while (p < end) {
                if (__builtin_expect(!carry_len && r.meta, 1)) {
                    while (p + 160 <= end) {
                        const uint8_t *next = try_compact_stream(&r, p, line_no + 1u, &ok);
                        if (!ok) goto stream_break;
                        if (!next) break;
                        p = next;
                        ++line_no;
                        if (!fk_tick(k)) { ok = false; goto stream_break; }
                    }
                    if (p >= end) break;
                }
                const uint8_t *nl = memchr(p, '\n', (size_t)(end - p));
                if (!nl) {
                    size_t rem = (size_t)(end - p);
                    if (carry_len + rem > carry_cap) {
                        size_t ncap = carry_cap ? carry_cap * 2u : 4096u;
                        while (ncap < carry_len + rem) ncap *= 2u;
                        uint8_t *nc = realloc(carry, ncap);
                        if (!nc) { ok = fk_fail(k, LEAN_RESOURCE, "line buffer"); break; }
                        carry = nc; carry_cap = ncap;
                    }
                    memcpy(carry + carry_len, p, rem);
                    carry_len += rem;
                    break;
                }
                const uint8_t *raw;
                size_t raw_len;
                if (carry_len) {
                    size_t seg = (size_t)(nl - p + 1);
                    if (carry_len + seg > carry_cap) {
                        size_t ncap = carry_cap ? carry_cap * 2u : 4096u;
                        while (ncap < carry_len + seg) ncap *= 2u;
                        uint8_t *nc = realloc(carry, ncap);
                        if (!nc) { ok = fk_fail(k, LEAN_RESOURCE, "line buffer"); break; }
                        carry = nc; carry_cap = ncap;
                    }
                    memcpy(carry + carry_len, p, seg);
                    raw = carry; raw_len = carry_len + seg;
                    carry_len = 0;
                } else {
                    raw = p; raw_len = (size_t)(nl - p + 1);
                }
                p = nl + 1;
                ++line_no;
                if (!process_line(&r, raw, raw_len, line_no)) { ok = false; break; }
            }
stream_break:;
        }
        if (ok && carry_len) {
            ++line_no;
            if (!process_line(&r, carry, carry_len, line_no)) ok = false;
        }
        if (ok && ferror(f)) ok = fk_fail(k, LEAN_FAULT, "read error");
        free(carry);
        free(rbuf);
    }

    /* Always flush any queued theorem wave before final verdict (earliest line wins!) */
    if (r.wave_len) ok = flush_thm_wave(&r) && ok;
    if (ok && r.pending_quot) {
        k->attempted_name = k->n_quot[0];
        ok = fk_fail(k, LEAN_REFUSE, "missing Quot declaration");
    }
    if (r.doubt.reason) {
        fk_restore(k, r.doubt.count, r.doubt.quot);
        k->checked = r.doubt.checked;
        k->root_count = r.doubt.roots;
        if (ok) {
            k->attempted_name = r.doubt.attempted;
            k->line = r.doubt.line;
            ok = fk_fail(k, LEAN_DECLINE, r.doubt.reason);
        }
    }
    if (ok && r.unsupported_header) ok = fk_fail(k, LEAN_DECLINE, "export version");
    if (ok && !r.meta) ok = fk_fail(k, LEAN_DECLINE, "empty export");
    if (ok && k->strat.hash_input) cetta_native_sha256_finish_hex(&sha, k->digest);

cleanup_file:
    cetta_mam_parallel_pool_destroy(r.pool);
    free(r.wave_jobs);
    free(r.wave_results);
    fk_id_table_free(&r.names);
    fk_id_table_free(&r.levels);
    fk_id_table_free(&r.exprs);
    if (!prior_symbols) {
        g_symbols = NULL;
        symbol_table_free(&symbols);
    }
    clock_gettime(CLOCK_MONOTONIC, &t1);
    k->stats.total_ms = 1000.0 * (t1.tv_sec - t0.tv_sec) + 1e-6 * (t1.tv_nsec - t0.tv_nsec);
    k->stats.work_total = k->work;
}

typedef struct {
    FastKernel *k;
    FILE *input;
} FastDeepArgs;

static void check_stream_deep(CettaDeepCall *call) {
    FastDeepArgs *a = call->context;
    check_stream_inner(a->k, a->input);
}

/* The caller owns the stream. Each document has a new export index,
 * even when a session retains the declarations from earlier documents. */
bool fk_check_stream(FastKernel *k, FILE *input) {
    if (!input) return fk_fail(k, LEAN_FAULT, "cannot open export");
    FastDeepArgs args = {.k = k, .input = input};
    CettaDeepCall call = {.run = check_stream_deep, .context = &args};
    if (!cetta_deep_call(&call, eval_native_interrupted))
        check_stream_inner(k, input);
    return k->status == LEAN_ACCEPT;
}

bool fk_check_file(FastKernel *k, const char *path) {
    FILE *input = !strcmp(path, "-") ? stdin : fopen(path, "rb");
    bool ok = fk_check_stream(k, input);
    if (input && input != stdin && fclose(input) && ok)
        return fk_fail(k, LEAN_FAULT, "cannot close export");
    return ok;
}

int cetta_lean_fast_check_export(const char *path, const CettaLeanCliOpts *opts) {
    CettaLeanStrategy strat = fk_default_strategy();
    strat.profile = opts->profile;
    strat.max_work = opts->max_steps;
    strat.per_declaration = opts->per_declaration;
    strat.num_threads = opts->num_threads ? opts->num_threads : 1u;
    strat.hash_input = opts->explain;
    FastKernel k;
    if (!fk_init(&k, &strat)) {
        if (opts->explain) {
            LeanVerdict st = LEAN_RESOURCE;
            char *json = fk_explain_json(&k, opts->root_name, true, &st);
            if (json) { puts(json); free(json); }
            else fprintf(stderr, "(lean:resource \"line 0: explanation\")\n");
        } else {
            fprintf(stderr, "(lean:resource \"line 0: %s\")\n", k.reason ? k.reason : "init");
        }
        fk_destroy(&k);
        return LEAN_RESOURCE;
    }
    if (opts->max_steps == 0u) k.remaining = 0u;
    fk_check_file(&k, path);
    if (!k.status && opts->root_name && *opts->root_name && !fk_root_decl(&k, opts->root_name))
        fk_fail(&k, LEAN_FAULT, "requested root absent");
    static const char *const verdict[] = {"accepted", "refused", "declined", "error", "resource"};
    LeanVerdict status = k.status;
    if (opts->explain) {
        char *json = fk_explain_json(&k, opts->root_name, true, &status);
        if (json) { puts(json); free(json); }
        else fprintf(stderr, "(lean:%s \"line %zu: explanation\")\n", verdict[status], k.line);
    } else if (status) {
        fprintf(stderr, "(lean:%s \"line %zu: %s\")\n", verdict[status], k.line, k.reason ? k.reason : "check failed");
    } else if (!opts->no_results) {
        if (opts->count_only) printf("%zu\n", k.checked);
        else printf("(lean:accepted %zu %" PRIu64 ")\n", k.checked, fk_proof_steps(&k));
    }
    if (opts->statistics) fk_print_stats(stderr, &k);
    fk_destroy(&k);
    return fflush(stdout) || ferror(stdout) ? LEAN_FAULT : status;
}
