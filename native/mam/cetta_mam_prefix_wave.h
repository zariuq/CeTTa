/* cetta_mam_prefix_wave.h - generic read-only-prefix parallel wave protocol.
 *
 * Separates the algebraic concurrency discipline from language-specific kernels
 * so Transform sessions, Relay batches, and proof checkers share one
 * deterministic wave-execution contract:
 *   1. Private mutable worker state + frozen read-only prefix during each wave.
 *   2. Explicit serialization barriers for non-independent items (inductive or
 *      quotient blocks, equation/permission changes, mutable-store writes).
 *   3. Distinct-name wave formation (exact key equality, never hash-only) and
 *      positive/negative read footprints validated against current prefix epoch
 *      at commit time (stale negative reads or equation/permission changes
 *      trigger deterministic serial re-execution rather than blind publication).
 *   4. Atomic publication and rollback (both ordered-prefix and atomic-wave
 *      transactions) with ownership-safe cleanup of all staged worker outputs.
 *   5. Exact deterministic earliest-index failure and refusal provenance across
 *      1, 2, 4, and 8 threads, with first-class interruption, OOM distinction,
 *      and seamless 1-thread serial fallback.
 */
#ifndef CETTA_MAM_PREFIX_WAVE_H
#define CETTA_MAM_PREFIX_WAVE_H

#include "cetta_mam_parallel_prefix.h"
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
    uint64_t content;     /* monotone prefix revision / item count */
    uint64_t equations;   /* bumped on rewrite, constructor, or store mutations */
    uint64_t permissions; /* bumped on axiom, policy, or line-permission changes */
} CettaMamPrefixEpoch;

typedef enum {
    CETTA_MAM_ITEM_INDEPENDENT = 0, /* admissible against frozen read-only prefix */
    CETTA_MAM_ITEM_BARRIER     = 1  /* must run serially after open wave commits */
} CettaMamItemClass;

typedef struct {
    uint64_t    hash;
    uint64_t    id;
    const void *payload;
} CettaMamPrefixKey;

typedef struct {
    CettaMamItemClass        kind;
    bool                     has_publish_key;
    CettaMamPrefixKey        publish_key;
    const CettaMamPrefixKey *deps;
    size_t                   dep_count;
} CettaMamItemDesc;

typedef struct {
    CettaMamPrefixEpoch observed_epoch;
    CettaMamPrefixKey  *pos_reads;
    size_t              pos_len;
    size_t              pos_cap;
    bool                pos_overflow;
    CettaMamPrefixKey  *neg_reads;
    size_t              neg_len;
    size_t              neg_cap;
    bool                neg_overflow;
} CettaMamPrefixFootprint;

typedef enum {
    CETTA_MAM_PREFIX_OK          = 0,
    CETTA_MAM_PREFIX_REFUSED     = 1, /* logical refusal with deterministic provenance */
    CETTA_MAM_PREFIX_INTERRUPTED = 2, /* external cancellation / interrupt */
    CETTA_MAM_PREFIX_NO_MEMORY   = 3, /* allocation failure (distinct from refusal) */
    CETTA_MAM_PREFIX_FAULT       = 4  /* internal invariant violation */
} CettaMamPrefixStatus;

typedef struct {
    CettaMamPrefixStatus status;
    size_t               item_index;  /* exact 0-based source index, or SIZE_MAX */
    uint32_t             reason_code; /* client-defined refusal/error code */
    uint64_t             subject_id;  /* client-defined subject/name/term id */
    uint64_t             source_line; /* client-defined 1-based line coordinate */
    char                 detail[128]; /* deterministic refusal provenance */
} CettaMamPrefixReport;

typedef enum {
    CETTA_MAM_COMMIT_PREFIX      = 0, /* commit [0..f-1] in order; stop at earliest failure f */
    CETTA_MAM_COMMIT_ATOMIC_WAVE = 1  /* all-or-nothing wave transaction; rollback on failure */
} CettaMamCommitMode;

typedef enum {
    CETTA_MAM_VALIDATE_ACCEPT         = 0, /* staged result still valid: publish directly */
    CETTA_MAM_VALIDATE_RECHECK_SERIAL = 1, /* stale read/epoch: discard and run serial_fn */
    CETTA_MAM_VALIDATE_STOP           = 2  /* stop deterministically using *report_out */
} CettaMamValidateAction;

typedef struct {
    CettaMamParallelPool *pool;
    size_t                wave_pos; /* 0-based position inside current wave */
    CettaMamInterruptFn   interrupt_fn;
    void                 *interrupt_ctx;
} CettaMamPrefixCancel;

typedef struct {
    size_t   waves_run;
    size_t   parallel_items;
    size_t   serial_barriers;
    size_t   rechecked_items;
    size_t   committed_items;
    size_t   rollbacks;
    uint32_t actual_threads;
    bool     used_serial_fallback;
} CettaMamPrefixStats;

typedef struct {
    uint32_t            num_threads;          /* <= 1 runs strictly serially */
    size_t              max_wave;             /* 0 defaults to 64 */
    size_t              worker_stack_bytes;   /* 0 uses OS default */
    CettaMamCommitMode  commit_mode;
    bool                allow_serial_fallback;
    CettaMamInterruptFn interrupt_fn;
    void               *interrupt_ctx;
} CettaMamPrefixConfig;

typedef struct {
    /* Worker lifecycle: each worker owns private mutable state on its own thread. */
    CettaMamWorkerInitFn worker_init;
    CettaMamWorkerFiniFn worker_fini;

    /* Prefix inspection & key contract (called on coordinator or read-only during waves). */
    CettaMamPrefixEpoch (*epoch_fn)(const void *prefix);
    bool (*classify_fn)(const void *prefix, size_t item_idx, CettaMamItemDesc *out_desc,
                        CettaMamPrefixReport *out_err);
    bool (*same_key_fn)(const void *prefix, CettaMamPrefixKey a, CettaMamPrefixKey b);
    bool (*key_present_fn)(const void *prefix, CettaMamPrefixKey key);

    /* Positive-read soundness contract:
     * - Set append_only_immutable_bindings = true ONLY when once a key is bound
     *   in prefix, its binding never mutates or disappears.
     * - Provide pos_valid_fn to revalidate positive reads when bindings may
     *   change or disappear (or for defense in depth).
     * - If neither append_only_immutable_bindings nor pos_valid_fn is set and
     *   an item recorded pos_reads, any prior publication in the wave marks
     *   pos_invalidated = true and forces serial recheck. */
    bool append_only_immutable_bindings;
    bool (*pos_valid_fn)(const void *prefix, CettaMamPrefixKey key,
                         CettaMamPrefixEpoch snapshot_epoch);

    /* Read-only worker check over frozen ro_prefix. Must mutate ONLY worker_ctx,
     * footprint, *staged_out, and *report_out. */
    void (*check_fn)(void *worker_ctx, const void *ro_prefix, size_t item_idx,
                     CettaMamPrefixEpoch snapshot_epoch,
                     const CettaMamPrefixCancel *cancel,
                     CettaMamPrefixFootprint *footprint,
                     void **staged_out, CettaMamPrefixReport *report_out);

    /* Optional commit-time validator (coordinator thread). If NULL, built-in
     * checks handle publish_key freshness, neg_reads absence, pos_reads
     * validity, and equation/permission epoch equality (re-running serially
     * when stale). A custom validator may tighten validation (STOP or
     * RECHECK_SERIAL), but the coordinator never allows ACCEPT when any
     * staleness flag is set or when spec_status is REFUSED. */
    CettaMamValidateAction (*validate_fn)(
        void *prefix, size_t item_idx, CettaMamPrefixStatus spec_status,
        const void *staged, const CettaMamPrefixFootprint *footprint,
        CettaMamPrefixEpoch snapshot_epoch, CettaMamPrefixEpoch current_epoch,
        bool key_conflict, bool neg_invalidated, bool pos_invalidated,
        bool epoch_changed, CettaMamPrefixReport *report_out);

    /* Atomic transaction hooks (optional if client mutations cannot partially fail). */
    bool (*begin_tx_fn)(void *prefix, uint64_t *out_snapshot);
    bool (*commit_tx_fn)(void *prefix, uint64_t snapshot, CettaMamPrefixReport *report_out);
    void (*rollback_tx_fn)(void *prefix, uint64_t snapshot);

    /* Publish one validated staged artifact into prefix (coordinator thread).
     * Ownership: publish_fn may transfer *staged_inout and set it to NULL;
     * any non-NULL *staged_inout remaining is freed via discard_staged_fn. */
    void (*publish_fn)(void *prefix, size_t item_idx, void **staged_inout,
                       CettaMamPrefixReport *report_out);
    void (*discard_staged_fn)(void *prefix, size_t item_idx, void *staged);

    /* Strictly serial execution for BARRIER items and stale rechecks (coordinator). */
    void (*serial_fn)(void *prefix, size_t item_idx, CettaMamPrefixReport *report_out);

    /* Optional notification of the earliest confirmed refusal. The
     * consumer may read its diagnostic until discard_staged_fn runs.
     * Speculative or stale failures are never reported through this hook. */
    void (*observe_refusal_fn)(void *prefix, size_t item_idx, const void *staged);
} CettaMamPrefixOps;

/* ---- Helpers ---------------------------------------------------------------- */

static inline CettaMamPrefixReport cetta_mam_prefix_report_ok(void) {
    CettaMamPrefixReport r;
    memset(&r, 0, sizeof(r));
    r.status = CETTA_MAM_PREFIX_OK;
    r.item_index = SIZE_MAX;
    return r;
}

static inline CettaMamPrefixReport cetta_mam_prefix_report_make(
        CettaMamPrefixStatus status, size_t item_index, uint32_t reason_code,
        uint64_t subject_id, uint64_t source_line, const char *detail) {
    CettaMamPrefixReport r;
    memset(&r, 0, sizeof(r));
    r.status = status;
    r.item_index = item_index;
    r.reason_code = reason_code;
    r.subject_id = subject_id;
    r.source_line = source_line;
    if (detail) {
        size_t n = strlen(detail);
        if (n >= sizeof(r.detail)) n = sizeof(r.detail) - 1u;
        memcpy(r.detail, detail, n);
        r.detail[n] = '\0';
    }
    return r;
}

static inline bool cetta_mam_prefix_cancelled(const CettaMamPrefixCancel *c) {
    if (!c) return false;
    if (c->pool && cetta_mam_parallel_pool_should_stop(c->pool, c->wave_pos)) return true;
    return c->interrupt_fn && c->interrupt_fn(c->interrupt_ctx);
}

static inline bool cetta_mam_footprint_push(CettaMamPrefixKey **arr, size_t *len, size_t *cap,
                                            CettaMamPrefixKey key) {
    if (*len == *cap) {
        size_t ncap = *cap ? (*cap <= SIZE_MAX / 2u ? *cap * 2u : 0u) : 8u;
        if (!ncap || ncap > SIZE_MAX / sizeof(CettaMamPrefixKey)) return false;
        CettaMamPrefixKey *p = (CettaMamPrefixKey *)realloc(*arr, ncap * sizeof(CettaMamPrefixKey));
        if (!p) return false;
        *arr = p;
        *cap = ncap;
    }
    (*arr)[(*len)++] = key;
    return true;
}

static inline bool cetta_mam_footprint_add_pos(CettaMamPrefixFootprint *fp, CettaMamPrefixKey key) {
    if (!cetta_mam_footprint_push(&fp->pos_reads, &fp->pos_len, &fp->pos_cap, key)) {
        fp->pos_overflow = true;
        return false;
    }
    return true;
}

static inline bool cetta_mam_footprint_add_neg(CettaMamPrefixFootprint *fp, CettaMamPrefixKey key) {
    if (!cetta_mam_footprint_push(&fp->neg_reads, &fp->neg_len, &fp->neg_cap, key)) {
        fp->neg_overflow = true;
        return false;
    }
    return true;
}

static inline void cetta_mam_footprint_reset(CettaMamPrefixFootprint *fp,
                                             CettaMamPrefixEpoch epoch) {
    fp->observed_epoch = epoch;
    fp->pos_len = 0u;
    fp->neg_len = 0u;
    fp->pos_overflow = false;
    fp->neg_overflow = false;
}

static inline void cetta_mam_footprint_free(CettaMamPrefixFootprint *fp) {
    free(fp->pos_reads);
    free(fp->neg_reads);
    fp->pos_reads = NULL;
    fp->neg_reads = NULL;
    fp->pos_len = fp->pos_cap = 0u;
    fp->neg_len = fp->neg_cap = 0u;
    fp->pos_overflow = false;
    fp->neg_overflow = false;
}

/* ---- Wave-local pending key set (exact equality, never hash-only) ---------- */

typedef struct {
    CettaMamPrefixKey *keys;
    uint8_t           *used;
    size_t             cap; /* power of 2 */
    size_t             len;
} CettaMamPrefixKeySet;

static inline bool cetta_mam_keyset_init(CettaMamPrefixKeySet *s, size_t max_items) {
    size_t cap = 16u;
    while (cap < max_items * 2u + 2u) {
        if (cap > SIZE_MAX / 2u) return false;
        cap *= 2u;
    }
    if (cap > SIZE_MAX / sizeof(CettaMamPrefixKey)) return false;
    s->keys = (CettaMamPrefixKey *)calloc(cap, sizeof(CettaMamPrefixKey));
    s->used = (uint8_t *)calloc(cap, 1u);
    if (!s->keys || !s->used) {
        free(s->keys);
        free(s->used);
        s->keys = NULL;
        s->used = NULL;
        s->cap = s->len = 0u;
        return false;
    }
    s->cap = cap;
    s->len = 0u;
    return true;
}

static inline void cetta_mam_keyset_clear(CettaMamPrefixKeySet *s) {
    if (s->used && s->cap) memset(s->used, 0, s->cap);
    s->len = 0u;
}

static inline void cetta_mam_keyset_free(CettaMamPrefixKeySet *s) {
    free(s->keys);
    free(s->used);
    s->keys = NULL;
    s->used = NULL;
    s->cap = s->len = 0u;
}

static inline bool cetta_mam_keys_equal(const void *prefix, const CettaMamPrefixOps *ops,
                                        CettaMamPrefixKey a, CettaMamPrefixKey b) {
    if (a.hash != b.hash) return false;
    if (ops->same_key_fn) return ops->same_key_fn(prefix, a, b);
    return a.id == b.id && a.payload == b.payload;
}

static inline bool cetta_mam_keyset_contains(const CettaMamPrefixKeySet *s,
                                             const void *prefix, const CettaMamPrefixOps *ops,
                                             CettaMamPrefixKey key) {
    if (!s->cap || !s->len) return false;
    size_t mask = s->cap - 1u;
    size_t at = (size_t)key.hash & mask;
    for (size_t step = 0u; step < s->cap; ++step, at = (at + 1u) & mask) {
        if (!s->used[at]) return false;
        if (cetta_mam_keys_equal(prefix, ops, s->keys[at], key)) return true;
    }
    return false;
}

static inline bool cetta_mam_keyset_insert(CettaMamPrefixKeySet *s,
                                           const void *prefix, const CettaMamPrefixOps *ops,
                                           CettaMamPrefixKey key) {
    if (!s->cap || s->len * 2u >= s->cap) return false;
    size_t mask = s->cap - 1u;
    size_t at = (size_t)key.hash & mask;
    for (size_t step = 0u; step < s->cap; ++step, at = (at + 1u) & mask) {
        if (!s->used[at]) {
            s->used[at] = 1u;
            s->keys[at] = key;
            ++s->len;
            return true;
        }
        if (cetta_mam_keys_equal(prefix, ops, s->keys[at], key)) return false;
    }
    return false;
}

/* ---- Internal wave execution structures ------------------------------------ */

typedef struct {
    size_t                  item_index;
    CettaMamItemDesc        desc;
    CettaMamPrefixFootprint footprint;
    void                   *staged;
    CettaMamPrefixReport    report;
    bool                    ran;
} CettaMamWaveSlot;

typedef struct {
    const void              *ro_prefix;
    const CettaMamPrefixOps *ops;
    CettaMamPrefixEpoch      snapshot_epoch;
    CettaMamPrefixCancel     cancel;
    CettaMamWaveSlot        *slots;
} CettaMamWaveRunCtx;

static inline bool cetta_mam_prefix_wave_job_adapter(void *worker_ctx, void *vctx, size_t k) {
    CettaMamWaveRunCtx *w = (CettaMamWaveRunCtx *)vctx;
    CettaMamWaveSlot *slot = &w->slots[k];
    CettaMamPrefixCancel cancel = w->cancel;
    cancel.wave_pos = k;
    cetta_mam_footprint_reset(&slot->footprint, w->snapshot_epoch);
    slot->staged = NULL;
    slot->report = cetta_mam_prefix_report_ok();
    slot->report.item_index = slot->item_index;
    slot->ran = true;

    w->ops->check_fn(worker_ctx, w->ro_prefix, slot->item_index, w->snapshot_epoch,
                     &cancel, &slot->footprint, &slot->staged, &slot->report);
    if (slot->report.status != CETTA_MAM_PREFIX_OK && slot->report.item_index == SIZE_MAX)
        slot->report.item_index = slot->item_index;
    return slot->report.status == CETTA_MAM_PREFIX_OK;
}

static inline void cetta_mam_prefix_discard_range(void *prefix, const CettaMamPrefixOps *ops,
                                                  CettaMamWaveSlot *slots, size_t from, size_t count) {
    for (size_t k = from; k < count; ++k) {
        if (slots[k].staged && ops->discard_staged_fn) {
            ops->discard_staged_fn(prefix, slots[k].item_index, slots[k].staged);
            slots[k].staged = NULL;
        }
    }
}

/* ---- Persistent streaming session + one-shot parallel-prefix runner -------- */

typedef struct {
    void                 *prefix;
    CettaMamPrefixOps     ops;
    CettaMamPrefixConfig  conf;
    size_t                max_wave;
    CettaMamWaveSlot     *slots;
    CettaMamPrefixKeySet  pending;
    CettaMamParallelPool *pool;
    void                 *serial_wctx;
    bool                  serial_wctx_init;
    uint32_t              actual_threads;
    bool                  used_serial_fallback;
} CettaMamPrefixSession;

static inline void cetta_mam_prefix_session_destroy(CettaMamPrefixSession *sess) {
    if (!sess) return;
    if (sess->pool) {
        cetta_mam_parallel_pool_destroy(sess->pool);
    } else if (sess->serial_wctx_init && sess->ops.worker_fini) {
        sess->ops.worker_fini(0u, sess->prefix, sess->serial_wctx);
    }
    if (sess->slots) {
        for (size_t k = 0u; k < sess->max_wave; ++k)
            cetta_mam_footprint_free(&sess->slots[k].footprint);
        free(sess->slots);
    }
    cetta_mam_keyset_free(&sess->pending);
    free(sess);
}

static inline CettaMamPrefixSession *cetta_mam_prefix_session_create(
        void *prefix, const CettaMamPrefixOps *ops, const CettaMamPrefixConfig *cfg,
        CettaMamPrefixReport *err_out) {
    if (!ops || !ops->classify_fn || !ops->check_fn || !ops->publish_fn || !ops->serial_fn) {
        if (err_out)
            *err_out = cetta_mam_prefix_report_make(CETTA_MAM_PREFIX_FAULT, SIZE_MAX, 0u, 0u, 0u,
                                                    "incomplete prefix-wave ops");
        return NULL;
    }

    CettaMamPrefixConfig conf;
    if (cfg) {
        conf = *cfg;
    } else {
        memset(&conf, 0, sizeof(conf));
        conf.num_threads = 1u;
        conf.allow_serial_fallback = true;
    }
    size_t max_wave = conf.max_wave ? conf.max_wave : 64u;

    CettaMamPrefixSession *sess = (CettaMamPrefixSession *)calloc(1u, sizeof(*sess));
    if (!sess) {
        if (err_out)
            *err_out = cetta_mam_prefix_report_make(CETTA_MAM_PREFIX_NO_MEMORY, 0u, 0u, 0u, 0u,
                                                    "wave session allocation");
        return NULL;
    }
    sess->prefix = prefix;
    sess->ops = *ops;
    sess->conf = conf;
    sess->max_wave = max_wave;
    sess->actual_threads = 1u;
    sess->slots = (CettaMamWaveSlot *)calloc(max_wave, sizeof(CettaMamWaveSlot));
    if (!sess->slots || !cetta_mam_keyset_init(&sess->pending, max_wave)) {
        cetta_mam_prefix_session_destroy(sess);
        if (err_out)
            *err_out = cetta_mam_prefix_report_make(CETTA_MAM_PREFIX_NO_MEMORY, 0u, 0u, 0u, 0u,
                                                    "wave scratch allocation");
        return NULL;
    }

    if (conf.num_threads >= 2u) {
        sess->pool = cetta_mam_parallel_pool_create(conf.num_threads, conf.worker_stack_bytes,
                                                    prefix, ops->worker_init, ops->worker_fini);
        if (sess->pool) {
            sess->actual_threads = cetta_mam_parallel_pool_size(sess->pool);
        } else if (!conf.allow_serial_fallback) {
            cetta_mam_prefix_session_destroy(sess);
            if (err_out)
                *err_out = cetta_mam_prefix_report_make(CETTA_MAM_PREFIX_NO_MEMORY, 0u, 0u, 0u, 0u,
                                                        "parallel worker pool init");
            return NULL;
        } else {
            sess->used_serial_fallback = true;
        }
    }

    if (!sess->pool && ops->worker_init) {
        if (!ops->worker_init(0u, prefix, &sess->serial_wctx)) {
            cetta_mam_prefix_session_destroy(sess);
            if (err_out)
                *err_out = cetta_mam_prefix_report_make(CETTA_MAM_PREFIX_NO_MEMORY, 0u, 0u, 0u, 0u,
                                                        "serial worker init");
            return NULL;
        }
        sess->serial_wctx_init = true;
    }

    return sess;
}

static inline CettaMamPrefixReport cetta_mam_prefix_session_run(
        CettaMamPrefixSession *sess, size_t total_items, CettaMamPrefixStats *out_stats) {
    CettaMamPrefixStats stats;
    memset(&stats, 0, sizeof(stats));
    if (!sess) {
        stats.actual_threads = 1u;
        if (out_stats) *out_stats = stats;
        return cetta_mam_prefix_report_make(CETTA_MAM_PREFIX_FAULT, SIZE_MAX, 0u, 0u, 0u,
                                            "null prefix-wave session");
    }
    stats.actual_threads = sess->actual_threads;
    stats.used_serial_fallback = sess->used_serial_fallback;
    if (total_items == 0u) {
        if (out_stats) *out_stats = stats;
        return cetta_mam_prefix_report_ok();
    }

    void *prefix = sess->prefix;
    const CettaMamPrefixOps *ops = &sess->ops;
    const CettaMamPrefixConfig conf = sess->conf;
    size_t max_wave = sess->max_wave;
    CettaMamWaveSlot *slots = sess->slots;
    CettaMamPrefixKeySet *pending_set = &sess->pending;
    CettaMamParallelPool *pool = sess->pool;
    void *serial_wctx = sess->serial_wctx;
    CettaMamPrefixReport final_report = cetta_mam_prefix_report_ok();

    size_t cursor = 0u;
    while (cursor < total_items) {
        if (conf.interrupt_fn && conf.interrupt_fn(conf.interrupt_ctx)) {
            final_report = cetta_mam_prefix_report_make(CETTA_MAM_PREFIX_INTERRUPTED, cursor, 0u, 0u, 0u,
                                                        "interrupted before wave");
            goto done;
        }

        /* Classify leading item at cursor. */
        CettaMamItemDesc first_desc;
        memset(&first_desc, 0, sizeof(first_desc));
        CettaMamPrefixReport class_err = cetta_mam_prefix_report_ok();
        if (!ops->classify_fn(prefix, cursor, &first_desc, &class_err)) {
            if (class_err.status == CETTA_MAM_PREFIX_OK)
                class_err = cetta_mam_prefix_report_make(CETTA_MAM_PREFIX_NO_MEMORY, cursor, 0u, 0u, 0u,
                                                         "classify failed");
            if (class_err.item_index == SIZE_MAX) class_err.item_index = cursor;
            final_report = class_err;
            goto done;
        }

        /* Barrier items always execute strictly serially on coordinator. */
        if (first_desc.kind == CETTA_MAM_ITEM_BARRIER) {
            uint64_t tx_snap = 0u;
            bool have_tx = false;
            if (ops->begin_tx_fn) {
                if (!ops->begin_tx_fn(prefix, &tx_snap)) {
                    final_report = cetta_mam_prefix_report_make(CETTA_MAM_PREFIX_NO_MEMORY, cursor, 0u, 0u, 0u,
                                                                "barrier begin_tx");
                    goto done;
                }
                have_tx = true;
            }
            CettaMamPrefixReport rep = cetta_mam_prefix_report_ok();
            rep.item_index = cursor;
            ops->serial_fn(prefix, cursor, &rep);
            ++stats.serial_barriers;
            if (rep.status == CETTA_MAM_PREFIX_OK && have_tx && ops->commit_tx_fn) {
                if (!ops->commit_tx_fn(prefix, tx_snap, &rep)) {
                    if (rep.status == CETTA_MAM_PREFIX_OK)
                        rep = cetta_mam_prefix_report_make(CETTA_MAM_PREFIX_NO_MEMORY, cursor, 0u, 0u, 0u,
                                                           "barrier commit_tx");
                }
            }
            if (rep.status != CETTA_MAM_PREFIX_OK) {
                if (have_tx && ops->rollback_tx_fn) {
                    ops->rollback_tx_fn(prefix, tx_snap);
                    ++stats.rollbacks;
                }
                if (rep.item_index == SIZE_MAX) rep.item_index = cursor;
                final_report = rep;
                goto done;
            }
            ++stats.committed_items;
            ++cursor;
            continue;
        }

        /* Form maximal wave of independent singletons with distinct names & no in-wave deps. */
        cetta_mam_keyset_clear(pending_set);
        size_t wlen = 0u;
        slots[wlen].item_index = cursor;
        slots[wlen].desc = first_desc;
        slots[wlen].staged = NULL;
        slots[wlen].ran = false;
        if (first_desc.has_publish_key)
            (void)cetta_mam_keyset_insert(pending_set, prefix, ops, first_desc.publish_key);
        ++wlen;

        while (wlen < max_wave && cursor + wlen < total_items) {
            size_t next_idx = cursor + wlen;
            CettaMamItemDesc desc;
            memset(&desc, 0, sizeof(desc));
            CettaMamPrefixReport cerr = cetta_mam_prefix_report_ok();
            if (!ops->classify_fn(prefix, next_idx, &desc, &cerr)) {
                /* Stop wave cleanly before next_idx; next_idx's error is reported after
                 * the valid prefix [cursor .. cursor + wlen - 1] commits. */
                break;
            }
            if (desc.kind == CETTA_MAM_ITEM_BARRIER) break;

            bool conflicts = false;
            if (desc.has_publish_key &&
                cetta_mam_keyset_contains(pending_set, prefix, ops, desc.publish_key)) {
                conflicts = true;
            }
            for (size_t d = 0u; !conflicts && d < desc.dep_count; ++d) {
                if (cetta_mam_keyset_contains(pending_set, prefix, ops, desc.deps[d]))
                    conflicts = true;
            }
            if (conflicts) break;

            if (desc.has_publish_key &&
                !cetta_mam_keyset_insert(pending_set, prefix, ops, desc.publish_key)) {
                break;
            }
            slots[wlen].item_index = next_idx;
            slots[wlen].desc = desc;
            slots[wlen].staged = NULL;
            slots[wlen].ran = false;
            ++wlen;
        }

        /* Execute wave [cursor .. cursor + wlen - 1] over frozen read-only prefix. */
        CettaMamPrefixEpoch snap_epoch = ops->epoch_fn
            ? ops->epoch_fn(prefix)
            : (CettaMamPrefixEpoch){0u, 0u, 0u};
        CettaMamWaveRunCtx wctx;
        wctx.ro_prefix = prefix;
        wctx.ops = ops;
        wctx.snapshot_epoch = snap_epoch;
        wctx.cancel.pool = (pool && wlen >= 2u) ? pool : NULL;
        wctx.cancel.wave_pos = 0u;
        wctx.cancel.interrupt_fn = conf.interrupt_fn;
        wctx.cancel.interrupt_ctx = conf.interrupt_ctx;
        wctx.slots = slots;

        ++stats.waves_run;
        bool used_parallel_wave = (pool && wlen >= 2u);
        bool wave_interrupted = false;
        if (used_parallel_wave) {
            (void)cetta_mam_parallel_wave_run_ex(pool, wlen, &wctx,
                                                 cetta_mam_prefix_wave_job_adapter,
                                                 conf.interrupt_fn, conf.interrupt_ctx);
            wave_interrupted = cetta_mam_parallel_pool_was_interrupted(pool);
            for (size_t k = 0u; k < wlen; ++k)
                if (slots[k].ran) ++stats.parallel_items;
        } else {
            void *w0 = pool ? cetta_mam_parallel_pool_worker_ctx(pool, 0u) : serial_wctx;
            for (size_t k = 0u; k < wlen; ++k) {
                if (conf.interrupt_fn && conf.interrupt_fn(conf.interrupt_ctx)) {
                    wave_interrupted = true;
                    break;
                }
                if (!cetta_mam_prefix_wave_job_adapter(w0, &wctx, k)) break;
            }
        }

        /* Ordered serial validation and atomic publication on coordinator thread. */
        uint64_t wave_tx = 0u;
        bool have_wave_tx = false;
        if (conf.commit_mode == CETTA_MAM_COMMIT_ATOMIC_WAVE && ops->begin_tx_fn) {
            if (!ops->begin_tx_fn(prefix, &wave_tx)) {
                cetta_mam_prefix_discard_range(prefix, ops, slots, 0u, wlen);
                final_report = cetta_mam_prefix_report_make(CETTA_MAM_PREFIX_NO_MEMORY, cursor, 0u, 0u, 0u,
                                                            "wave begin_tx");
                goto done;
            }
            have_wave_tx = true;
        }

        for (size_t k = 0u; k < wlen; ++k) {
            size_t item_idx = slots[k].item_index;
            if (wave_interrupted || (conf.interrupt_fn && conf.interrupt_fn(conf.interrupt_ctx))) {
                if (have_wave_tx && ops->rollback_tx_fn) {
                    ops->rollback_tx_fn(prefix, wave_tx);
                    ++stats.rollbacks;
                }
                cetta_mam_prefix_discard_range(prefix, ops, slots, k, wlen);
                final_report = cetta_mam_prefix_report_make(CETTA_MAM_PREFIX_INTERRUPTED, item_idx, 0u, 0u, 0u,
                                                            "interrupted before commit");
                goto done;
            }

            CettaMamValidateAction action = CETTA_MAM_VALIDATE_ACCEPT;
            CettaMamPrefixReport val_rep = cetta_mam_prefix_report_ok();
            val_rep.item_index = item_idx;

            if (!slots[k].ran) {
                /* Unclaimed only because an earlier slot speculatively refused
                 * (setting first_fail) and then recovered via serial recheck. */
                action = CETTA_MAM_VALIDATE_RECHECK_SERIAL;
            } else {
                CettaMamPrefixStatus spec_status = slots[k].report.status;
                /* If a worker returned INTERRUPTED strictly because an earlier
                 * slot set pool->first_fail (and that earlier slot recovered via
                 * serial recheck, with no external interrupt), re-run serially.
                 * Genuine external cancellation, OOM, and FAULT are never retried. */
                bool aborted_by_earlier_spec_fail =
                    (spec_status == CETTA_MAM_PREFIX_INTERRUPTED &&
                     used_parallel_wave && !wave_interrupted &&
                     !(conf.interrupt_fn && conf.interrupt_fn(conf.interrupt_ctx)) &&
                     k > atomic_load_explicit(&pool->first_fail, memory_order_acquire));
                if (aborted_by_earlier_spec_fail) {
                    action = CETTA_MAM_VALIDATE_RECHECK_SERIAL;
                } else if (spec_status != CETTA_MAM_PREFIX_OK && spec_status != CETTA_MAM_PREFIX_REFUSED) {
                    if (have_wave_tx && ops->rollback_tx_fn) {
                        ops->rollback_tx_fn(prefix, wave_tx);
                        ++stats.rollbacks;
                    }
                    CettaMamPrefixReport rep = slots[k].report;
                    cetta_mam_prefix_discard_range(prefix, ops, slots, k, wlen);
                    final_report = rep;
                    goto done;
                } else {

                /* Validate publish_key freshness, negative reads, positive reads,
                 * and equation/permission epoch BEFORE accepting OR trusting a
                 * speculative semantic refusal. */
                CettaMamPrefixEpoch cur_epoch = ops->epoch_fn
                    ? ops->epoch_fn(prefix)
                    : (CettaMamPrefixEpoch){0u, 0u, 0u};
                bool content_changed = (cur_epoch.content != snap_epoch.content);
                bool key_conflict = slots[k].desc.has_publish_key && ops->key_present_fn &&
                                    ops->key_present_fn(prefix, slots[k].desc.publish_key);
                bool neg_invalid = slots[k].footprint.neg_overflow;
                if (!neg_invalid && slots[k].footprint.neg_len > 0u) {
                    if (ops->key_present_fn) {
                        for (size_t n = 0u; n < slots[k].footprint.neg_len; ++n) {
                            if (ops->key_present_fn(prefix, slots[k].footprint.neg_reads[n])) {
                                neg_invalid = true;
                                break;
                            }
                        }
                    } else if (content_changed) {
                        neg_invalid = true;
                    }
                }
                bool pos_invalid = slots[k].footprint.pos_overflow;
                if (!pos_invalid && slots[k].footprint.pos_len > 0u) {
                    if (ops->pos_valid_fn) {
                        for (size_t p_i = 0u; p_i < slots[k].footprint.pos_len; ++p_i) {
                            if (!ops->pos_valid_fn(prefix, slots[k].footprint.pos_reads[p_i],
                                                   snap_epoch)) {
                                pos_invalid = true;
                                break;
                            }
                        }
                    } else if (!ops->append_only_immutable_bindings && content_changed) {
                        pos_invalid = true;
                    }
                }
                bool epoch_changed = cur_epoch.equations != snap_epoch.equations ||
                                     cur_epoch.permissions != snap_epoch.permissions;
                bool stale = key_conflict || neg_invalid || pos_invalid || epoch_changed;

                if (spec_status == CETTA_MAM_PREFIX_REFUSED) {
                    if (!stale) {
                        /* Relevant prefix unchanged: speculative refusal persists. */
                        if (have_wave_tx && ops->rollback_tx_fn) {
                            ops->rollback_tx_fn(prefix, wave_tx);
                            ++stats.rollbacks;
                        }
                        CettaMamPrefixReport rep = slots[k].report;
                        if (ops->observe_refusal_fn && slots[k].staged)
                            ops->observe_refusal_fn(prefix, item_idx, slots[k].staged);
                        cetta_mam_prefix_discard_range(prefix, ops, slots, k, wlen);
                        final_report = rep;
                        goto done;
                    }
                    action = CETTA_MAM_VALIDATE_RECHECK_SERIAL;
                    if (ops->validate_fn) {
                        val_rep = slots[k].report;
                        action = ops->validate_fn(prefix, item_idx, spec_status, slots[k].staged,
                                                  &slots[k].footprint, snap_epoch, cur_epoch,
                                                  key_conflict, neg_invalid, pos_invalid,
                                                  epoch_changed, &val_rep);
                        /* Custom validator may prove refusal persists (STOP) or recheck,
                         * never bless a speculative refusal as ACCEPT. */
                        if (action == CETTA_MAM_VALIDATE_ACCEPT)
                            action = CETTA_MAM_VALIDATE_RECHECK_SERIAL;
                    }
                } else {
                    action = stale ? CETTA_MAM_VALIDATE_RECHECK_SERIAL : CETTA_MAM_VALIDATE_ACCEPT;
                    if (ops->validate_fn) {
                        action = ops->validate_fn(prefix, item_idx, spec_status, slots[k].staged,
                                                  &slots[k].footprint, snap_epoch, cur_epoch,
                                                  key_conflict, neg_invalid, pos_invalid,
                                                  epoch_changed, &val_rep);
                        /* Hard guard: custom validator must never bless a stale result. */
                        if (stale && action == CETTA_MAM_VALIDATE_ACCEPT)
                            action = CETTA_MAM_VALIDATE_RECHECK_SERIAL;
                    }
                }

                if (action == CETTA_MAM_VALIDATE_STOP) {
                    if (have_wave_tx && ops->rollback_tx_fn) {
                        ops->rollback_tx_fn(prefix, wave_tx);
                        ++stats.rollbacks;
                    }
                    if (val_rep.status == CETTA_MAM_PREFIX_OK) val_rep.status = CETTA_MAM_PREFIX_REFUSED;
                    if (val_rep.item_index == SIZE_MAX) val_rep.item_index = item_idx;
                    cetta_mam_prefix_discard_range(prefix, ops, slots, k, wlen);
                    final_report = val_rep;
                    goto done;
                }
                }
            }

            uint64_t item_tx = 0u;
            bool have_item_tx = false;
            if (conf.commit_mode == CETTA_MAM_COMMIT_PREFIX && ops->begin_tx_fn) {
                if (!ops->begin_tx_fn(prefix, &item_tx)) {
                    cetta_mam_prefix_discard_range(prefix, ops, slots, k, wlen);
                    final_report = cetta_mam_prefix_report_make(CETTA_MAM_PREFIX_NO_MEMORY, item_idx, 0u, 0u, 0u,
                                                                "item begin_tx");
                    goto done;
                }
                have_item_tx = true;
            }

            CettaMamPrefixReport pub_rep = cetta_mam_prefix_report_ok();
            pub_rep.item_index = item_idx;
            if (action == CETTA_MAM_VALIDATE_RECHECK_SERIAL) {
                if (slots[k].staged && ops->discard_staged_fn) {
                    ops->discard_staged_fn(prefix, item_idx, slots[k].staged);
                    slots[k].staged = NULL;
                }
                ++stats.rechecked_items;
                ops->serial_fn(prefix, item_idx, &pub_rep);
            } else {
                ops->publish_fn(prefix, item_idx, &slots[k].staged, &pub_rep);
                if (slots[k].staged && ops->discard_staged_fn) {
                    ops->discard_staged_fn(prefix, item_idx, slots[k].staged);
                    slots[k].staged = NULL;
                }
            }

            if (pub_rep.status == CETTA_MAM_PREFIX_OK && have_item_tx && ops->commit_tx_fn) {
                if (!ops->commit_tx_fn(prefix, item_tx, &pub_rep)) {
                    if (pub_rep.status == CETTA_MAM_PREFIX_OK)
                        pub_rep = cetta_mam_prefix_report_make(CETTA_MAM_PREFIX_NO_MEMORY, item_idx, 0u, 0u, 0u,
                                                               "item commit_tx");
                }
            }

            if (pub_rep.status != CETTA_MAM_PREFIX_OK) {
                if (have_wave_tx && ops->rollback_tx_fn) {
                    ops->rollback_tx_fn(prefix, wave_tx);
                    ++stats.rollbacks;
                } else if (have_item_tx && ops->rollback_tx_fn) {
                    ops->rollback_tx_fn(prefix, item_tx);
                    ++stats.rollbacks;
                }
                if (pub_rep.item_index == SIZE_MAX) pub_rep.item_index = item_idx;
                cetta_mam_prefix_discard_range(prefix, ops, slots, k, wlen);
                final_report = pub_rep;
                goto done;
            }
            ++stats.committed_items;
        }

        if (have_wave_tx && ops->commit_tx_fn) {
            CettaMamPrefixReport commit_rep = cetta_mam_prefix_report_ok();
            commit_rep.item_index = cursor;
            if (!ops->commit_tx_fn(prefix, wave_tx, &commit_rep)) {
                if (ops->rollback_tx_fn) {
                    ops->rollback_tx_fn(prefix, wave_tx);
                    ++stats.rollbacks;
                }
                if (commit_rep.status == CETTA_MAM_PREFIX_OK)
                    commit_rep = cetta_mam_prefix_report_make(CETTA_MAM_PREFIX_NO_MEMORY, cursor, 0u, 0u, 0u,
                                                              "wave commit_tx");
                if (commit_rep.item_index == SIZE_MAX) commit_rep.item_index = cursor;
                final_report = commit_rep;
                goto done;
            }
        }

        cursor += wlen;
    }

done:
    if (out_stats) *out_stats = stats;
    return final_report;
}

static inline CettaMamPrefixReport cetta_mam_prefix_run(
        void *prefix, size_t total_items, const CettaMamPrefixOps *ops,
        const CettaMamPrefixConfig *cfg, CettaMamPrefixStats *out_stats) {
    CettaMamPrefixStats stats;
    memset(&stats, 0, sizeof(stats));
    stats.actual_threads = 1u;

    if (!ops || !ops->classify_fn || !ops->check_fn || !ops->publish_fn || !ops->serial_fn) {
        if (out_stats) *out_stats = stats;
        return cetta_mam_prefix_report_make(CETTA_MAM_PREFIX_FAULT, SIZE_MAX, 0u, 0u, 0u,
                                            "incomplete prefix-wave ops");
    }
    if (total_items == 0u) {
        if (out_stats) *out_stats = stats;
        return cetta_mam_prefix_report_ok();
    }

    CettaMamPrefixConfig conf;
    if (cfg) {
        conf = *cfg;
    } else {
        memset(&conf, 0, sizeof(conf));
        conf.num_threads = 1u;
        conf.allow_serial_fallback = true;
    }
    if (!conf.max_wave || conf.max_wave > total_items) {
        size_t mw = conf.max_wave ? conf.max_wave : 64u;
        conf.max_wave = mw > total_items ? total_items : mw;
    }
    if (total_items < 2u) conf.num_threads = 1u;

    CettaMamPrefixReport init_err = cetta_mam_prefix_report_ok();
    CettaMamPrefixSession *sess = cetta_mam_prefix_session_create(prefix, ops, &conf, &init_err);
    if (!sess) {
        if (out_stats) *out_stats = stats;
        return init_err;
    }
    CettaMamPrefixReport rep = cetta_mam_prefix_session_run(sess, total_items, out_stats);
    cetta_mam_prefix_session_destroy(sess);
    return rep;
}

#endif /* CETTA_MAM_PREFIX_WAVE_H */
