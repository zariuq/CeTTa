/* tcalc_prefix_wave_test.c - comprehensive qualification suite for:
 *   1. Shared MAM parallel-prefix wave engine (native/mam/cetta_mam_prefix_wave.h)
 *      exercised against a faithful Revision.Independent domain model with
 *      worker-private TcTerms pools across 1, 2, 4, and 8 threads.
 *   2. Real Transform parallel-prefix batch client (native/tcalc/tcalc_parallel.h)
 *      across 1, 2, 4, and 8 threads (pure read-only waves, mixed barriers,
 *      earliest-error determinism, atomic wave rollback, and interruption).
 */
#ifndef _POSIX_C_SOURCE
#define _POSIX_C_SOURCE 200809L
#endif

#include "tcalc_parallel.h"
#include "tcalc_memory.h"
#include "tcalc_core.h"
#include "tcalc_binder.h"
#include "tcalc_digits.h"
#include "tcalc_pool.h"
#include "tcalc_records.h"
#include "tcalc_cursor.h"

#include <assert.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static void sleep_ms(unsigned ms) {
    struct timespec ts;
    ts.tv_sec = (time_t)(ms / 1000u);
    ts.tv_nsec = (long)((ms % 1000u) * 1000000u);
    nanosleep(&ts, NULL);
}

/* ============================================================================
 * Part A: Independent-Revision Domain Model Client (with worker-private TcTerms)
 * ============================================================================ */

typedef enum {
    ITEM_DEF = 0,          /* independent singleton definition */
    ITEM_THM = 1,          /* independent singleton theorem */
    ITEM_IND_BLOCK = 2,    /* serialized inductive block barrier */
    ITEM_QUOT_BLOCK = 3,   /* serialized quotient block barrier */
    ITEM_EQ_DEF = 4,       /* serialized equation/reduction update */
    ITEM_POLICY_CHANGE = 5 /* serialized permission / visibility policy change */
} ModelItemKind;

typedef enum {
    INJECT_NONE = 0,
    INJECT_REFUSE_CHECK = 1,
    INJECT_OOM_CHECK = 2,
    INJECT_OOM_PUBLISH = 3,
    INJECT_BUMP_EQ_ON_PUBLISH = 4,     /* simulates equation change mid-wave */
    INJECT_REVOKE_PERM_ON_PUBLISH = 5, /* simulates permission revocation mid-wave */
    INJECT_MUTATE_POS_ON_PUBLISH = 6   /* simulates non-append-only positive binding mutation */
} ModelFault;

typedef struct {
    ModelItemKind kind;
    const char   *name;
    uint64_t      name_hash;     /* custom hash (can intentionally collide!) */
    uint64_t      subject_id;
    uint64_t      source_line;
    const char   *deps[4];
    uint64_t      dep_hashes[4];
    size_t        dep_count;
    const char   *dynamic_lookup;       /* looked up dynamically during check (NOT declared in classify deps!) */
    uint64_t      dynamic_expect_tag;   /* if != 0 and dynamic_lookup exists with different tag -> reason 1004 */
    const char   *forbid_present;       /* if present during check/serial -> reason 1005 (newly forbidden) */
    const char   *neg_reads[2];  /* names expected absent during check */
    uint64_t      neg_hashes[2];
    size_t        neg_count;
    bool          needs_perm;    /* requires prefix->perm_allow_opaque == true */
    bool          set_perm_to;   /* for ITEM_POLICY_CHANGE */
    unsigned      delay_ms;      /* adversarial timing skew */
    ModelFault    fault;
    uint32_t      fault_reason;
    const char   *fault_detail;
    uint64_t      value_tag;
} ModelItem;

typedef struct {
    const char *name;
    uint64_t    hash;
    uint64_t    digest;
    uint64_t    value_tag;
    uint64_t    mutated_at_content;
    bool        checked_serially;
} ModelEntry;

typedef struct {
    const char *name;
    uint64_t    hash;
    uint64_t    digest;
    uint64_t    value_tag;
    bool        checked_serially;
    bool        bump_eq_on_publish;
    bool        revoke_perm_on_publish;
    bool        mutate_pos_on_publish;
    ModelFault  publish_fault;
    uint32_t    fault_reason;
    uint64_t    subject_id;
    uint64_t    source_line;
    const char *fault_detail;
} ModelStaged;

typedef struct {
    TcTerms *terms; /* worker-private TcTerms table */
    uint32_t worker_id;
} ModelWorker;

typedef struct {
    const ModelItem    *items;
    size_t              nitems;

    ModelEntry         *entries;
    size_t              entry_count;
    size_t              entry_cap;

    CettaMamPrefixEpoch epoch;
    bool                perm_allow_opaque;

    /* Snapshot for atomic rollback */
    size_t              tx_entry_count;
    CettaMamPrefixEpoch tx_epoch;
    bool                tx_perm_allow_opaque;
    bool                tx_has_entry0;
    ModelEntry          tx_entry0;

    /* Diagnostics & concurrency checks */
    _Atomic int         in_flight_workers;
    _Atomic size_t      staged_allocs;
    _Atomic size_t      staged_frees;
    int                 fail_bg_worker_init_id; /* >= 0 fails that worker_id in worker_init */
    _Atomic bool       *trigger_interrupt_flag;
    size_t              trigger_interrupt_at_idx;
} ModelPrefix;

static uint64_t model_hash_str(const char *s) {
    uint64_t h = 14695981039346656037ULL;
    for (const unsigned char *p = (const unsigned char *)s; *p; ++p) {
        h ^= (uint64_t)*p;
        h *= 1099511628211ULL;
    }
    return h ? h : 1ULL;
}

static CettaMamPrefixKey model_key(const char *name, uint64_t custom_hash) {
    CettaMamPrefixKey k;
    k.hash = custom_hash ? custom_hash : model_hash_str(name);
    k.id = 0u;
    k.payload = name;
    return k;
}

static const ModelEntry *model_find(const ModelPrefix *p, const char *name) {
    for (size_t i = 0u; i < p->entry_count; ++i) {
        if (strcmp(p->entries[i].name, name) == 0) return &p->entries[i];
    }
    return NULL;
}

static bool model_same_key(const void *vprefix, CettaMamPrefixKey a, CettaMamPrefixKey b) {
    (void)vprefix;
    const char *sa = (const char *)a.payload;
    const char *sb = (const char *)b.payload;
    return sa && sb && strcmp(sa, sb) == 0;
}

static bool model_key_present(const void *vprefix, CettaMamPrefixKey k) {
    const ModelPrefix *p = (const ModelPrefix *)vprefix;
    return k.payload && model_find(p, (const char *)k.payload) != NULL;
}

static CettaMamPrefixEpoch model_epoch(const void *vprefix) {
    const ModelPrefix *p = (const ModelPrefix *)vprefix;
    return p->epoch;
}

static bool model_worker_init(uint32_t worker_id, void *shared_ctx, void **out_worker_ctx) {
    ModelPrefix *p = (ModelPrefix *)shared_ctx;
    if (p->fail_bg_worker_init_id >= 0 && (int)worker_id == p->fail_bg_worker_init_id)
        return false;
    ModelWorker *w = (ModelWorker *)calloc(1u, sizeof(*w));
    if (!w) return false;
    w->terms = tc_terms_new();
    if (!w->terms) { free(w); return false; }
    w->worker_id = worker_id;
    *out_worker_ctx = w;
    return true;
}

static void model_worker_fini(uint32_t worker_id, void *shared_ctx, void *worker_ctx) {
    (void)worker_id;
    (void)shared_ctx;
    ModelWorker *w = (ModelWorker *)worker_ctx;
    if (!w) return;
    tc_terms_free(w->terms);
    free(w);
}

static bool model_classify(const void *vprefix, size_t item_idx,
                           CettaMamItemDesc *out_desc, CettaMamPrefixReport *out_err) {
    (void)out_err;
    const ModelPrefix *p = (const ModelPrefix *)vprefix;
    const ModelItem *it = &p->items[item_idx];
    memset(out_desc, 0, sizeof(*out_desc));

    bool is_indep = (it->kind == ITEM_DEF || it->kind == ITEM_THM);
    out_desc->kind = is_indep ? CETTA_MAM_ITEM_INDEPENDENT : CETTA_MAM_ITEM_BARRIER;
    if (it->name) {
        out_desc->has_publish_key = true;
        out_desc->publish_key = model_key(it->name, it->name_hash);
    }
    /* Note: deps array must outlive classify_fn for wave formation. */
    static _Thread_local CettaMamPrefixKey dep_buf[4];
    for (size_t d = 0u; d < it->dep_count && d < 4u; ++d) {
        dep_buf[d] = model_key(it->deps[d], it->dep_hashes[d]);
    }
    out_desc->deps = it->dep_count ? dep_buf : NULL;
    out_desc->dep_count = it->dep_count;
    return true;
}

/* Deterministic digest computed inside worker-private TcTerms so every thread
 * exercises real term interning without touching any shared mutable pool. */
static uint64_t model_compute_digest(TcTerms *terms, const ModelPrefix *p,
                                     const ModelItem *it, bool *oom) {
    TcTerm name_sym = tc_symbol(terms, it->name, strlen(it->name));
    if (!name_sym) { *oom = true; return 0u; }
    uint64_t acc = model_hash_str(it->name) ^ (it->value_tag * 0x9e3779b97f4a7c15ULL);
    acc ^= p->epoch.equations * 0xbf58476d1ce4e5b9ULL;
    acc ^= (p->perm_allow_opaque ? 0x1111u : 0x2222u);
    for (size_t d = 0u; d < it->dep_count; ++d) {
        const ModelEntry *e = model_find(p, it->deps[d]);
        TcTerm ds = tc_symbol(terms, it->deps[d], strlen(it->deps[d]));
        if (!ds) { *oom = true; return 0u; }
        TcTerm pair[2] = {name_sym, ds};
        TcTerm app = tc_expression(terms, pair, 2u);
        if (!app) { *oom = true; return 0u; }
        acc ^= (e ? e->digest : 0ULL) + 0x9e3779b97f4a7c15ULL + (acc << 6) + (acc >> 2);
    }
    for (size_t n = 0u; n < it->neg_count; ++n) {
        const ModelEntry *e = model_find(p, it->neg_reads[n]);
        if (e) acc ^= 0xCAFEBABE00000000ULL ^ e->digest;
    }
    return acc;
}

static void model_check(void *worker_ctx, const void *ro_prefix, size_t item_idx,
                        CettaMamPrefixEpoch snapshot_epoch,
                        const CettaMamPrefixCancel *cancel,
                        CettaMamPrefixFootprint *footprint,
                        void **staged_out, CettaMamPrefixReport *report_out) {
    ModelWorker *w = (ModelWorker *)worker_ctx;
    const ModelPrefix *p = (const ModelPrefix *)ro_prefix;
    const ModelItem *it = &p->items[item_idx];
    ModelPrefix *mut_diag = (ModelPrefix *)(uintptr_t)ro_prefix; /* atomic diag counter only */

    atomic_fetch_add_explicit(&mut_diag->in_flight_workers, 1, memory_order_acq_rel);

    if (p->trigger_interrupt_flag && item_idx == p->trigger_interrupt_at_idx) {
        atomic_store_explicit(p->trigger_interrupt_flag, true, memory_order_release);
    }

    if (it->delay_ms > 0u) {
        unsigned remaining = it->delay_ms;
        while (remaining > 0u) {
            if (cetta_mam_prefix_cancelled(cancel)) {
                atomic_fetch_sub_explicit(&mut_diag->in_flight_workers, 1, memory_order_acq_rel);
                *report_out = cetta_mam_prefix_report_make(
                    CETTA_MAM_PREFIX_INTERRUPTED, item_idx, 0u, it->subject_id,
                    it->source_line, "cancelled during check");
                return;
            }
            unsigned step = remaining > 2u ? 2u : remaining;
            sleep_ms(step);
            remaining -= step;
        }
    }

    if (cetta_mam_prefix_cancelled(cancel)) {
        atomic_fetch_sub_explicit(&mut_diag->in_flight_workers, 1, memory_order_acq_rel);
        *report_out = cetta_mam_prefix_report_make(
            CETTA_MAM_PREFIX_INTERRUPTED, item_idx, 0u, it->subject_id,
            it->source_line, "cancelled");
        return;
    }

    /* Freshness check against frozen prefix (Independent.Controls.stale_name). */
    if (it->name && model_find(p, it->name) != NULL) {
        atomic_fetch_sub_explicit(&mut_diag->in_flight_workers, 1, memory_order_acq_rel);
        *report_out = cetta_mam_prefix_report_make(
            CETTA_MAM_PREFIX_REFUSED, item_idx, 1001u, it->subject_id,
            it->source_line, "duplicate declaration name");
        return;
    }

    /* Permission check (Independent.allowed q u c). */
    if (it->needs_perm && !p->perm_allow_opaque) {
        atomic_fetch_sub_explicit(&mut_diag->in_flight_workers, 1, memory_order_acq_rel);
        *report_out = cetta_mam_prefix_report_make(
            CETTA_MAM_PREFIX_REFUSED, item_idx, 1002u, it->subject_id,
            it->source_line, "permission revoked by prefix policy");
        return;
    }

    /* Positive dependencies. */
    for (size_t d = 0u; d < it->dep_count; ++d) {
        if (!cetta_mam_footprint_add_pos(footprint, model_key(it->deps[d], it->dep_hashes[d]))) {
            atomic_fetch_sub_explicit(&mut_diag->in_flight_workers, 1, memory_order_acq_rel);
            *report_out = cetta_mam_prefix_report_make(
                CETTA_MAM_PREFIX_NO_MEMORY, item_idx, 1u, it->subject_id,
                it->source_line, "footprint pos_reads OOM");
            return;
        }
        if (model_find(p, it->deps[d]) == NULL) {
            atomic_fetch_sub_explicit(&mut_diag->in_flight_workers, 1, memory_order_acq_rel);
            *report_out = cetta_mam_prefix_report_make(
                CETTA_MAM_PREFIX_REFUSED, item_idx, 1003u, it->subject_id,
                it->source_line, "missing dependency");
            return;
        }
    }

    /* Dynamic undeclared lookup (exercises speculative refusal -> serial success
     * or speculative refusal -> changed error/provenance when an earlier wave item
     * adds dynamic_lookup). */
    if (it->dynamic_lookup) {
        const ModelEntry *de = model_find(p, it->dynamic_lookup);
        if (!de) {
            if (!cetta_mam_footprint_add_neg(footprint, model_key(it->dynamic_lookup, 0u))) {
                atomic_fetch_sub_explicit(&mut_diag->in_flight_workers, 1, memory_order_acq_rel);
                *report_out = cetta_mam_prefix_report_make(
                    CETTA_MAM_PREFIX_NO_MEMORY, item_idx, 1u, it->subject_id,
                    it->source_line, "footprint dynamic neg OOM");
                return;
            }
            atomic_fetch_sub_explicit(&mut_diag->in_flight_workers, 1, memory_order_acq_rel);
            *report_out = cetta_mam_prefix_report_make(
                CETTA_MAM_PREFIX_REFUSED, item_idx, 1003u, it->subject_id,
                it->source_line, "missing dynamic lookup");
            return;
        }
        if (!cetta_mam_footprint_add_pos(footprint, model_key(it->dynamic_lookup, 0u))) {
            atomic_fetch_sub_explicit(&mut_diag->in_flight_workers, 1, memory_order_acq_rel);
            *report_out = cetta_mam_prefix_report_make(
                CETTA_MAM_PREFIX_NO_MEMORY, item_idx, 1u, it->subject_id,
                it->source_line, "footprint dynamic pos OOM");
            return;
        }
        if (it->dynamic_expect_tag && de->value_tag != it->dynamic_expect_tag) {
            atomic_fetch_sub_explicit(&mut_diag->in_flight_workers, 1, memory_order_acq_rel);
            *report_out = cetta_mam_prefix_report_make(
                CETTA_MAM_PREFIX_REFUSED, item_idx, 1004u, it->subject_id,
                it->source_line, "incompatible dynamic binding tag");
            return;
        }
    }

    /* Forbidden presence check (exercises speculative success -> newly forbidden refusal). */
    if (it->forbid_present) {
        if (model_find(p, it->forbid_present) != NULL) {
            atomic_fetch_sub_explicit(&mut_diag->in_flight_workers, 1, memory_order_acq_rel);
            *report_out = cetta_mam_prefix_report_make(
                CETTA_MAM_PREFIX_REFUSED, item_idx, 1005u, it->subject_id,
                it->source_line, "forbidden symbol now present");
            return;
        }
        if (!cetta_mam_footprint_add_neg(footprint, model_key(it->forbid_present, 0u))) {
            atomic_fetch_sub_explicit(&mut_diag->in_flight_workers, 1, memory_order_acq_rel);
            *report_out = cetta_mam_prefix_report_make(
                CETTA_MAM_PREFIX_NO_MEMORY, item_idx, 1u, it->subject_id,
                it->source_line, "footprint forbid neg OOM");
            return;
        }
    }

    /* Negative reads: record keys observed absent in snapshot. */
    for (size_t n = 0u; n < it->neg_count; ++n) {
        if (model_find(p, it->neg_reads[n]) == NULL) {
            if (!cetta_mam_footprint_add_neg(footprint, model_key(it->neg_reads[n], it->neg_hashes[n]))) {
                atomic_fetch_sub_explicit(&mut_diag->in_flight_workers, 1, memory_order_acq_rel);
                *report_out = cetta_mam_prefix_report_make(
                    CETTA_MAM_PREFIX_NO_MEMORY, item_idx, 1u, it->subject_id,
                    it->source_line, "footprint neg_reads OOM");
                return;
            }
        }
    }

    if (it->fault == INJECT_OOM_CHECK) {
        atomic_fetch_sub_explicit(&mut_diag->in_flight_workers, 1, memory_order_acq_rel);
        *report_out = cetta_mam_prefix_report_make(
            CETTA_MAM_PREFIX_NO_MEMORY, item_idx, it->fault_reason, it->subject_id,
            it->source_line, it->fault_detail ? it->fault_detail : "injected check OOM");
        return;
    }
    if (it->fault == INJECT_REFUSE_CHECK) {
        atomic_fetch_sub_explicit(&mut_diag->in_flight_workers, 1, memory_order_acq_rel);
        *report_out = cetta_mam_prefix_report_make(
            CETTA_MAM_PREFIX_REFUSED, item_idx, it->fault_reason, it->subject_id,
            it->source_line, it->fault_detail ? it->fault_detail : "injected check refusal");
        return;
    }

    bool oom = false;
    uint64_t digest = model_compute_digest(w->terms, p, it, &oom);
    if (oom) {
        atomic_fetch_sub_explicit(&mut_diag->in_flight_workers, 1, memory_order_acq_rel);
        *report_out = cetta_mam_prefix_report_make(
            CETTA_MAM_PREFIX_NO_MEMORY, item_idx, 1u, it->subject_id,
            it->source_line, "worker TcTerms OOM");
        return;
    }

    ModelStaged *st = (ModelStaged *)calloc(1u, sizeof(*st));
    if (!st) {
        atomic_fetch_sub_explicit(&mut_diag->in_flight_workers, 1, memory_order_acq_rel);
        *report_out = cetta_mam_prefix_report_make(
            CETTA_MAM_PREFIX_NO_MEMORY, item_idx, 1u, it->subject_id,
            it->source_line, "staged allocation OOM");
        return;
    }
    atomic_fetch_add_explicit(&mut_diag->staged_allocs, 1u, memory_order_relaxed);
    (void)snapshot_epoch;
    st->name = it->name;
    st->hash = it->name_hash ? it->name_hash : model_hash_str(it->name);
    st->digest = digest;
    st->value_tag = it->value_tag;
    st->checked_serially = false;
    st->bump_eq_on_publish = (it->fault == INJECT_BUMP_EQ_ON_PUBLISH);
    st->revoke_perm_on_publish = (it->fault == INJECT_REVOKE_PERM_ON_PUBLISH);
    st->mutate_pos_on_publish = (it->fault == INJECT_MUTATE_POS_ON_PUBLISH);
    st->publish_fault = it->fault;
    st->fault_reason = it->fault_reason;
    st->subject_id = it->subject_id;
    st->source_line = it->source_line;
    st->fault_detail = it->fault_detail;

    *staged_out = st;
    *report_out = cetta_mam_prefix_report_ok();
    report_out->item_index = item_idx;
    atomic_fetch_sub_explicit(&mut_diag->in_flight_workers, 1, memory_order_acq_rel);
}

static bool model_append_entry(ModelPrefix *p, ModelEntry e) {
    if (p->entry_count == p->entry_cap) {
        size_t ncap = p->entry_cap ? p->entry_cap * 2u : 16u;
        ModelEntry *ne = (ModelEntry *)realloc(p->entries, ncap * sizeof(ModelEntry));
        if (!ne) return false;
        p->entries = ne;
        p->entry_cap = ncap;
    }
    p->entries[p->entry_count++] = e;
    return true;
}

static bool model_begin_tx(void *vprefix, uint64_t *out_snapshot) {
    ModelPrefix *p = (ModelPrefix *)vprefix;
    p->tx_entry_count = p->entry_count;
    p->tx_epoch = p->epoch;
    p->tx_perm_allow_opaque = p->perm_allow_opaque;
    p->tx_has_entry0 = (p->entry_count > 0u);
    if (p->tx_has_entry0) p->tx_entry0 = p->entries[0];
    *out_snapshot = (uint64_t)p->entry_count;
    return true;
}

static void model_rollback_tx(void *vprefix, uint64_t snapshot) {
    ModelPrefix *p = (ModelPrefix *)vprefix;
    (void)snapshot;
    p->entry_count = p->tx_entry_count;
    p->epoch = p->tx_epoch;
    p->perm_allow_opaque = p->tx_perm_allow_opaque;
    if (p->tx_has_entry0 && p->entry_count > 0u) p->entries[0] = p->tx_entry0;
}

static void model_publish(void *vprefix, size_t item_idx, void **staged_inout,
                          CettaMamPrefixReport *report_out) {
    ModelPrefix *p = (ModelPrefix *)vprefix;
    ModelStaged *st = (ModelStaged *)(*staged_inout);
    assert(atomic_load_explicit(&p->in_flight_workers, memory_order_acquire) == 0);
    assert(st != NULL);

    if (st->publish_fault == INJECT_OOM_PUBLISH) {
        *report_out = cetta_mam_prefix_report_make(
            CETTA_MAM_PREFIX_NO_MEMORY, item_idx, st->fault_reason, st->subject_id,
            st->source_line, st->fault_detail ? st->fault_detail : "injected publish OOM");
        return;
    }

    ModelEntry e;
    e.name = st->name;
    e.hash = st->hash;
    e.digest = st->digest;
    e.value_tag = st->value_tag;
    e.mutated_at_content = 0u;
    e.checked_serially = st->checked_serially;
    if (!model_append_entry(p, e)) {
        *report_out = cetta_mam_prefix_report_make(
            CETTA_MAM_PREFIX_NO_MEMORY, item_idx, 1u, st->subject_id,
            st->source_line, "prefix env append OOM");
        return;
    }
    ++p->epoch.content;
    if (st->bump_eq_on_publish) ++p->epoch.equations;
    if (st->revoke_perm_on_publish) {
        p->perm_allow_opaque = false;
        ++p->epoch.permissions;
    }
    if (st->mutate_pos_on_publish && p->entry_count >= 1u) {
        /* Mutates entry 0 in place to exercise non-append-only pos_reads invalidation. */
        p->entries[0].value_tag ^= 0x55AAu;
        p->entries[0].digest ^= 0x12345678ULL;
        p->entries[0].mutated_at_content = p->epoch.content;
    }
    *report_out = cetta_mam_prefix_report_ok();
    report_out->item_index = item_idx;
}

static void model_discard(void *vprefix, size_t item_idx, void *staged) {
    ModelPrefix *p = (ModelPrefix *)vprefix;
    (void)item_idx;
    if (!staged) return;
    free(staged);
    atomic_fetch_add_explicit(&p->staged_frees, 1u, memory_order_relaxed);
}

static void model_serial(void *vprefix, size_t item_idx, CettaMamPrefixReport *report_out) {
    ModelPrefix *p = (ModelPrefix *)vprefix;
    const ModelItem *it = &p->items[item_idx];
    /* Strict invariant: ZERO workers may be in-flight during any serialized barrier/recheck! */
    assert(atomic_load_explicit(&p->in_flight_workers, memory_order_acquire) == 0);

    if (it->name && model_find(p, it->name) != NULL) {
        *report_out = cetta_mam_prefix_report_make(
            CETTA_MAM_PREFIX_REFUSED, item_idx, 1001u, it->subject_id,
            it->source_line, "duplicate declaration name");
        return;
    }
    if (it->needs_perm && !p->perm_allow_opaque) {
        *report_out = cetta_mam_prefix_report_make(
            CETTA_MAM_PREFIX_REFUSED, item_idx, 1002u, it->subject_id,
            it->source_line, "permission revoked by prefix policy");
        return;
    }
    for (size_t d = 0u; d < it->dep_count; ++d) {
        if (model_find(p, it->deps[d]) == NULL) {
            *report_out = cetta_mam_prefix_report_make(
                CETTA_MAM_PREFIX_REFUSED, item_idx, 1003u, it->subject_id,
                it->source_line, "missing dependency");
            return;
        }
    }
    if (it->dynamic_lookup) {
        const ModelEntry *de = model_find(p, it->dynamic_lookup);
        if (!de) {
            *report_out = cetta_mam_prefix_report_make(
                CETTA_MAM_PREFIX_REFUSED, item_idx, 1003u, it->subject_id,
                it->source_line, "missing dynamic lookup");
            return;
        }
        if (it->dynamic_expect_tag && de->value_tag != it->dynamic_expect_tag) {
            *report_out = cetta_mam_prefix_report_make(
                CETTA_MAM_PREFIX_REFUSED, item_idx, 1004u, it->subject_id,
                it->source_line, "incompatible dynamic binding tag");
            return;
        }
    }
    if (it->forbid_present && model_find(p, it->forbid_present) != NULL) {
        *report_out = cetta_mam_prefix_report_make(
            CETTA_MAM_PREFIX_REFUSED, item_idx, 1005u, it->subject_id,
            it->source_line, "forbidden symbol now present");
        return;
    }
    if (it->fault == INJECT_OOM_CHECK || it->fault == INJECT_OOM_PUBLISH) {
        *report_out = cetta_mam_prefix_report_make(
            CETTA_MAM_PREFIX_NO_MEMORY, item_idx, it->fault_reason, it->subject_id,
            it->source_line, it->fault_detail ? it->fault_detail : "injected serial OOM");
        return;
    }
    if (it->fault == INJECT_REFUSE_CHECK) {
        *report_out = cetta_mam_prefix_report_make(
            CETTA_MAM_PREFIX_REFUSED, item_idx, it->fault_reason, it->subject_id,
            it->source_line, it->fault_detail ? it->fault_detail : "injected serial refusal");
        return;
    }

    TcTerms *tmp = tc_terms_new();
    if (!tmp) {
        *report_out = cetta_mam_prefix_report_make(
            CETTA_MAM_PREFIX_NO_MEMORY, item_idx, 1u, it->subject_id,
            it->source_line, "serial TcTerms OOM");
        return;
    }
    bool oom = false;
    uint64_t digest = model_compute_digest(tmp, p, it, &oom);
    tc_terms_free(tmp);
    if (oom) {
        *report_out = cetta_mam_prefix_report_make(
            CETTA_MAM_PREFIX_NO_MEMORY, item_idx, 1u, it->subject_id,
            it->source_line, "serial digest OOM");
        return;
    }

    ModelEntry e;
    e.name = it->name;
    e.hash = it->name_hash ? it->name_hash : model_hash_str(it->name);
    e.digest = digest;
    e.value_tag = it->value_tag;
    e.mutated_at_content = 0u;
    e.checked_serially = true;
    if (!model_append_entry(p, e)) {
        *report_out = cetta_mam_prefix_report_make(
            CETTA_MAM_PREFIX_NO_MEMORY, item_idx, 1u, it->subject_id,
            it->source_line, "serial env append OOM");
        return;
    }

    ++p->epoch.content;
    if (it->kind == ITEM_IND_BLOCK || it->kind == ITEM_QUOT_BLOCK ||
        it->kind == ITEM_EQ_DEF || it->fault == INJECT_BUMP_EQ_ON_PUBLISH) {
        ++p->epoch.equations;
    }
    if (it->kind == ITEM_POLICY_CHANGE || it->fault == INJECT_REVOKE_PERM_ON_PUBLISH) {
        p->perm_allow_opaque = (it->kind == ITEM_POLICY_CHANGE) ? it->set_perm_to : false;
        ++p->epoch.permissions;
    }
    if (it->fault == INJECT_MUTATE_POS_ON_PUBLISH && p->entry_count >= 1u) {
        p->entries[0].value_tag ^= 0x55AAu;
        p->entries[0].digest ^= 0x12345678ULL;
        p->entries[0].mutated_at_content = p->epoch.content;
    }

    *report_out = cetta_mam_prefix_report_ok();
    report_out->item_index = item_idx;
}

static bool model_pos_valid(const void *vprefix, CettaMamPrefixKey key,
                            CettaMamPrefixEpoch snapshot_epoch) {
    const ModelPrefix *p = (const ModelPrefix *)vprefix;
    if (!key.payload) return false;
    const ModelEntry *e = model_find(p, (const char *)key.payload);
    return e != NULL && e->mutated_at_content <= snapshot_epoch.content;
}

static CettaMamPrefixOps model_ops(void) {
    CettaMamPrefixOps ops;
    memset(&ops, 0, sizeof(ops));
    ops.worker_init = model_worker_init;
    ops.worker_fini = model_worker_fini;
    ops.epoch_fn = model_epoch;
    ops.classify_fn = model_classify;
    ops.same_key_fn = model_same_key;
    ops.key_present_fn = model_key_present;
    ops.append_only_immutable_bindings = true;
    ops.check_fn = model_check;
    ops.begin_tx_fn = model_begin_tx;
    ops.rollback_tx_fn = model_rollback_tx;
    ops.publish_fn = model_publish;
    ops.discard_staged_fn = model_discard;
    ops.serial_fn = model_serial;
    return ops;
}

static void model_prefix_init(ModelPrefix *p, const ModelItem *items, size_t nitems) {
    memset(p, 0, sizeof(*p));
    p->items = items;
    p->nitems = nitems;
    p->perm_allow_opaque = true;
    p->fail_bg_worker_init_id = -1;
    p->trigger_interrupt_at_idx = SIZE_MAX;
}

static void model_prefix_free(ModelPrefix *p) {
    free(p->entries);
    p->entries = NULL;
    p->entry_count = p->entry_cap = 0u;
}

static void assert_reports_equal(const CettaMamPrefixReport *a, const CettaMamPrefixReport *b) {
    assert(a->status == b->status);
    assert(a->item_index == b->item_index);
    assert(a->reason_code == b->reason_code);
    assert(a->subject_id == b->subject_id);
    assert(a->source_line == b->source_line);
    assert(strcmp(a->detail, b->detail) == 0);
}

static void assert_prefixes_equal(const ModelPrefix *a, const ModelPrefix *b) {
    assert(a->entry_count == b->entry_count);
    assert(a->epoch.content == b->epoch.content);
    assert(a->epoch.equations == b->epoch.equations);
    assert(a->epoch.permissions == b->epoch.permissions);
    assert(a->perm_allow_opaque == b->perm_allow_opaque);
    for (size_t i = 0u; i < a->entry_count; ++i) {
        assert(strcmp(a->entries[i].name, b->entries[i].name) == 0);
        assert(a->entries[i].digest == b->entries[i].digest);
    }
}

static const uint32_t THREAD_COUNTS[4] = {1u, 2u, 4u, 8u};

static void test_indep_parity_1_2_4_8(void) {
    static char names[64][24];
    ModelItem items[64];
    memset(items, 0, sizeof(items));
    for (size_t i = 0u; i < 64u; ++i) {
        snprintf(names[i], sizeof(names[i]), "decl_%zu", i);
        items[i].name = names[i];
        items[i].subject_id = 100u + i;
        items[i].source_line = i + 1u;
        items[i].value_tag = i * 7u + 3u;
        if (i == 0u) {
            items[i].kind = ITEM_IND_BLOCK;
        } else if (i == 16u) {
            items[i].kind = ITEM_QUOT_BLOCK;
            items[i].deps[0] = names[0];
            items[i].dep_count = 1u;
        } else if (i == 32u) {
            items[i].kind = ITEM_EQ_DEF;
            items[i].deps[0] = names[16];
            items[i].dep_count = 1u;
        } else if (i == 48u) {
            items[i].kind = ITEM_POLICY_CHANGE;
            items[i].set_perm_to = true;
        } else {
            items[i].kind = (i % 2u == 0u) ? ITEM_DEF : ITEM_THM;
            items[i].deps[0] = names[0];
            items[i].dep_count = 1u;
            if (i > 16u && (i % 5u == 0u)) {
                /* Creates an intra-wave dep on i-1 to exercise dynamic wave breaking. */
                items[i].deps[1] = names[i - 1u];
                items[i].dep_count = 2u;
            }
            if (i > 32u) items[i].needs_perm = true;
        }
    }

    CettaMamPrefixOps ops = model_ops();
    for (int mode = 0; mode < 2; ++mode) {
        ModelPrefix base;
        CettaMamPrefixReport base_rep;
        for (size_t t = 0u; t < 4u; ++t) {
            ModelPrefix cur;
            model_prefix_init(&cur, items, 64u);
            CettaMamPrefixConfig cfg;
            memset(&cfg, 0, sizeof(cfg));
            cfg.num_threads = THREAD_COUNTS[t];
            cfg.max_wave = 16u;
            cfg.commit_mode = (mode == 0) ? CETTA_MAM_COMMIT_PREFIX : CETTA_MAM_COMMIT_ATOMIC_WAVE;
            cfg.allow_serial_fallback = false;
            CettaMamPrefixStats stats;
            CettaMamPrefixReport rep = cetta_mam_prefix_run(&cur, 64u, &ops, &cfg, &stats);

            assert(rep.status == CETTA_MAM_PREFIX_OK);
            assert(cur.entry_count == 64u);
            assert(stats.serial_barriers == 4u);
            assert(stats.committed_items == 64u);
            assert(stats.rollbacks == 0u);
            assert(atomic_load(&cur.staged_allocs) == atomic_load(&cur.staged_frees));
            if (THREAD_COUNTS[t] >= 2u) {
                assert(stats.actual_threads == THREAD_COUNTS[t]);
                assert(stats.parallel_items >= 40u);
            }
            if (t == 0u) {
                base = cur;
                base_rep = rep;
            } else {
                assert_reports_equal(&base_rep, &rep);
                assert_prefixes_equal(&base, &cur);
                model_prefix_free(&cur);
            }
        }
        model_prefix_free(&base);
    }
    printf("PASS: test_indep_parity_1_2_4_8 (64 items, 4 barriers, COMMIT_PREFIX & ATOMIC_WAVE across 1/2/4/8 threads)\n");
}

static void test_indep_hash_collision_distinct_names(void) {
    /* First two items share identical hash 0xDEADBEEF but distinct full names:
     * MUST both run in the same parallel wave and commit. Third item duplicates
     * "alpha" with the same hash: MUST break wave and be refused deterministically. */
    const uint64_t COLLIDE = 0xDEADBEEFULL;
    ModelItem items[4];
    memset(items, 0, sizeof(items));
    items[0] = (ModelItem){.kind = ITEM_DEF, .name = "alpha", .name_hash = COLLIDE, .subject_id = 1, .source_line = 1, .value_tag = 11};
    items[1] = (ModelItem){.kind = ITEM_DEF, .name = "beta",  .name_hash = COLLIDE, .subject_id = 2, .source_line = 2, .value_tag = 22};
    items[2] = (ModelItem){.kind = ITEM_DEF, .name = "alpha", .name_hash = COLLIDE, .subject_id = 3, .source_line = 3, .value_tag = 33};
    items[3] = (ModelItem){.kind = ITEM_DEF, .name = "gamma", .name_hash = COLLIDE, .subject_id = 4, .source_line = 4, .value_tag = 44};

    CettaMamPrefixOps ops = model_ops();
    ModelPrefix base;
    CettaMamPrefixReport base_rep;
    for (size_t t = 0u; t < 4u; ++t) {
        ModelPrefix cur;
        model_prefix_init(&cur, items, 4u);
        CettaMamPrefixConfig cfg = {.num_threads = THREAD_COUNTS[t], .max_wave = 16u,
                                    .commit_mode = CETTA_MAM_COMMIT_PREFIX, .allow_serial_fallback = false};
        CettaMamPrefixStats stats;
        CettaMamPrefixReport rep = cetta_mam_prefix_run(&cur, 4u, &ops, &cfg, &stats);

        assert(rep.status == CETTA_MAM_PREFIX_REFUSED);
        assert(rep.item_index == 2u);
        assert(rep.reason_code == 1001u);
        assert(rep.subject_id == 3u);
        assert(rep.source_line == 3u);
        assert(cur.entry_count == 2u);
        assert(atomic_load(&cur.staged_allocs) == atomic_load(&cur.staged_frees));
        if (THREAD_COUNTS[t] >= 2u) assert(stats.parallel_items >= 2u);

        if (t == 0u) { base = cur; base_rep = rep; }
        else {
            assert_reports_equal(&base_rep, &rep);
            assert_prefixes_equal(&base, &cur);
            model_prefix_free(&cur);
        }
    }
    model_prefix_free(&base);
    printf("PASS: test_indep_hash_collision_distinct_names (full-key equality + stale_name refusal across 1/2/4/8 threads)\n");
}

static void test_indep_negative_read_and_epoch_recheck(void) {
    /* Item 0 publishes "shadow"; Item 1 has a negative read on "shadow" (observed
     * absent during the snapshot!) -> commit loop MUST detect neg_invalidated and
     * re-run Item 1 serially so its digest matches 1-thread serial order!
     * Item 2 bumps epoch.equations on publish; Item 3 observes old epoch.equations ->
     * commit loop MUST detect epoch_changed and re-run Item 3 serially! */
    ModelItem items[5];
    memset(items, 0, sizeof(items));
    items[0] = (ModelItem){.kind = ITEM_DEF, .name = "shadow", .subject_id = 10, .source_line = 1, .value_tag = 1};
    items[1] = (ModelItem){.kind = ITEM_DEF, .name = "neg_reader", .subject_id = 11, .source_line = 2,
                           .neg_reads = {"shadow", NULL}, .neg_count = 1u, .value_tag = 2};
    items[2] = (ModelItem){.kind = ITEM_DEF, .name = "eq_bumper", .subject_id = 12, .source_line = 3,
                           .fault = INJECT_BUMP_EQ_ON_PUBLISH, .value_tag = 3};
    items[3] = (ModelItem){.kind = ITEM_DEF, .name = "eq_observer", .subject_id = 13, .source_line = 4, .value_tag = 4};
    items[4] = (ModelItem){.kind = ITEM_POLICY_CHANGE, .name = "revoke_perm", .subject_id = 14, .source_line = 5,
                           .set_perm_to = false, .value_tag = 5};

    CettaMamPrefixOps ops = model_ops();
    ModelPrefix base;
    for (size_t t = 0u; t < 4u; ++t) {
        ModelPrefix cur;
        model_prefix_init(&cur, items, 5u);
        CettaMamPrefixConfig cfg = {.num_threads = THREAD_COUNTS[t], .max_wave = 16u,
                                    .commit_mode = CETTA_MAM_COMMIT_PREFIX, .allow_serial_fallback = false};
        CettaMamPrefixStats stats;
        CettaMamPrefixReport rep = cetta_mam_prefix_run(&cur, 5u, &ops, &cfg, &stats);
        assert(rep.status == CETTA_MAM_PREFIX_OK);
        assert(cur.entry_count == 5u);
        assert(stats.rechecked_items == 2u); /* item 1 (neg_read) + item 3 (epoch_changed) */
        assert(cur.entries[1].checked_serially == true);
        assert(cur.entries[3].checked_serially == true);
        assert(atomic_load(&cur.staged_allocs) == atomic_load(&cur.staged_frees));

        if (t == 0u) base = cur;
        else {
            assert_prefixes_equal(&base, &cur);
            model_prefix_free(&cur);
        }
    }
    model_prefix_free(&base);

    /* Now verify permission revocation refuses dependent item across 1/2/4/8 threads. */
    ModelItem perm_items[4];
    memset(perm_items, 0, sizeof(perm_items));
    perm_items[0] = (ModelItem){.kind = ITEM_DEF, .name = "ok_before", .needs_perm = true, .subject_id = 20, .source_line = 1, .value_tag = 1};
    perm_items[1] = (ModelItem){.kind = ITEM_POLICY_CHANGE, .name = "revoke", .set_perm_to = false, .subject_id = 21, .source_line = 2, .value_tag = 2};
    perm_items[2] = (ModelItem){.kind = ITEM_DEF, .name = "ok_public", .needs_perm = false, .subject_id = 22, .source_line = 3, .value_tag = 3};
    perm_items[3] = (ModelItem){.kind = ITEM_THM, .name = "denied_after", .needs_perm = true, .subject_id = 23, .source_line = 4, .value_tag = 4};

    CettaMamPrefixReport base_rep;
    for (size_t t = 0u; t < 4u; ++t) {
        ModelPrefix cur;
        model_prefix_init(&cur, perm_items, 4u);
        CettaMamPrefixConfig cfg = {.num_threads = THREAD_COUNTS[t], .max_wave = 16u,
                                    .commit_mode = CETTA_MAM_COMMIT_PREFIX, .allow_serial_fallback = false};
        CettaMamPrefixReport rep = cetta_mam_prefix_run(&cur, 4u, &ops, &cfg, NULL);
        assert(rep.status == CETTA_MAM_PREFIX_REFUSED);
        assert(rep.item_index == 3u);
        assert(rep.reason_code == 1002u);
        assert(rep.subject_id == 23u);
        assert(cur.entry_count == 3u);
        assert(atomic_load(&cur.staged_allocs) == atomic_load(&cur.staged_frees));
        if (t == 0u) base_rep = rep;
        else assert_reports_equal(&base_rep, &rep);
        model_prefix_free(&cur);
    }
    printf("PASS: test_indep_negative_read_and_epoch_recheck (neg_reads + eq epoch + perm revocation across 1/2/4/8 threads)\n");
}

static void test_indep_earliest_error_timing_skew(void) {
    /* Wave 1 (items 0..3) commits cleanly; Wave 2 (barrier at 4, then items 5..15):
     * item 7 sleeps 12ms and returns REFUSED; item 10 fails immediately (0ms) with REFUSED;
     * item 13 fails immediately (0ms) with NO_MEMORY.
     * Across 1/2/4/8 threads, item 7 MUST win every single time! */
    static char names[16][24];
    ModelItem items[16];
    memset(items, 0, sizeof(items));
    for (size_t i = 0u; i < 16u; ++i) {
        snprintf(names[i], sizeof(names[i]), "skew_%zu", i);
        items[i].kind = (i == 4u) ? ITEM_IND_BLOCK : ITEM_DEF;
        items[i].name = names[i];
        items[i].subject_id = 500u + i;
        items[i].source_line = 100u + i;
        items[i].value_tag = i + 1u;
    }
    items[7].delay_ms = 12u;
    items[7].fault = INJECT_REFUSE_CHECK;
    items[7].fault_reason = 42u;
    items[7].fault_detail = "earliest type mismatch at skew_7";

    items[10].delay_ms = 0u;
    items[10].fault = INJECT_REFUSE_CHECK;
    items[10].fault_reason = 99u;
    items[10].fault_detail = "later refusal at skew_10";

    items[13].delay_ms = 0u;
    items[13].fault = INJECT_OOM_CHECK;
    items[13].fault_reason = 1u;
    items[13].fault_detail = "later OOM at skew_13";

    CettaMamPrefixOps ops = model_ops();
    for (int mode = 0; mode < 2; ++mode) {
        CettaMamPrefixReport base_rep;
        for (size_t t = 0u; t < 4u; ++t) {
            ModelPrefix cur;
            model_prefix_init(&cur, items, 16u);
            CettaMamPrefixConfig cfg = {.num_threads = THREAD_COUNTS[t], .max_wave = 16u,
                                        .commit_mode = (mode == 0) ? CETTA_MAM_COMMIT_PREFIX
                                                                   : CETTA_MAM_COMMIT_ATOMIC_WAVE,
                                        .allow_serial_fallback = false};
            CettaMamPrefixStats stats;
            CettaMamPrefixReport rep = cetta_mam_prefix_run(&cur, 16u, &ops, &cfg, &stats);
            assert(rep.status == CETTA_MAM_PREFIX_REFUSED);
            assert(rep.item_index == 7u);
            assert(rep.reason_code == 42u);
            assert(rep.subject_id == 507u);
            assert(rep.source_line == 107u);
            assert(strcmp(rep.detail, "earliest type mismatch at skew_7") == 0);
            if (mode == 0) {
                assert(cur.entry_count == 7u); /* [0..6] committed */
                assert(stats.rollbacks == 0u);
            } else {
                assert(cur.entry_count == 5u); /* Wave 1 [0..3] + barrier [4] intact; Wave 2 [5..15] rolled back! */
                assert(stats.rollbacks == 1u);
            }
            assert(atomic_load(&cur.staged_allocs) == atomic_load(&cur.staged_frees));
            if (t == 0u) base_rep = rep;
            else assert_reports_equal(&base_rep, &rep);
            model_prefix_free(&cur);
        }
    }
    printf("PASS: test_indep_earliest_error_timing_skew (slow earlier refusal beats fast later refusal/OOM across 1/2/4/8 threads)\n");
}

static void test_indep_oom_vs_refusal_and_atomic_rollback(void) {
    /* Case 1: Earlier slow OOM (item 2) vs later fast refusal (item 6) -> MUST report NO_MEMORY at 2! */
    static char names[8][24];
    ModelItem items[8];
    memset(items, 0, sizeof(items));
    for (size_t i = 0u; i < 8u; ++i) {
        snprintf(names[i], sizeof(names[i]), "oom_%zu", i);
        items[i] = (ModelItem){.kind = ITEM_DEF, .name = names[i], .subject_id = 700u + i,
                               .source_line = i + 1u, .value_tag = i};
    }
    items[2].delay_ms = 10u;
    items[2].fault = INJECT_OOM_CHECK;
    items[2].fault_reason = 1u;
    items[2].fault_detail = "early check OOM";
    items[6].fault = INJECT_REFUSE_CHECK;
    items[6].fault_reason = 77u;
    items[6].fault_detail = "later refusal";

    CettaMamPrefixOps ops = model_ops();
    for (size_t t = 0u; t < 4u; ++t) {
        ModelPrefix cur;
        model_prefix_init(&cur, items, 8u);
        CettaMamPrefixConfig cfg = {.num_threads = THREAD_COUNTS[t], .max_wave = 16u,
                                    .commit_mode = CETTA_MAM_COMMIT_ATOMIC_WAVE, .allow_serial_fallback = false};
        CettaMamPrefixStats stats;
        CettaMamPrefixReport rep = cetta_mam_prefix_run(&cur, 8u, &ops, &cfg, &stats);
        assert(rep.status == CETTA_MAM_PREFIX_NO_MEMORY);
        assert(rep.item_index == 2u);
        assert(cur.entry_count == 0u);
        assert(stats.rollbacks == 1u);
        assert(atomic_load(&cur.staged_allocs) == atomic_load(&cur.staged_frees));
        model_prefix_free(&cur);
    }

    /* Case 2: Publish-phase OOM at item 5 in ATOMIC_WAVE rolls back items 0..4 completely! */
    items[2].delay_ms = 0u;
    items[2].fault = INJECT_NONE;
    items[6].fault = INJECT_NONE;
    items[5].fault = INJECT_OOM_PUBLISH;
    items[5].fault_reason = 1u;
    items[5].fault_detail = "publish OOM at 5";

    for (size_t t = 0u; t < 4u; ++t) {
        ModelPrefix cur;
        model_prefix_init(&cur, items, 8u);
        CettaMamPrefixConfig cfg = {.num_threads = THREAD_COUNTS[t], .max_wave = 16u,
                                    .commit_mode = CETTA_MAM_COMMIT_ATOMIC_WAVE, .allow_serial_fallback = false};
        CettaMamPrefixStats stats;
        CettaMamPrefixReport rep = cetta_mam_prefix_run(&cur, 8u, &ops, &cfg, &stats);
        assert(rep.status == CETTA_MAM_PREFIX_NO_MEMORY);
        assert(rep.item_index == 5u);
        assert(cur.entry_count == 0u);
        assert(cur.epoch.content == 0u);
        assert(stats.rollbacks == 1u);
        assert(atomic_load(&cur.staged_allocs) == atomic_load(&cur.staged_frees));
        model_prefix_free(&cur);
    }
    printf("PASS: test_indep_oom_vs_refusal_and_atomic_rollback (NO_MEMORY distinct from REFUSED + clean rollback across 1/2/4/8 threads)\n");
}

static bool poll_atomic_interrupt(void *ctx) {
    return atomic_load_explicit((_Atomic bool *)ctx, memory_order_acquire);
}

static void test_indep_external_interruption(void) {
    static char names[24][24];
    ModelItem items[24];
    memset(items, 0, sizeof(items));
    for (size_t i = 0u; i < 24u; ++i) {
        snprintf(names[i], sizeof(names[i]), "intr_%zu", i);
        items[i] = (ModelItem){.kind = ITEM_DEF, .name = names[i], .subject_id = 900u + i,
                               .source_line = i + 1u, .delay_ms = (i >= 4u ? 4u : 0u), .value_tag = i};
    }

    CettaMamPrefixOps ops = model_ops();
    for (int mode = 0; mode < 2; ++mode) {
        for (size_t t = 0u; t < 4u; ++t) {
            _Atomic bool flag = false;
            ModelPrefix cur;
            model_prefix_init(&cur, items, 24u);
            cur.trigger_interrupt_flag = &flag;
            cur.trigger_interrupt_at_idx = 3u;

            CettaMamPrefixConfig cfg = {.num_threads = THREAD_COUNTS[t], .max_wave = 24u,
                                        .commit_mode = (mode == 0) ? CETTA_MAM_COMMIT_PREFIX
                                                                   : CETTA_MAM_COMMIT_ATOMIC_WAVE,
                                        .allow_serial_fallback = false,
                                        .interrupt_fn = poll_atomic_interrupt,
                                        .interrupt_ctx = &flag};
            CettaMamPrefixStats stats;
            CettaMamPrefixReport rep = cetta_mam_prefix_run(&cur, 24u, &ops, &cfg, &stats);
            assert(rep.status == CETTA_MAM_PREFIX_INTERRUPTED);
            assert(atomic_load(&cur.staged_allocs) == atomic_load(&cur.staged_frees));
            if (mode == 1) {
                assert(cur.entry_count == 0u);
                assert(stats.rollbacks == 1u);
            }
            model_prefix_free(&cur);
        }
    }
    printf("PASS: test_indep_external_interruption (clean INTERRUPTED + atomic rollback + 0 leaks across 1/2/4/8 threads)\n");
}

static void test_indep_serial_fallback(void) {
    static char names[8][24];
    ModelItem items[8];
    memset(items, 0, sizeof(items));
    for (size_t i = 0u; i < 8u; ++i) {
        snprintf(names[i], sizeof(names[i]), "fb_%zu", i);
        items[i] = (ModelItem){.kind = ITEM_DEF, .name = names[i], .subject_id = i, .source_line = i + 1u, .value_tag = i + 5u};
    }
    CettaMamPrefixOps ops = model_ops();

    ModelPrefix baseline;
    model_prefix_init(&baseline, items, 8u);
    CettaMamPrefixConfig cfg1 = {.num_threads = 1u, .max_wave = 8u, .allow_serial_fallback = true};
    assert(cetta_mam_prefix_run(&baseline, 8u, &ops, &cfg1, NULL).status == CETTA_MAM_PREFIX_OK);

    /* Simulate background worker 1 init failure with fallback enabled -> matches baseline! */
    ModelPrefix fb;
    model_prefix_init(&fb, items, 8u);
    fb.fail_bg_worker_init_id = 1;
    CettaMamPrefixConfig cfg_fb = {.num_threads = 4u, .max_wave = 8u, .allow_serial_fallback = true};
    CettaMamPrefixStats stats;
    CettaMamPrefixReport rep = cetta_mam_prefix_run(&fb, 8u, &ops, &cfg_fb, &stats);
    assert(rep.status == CETTA_MAM_PREFIX_OK);
    assert(stats.used_serial_fallback == true);
    assert(stats.actual_threads == 1u);
    assert_prefixes_equal(&baseline, &fb);
    assert(atomic_load(&fb.staged_allocs) == atomic_load(&fb.staged_frees));
    model_prefix_free(&fb);

    /* Same failure with fallback disabled -> NO_MEMORY! */
    ModelPrefix nofb;
    model_prefix_init(&nofb, items, 8u);
    nofb.fail_bg_worker_init_id = 1;
    CettaMamPrefixConfig cfg_nofb = {.num_threads = 4u, .max_wave = 8u, .allow_serial_fallback = false};
    rep = cetta_mam_prefix_run(&nofb, 8u, &ops, &cfg_nofb, &stats);
    assert(rep.status == CETTA_MAM_PREFIX_NO_MEMORY);
    assert(nofb.entry_count == 0u);
    assert(atomic_load(&nofb.staged_allocs) == atomic_load(&nofb.staged_frees));
    model_prefix_free(&nofb);
    model_prefix_free(&baseline);
    printf("PASS: test_indep_serial_fallback (allow_serial_fallback true & false)\n");
}

static CettaMamValidateAction buggy_always_accept_validator(
        void *prefix, size_t item_idx, CettaMamPrefixStatus spec_status,
        const void *staged, const CettaMamPrefixFootprint *footprint,
        CettaMamPrefixEpoch snapshot_epoch, CettaMamPrefixEpoch current_epoch,
        bool key_conflict, bool neg_invalidated, bool pos_invalidated,
        bool epoch_changed, CettaMamPrefixReport *report_out) {
    (void)prefix; (void)item_idx; (void)spec_status; (void)staged; (void)footprint;
    (void)snapshot_epoch; (void)current_epoch; (void)key_conflict;
    (void)neg_invalidated; (void)pos_invalidated; (void)epoch_changed; (void)report_out;
    return CETTA_MAM_VALIDATE_ACCEPT; /* deliberately buggy: coordinator MUST override when stale/refused */
}

static void test_indep_speculative_refusal_counterexamples(void) {
    CettaMamPrefixOps ops = model_ops();

    /* Counterexample 1: Speculative REFUSED -> serial SUCCESS!
     * Item 0 (slow, 8ms) adds K. Item 1 (fast, 0ms) dynamically looks up absent K,
     * records K in neg_reads, and speculatively returns REFUSED (setting first_fail=1).
     * Item 2 follows in the same wave (may be unclaimed due to first_fail=1).
     * Serial execution commits K, then Item 1 SUCCEEDS, then Item 2 SUCCEEDS! */
    ModelItem ce1[3];
    memset(ce1, 0, sizeof(ce1));
    ce1[0] = (ModelItem){.kind = ITEM_DEF, .name = "K", .subject_id = 101, .source_line = 1,
                         .delay_ms = 8u, .value_tag = 77u};
    ce1[1] = (ModelItem){.kind = ITEM_THM, .name = "uses_K", .subject_id = 102, .source_line = 2,
                         .dynamic_lookup = "K", .dynamic_expect_tag = 77u, .value_tag = 2u};
    ce1[2] = (ModelItem){.kind = ITEM_DEF, .name = "after_K", .subject_id = 103, .source_line = 3,
                         .delay_ms = 10u, .value_tag = 3u};

    for (int mode = 0; mode < 2; ++mode) {
        ModelPrefix base;
        for (size_t t = 0u; t < 4u; ++t) {
            ModelPrefix cur;
            model_prefix_init(&cur, ce1, 3u);
            CettaMamPrefixConfig cfg = {.num_threads = THREAD_COUNTS[t], .max_wave = 8u,
                                        .commit_mode = (mode == 0) ? CETTA_MAM_COMMIT_PREFIX
                                                                   : CETTA_MAM_COMMIT_ATOMIC_WAVE,
                                        .allow_serial_fallback = false};
            CettaMamPrefixStats stats;
            CettaMamPrefixReport rep = cetta_mam_prefix_run(&cur, 3u, &ops, &cfg, &stats);
            assert(rep.status == CETTA_MAM_PREFIX_OK);
            assert(cur.entry_count == 3u);
            assert(stats.rechecked_items >= 1u);
            assert(atomic_load(&cur.staged_allocs) == atomic_load(&cur.staged_frees));
            if (t == 0u) base = cur;
            else {
                assert_prefixes_equal(&base, &cur);
                model_prefix_free(&cur);
            }
        }
        model_prefix_free(&base);
    }

    /* Counterexample 2: Speculative SUCCESS -> newly forbidden REFUSED!
     * Item 0 adds "banned" (and another case revokes perm); Item 1 speculatively
     * succeeds because "banned" was absent in snapshot, recording neg_read("banned").
     * Commit loop detects neg_invalidated and rechecks serially -> REFUSED (1005),
     * rolling back the entire wave in COMMIT_ATOMIC_WAVE! */
    ModelItem ce2[3];
    memset(ce2, 0, sizeof(ce2));
    ce2[0] = (ModelItem){.kind = ITEM_DEF, .name = "banned", .subject_id = 201, .source_line = 1,
                         .value_tag = 1u};
    ce2[1] = (ModelItem){.kind = ITEM_THM, .name = "needs_no_banned", .subject_id = 202, .source_line = 2,
                         .forbid_present = "banned", .value_tag = 2u};
    ce2[2] = (ModelItem){.kind = ITEM_DEF, .name = "trailing", .subject_id = 203, .source_line = 3,
                         .value_tag = 3u};

    for (int mode = 0; mode < 2; ++mode) {
        CettaMamPrefixReport base_rep;
        for (size_t t = 0u; t < 4u; ++t) {
            ModelPrefix cur;
            model_prefix_init(&cur, ce2, 3u);
            CettaMamPrefixConfig cfg = {.num_threads = THREAD_COUNTS[t], .max_wave = 8u,
                                        .commit_mode = (mode == 0) ? CETTA_MAM_COMMIT_PREFIX
                                                                   : CETTA_MAM_COMMIT_ATOMIC_WAVE,
                                        .allow_serial_fallback = false};
            CettaMamPrefixStats stats;
            CettaMamPrefixReport rep = cetta_mam_prefix_run(&cur, 3u, &ops, &cfg, &stats);
            assert(rep.status == CETTA_MAM_PREFIX_REFUSED);
            assert(rep.item_index == 1u);
            assert(rep.reason_code == 1005u);
            assert(strcmp(rep.detail, "forbidden symbol now present") == 0);
            assert(stats.rechecked_items == 1u);
            if (mode == 0) assert(cur.entry_count == 1u);
            else { assert(cur.entry_count == 0u); assert(stats.rollbacks == 1u); }
            assert(atomic_load(&cur.staged_allocs) == atomic_load(&cur.staged_frees));
            if (t == 0u) base_rep = rep;
            else assert_reports_equal(&base_rep, &rep);
            model_prefix_free(&cur);
        }
    }

    /* Counterexample 3: Speculative REFUSED -> CHANGED error/provenance!
     * Item 0 adds K with tag=77. Item 1 expects K with tag=99. Speculatively, K is
     * absent so Item 1 refuses with reason=1003 ("missing dynamic lookup"). After
     * Item 0 commits K, serial recheck finds K and refuses with reason=1004
     * ("incompatible dynamic binding tag") across 1/2/4/8 threads in both modes! */
    ModelItem ce3[2];
    memset(ce3, 0, sizeof(ce3));
    ce3[0] = (ModelItem){.kind = ITEM_DEF, .name = "K", .subject_id = 301, .source_line = 1,
                         .delay_ms = 6u, .value_tag = 77u};
    ce3[1] = (ModelItem){.kind = ITEM_THM, .name = "wrong_tag_K", .subject_id = 302, .source_line = 2,
                         .dynamic_lookup = "K", .dynamic_expect_tag = 99u, .value_tag = 2u};

    for (int mode = 0; mode < 2; ++mode) {
        CettaMamPrefixReport base_rep;
        for (size_t t = 0u; t < 4u; ++t) {
            ModelPrefix cur;
            model_prefix_init(&cur, ce3, 2u);
            CettaMamPrefixConfig cfg = {.num_threads = THREAD_COUNTS[t], .max_wave = 8u,
                                        .commit_mode = (mode == 0) ? CETTA_MAM_COMMIT_PREFIX
                                                                   : CETTA_MAM_COMMIT_ATOMIC_WAVE,
                                        .allow_serial_fallback = false};
            CettaMamPrefixStats stats;
            CettaMamPrefixReport rep = cetta_mam_prefix_run(&cur, 2u, &ops, &cfg, &stats);
            assert(rep.status == CETTA_MAM_PREFIX_REFUSED);
            assert(rep.item_index == 1u);
            assert(rep.reason_code == 1004u);
            assert(strcmp(rep.detail, "incompatible dynamic binding tag") == 0);
            assert(stats.rechecked_items == 1u);
            if (mode == 0) assert(cur.entry_count == 1u);
            else { assert(cur.entry_count == 0u); assert(stats.rollbacks == 1u); }
            assert(atomic_load(&cur.staged_allocs) == atomic_load(&cur.staged_frees));
            if (t == 0u) base_rep = rep;
            else assert_reports_equal(&base_rep, &rep);
            model_prefix_free(&cur);
        }
    }

    /* Counterexample 4: Non-append-only positive binding mutation + buggy validator guard!
     * Wave 1 (barrier): adds "base_key" (tag=10).
     * Wave 2: Item 1 mutates "base_key" on publish (tag ^= 0x55AA). Item 2 reads
     * "base_key" positively (expecting tag=10) -> speculatively SUCCEEDS against
     * snapshot. With pos_valid_fn (and even with a deliberately buggy validate_fn
     * returning ACCEPT!), coordinator MUST force RECHECK_SERIAL and refuse Item 2
     * with reason=1004 in both modes across 1/2/4/8 threads! */
    ModelItem ce4[3];
    memset(ce4, 0, sizeof(ce4));
    ce4[0] = (ModelItem){.kind = ITEM_IND_BLOCK, .name = "base_key", .subject_id = 401, .source_line = 1,
                         .value_tag = 10u};
    ce4[1] = (ModelItem){.kind = ITEM_DEF, .name = "mutator", .subject_id = 402, .source_line = 2,
                         .fault = INJECT_MUTATE_POS_ON_PUBLISH, .value_tag = 1u};
    ce4[2] = (ModelItem){.kind = ITEM_THM, .name = "pos_reader", .subject_id = 403, .source_line = 3,
                         .dynamic_lookup = "base_key", .dynamic_expect_tag = 10u, .value_tag = 2u};

    CettaMamPrefixOps ops_non_append = model_ops();
    ops_non_append.append_only_immutable_bindings = false;
    ops_non_append.pos_valid_fn = model_pos_valid;
    ops_non_append.validate_fn = buggy_always_accept_validator; /* MUST be overridden! */

    for (int mode = 0; mode < 2; ++mode) {
        for (size_t t = 0u; t < 4u; ++t) {
            ModelPrefix cur;
            model_prefix_init(&cur, ce4, 3u);
            CettaMamPrefixConfig cfg = {.num_threads = THREAD_COUNTS[t], .max_wave = 8u,
                                        .commit_mode = (mode == 0) ? CETTA_MAM_COMMIT_PREFIX
                                                                   : CETTA_MAM_COMMIT_ATOMIC_WAVE,
                                        .allow_serial_fallback = false};
            CettaMamPrefixStats stats;
            CettaMamPrefixReport rep = cetta_mam_prefix_run(&cur, 3u, &ops_non_append, &cfg, &stats);
            assert(rep.status == CETTA_MAM_PREFIX_REFUSED);
            assert(rep.item_index == 2u);
            assert(rep.reason_code == 1004u);
            assert(stats.rechecked_items == 1u);
            if (mode == 0) assert(cur.entry_count == 2u);
            else { assert(cur.entry_count == 1u); assert(stats.rollbacks == 1u); }
            assert(atomic_load(&cur.staged_allocs) == atomic_load(&cur.staged_frees));
            model_prefix_free(&cur);
        }
    }

    /* Also verify conservative fallback when append_only_immutable_bindings==false and pos_valid_fn==NULL. */
    CettaMamPrefixOps ops_cons = model_ops();
    ops_cons.append_only_immutable_bindings = false;
    ops_cons.pos_valid_fn = NULL;
    ops_cons.validate_fn = buggy_always_accept_validator;
    {
        ModelPrefix cur;
        model_prefix_init(&cur, ce4, 3u);
        CettaMamPrefixConfig cfg = {.num_threads = 4u, .max_wave = 8u,
                                    .commit_mode = CETTA_MAM_COMMIT_ATOMIC_WAVE,
                                    .allow_serial_fallback = false};
        CettaMamPrefixStats stats;
        CettaMamPrefixReport rep = cetta_mam_prefix_run(&cur, 3u, &ops_cons, &cfg, &stats);
        assert(rep.status == CETTA_MAM_PREFIX_REFUSED);
        assert(rep.item_index == 2u);
        assert(rep.reason_code == 1004u);
        assert(stats.rechecked_items == 1u);
        assert(cur.entry_count == 1u);
        assert(stats.rollbacks == 1u);
        assert(atomic_load(&cur.staged_allocs) == atomic_load(&cur.staged_frees));
        model_prefix_free(&cur);
    }

    printf("PASS: test_indep_speculative_refusal_counterexamples (refused->ok, ok->forbidden, refused->new-provenance, non-append pos_reads & buggy validator guard across 1/2/4/8t in both modes)\n");
}

/* ============================================================================
 * Part B: Real Transform Session Batch Client (tcalc_session_run_batch)
 * ============================================================================ */

static const char TCALC_PROG[] =
    "(budget 200000) (step one) (native-binder lam)\n"
    "(result-sort \"P\" \"Sort\") (result-sort \"T\" \"Sort\")\n"
    "(result-sort \"a\" \"P\") (result-sort \"b\" \"P\")\n"
    "(telescope \"s\" (Pi (\"P\") (x. (result (\"P\")))))\n"
    "(telescope \"p\" (Pi (\"P\") (x. (result (\"T\")))))\n"
    "(telescope \"q\" (Pi (\"P\") (x. (result (\"T\")))))\n"
    "(telescope \"all\" (Pi (Arrow (\"P\") (\"T\")) (f. (result (\"T\")))))\n"
    "(mode ok (in 0) (out) (sorts \"T\")) (family ok ok)\n"
    "(mode next (in 0) (out 1) (sorts \"P\" \"P\")) (family next next)\n"
    "(mode known (in 0) (out) (sorts \"P\"))\n"
    "(infer 0-q (($x (\"P\"))) (ok (\"p\" $x)) --- (ok (\"q\" $x)))\n"
    "(infer 1-all (($f (Arrow (\"P\") (\"T\")))) (fresh ($x (\"P\")) (ok (@apply $f $x))) --- (ok (\"all\" $f)))\n"
    "(infer 2-next --- (next (\"a\") (\"b\")))\n"
    "(infer 3-next (($x (\"P\")) ($y (\"P\"))) (next $x $y) --- (next (\"s\" $x) (\"s\" $y)))\n"
    "(infer 4-known (($x (\"P\")) ($y (\"P\"))) (read (said $x $y)) --- (known $x))\n"
    "(admit say (read (say $x)) (next $x $y) (ok (\"q\" $y)) --- (said $x $y))\n";

static TcText tc_str(const char *s) {
    TcText t = {s, strlen(s)};
    return t;
}

static void test_tcalc_readonly_classifier(void) {
    const char *ro[] = {
        "(proof (ok (\"q\" (\"a\"))) (derivation))",
        "  ; leading comment\n  (line every-q)",
        "(query (next (\"a\")))",
        "(derive (next (\"a\") (\"b\")))",
        "(form-judgment (next (\"a\") (\"b\")))",
        "(derive-sequent (sequent (context) (next (\"a\") (\"b\"))))",
        "(form-sequent (sequent (context) (next (\"a\") (\"b\"))))",
        "(form-term (context) (\"P\") (\"s\" (\"a\")))",
        "(read-judgment (derivation))",
        "(read-sequent (derivation))"
    };
    const char *barriers[] = {
        "(terms t 1 (construct \"a\"))",
        "(release t 1)",
        "(given every-p (ok (\"p\" (\"a\"))))",
        "(extend (telescope \"c\" (result (\"P\"))) ())",
        "(lemma every-q (derivation))",
        "(ask t (next (\"a\")))",
        "(refusals why (ok (\"q\" (\"a\"))))",
        "(ask-command t (say (\"a\")))",
        "(fire say (\"a\"))",
        "not-a-form",
        "",
        "   ; comment only"
    };
    for (size_t i = 0u; i < sizeof(ro) / sizeof(ro[0]); ++i)
        assert(tcalc_command_is_readonly(tc_str(ro[i])) == true);
    for (size_t i = 0u; i < sizeof(barriers) / sizeof(barriers[0]); ++i)
        assert(tcalc_command_is_readonly(tc_str(barriers[i])) == false);
    printf("PASS: test_tcalc_readonly_classifier (10 readonly forms, 12 barrier/malformed forms)\n");
}

static void run_tcalc_capture(const TcText *cmds, size_t ncmds, const TcalcBatchOptions *opts,
                              int *out_rc, CettaMamPrefixReport *out_rep, CettaMamPrefixStats *out_stats,
                              char **out_buf, size_t *out_len, char **err_buf, size_t *err_len) {
    *out_buf = NULL; *out_len = 0u;
    *err_buf = NULL; *err_len = 0u;
    FILE *fo = tc_text_open(out_buf, out_len);
    FILE *fe = tc_text_open(err_buf, err_len);
    assert(fo && fe);
    *out_rc = tcalc_session_run_batch(TCALC_PROG, strlen(TCALC_PROG), NULL, cmds, ncmds,
                                      opts, fo, fe, out_rep, out_stats);
    assert(tc_text_close(fo));
    assert(tc_text_close(fe));
}

static void test_tcalc_batch_pure_readonly_parity(void) {
    static char cmd_bufs[32][160];
    TcText cmds[32];
    for (size_t i = 0u; i < 32u; ++i) {
        size_t depth = (i % 6u) + 1u;
        char term[96];
        size_t pos = 0u;
        for (size_t d = 0u; d < depth; ++d)
            pos += (size_t)snprintf(term + pos, sizeof(term) - pos, "(\"s\" ");
        pos += (size_t)snprintf(term + pos, sizeof(term) - pos, "(\"a\")");
        for (size_t d = 0u; d < depth; ++d)
            pos += (size_t)snprintf(term + pos, sizeof(term) - pos, ")");
        if (i % 3u == 0u)
            snprintf(cmd_bufs[i], sizeof(cmd_bufs[i]), "(query next %s)", term);
        else if (i % 3u == 1u)
            snprintf(cmd_bufs[i], sizeof(cmd_bufs[i]), "(form-term (context) (\"P\") %s)", term);
        else
            snprintf(cmd_bufs[i], sizeof(cmd_bufs[i]), "(derive (next (\"s\" (\"a\")) (\"s\" (\"b\"))))");
        cmds[i] = tc_str(cmd_bufs[i]);
    }

    char *base_out = NULL, *base_err = NULL;
    size_t base_out_len = 0u, base_err_len = 0u;
    int base_rc = 0;
    CettaMamPrefixReport base_rep;

    for (size_t t = 0u; t < 4u; ++t) {
        TcalcBatchOptions opts = {.threads = THREAD_COUNTS[t], .max_wave = 32u,
                                  .stop_on_error = true, .allow_serial_fallback = false,
                                  .commit_mode = CETTA_MAM_COMMIT_PREFIX};
        char *cur_out = NULL, *cur_err = NULL;
        size_t cur_out_len = 0u, cur_err_len = 0u;
        int rc = 0;
        CettaMamPrefixReport rep;
        CettaMamPrefixStats stats;
        run_tcalc_capture(cmds, 32u, &opts, &rc, &rep, &stats,
                          &cur_out, &cur_out_len, &cur_err, &cur_err_len);
        assert(rc == TCALC_BATCH_OK);
        assert(rep.status == CETTA_MAM_PREFIX_OK);
        assert(stats.serial_barriers == 0u);
        assert(stats.committed_items == 32u);
        if (THREAD_COUNTS[t] >= 2u) assert(stats.parallel_items == 32u);

        if (t == 0u) {
            base_out = cur_out; base_out_len = cur_out_len;
            base_err = cur_err; base_err_len = cur_err_len;
            base_rc = rc; base_rep = rep;
        } else {
            assert(rc == base_rc);
            assert_reports_equal(&base_rep, &rep);
            assert(cur_out_len == base_out_len && memcmp(cur_out, base_out, base_out_len) == 0);
            assert(cur_err_len == base_err_len && memcmp(cur_err, base_err, base_err_len) == 0);
            free(cur_out);
            free(cur_err);
        }
    }
    free(base_out);
    free(base_err);
    printf("PASS: test_tcalc_batch_pure_readonly_parity (32 Transform queries/derivations byte-identical across 1/2/4/8 threads)\n");
}

static void test_tcalc_batch_mixed_barriers_parity(void) {
    /* Interleaves mutating barriers (given, lemma, terms, extend, ask, ask-command, fire, release)
     * with multi-command read-only waves (proof, line, query, derive, form-term), including
     * commands that depend on prior barriers and intentional refusals under stop_on_error=false. */
    const char *raw[] = {
        /* Wave 1 (read-only) */
        "(query next (\"a\"))",
        "(form-term (context) (\"P\") (\"s\" (\"a\")))",
        "(derive (next (\"a\") (\"b\")))",
        /* Barriers: given + lemma + terms */
        "(given every-p (sequent (context (binding @0 (\"P\"))) (ok (\"p\" @0))))",
        "(lemma every-q (derivation (inference (sequent 0 (arguments (\"p\" @0)) (context (binding @0 (\"P\")))) (line every-p @0)) (inference (sequent 0 (arguments (\"q\" @0)) (context (binding @0 (\"P\")))) 0 (parents 1))))",
        "(terms t 1 (construct \"P\") (construct \"a\") (construct \"s\" 2) (construct \"q\" 3))",
        /* Wave 2 (read-only citing every-q & table t) */
        "(proof (ok (of t 4)) (derivation (inference (sequent 0 (arguments (of t 4)) (context)) (line every-q (of t 3)))))",
        "(line every-q)",
        "(query next (of t 3))",
        "(proof (ok (\"q\" (\"b\"))) (derivation (inference (sequent 0 (arguments (\"q\" (\"b\"))) (context)) (line every-q (\"b\")))))",
        /* Barriers: extend + ask-command + fire */
        "(extend (telescope \"c\" (Pi (\"P\") (x. (result (\"P\"))))) ((sequent (context (binding @0 (\"P\"))) (next (\"c\" @0) @0)) (next (\"c\" (\"b\")) (\"s\" (\"b\")))))",
        "(ask-command t (say (\"a\")))",
        "(fire say (\"s\" (\"a\")))",
        /* Wave 3 (read-only observing extended signature + store mutations) */
        "(query (known (\"a\")))",
        "(query (known (\"s\" (\"a\"))))",
        "(query next (\"c\" (\"b\")))",
        "(derive (known (\"s\" (\"a\"))))",
        "(line (said \"c\" 1))",
        /* Barrier: release + intentional duplicate error (status 2 under stop_on_error=false) */
        "(release t 2 3)",
        "(given every-p (ok (\"p\" (\"a\"))))",
        /* Wave 4 (read-only after failed barrier) */
        "(query (known (\"a\")))",
        "(line every-q)"
    };
    const size_t N = sizeof(raw) / sizeof(raw[0]);
    TcText cmds[32];
    for (size_t i = 0u; i < N; ++i) cmds[i] = tc_str(raw[i]);

    char *base_out = NULL, *base_err = NULL;
    size_t base_out_len = 0u, base_err_len = 0u;
    int base_rc = 0;

    for (size_t t = 0u; t < 4u; ++t) {
        TcalcBatchOptions opts = {.threads = THREAD_COUNTS[t], .max_wave = 16u,
                                  .stop_on_error = false, .allow_serial_fallback = false,
                                  .commit_mode = CETTA_MAM_COMMIT_PREFIX};
        char *cur_out = NULL, *cur_err = NULL;
        size_t cur_out_len = 0u, cur_err_len = 0u;
        int rc = 0;
        CettaMamPrefixReport rep;
        CettaMamPrefixStats stats;
        run_tcalc_capture(cmds, N, &opts, &rc, &rep, &stats,
                          &cur_out, &cur_out_len, &cur_err, &cur_err_len);
        assert(rc == TCALC_BATCH_REFUSED); /* from intentional duplicate (given every-p ...) */
        assert(rep.status == CETTA_MAM_PREFIX_OK);
        assert(stats.serial_barriers == 8u);
        assert(stats.committed_items == N);
        if (THREAD_COUNTS[t] >= 2u) assert(stats.parallel_items == N - 8u);

        if (t == 0u) {
            base_out = cur_out; base_out_len = cur_out_len;
            base_err = cur_err; base_err_len = cur_err_len;
            base_rc = rc;
        } else {
            assert(rc == base_rc);
            assert(cur_out_len == base_out_len && memcmp(cur_out, base_out, base_out_len) == 0);
            assert(cur_err_len == base_err_len && memcmp(cur_err, base_err, base_err_len) == 0);
            free(cur_out);
            free(cur_err);
        }
    }
    free(base_out);
    free(base_err);
    printf("PASS: test_tcalc_batch_mixed_barriers_parity (22 mixed Transform commands byte-identical across 1/2/4/8 threads)\n");
}

static void test_tcalc_batch_earliest_error_and_atomic_wave(void) {
    /* Read-only wave with 2 syntax/formation errors at indices 2 and 5 under stop_on_error=true. */
    const char *raw[] = {
        "(query next (\"a\"))",
        "(form-term (context) (\"P\") (\"s\" (\"a\")))",
        "(query nonexistent-mode-alpha (\"a\"))", /* index 2: earliest error */
        "(query next (\"s\" (\"a\")))",
        "(form-term (context) (\"P\") (\"b\"))",
        "(query nonexistent-mode-beta (\"b\"))"   /* index 5: later error */
    };
    const size_t N = sizeof(raw) / sizeof(raw[0]);
    TcText cmds[8];
    for (size_t i = 0u; i < N; ++i) cmds[i] = tc_str(raw[i]);

    for (int mode = 0; mode < 2; ++mode) {
        char *base_out = NULL, *base_err = NULL;
        size_t base_out_len = 0u, base_err_len = 0u;
        CettaMamPrefixReport base_rep;

        for (size_t t = 0u; t < 4u; ++t) {
            TcalcBatchOptions opts = {.threads = THREAD_COUNTS[t], .max_wave = 16u,
                                      .stop_on_error = true, .allow_serial_fallback = false,
                                      .commit_mode = (mode == 0) ? CETTA_MAM_COMMIT_PREFIX
                                                                 : CETTA_MAM_COMMIT_ATOMIC_WAVE};
            char *cur_out = NULL, *cur_err = NULL;
            size_t cur_out_len = 0u, cur_err_len = 0u;
            int rc = 0;
            CettaMamPrefixReport rep;
            CettaMamPrefixStats stats;
            run_tcalc_capture(cmds, N, &opts, &rc, &rep, &stats,
                              &cur_out, &cur_out_len, &cur_err, &cur_err_len);
            assert(rc == TCALC_BATCH_REFUSED);
            assert(rep.status == CETTA_MAM_PREFIX_REFUSED);
            assert(rep.item_index == 2u);
            assert(rep.source_line == 3u);
            assert(rep.detail[0] != '\0');
            if (mode == 0) {
                assert(cur_out_len > 0u);
                assert(stats.committed_items == 2u);
            } else {
                assert(cur_out_len == 0u); /* atomic wave rolled back completely! */
                assert(stats.rollbacks == 1u);
            }
            if (t == 0u) {
                base_out = cur_out; base_out_len = cur_out_len;
                base_err = cur_err; base_err_len = cur_err_len;
                base_rep = rep;
            } else {
                assert_reports_equal(&base_rep, &rep);
                assert(cur_out_len == base_out_len && memcmp(cur_out, base_out, base_out_len) == 0);
                assert(cur_err_len == base_err_len && memcmp(cur_err, base_err, base_err_len) == 0);
                free(cur_out);
                free(cur_err);
            }
        }
        free(base_out);
        free(base_err);
    }
    printf("PASS: test_tcalc_batch_earliest_error_and_atomic_wave (exact index 2 refusal + atomic rollback across 1/2/4/8 threads)\n");
}

typedef struct {
    _Atomic size_t polls;
    size_t         limit;
} PollInterruptCtx;

static bool poll_after_n(void *vctx) {
    PollInterruptCtx *c = (PollInterruptCtx *)vctx;
    return atomic_fetch_add_explicit(&c->polls, 1u, memory_order_acq_rel) >= c->limit;
}

static void test_tcalc_batch_interrupt(void) {
    TcText cmds[24];
    for (size_t i = 0u; i < 24u; ++i) cmds[i] = tc_str("(query next (\"s\" (\"s\" (\"a\"))))");

    for (size_t t = 0u; t < 4u; ++t) {
        PollInterruptCtx ictx = {0u, 3u};
        TcalcBatchOptions opts = {.threads = THREAD_COUNTS[t], .max_wave = 24u,
                                  .stop_on_error = true, .allow_serial_fallback = false,
                                  .commit_mode = CETTA_MAM_COMMIT_ATOMIC_WAVE,
                                  .interrupt_fn = poll_after_n,
                                  .interrupt_ctx = &ictx};
        char *cur_out = NULL, *cur_err = NULL;
        size_t cur_out_len = 0u, cur_err_len = 0u;
        int rc = 0;
        CettaMamPrefixReport rep;
        CettaMamPrefixStats stats;
        run_tcalc_capture(cmds, 24u, &opts, &rc, &rep, &stats,
                          &cur_out, &cur_out_len, &cur_err, &cur_err_len);
        assert(rc == TCALC_BATCH_INTERRUPTED);
        assert(rep.status == CETTA_MAM_PREFIX_INTERRUPTED);
        assert(cur_out_len == 0u);
        free(cur_out);
        free(cur_err);
    }
    printf("PASS: test_tcalc_batch_interrupt (clean INTERRUPTED + atomic rollback across 1/2/4/8 threads)\n");
}

/* ============================================================================
 * Part C: Shared MAM TcTerms Read-Only-Prefix Overlay Concurrency Qualification
 * ============================================================================ */

static uint64_t fnv1a_bytes(const void *data, size_t len, uint64_t h) {
    const uint8_t *p = (const uint8_t *)data;
    for (size_t i = 0; i < len; ++i) {
        h ^= p[i];
        h *= UINT64_C(0x100000001b3);
    }
    return h;
}

static uint64_t checksum_base_terms(const TcTerms *b) {
    uint64_t h = UINT64_C(0xcbf29ce484222325);
    h = fnv1a_bytes(&b->nodes, sizeof b->nodes, h);
    h = fnv1a_bytes(&b->items, sizeof b->items, h);
    h = fnv1a_bytes(&b->bytes, sizeof b->bytes, h);
    if (b->node && b->nodes) h = fnv1a_bytes(b->node, b->nodes * sizeof *b->node, h);
    if (b->item && b->items) h = fnv1a_bytes(b->item, b->items * sizeof *b->item, h);
    if (b->byte && b->bytes) h = fnv1a_bytes(b->byte, b->bytes, h);
    return h;
}

typedef struct {
    const TcTerms *base;
    TcTerm sym_f, sym_g, sym_p, str_hi, big_n, expr_fg, expr_fg2, lam_id, lam_app, param_u, param_v;
    const TcStoredTerm *stored_body;
    unsigned tid;
    bool ok;
} OverlayWorkerArgs;

static void *overlay_worker_main(void *varg) {
    OverlayWorkerArgs *a = (OverlayWorkerArgs *)varg;
    TcTerms *ov = tc_terms_new_overlay(a->base);
    assert(ov != NULL);
    TcBinder *binder = tc_binder_new(ov);
    assert(binder != NULL);

    size_t base_n = tc_terms_extent(a->base);
    for (unsigned round = 0u; round < 6u; ++round) {
        tc_terms_overlay_reset(ov);
        assert(tc_terms_extent(ov) == base_n);

        /* 1. Exact canonical base ID reuse for leaves and expressions (both anchor & table hits). */
        assert(tc_symbol(ov, "f", 1) == a->sym_f);
        assert(tc_symbol(ov, "g", 1) == a->sym_g);
        assert(tc_string(ov, "hello-overlay", 13) == a->str_hi);
        assert(tc_number(ov, "123456789012345678901234567890", 30) == a->big_n);
        assert(tc_expression(ov, (const TcTerm[]){a->sym_f, a->sym_g}, 2) == a->expr_fg);
        assert(tc_expression(ov, (const TcTerm[]){a->sym_g, a->expr_fg}, 2) == a->expr_fg2);
        assert(tc_terms_extent(ov) == base_n);

        /* 2. Scratch interning >= base_n, deduplication, and overlay rehash (both slot & bucket10). */
        char buf[48];
        TcTerm prev = a->expr_fg;
        for (unsigned i = 0u; i < 600u; ++i) {
            int n = snprintf(buf, sizeof buf, "w%u_r%u_k%u", a->tid, round, i);
            TcTerm s = tc_symbol(ov, buf, (size_t)n);
            assert(s >= base_n);
            assert(tc_symbol(ov, buf, (size_t)n) == s);
            TcTerm e1 = tc_expression(ov, (const TcTerm[]){a->sym_f, s, prev}, 3);
            assert(e1 >= base_n);
            assert(tc_expression(ov, (const TcTerm[]){a->sym_f, s, prev}, 3) == e1);
            /* Parameter-head tracking inherited from base. */
            TcTerm pu = tc_expression(ov, (const TcTerm[]){a->sym_p, a->param_u}, 2);
            assert(pu < base_n);
            TcTerm wrapped = tc_expression(ov, (const TcTerm[]){a->sym_g, pu, s}, 3);
            assert(wrapped >= base_n);
            assert((tc_param_mask(ov, wrapped) & tc_param_mask(a->base, pu)) != 0);
            prev = e1;
        }
        assert(tc_terms_extent(ov) > base_n + 600u);

        /* 3. Binder operations (substitute, shift, instantiate, capture, order) over mixed base+scratch. */
        TcTerm wsym = tc_symbol(ov, "worker_arg", 10);
        assert(wsym >= base_n);
        TcTerm id_sub = tc_binder_substitute(binder, tc_item(ov, a->lam_id, 1), wsym);
        assert(id_sub == wsym);
        TcTerm app_sub = tc_binder_substitute(binder, tc_item(ov, a->lam_app, 1), wsym);
        assert(app_sub == tc_expression(ov, (const TcTerm[]){a->sym_f, wsym, a->expr_fg}, 3));
        assert(tc_locally_closed(ov, app_sub) == TC_DECIDED_ADMITTED);
        TcTerm cap = tc_binder_capture(ov, &wsym, 1, app_sub);
        assert(cap == a->lam_app);
        assert(tc_term_order(ov, a->sym_f, a->sym_g) < 0);
        assert(tc_term_order(ov, a->expr_fg, app_sub) != 0);

        /* 4. Compressed TcStoredTerm expansion from base into overlay without touching base. */
        if (a->stored_body) {
            TcTerm restored = tc_stored_term(ov, a->stored_body);
            assert(restored >= base_n);
            assert(tc_length(ov, restored) == 3u);
            assert(tc_item(ov, restored, 0) == a->sym_f);
            assert(tc_item(ov, restored, 1) == a->expr_fg2);
        }
    }

    tc_binder_free(binder);
    tc_terms_free(ov);
    a->ok = true;
    return NULL;
}

typedef struct {
    TcTerm keep[12];
    size_t nkeep;
    TcTerm stored_src;
    const TcStoredTerm *stored_out;
} OverlayRetainCtx;

static bool overlay_retain_cb(TcRetainer *r, const void *vctx) {
    OverlayRetainCtx *c = (OverlayRetainCtx *)vctx;
    for (size_t i = 0; i < c->nkeep; ++i)
        if (!tc_retain_term(r, c->keep[i])) return false;
    return tc_retain_stored(r, c->stored_src, &c->stored_out);
}

static void test_tcterms_overlay_concurrent_default_and_bucket10(void) {
    for (int compact = 0; compact < 2; ++compact) {
        TcTerms *base = tc_terms_new_compact(compact != 0);
        assert(base != NULL);
        TcTerm sym_f = tc_symbol(base, "f", 1);
        TcTerm sym_g = tc_symbol(base, "g", 1);
        TcTerm sym_p = tc_symbol(base, "param", 5);
        TcTerm param_u = tc_symbol(base, "u_1", 3);
        TcTerm param_v = tc_symbol(base, "u_2", 3);
        tc_terms_track_param_head(base, sym_p, (const TcTerm[]){param_u, param_v}, 2);
        TcTerm pu = tc_expression(base, (const TcTerm[]){sym_p, param_u}, 2);
        TcTerm str_hi = tc_string(base, "hello-overlay", 13);
        TcTerm big_n = tc_number(base, "123456789012345678901234567890", 30);
        TcTerm expr_fg = tc_expression(base, (const TcTerm[]){sym_f, sym_g}, 2);
        TcTerm expr_fg2 = tc_expression(base, (const TcTerm[]){sym_g, expr_fg}, 2);
        TcTerm expr_fg3 = tc_expression(base, (const TcTerm[]){sym_f, expr_fg, sym_g}, 3);
        TcTerm zero = tc_integer(base, 0);
        TcTerm bvar0 = tc_binding_form(base, TC_BINDER_INDEX, &zero, 1);
        TcTerm lam_id = tc_binding_form(base, TC_BINDER_LAMBDA, &bvar0, 1);
        TcTerm app_body = tc_expression(base, (const TcTerm[]){sym_f, bvar0, expr_fg}, 3);
        TcTerm lam_app = tc_binding_form(base, TC_BINDER_LAMBDA, &app_body, 1);
        /* Build a term that will be compressed into TcStoredTerm via tc_terms_collect_append. */
        TcTerm ephemeral = tc_expression(base, (const TcTerm[]){sym_g, str_hi, big_n}, 3);
        TcTerm stored_src = tc_expression(base, (const TcTerm[]){sym_f, expr_fg2, ephemeral}, 3);

        OverlayRetainCtx rctx = {
            .keep = {sym_f, sym_g, sym_p, param_u, param_v, pu, str_hi, big_n, expr_fg, expr_fg2, lam_id, lam_app},
            .nkeep = 12u,
            .stored_src = stored_src,
            .stored_out = NULL
        };
        (void)expr_fg3;
        TcRootPrefix *prefix = NULL;
        assert(tc_terms_collect_append(base, 1u, overlay_retain_cb, &rctx, &prefix));
        assert(rctx.stored_out != NULL);

        uint64_t before_hash = checksum_base_terms(base);
        pthread_t threads[8];
        OverlayWorkerArgs wargs[8];
        for (unsigned i = 0u; i < 8u; ++i) {
            wargs[i] = (OverlayWorkerArgs){
                .base = base, .sym_f = sym_f, .sym_g = sym_g, .sym_p = sym_p,
                .str_hi = str_hi, .big_n = big_n, .expr_fg = expr_fg, .expr_fg2 = expr_fg2,
                .lam_id = lam_id, .lam_app = lam_app, .param_u = param_u, .param_v = param_v,
                .stored_body = rctx.stored_out, .tid = i, .ok = false
            };
            assert(pthread_create(&threads[i], NULL, overlay_worker_main, &wargs[i]) == 0);
        }
        for (unsigned i = 0u; i < 8u; ++i) {
            assert(pthread_join(threads[i], NULL) == 0);
            assert(wargs[i].ok);
        }
        uint64_t after_hash = checksum_base_terms(base);
        assert(before_hash == after_hash);

        tc_root_prefix_free(prefix);
        tc_terms_free(base);
    }
    printf("PASS: test_tcterms_overlay_concurrent_default_and_bucket10 (8 threads x 6 rounds, both default & bucket10, zero base mutation)\n");
}

typedef struct {
    const TcTerm *terms;
    size_t count;
} SliceRoots;

static bool retain_slice_cb(TcRetainer *r, const void *vctx) {
    const SliceRoots *s = (const SliceRoots *)vctx;
    for (size_t i = 0; i < s->count; ++i)
        if (!tc_retain_term(r, s->terms[i])) return false;
    return true;
}

static void assert_label_invariant(const TcTerms *t, TcTerm id) {
    assert(id != 0 && id < tc_total_nodes(t));
    const TcNode *n = tc_node_ro(t, id);
    assert(n->kind == TC_EXPRESSION);
    TcTerm expected = n->length ? tc_item(t, id, 0) : 0;
    assert(tc_expression_label(n->value) == expected);
}

/* Controls for packed-label lookup (has_items / base_has_items) and
 * parent-index weak-parent bypass (edited_expression), exercised across
 * both default open-addressing and 10-way compact indices, overlays,
 * full & incremental collections, and moving-tables GC. */
static void test_parent_index_and_label_controls(void) {
    for (int compact = 0; compact < 2; ++compact) {
        /* Controls 1, 3, 4, 6, 7: zero-arity, non-symbol labels, moving-tables GC,
         * collected first parent with live sibling (full + incremental), and repeated
         * lookup through both tc_expression and TcBinder edited_expression. */
        TcTerms *t = tc_terms_new_compact(compact != 0);
        assert(t != NULL);
        TcBinder *binder = tc_binder_new(t);
        assert(binder != NULL);

        TcTerm sym_f = tc_symbol(t, "f", 1);
        TcTerm sym_g = tc_symbol(t, "g", 1);
        TcTerm sym_h = tc_symbol(t, "h", 1);
        TcTerm sym_a = tc_symbol(t, "a", 1);
        TcTerm sym_b = tc_symbol(t, "b", 1);
        TcTerm sym_x = tc_symbol(t, "x", 1);
        TcTerm sym_y = tc_symbol(t, "y", 1);
        TcTerm int_0 = tc_integer(t, 0);
        TcTerm int_42 = tc_integer(t, 42);
        TcTerm int_99 = tc_integer(t, 99);
        TcTerm bvar0 = tc_binding_form(t, TC_BINDER_INDEX, &int_0, 1);

        /* Control 1: zero-arity expression (count == 0). */
        TcTerm e0 = tc_expression(t, NULL, 0);
        assert(e0 != 0);
        assert_label_invariant(t, e0);
        assert(tc_length(t, e0) == 0u);
        assert(tc_expression_label(tc_node_ro(t, e0)->value) == 0u);
        assert(tc_expression(t, NULL, 0) == e0);
        TcTerm e1 = tc_expression(t, (const TcTerm[]){sym_f}, 1);
        assert(e1 != e0);
        assert_label_invariant(t, e1);

        /* Control 3: non-symbol labels (expression label, integer label, binding label). */
        TcTerm lbl_expr1 = tc_expression(t, (const TcTerm[]){sym_f, sym_g}, 2);
        TcTerm lbl_expr2 = tc_expression(t, (const TcTerm[]){sym_g, sym_f}, 2);
        TcTerm e_expr_lbl = tc_expression(t, (const TcTerm[]){lbl_expr1, sym_a, sym_b}, 3);
        TcTerm e_expr_lbl_sib = tc_expression(t, (const TcTerm[]){lbl_expr2, sym_a, sym_b}, 3);
        TcTerm e_int_lbl = tc_expression(t, (const TcTerm[]){int_42, sym_a}, 2);
        TcTerm e_int_lbl_sib = tc_expression(t, (const TcTerm[]){int_99, sym_a}, 2);
        TcTerm e_bind_lbl = tc_expression(t, (const TcTerm[]){bvar0, sym_a}, 2);
        assert(e_expr_lbl != e_expr_lbl_sib);
        assert(e_int_lbl != e_int_lbl_sib);
        assert(e_bind_lbl != e_int_lbl);
        assert(tc_node_ro(t, e_expr_lbl)->head == 0u);
        assert(tc_node_ro(t, e_int_lbl)->head == 0u);
        assert(tc_node_ro(t, e_bind_lbl)->head == 0u);
        assert_label_invariant(t, e_expr_lbl);
        assert_label_invariant(t, e_expr_lbl_sib);
        assert_label_invariant(t, e_int_lbl);
        assert_label_invariant(t, e_int_lbl_sib);
        assert_label_invariant(t, e_bind_lbl);
        /* Re-intern both via weak parent and via hash index. */
        assert(tc_expression(t, (const TcTerm[]){lbl_expr1, sym_a, sym_b}, 3) == e_expr_lbl);
        assert(tc_expression(t, (const TcTerm[]){lbl_expr2, sym_a, sym_b}, 3) == e_expr_lbl_sib);
        assert(tc_expression(t, (const TcTerm[]){int_42, sym_a}, 2) == e_int_lbl);
        assert(tc_expression(t, (const TcTerm[]){int_99, sym_a}, 2) == e_int_lbl_sib);
        assert(tc_expression(t, (const TcTerm[]){bvar0, sym_a}, 2) == e_bind_lbl);

        /* Control 4 + 6 + 7 (Path A: full tc_terms_collect with moving-tables). */
        TcTerm anchor = tc_expression(t, (const TcTerm[]){sym_f, sym_a, sym_b}, 3);
        /* Build > 64 transient expressions to force move_tables reallocations. */
        TcTerm noise = sym_a;
        for (int k = 0; k < 80; ++k) {
            TcTerm ki = tc_integer(t, 1000 + k);
            noise = tc_expression(t, (const TcTerm[]){sym_f, noise, ki}, 3);
        }
        (void)noise;
        /* First parent occupies anchor's weak parent; sibling p2 goes to hash index
         * and sets TC_PARENT_HAS_SLOT on anchor. */
        TcTerm p1 = tc_expression(t, (const TcTerm[]){sym_g, anchor, sym_x}, 3);
        TcTerm p2 = tc_expression(t, (const TcTerm[]){sym_h, anchor, sym_x}, 3);
        assert(tc_expression_parent(tc_node_ro(t, anchor)->value) == p1);
        assert(tc_expression_has_slot(tc_node_ro(t, anchor)->value));
        assert(p1 != p2);
        TcTerm tmpl_h = tc_expression(t, (const TcTerm[]){sym_h, bvar0, sym_x}, 3);
        TcTerm tmpl_g = tc_expression(t, (const TcTerm[]){sym_g, bvar0, sym_x}, 3);
        /* Warm binder->tuples before collecting p1. */
        assert(tc_binder_substitute(binder, tmpl_h, anchor) == p2);
        assert(tc_binder_substitute(binder, tmpl_g, anchor) == p1);

        /* Drop p1 (and noise), keep p2 + controls. */
        TcTerm keep_full[] = {
            sym_f, sym_g, sym_h, sym_a, sym_b, sym_x, sym_y,
            int_0, int_42, int_99, bvar0,
            e0, e1, lbl_expr1, lbl_expr2, e_expr_lbl, e_expr_lbl_sib,
            e_int_lbl, e_int_lbl_sib, e_bind_lbl,
            anchor, p2, tmpl_h, tmpl_g
        };
        assert(tc_terms_collect(t, 1u, keep_full, sizeof(keep_full) / sizeof(keep_full[0])));

        /* Verify label preservation across full GC + moving-tables. */
        assert_label_invariant(t, e0);
        assert_label_invariant(t, e1);
        assert_label_invariant(t, e_expr_lbl);
        assert_label_invariant(t, e_expr_lbl_sib);
        assert_label_invariant(t, e_int_lbl);
        assert_label_invariant(t, e_int_lbl_sib);
        assert_label_invariant(t, e_bind_lbl);
        assert_label_invariant(t, anchor);
        assert_label_invariant(t, p2);
        /* Full GC with ParentIndex.Siblings keeps tombstone + TC_PARENT_HAS_SLOT while
         * surviving sibling p2 remains in the content index. */
        assert((TcTerm)tc_node_ro(t, anchor)->value == (anchor | TC_PARENT_HAS_SLOT));

        /* Control 7: repeated lookups after collection (direct + cold/warm edited_expression). */
        assert(tc_expression(t, (const TcTerm[]){sym_h, anchor, sym_x}, 3) == p2);
        assert(tc_binder_substitute(binder, tmpl_h, anchor) == p2);
        assert(tc_binder_substitute(binder, tmpl_h, anchor) == p2);
        tc_binder_forget_recycled(binder);
        assert(tc_binder_substitute(binder, tmpl_h, anchor) == p2);
        assert(tc_expression(t, (const TcTerm[]){lbl_expr1, sym_a, sym_b}, 3) == e_expr_lbl);
        assert(tc_expression(t, (const TcTerm[]){lbl_expr2, sym_a, sym_b}, 3) == e_expr_lbl_sib);
        assert(tc_expression(t, (const TcTerm[]){int_42, sym_a}, 2) == e_int_lbl);
        assert(tc_expression(t, NULL, 0) == e0);

        /* Also exercise recycled-ID child + immediate parent via edited_expression (last_new[0..1]). */
        TcTerm tmpl_nested = tc_expression(
            t, (const TcTerm[]){sym_h, tc_expression(t, (const TcTerm[]){sym_g, bvar0, sym_y}, 3), sym_x}, 3);
        TcTerm nested_1 = tc_binder_substitute(binder, tmpl_nested, sym_a);
        assert(nested_1 != 0);
        assert_label_invariant(t, nested_1);
        assert(tc_binder_substitute(binder, tmpl_nested, sym_a) == nested_1);
        assert(tc_expression(t, (const TcTerm[]){
            sym_h, tc_expression(t, (const TcTerm[]){sym_g, sym_a, sym_y}, 3), sym_x
        }, 3) == nested_1);

        /* Controls 6 & 7 (Path B: incremental tc_terms_collect_new fast_unindex self-sentinel). */
        TcTerm anchor2 = tc_expression(t, (const TcTerm[]){sym_f, sym_b, sym_a}, 3);
        TcTermsMark mark = tc_terms_mark(t);
        TcTerm q1 = tc_expression(t, (const TcTerm[]){sym_g, anchor2, sym_x}, 3);
        TcTerm q2 = tc_expression(t, (const TcTerm[]){sym_h, anchor2, sym_x}, 3);
        assert(tc_expression_parent(tc_node_ro(t, anchor2)->value) == q1);
        assert(tc_expression_has_slot(tc_node_ro(t, anchor2)->value));
        assert(q1 != q2);
        assert(tc_binder_substitute(binder, tmpl_h, anchor2) == q2);
        TcTerm inc_keep[] = {q2};
        SliceRoots inc_roots = {.terms = inc_keep, .count = 1u};
        assert(tc_terms_collect_new(t, &mark, retain_slice_cb, &inc_roots));
        assert_label_invariant(t, anchor2);
        assert_label_invariant(t, q2);
        /* Anchor2's weak parent must be nonzero (self-sentinel or promoted q2), never 0 while q2 lives! */
        assert((TcTerm)tc_node_ro(t, anchor2)->value != 0u);
        /* Repeated lookups after incremental collection MUST return exact q2, never duplicate! */
        assert(tc_expression(t, (const TcTerm[]){sym_h, anchor2, sym_x}, 3) == q2);
        assert(tc_binder_substitute(binder, tmpl_h, anchor2) == q2);
        assert(tc_binder_substitute(binder, tmpl_h, anchor2) == q2);
        tc_binder_forget_recycled(binder);
        assert(tc_binder_substitute(binder, tmpl_h, anchor2) == q2);
        /* Recreating collected q1 must produce a valid distinct expression and stay consistent. */
        TcTerm q1_reborn = tc_binder_substitute(binder, tmpl_g, anchor2);
        assert(q1_reborn != 0 && q1_reborn != q2);
        assert_label_invariant(t, q1_reborn);
        assert(tc_expression(t, (const TcTerm[]){sym_g, anchor2, sym_x}, 3) == q1_reborn);
        assert(tc_binder_substitute(binder, tmpl_g, anchor2) == q1_reborn);

        /* Control 5: shared-prefix frozen anchor with ONLY overlay parents. */
        TcTerm base_anchor = tc_expression(t, (const TcTerm[]){sym_f, sym_x, sym_y}, 3);
        assert((TcTerm)tc_node_ro(t, base_anchor)->value == 0u);
        uint64_t base_checksum = checksum_base_terms(t);
        TcTerms *ov = tc_terms_new_overlay(t);
        assert(ov != NULL);
        TcBinder *ov_binder = tc_binder_new(ov);
        assert(ov_binder != NULL);
        /* Zero-arity and non-symbol lookup across base prefix in overlay. */
        assert(tc_expression(ov, NULL, 0) == e0);
        assert(tc_expression(ov, (const TcTerm[]){lbl_expr1, sym_a, sym_b}, 3) == e_expr_lbl);
        assert(tc_expression(ov, (const TcTerm[]){int_42, sym_a}, 2) == e_int_lbl);
        /* Build overlay-only parents over frozen base_anchor (whose base weak parent is 0). */
        TcTerm ov_p1 = tc_binder_substitute(ov_binder, tmpl_g, base_anchor);
        TcTerm ov_p2 = tc_binder_substitute(ov_binder, tmpl_h, base_anchor);
        assert(ov_p1 >= tc_terms_extent(t) && ov_p2 >= tc_terms_extent(t) && ov_p1 != ov_p2);
        assert_label_invariant(ov, ov_p1);
        assert_label_invariant(ov, ov_p2);
        /* Base must remain completely untouched (weak parent still 0). */
        assert((TcTerm)tc_node_ro(t, base_anchor)->value == 0u);
        assert(checksum_base_terms(t) == base_checksum);
        /* Cold and warm repeated lookups in overlay MUST return exact ov_p1 and ov_p2! */
        assert(tc_expression(ov, (const TcTerm[]){sym_g, base_anchor, sym_x}, 3) == ov_p1);
        assert(tc_expression(ov, (const TcTerm[]){sym_h, base_anchor, sym_x}, 3) == ov_p2);
        tc_binder_forget_recycled(ov_binder);
        assert(tc_binder_substitute(ov_binder, tmpl_g, base_anchor) == ov_p1);
        assert(tc_binder_substitute(ov_binder, tmpl_h, base_anchor) == ov_p2);
        assert(tc_binder_substitute(ov_binder, tmpl_g, base_anchor) == ov_p1);
        assert(tc_binder_substitute(ov_binder, tmpl_h, base_anchor) == ov_p2);
        /* Reset overlay and verify clean rebuild. */
        tc_terms_overlay_reset(ov);
        TcTerm ov_p1_after = tc_binder_substitute(ov_binder, tmpl_g, base_anchor);
        assert(ov_p1_after >= tc_terms_extent(t));
        assert(tc_expression(ov, (const TcTerm[]){sym_g, base_anchor, sym_x}, 3) == ov_p1_after);
        assert(checksum_base_terms(t) == base_checksum);

        tc_binder_free(ov_binder);
        tc_terms_free(ov);

        /* Control 8: ParentIndex.vacant_miss in tc_overlay_find_expr across
         * (a) vacant non-extra-indexed base anchor, (b) incremental-GC dead weak parent
         * with self-sentinel and surviving sibling in base index, and (c) extra-indexed base. */
        {
            /* (a) Dead weak parent after incremental collection leaves self-sentinel so
             * surviving sibling parent in base->slot/buckets is still found by overlay. */
            TcTerm anc_s = tc_expression(t, (const TcTerm[]){sym_f, sym_b, sym_y}, 3);
            TcTermsMark mk = tc_terms_mark(t);
            TcTerm dead_p = tc_expression(t, (const TcTerm[]){sym_g, anc_s, sym_a}, 3);
            TcTerm live_p = tc_expression(t, (const TcTerm[]){sym_h, anc_s, sym_a}, 3);
            assert(tc_expression_parent(tc_node_ro(t, anc_s)->value) == dead_p);
            assert(tc_expression_has_slot(tc_node_ro(t, anc_s)->value));
            TcTerm keep_s[] = {sym_f, sym_g, sym_h, sym_a, sym_b, sym_y, anc_s, live_p};
            SliceRoots roots_s = {.terms = keep_s, .count = sizeof(keep_s) / sizeof(keep_s[0])};
            assert(tc_terms_collect_new(t, &mk, retain_slice_cb, &roots_s));
            assert((TcTerm)tc_node_ro(t, anc_s)->value != 0u);
            TcTerms *ov_s = tc_terms_new_overlay(t);
            assert(ov_s != NULL);
            assert(tc_expression(ov_s, (const TcTerm[]){sym_h, anc_s, sym_a}, 3) == live_p);
            /* Lookup of dead_p must miss base and intern freshly in overlay. */
            TcTerm ov_dead = tc_expression(ov_s, (const TcTerm[]){sym_g, anc_s, sym_a}, 3);
            assert(ov_dead >= tc_terms_extent(t));
            tc_terms_free(ov_s);

            /* (b) Base table with extra_indexed == true must NOT skip base lookup even when
             * anchor's weak parent is 0. */
            TcTerms *te = tc_terms_new_compact(compact != 0);
            assert(te != NULL);
            TcTerm es_f = tc_symbol(te, "ef", 2);
            TcTerm es_g = tc_symbol(te, "eg", 2);
            TcTerm es_x = tc_symbol(te, "ex", 2);
            TcTerm e_anc = tc_expression(te, (const TcTerm[]){es_f, es_x}, 2);
            TcTerm e_par = tc_expression(te, (const TcTerm[]){es_g, e_anc}, 2);
            assert((TcTerm)tc_node_ro(te, e_anc)->value == e_par);
            /* Re-index e_par explicitly and simulate a vacant weak parent on e_anc while
             * extra_indexed is true. */
            uint32_t eh = tc_items_hash((const TcTerm[]){es_g, e_anc}, 2);
            assert(tc_index_term(te, e_par, eh));
            assert(te->extra_indexed);
            te->node[e_anc].value = tc_expression_word(tc_expression_label(te->node[e_anc].value), 0);
            assert((TcTerm)tc_node_ro(te, e_anc)->value == 0u);
            TcTerms *ov_e = tc_terms_new_overlay(te);
            assert(ov_e != NULL);
            assert(tc_expression(ov_e, (const TcTerm[]){es_g, e_anc}, 2) == e_par);
            tc_terms_free(ov_e);
            tc_terms_free(te);

            /* Control 9: mixed-leaf / empty-expression hash-collision control across
             * default, bucket10, and overlay paths. A 0-length leaf (integer or empty string)
             * or length-k byte leaf indexed under an expression's exact hash MUST NEVER
             * match has_items / base_has_items or trigger an out-of-bounds item read. */
            TcTerms *tm = tc_terms_new_compact(compact != 0);
            assert(tm != NULL);
            TcTerm m_int = tc_integer(tm, 7);
            TcTerm m_empty_str = tc_string(tm, "", 0);
            TcTerm m_str2 = tc_string(tm, "ab", 2);
            TcTerm m_sym3 = tc_symbol(tm, "xyz", 3);
            TcTerm m_f = tc_symbol(tm, "mf", 2);
            TcTerm m_x = tc_symbol(tm, "mx", 2);
            TcTerm m_y = tc_symbol(tm, "my", 2);
            /* Force exact hash collisions between leaves and expressions of equal length. */
            uint32_t h0 = tc_items_hash(NULL, 0);
            uint32_t h2 = tc_items_hash((const TcTerm[]){m_f, m_x}, 2);
            uint32_t h3 = tc_items_hash((const TcTerm[]){m_f, m_x, m_y}, 3);
            assert(tc_index_term(tm, m_int, h0));
            assert(tc_index_term(tm, m_empty_str, h0));
            assert(tc_index_term(tm, m_str2, h2));
            assert(tc_index_term(tm, m_sym3, h3));
            /* Creating (), (mf mx), (mf mx my) must NOT return any colliding leaf. */
            TcTerm me0 = tc_expression(tm, NULL, 0);
            TcTerm me2 = tc_expression(tm, (const TcTerm[]){m_f, m_x}, 2);
            TcTerm me3 = tc_expression(tm, (const TcTerm[]){m_f, m_x, m_y}, 3);
            assert(me0 != 0 && me0 != m_int && me0 != m_empty_str && tc_node_ro(tm, me0)->kind == TC_EXPRESSION);
            assert(me2 != 0 && me2 != m_str2 && tc_node_ro(tm, me2)->kind == TC_EXPRESSION);
            assert(me3 != 0 && me3 != m_sym3 && tc_node_ro(tm, me3)->kind == TC_EXPRESSION);
            assert(tc_expression(tm, NULL, 0) == me0);
            assert(tc_expression(tm, (const TcTerm[]){m_f, m_x}, 2) == me2);
            assert(tc_expression(tm, (const TcTerm[]){m_f, m_x, m_y}, 3) == me3);
            /* Same collision check across an overlay: first with only colliding leaves in base. */
            TcTerms *tmb = tc_terms_new_compact(compact != 0);
            assert(tmb != NULL);
            TcTerm bi = tc_integer(tmb, 0);
            TcTerm bs0 = tc_string(tmb, "", 0);
            TcTerm bs2 = tc_string(tmb, "cd", 2);
            TcTerm bf = tc_symbol(tmb, "bf", 2);
            TcTerm bx = tc_symbol(tmb, "bx", 2);
            assert(tc_index_term(tmb, bi, tc_items_hash(NULL, 0)));
            assert(tc_index_term(tmb, bs0, tc_items_hash(NULL, 0)));
            assert(tc_index_term(tmb, bs2, tc_items_hash((const TcTerm[]){bf, bx}, 2)));
            TcTerms *ov_m = tc_terms_new_overlay(tmb);
            assert(ov_m != NULL);
            TcTerm ov_e0 = tc_expression(ov_m, NULL, 0);
            TcTerm ov_e2 = tc_expression(ov_m, (const TcTerm[]){bf, bx}, 2);
            assert(ov_e0 >= tc_terms_extent(tmb) && tc_node_ro(ov_m, ov_e0)->kind == TC_EXPRESSION);
            assert(ov_e2 >= tc_terms_extent(tmb) && tc_node_ro(ov_m, ov_e2)->kind == TC_EXPRESSION);
            assert(tc_expression(ov_m, NULL, 0) == ov_e0);
            assert(tc_expression(ov_m, (const TcTerm[]){bf, bx}, 2) == ov_e2);
            tc_terms_free(ov_m);
            tc_terms_free(tmb);
            tc_terms_free(tm);
        }

        tc_binder_free(binder);
        tc_terms_free(t);

        /* Control 2: numeric (tc_digit_on) expressions + edited_expression safety + GC. */
        TcTerms *td = tc_terms_new_compact(compact != 0);
        assert(td != NULL);
        TcBinder *dbinder = tc_binder_new(td);
        assert(dbinder != NULL);
        TcTerm d_zero = tc_symbol(td, "Z", 1);
        TcTerm d_even = tc_symbol(td, "E", 1);
        TcTerm d_odd = tc_symbol(td, "O", 1);
        TcTerm d_int0 = tc_integer(td, 0);
        TcTerm d_bvar0 = tc_binding_form(td, TC_BINDER_INDEX, &d_int0, 1);
        assert(tc_digits_declare(td, d_zero, d_even, d_odd));

        /* Build 1=(O Z), 2=(E 1), 5=(O 2) via tc_expression and compare against tc_digits_term. */
        TcTerm n1 = tc_expression(td, (const TcTerm[]){d_odd, d_zero}, 2);
        TcTerm n2 = tc_expression(td, (const TcTerm[]){d_even, n1}, 2);
        uint64_t w5 = 5u;
        TcTerm n5_direct = tc_digits_term(td, &w5, 1u);
        assert(tc_is_number(td, n1) && tc_is_number(td, n2) && tc_is_number(td, n5_direct));
        assert_label_invariant(td, n1);
        assert_label_invariant(td, n2);
        assert_label_invariant(td, n5_direct);
        assert(tc_expression_label(tc_node_ro(td, n5_direct)->value) == d_odd);

        /* Note: n2 has weak parent == 0 even though n5_direct = (O n2) already exists as a number! */
        assert((TcTerm)tc_node_ro(td, n2)->value == 0u);
        TcTerm tmpl_odd = tc_expression(td, (const TcTerm[]){d_odd, d_bvar0}, 2);
        TcTerm tmpl_even = tc_expression(td, (const TcTerm[]){d_even, d_bvar0}, 2);
        assert(tc_binder_substitute(dbinder, tmpl_odd, n2) == n5_direct);
        assert(tc_binder_substitute(dbinder, tmpl_odd, n2) == n5_direct);
        assert(tc_expression(td, (const TcTerm[]){d_odd, n2}, 2) == n5_direct);
        /* Non-number expression (E Z) must remain a distinct ordinary expression. */
        TcTerm non_num = tc_binder_substitute(dbinder, tmpl_even, d_zero);
        assert(non_num != 0 && !tc_is_number(td, non_num));
        assert_label_invariant(td, non_num);
        assert(tc_expression(td, (const TcTerm[]){d_even, d_zero}, 2) == non_num);

        /* Surviving numbers preserve label invariant through full GC + moving-tables. */
        TcTerm keep_d[] = {d_zero, d_even, d_odd, d_bvar0, n2, n5_direct, non_num, tmpl_odd, tmpl_even};
        assert(tc_terms_collect(td, 1u, keep_d, sizeof(keep_d) / sizeof(keep_d[0])));
        assert_label_invariant(td, n2);
        assert_label_invariant(td, n5_direct);
        assert_label_invariant(td, non_num);
        assert(tc_binder_substitute(dbinder, tmpl_odd, n2) == n5_direct);
        assert(tc_expression(td, (const TcTerm[]){d_even, d_zero}, 2) == non_num);

        tc_binder_free(dbinder);
        tc_terms_free(td);
    }
    printf("PASS: test_parent_index_and_label_controls (all 7 controls x default & bucket10)\n");
}

typedef struct {
    const TcTerm *ordinary;
    size_t ordinary_count;
    const TcTerm *stored_src;
    const TcStoredTerm **stored_out;
    size_t stored_count;
} StoredRootsCtx;

static bool retain_stored_cb(TcRetainer *r, const void *ctx) {
    const StoredRootsCtx *c = (const StoredRootsCtx *)ctx;
    for (size_t i = 0; i < c->ordinary_count; ++i)
        if (!tc_retain_term(r, c->ordinary[i])) return false;
    for (size_t i = 0; i < c->stored_count; ++i)
        if (!tc_retain_stored(r, c->stored_src[i], &c->stored_out[i])) return false;
    return true;
}

static void dummy_reader_cb(struct TcTermReader *r) { (void)r; }

static void test_inline_small_and_parent_siblings_controls(void) {
    for (int compact = 0; compact < 2; ++compact) {
        /* 10a: Store with NO item allocation (t->item == NULL, t->items == 0):
         * arity 0..3 inline expressions (symbol/expr/int/binding heads), print,
         * cursor, binder, overlay, full GC. */
        TcTerms *t = tc_terms_new_compact(compact != 0);
        assert(t != NULL);
        assert(tc_terms_enable_inline_small(t));
        assert(t->inline_small && t->item == NULL && t->items == 0);

        TcTerm s_f = tc_symbol(t, "f", 1);
        TcTerm s_g = tc_symbol(t, "g", 1);
        TcTerm s_h = tc_symbol(t, "h", 1);
        TcTerm s_a = tc_symbol(t, "a", 1);
        TcTerm s_b = tc_symbol(t, "b", 1);
        TcTerm i0 = tc_integer(t, 0);
        TcTerm i7 = tc_integer(t, 7);
        TcTerm bv0 = tc_binding_form(t, TC_BINDER_INDEX, &i0, 1);

        TcTerm e0 = tc_expression(t, NULL, 0);
        TcTerm e1 = tc_expression(t, (const TcTerm[]){s_f}, 1);
        TcTerm e2_sym = tc_expression(t, (const TcTerm[]){s_f, s_a}, 2);
        TcTerm e3_sym = tc_expression(t, (const TcTerm[]){s_f, s_a, s_b}, 3);
        TcTerm e2_int = tc_expression(t, (const TcTerm[]){i7, s_a}, 2);
        TcTerm e3_expr = tc_expression(t, (const TcTerm[]){e2_sym, s_a, s_b}, 3);
        TcTerm e2_lam = tc_binding_form(t, TC_BINDER_LAMBDA, &e3_sym, 1);
        assert(t->item == NULL && t->items == 0);

        TcTerm check_ids[] = {e0, e1, e2_sym, e3_sym, e2_int, e3_expr, e2_lam, bv0};
        for (size_t k = 0; k < sizeof(check_ids) / sizeof(check_ids[0]); ++k) {
            const TcNode *n = tc_node_ro(t, check_ids[k]);
            assert(tc_node_is_inline(n));
            assert_label_invariant(t, check_ids[k]);
        }
        assert(tc_node_head_sym(tc_node_ro(t, e0)) == 0u);
        assert(tc_node_head_sym(tc_node_ro(t, e1)) == s_f);
        assert(tc_node_head_sym(tc_node_ro(t, e2_sym)) == s_f);
        assert(tc_node_head_sym(tc_node_ro(t, e3_sym)) == s_f);
        assert(tc_node_head_sym(tc_node_ro(t, e2_int)) == 0u);
        assert(tc_node_head_sym(tc_node_ro(t, e3_expr)) == 0u);
        assert(tc_node_head_sym(tc_node_ro(t, e2_lam)) == 0u);
        assert(tc_item_at(t, e3_sym, 0) == s_f && tc_item_at(t, e3_sym, 1) == s_a && tc_item_at(t, e3_sym, 2) == s_b);
        TcChildren ch3 = tc_children(t, e3_expr);
        assert(ch3.count == 3 && tc_child(ch3, 0) == e2_sym && tc_child(ch3, 1) == s_a && tc_child(ch3, 2) == s_b);

        /* tc_print on inline_small store with t->item == NULL. */
        FILE *print_fp = tmpfile();
        assert(print_fp != NULL);
        tc_print(t, e3_expr, print_fp);
        assert(ftell(print_fp) > 0);
        fclose(print_fp);

        /* TcBinder operations on inline_small with t->item == NULL. */
        TcBinder *b = tc_binder_new(t);
        assert(b != NULL);
        TcTerm tmpl = tc_expression(t, (const TcTerm[]){s_f, bv0, s_b}, 3);
        assert(tc_binder_substitute(b, tmpl, s_a) == e3_sym);
        assert(t->item == NULL && t->items == 0);

        /* Overlay over an inline_small store with t->item == NULL. */
        TcTerms *ov0 = tc_terms_new_overlay(t);
        assert(ov0 != NULL && ov0->inline_small);
        assert(tc_expression(ov0, NULL, 0) == e0);
        assert(tc_expression(ov0, (const TcTerm[]){s_f, s_a, s_b}, 3) == e3_sym);
        assert(tc_expression(ov0, (const TcTerm[]){e2_sym, s_a, s_b}, 3) == e3_expr);
        TcTerm ov_new = tc_expression(ov0, (const TcTerm[]){s_g, e3_sym, s_a}, 3);
        assert(ov_new >= tc_terms_extent(t) && tc_node_is_inline(tc_node_ro(ov0, ov_new)));
        assert(ov0->item == NULL && ov0->items == 0);
        assert(tc_item_at(ov0, ov_new, 1) == e3_sym);
        tc_terms_overlay_reset(ov0);
        assert(tc_expression(ov0, (const TcTerm[]){s_f, s_a, s_b}, 3) == e3_sym);
        tc_terms_free(ov0);

        /* Full GC while t->item == NULL. */
        TcTerm keep0[] = {s_f, s_g, s_h, s_a, s_b, i0, i7, bv0, e0, e1, e2_sym, e3_sym, e2_int, e3_expr, e2_lam, tmpl};
        assert(tc_terms_collect(t, 1u, keep0, sizeof(keep0) / sizeof(keep0[0])));
        assert(t->items == 0);
        assert(tc_expression(t, (const TcTerm[]){s_f, s_a, s_b}, 3) == e3_sym);
        assert(tc_expression(t, (const TcTerm[]){e2_sym, s_a, s_b}, 3) == e3_expr);
        assert(tc_binder_substitute(b, tmpl, s_a) == e3_sym);

        /* 10b: First arity-4 overflow tuple after a long inline prefix. */
        TcTerm chain = s_a;
        for (int k = 0; k < 120; ++k) {
            TcTerm ki = tc_integer(t, 500 + k);
            chain = tc_expression(t, (const TcTerm[]){s_f, chain, ki}, 3);
            assert(tc_node_is_inline(tc_node_ro(t, chain)));
        }
        assert(t->items == 0);
        TcTerm ext4 = tc_expression(t, (const TcTerm[]){s_f, chain, s_a, s_b}, 4);
        TcTerm ext5 = tc_expression(t, (const TcTerm[]){s_g, ext4, s_a, s_b, i7}, 5);
        assert(t->item != NULL && t->items == 9);
        assert(!tc_node_is_inline(tc_node_ro(t, ext4)) && !tc_node_is_inline(tc_node_ro(t, ext5)));
        assert(tc_node_head_sym(tc_node_ro(t, ext4)) == s_f);
        assert(tc_expression(t, (const TcTerm[]){s_f, chain, s_a, s_b}, 4) == ext4);
        assert(tc_expression(t, (const TcTerm[]){s_g, ext4, s_a, s_b, i7}, 5) == ext5);
        assert(tc_item_at(t, ext4, 3) == s_b && tc_item_at(t, ext5, 4) == i7);

        /* 10d: Stored terms (TcStoredTerm) across inline 0..3 + external 4+ in BOTH layouts. */
        TcTerm st_in3 = tc_expression(t, (const TcTerm[]){s_g, e2_sym, e3_sym}, 3);
        TcTerm st_in2 = tc_expression(t, (const TcTerm[]){s_h, st_in3}, 2);
        TcTerm st_ext4 = tc_expression(t, (const TcTerm[]){s_h, st_in2, s_a, s_b}, 4);
        const TcStoredTerm *stored_handles[2] = {NULL, NULL};
        TcTerm st_srcs[2] = {st_in2, st_ext4};
        TcTerm keep_ord[] = {s_f, s_g, s_h, s_a, s_b, i0, i7, bv0, e0, e2_sym, e3_sym, e3_expr, chain, ext4, ext5, tmpl};
        StoredRootsCtx sctx = {
            .ordinary = keep_ord, .ordinary_count = sizeof(keep_ord) / sizeof(keep_ord[0]),
            .stored_src = st_srcs, .stored_out = stored_handles, .stored_count = 2
        };
        TcRootPrefix *prefix = NULL;
        assert(tc_terms_collect_append(t, 1u, retain_stored_cb, &sctx, &prefix));
        assert(prefix != NULL && tc_stored_count(prefix) > 0);
        assert(stored_handles[0] != NULL && stored_handles[1] != NULL);
        TcTerm restored_in2 = tc_stored_term(t, stored_handles[0]);
        TcTerm restored_ext4 = tc_stored_term(t, stored_handles[1]);
        assert(restored_in2 != 0 && tc_node_is_inline(tc_node_ro(t, restored_in2)));
        assert(restored_ext4 != 0 && !tc_node_is_inline(tc_node_ro(t, restored_ext4)));
        assert(tc_item_at(t, restored_in2, 0) == s_h);
        assert(tc_item_at(t, tc_item_at(t, restored_in2, 1), 2) == e3_sym);
        assert(tc_item_at(t, restored_ext4, 1) == restored_in2 && tc_item_at(t, restored_ext4, 3) == s_b);
        assert(tc_expression(t, (const TcTerm[]){s_h, restored_in2, s_a, s_b}, 4) == restored_ext4);
        tc_root_prefix_free(prefix);

        /* 10e: Eligibility refusals, TC_HALF exclusion, and ordinary fallback. */
        assert(!tc_terms_enable_inline_small(t)); /* non-empty */
        assert(!tc_digits_declare(t, s_a, s_g, s_h)); /* digits refused on inline_small */
        assert(!t->failed && t->digits == NULL);
        /* Verify tc_terms_collect_new refuses inline_small when mark.recycled != 0. */
        TcTerm temp_drop = tc_expression(t, (const TcTerm[]){s_h, s_a, s_b}, 3);
        (void)temp_drop;
        assert(tc_terms_collect(t, 1u, keep_ord, sizeof(keep_ord) / sizeof(keep_ord[0])));
        if (t->recycled_min != 0) {
            TcTermsMark m_rec = tc_terms_mark(t);
            assert(m_rec.recycled != 0);
            SliceRoots empty_r = {NULL, 0};
            assert(!tc_terms_collect_new(t, &m_rec, retain_slice_cb, &empty_r));
            assert(!t->failed);
            assert(tc_expression(t, (const TcTerm[]){s_f, chain, s_a, s_b}, 4) == ext4);
        }
        /* Non-empty, overlay, digit-enabled, and reader-attached tables refuse inline_small
         * and keep ordinary fallback intact. */
        {
            TcTerms *t_ne = tc_terms_new_compact(compact != 0);
            TcTerm z = tc_symbol(t_ne, "z", 1);
            assert(!tc_terms_enable_inline_small(t_ne) && !t_ne->inline_small);
            TcTerm e_ord = tc_expression(t_ne, (const TcTerm[]){z, z}, 2);
            assert(!tc_node_is_inline(tc_node_ro(t_ne, e_ord)));
            TcTerms *ov_ne = tc_terms_new_overlay(t_ne);
            assert(!tc_terms_enable_inline_small(ov_ne) && !ov_ne->inline_small);
            tc_terms_free(ov_ne);
            tc_terms_free(t_ne);

            TcTerms *t_rd = tc_terms_new_compact(compact != 0);
            struct TcTermReader rdr = {0};
            tc_add_reader(t_rd, &rdr, dummy_reader_cb);
            assert(!tc_terms_enable_inline_small(t_rd) && !t_rd->inline_small);
            tc_remove_reader(t_rd, &rdr);
            assert(tc_terms_enable_inline_small(t_rd) && t_rd->inline_small);
            tc_terms_free(t_rd);
        }

        /* 10c: Mixed tag hashes across inline 0..3, external 4+, and leaves. */
        {
            TcTerms *tm = tc_terms_new_compact(compact != 0);
            assert(tc_terms_enable_inline_small(tm));
            TcTerm lf0 = tc_integer(tm, 0), lfs = tc_string(tm, "", 0), lfb = tc_symbol(tm, "ab", 2);
            TcTerm mf = tc_symbol(tm, "f", 1), mx = tc_symbol(tm, "x", 1), my = tc_symbol(tm, "y", 1);
            assert(tc_index_term(tm, lf0, tc_items_hash(NULL, 0)));
            assert(tc_index_term(tm, lfs, tc_items_hash(NULL, 0)));
            assert(tc_index_term(tm, lfb, tc_items_hash((const TcTerm[]){mf, mx}, 2)));
            TcTerm ie0 = tc_expression(tm, NULL, 0);
            TcTerm ie2 = tc_expression(tm, (const TcTerm[]){mf, mx}, 2);
            TcTerm ie3 = tc_expression(tm, (const TcTerm[]){ie2, mx, my}, 3);
            TcTerm xe4 = tc_expression(tm, (const TcTerm[]){mf, ie2, mx, my}, 4);
            assert(ie0 != lf0 && ie0 != lfs && tc_node_is_inline(tc_node_ro(tm, ie0)));
            assert(ie2 != lfb && tc_node_is_inline(tc_node_ro(tm, ie2)));
            assert(tc_node_is_inline(tc_node_ro(tm, ie3)) && !tc_node_is_inline(tc_node_ro(tm, xe4)));
            TcTerms *ovm = tc_terms_new_overlay(tm);
            assert(ovm->inline_small);
            assert(tc_expression(ovm, NULL, 0) == ie0);
            assert(tc_expression(ovm, (const TcTerm[]){mf, mx}, 2) == ie2);
            assert(tc_expression(ovm, (const TcTerm[]){ie2, mx, my}, 3) == ie3);
            assert(tc_expression(ovm, (const TcTerm[]){mf, ie2, mx, my}, 4) == xe4);
            tc_terms_free(ovm);
            tc_terms_free(tm);
        }

        /* 11c: Repeated post-mark reuse + masked high-bit (TC_INLINE_HEAD_SYM) in newer()
         * and TC_PARENT_HAS_SLOT in clear_dead_anchors_new(). */
        {
            TcTerms *tr = tc_terms_new_compact(compact != 0);
            assert(tc_terms_enable_inline_small(tr));
            TcTerm rf = tc_symbol(tr, "rf", 2), rg = tc_symbol(tr, "rg", 2), rh = tc_symbol(tr, "rh", 2);
            TcTerm ra = tc_symbol(tr, "ra", 2), rb = tc_symbol(tr, "rb", 2);
            TcTerm r_anc = tc_expression(tr, (const TcTerm[]){rf, ra}, 2);
            assert(tc_node_is_inline(tc_node_ro(tr, r_anc)));
            assert((tc_node_ro(tr, r_anc)->start & TC_INLINE_HEAD_SYM) != 0); /* bit 31 set! */
            /* Create a dead hole, collect to make recycled id, then consume recycled id
             * with an inline symbol-headed expression so recycled_min==0 while reused_len>0. */
            TcTerm hole = tc_expression(tr, (const TcTerm[]){rg, ra, rb}, 3);
            (void)hole;
            TcTerm keep_r0[] = {rf, rg, rh, ra, rb, r_anc};
            assert(tc_terms_collect(tr, 1u, keep_r0, sizeof(keep_r0) / sizeof(keep_r0[0])));
            while (tr->recycled_min != 0) {
                TcTerm fill = tc_expression(tr, (const TcTerm[]){rf, r_anc, tc_integer(tr, (int64_t)tr->live)}, 3);
                assert(fill != 0);
            }
            assert(tr->recycled_min == 0);
            TcTermsMark mrk = tc_terms_mark(tr);
            assert(mrk.recycled == 0);
            for (int round = 0; round < 3; ++round) {
                TcTerm k1 = tc_integer(tr, 2000 + round);
                TcTerm p_uniq = tc_expression(tr, (const TcTerm[]){rg, r_anc, k1}, 3);
                TcTerm anc_sib = tc_expression(tr, (const TcTerm[]){rf, rb, k1}, 3);
                TcTerm s1 = tc_expression(tr, (const TcTerm[]){rg, anc_sib, ra}, 3);
                TcTerm s2 = tc_expression(tr, (const TcTerm[]){rh, anc_sib, ra}, 3);
                assert(tc_expression_parent(tc_node_ro(tr, anc_sib)->value) == s1);
                assert(tc_expression_has_slot(tc_node_ro(tr, anc_sib)->value));
                (void)p_uniq;
                TcTerm keep_r[] = {anc_sib, s2};
                SliceRoots sr = {keep_r, 2};
                assert(tc_terms_collect_new(tr, &mrk, retain_slice_cb, &sr));
                /* Unique-parent dead anchor clears back to 0 if no slot bit; sibling anchor stays tombstone+bit. */
                assert((TcTerm)tc_node_ro(tr, anc_sib)->value == (anc_sib | TC_PARENT_HAS_SLOT));
                assert(tc_expression(tr, (const TcTerm[]){rh, anc_sib, ra}, 3) == s2);
                /* Old symbol-headed inline node r_anc (bit 31 set in start) must never be collected! */
                assert(tc_node_ro(tr, r_anc)->kind == TC_EXPRESSION);
                assert(tc_expression(tr, (const TcTerm[]){rf, ra}, 2) == r_anc);
                mrk = tc_terms_mark(tr);
                if (mrk.recycled != 0) break;
            }
            tc_terms_free(tr);
        }

        /* 11a + 11b + 11d: Dirty child outliving direct parent + several siblings,
         * dirty-anchor list overflow, ParentSiblings.Covers fast-miss, and self-sentinel
         * without trustworthy bit MUST NOT fast-miss in overlay. */
        {
            TcTerms *tp = tc_terms_new_compact(compact != 0);
            assert(tc_terms_enable_inline_small(tp));
            TcTerm pf = tc_symbol(tp, "pf", 2), p1s = tc_symbol(tp, "p1", 2), p2s = tc_symbol(tp, "p2", 2);
            TcTerm p3s = tc_symbol(tp, "p3", 2), p4s = tc_symbol(tp, "p4", 2), px = tc_symbol(tp, "px", 2);
            TcTerm anc_multi = tc_expression(tp, (const TcTerm[]){pf, px}, 2);
            TcTerm anc_uniq = tc_expression(tp, (const TcTerm[]){p1s, px}, 2);
            TcTerm m1 = tc_expression(tp, (const TcTerm[]){p1s, anc_multi, px}, 3);
            TcTerm m2 = tc_expression(tp, (const TcTerm[]){p2s, anc_multi, px}, 3);
            TcTerm m3 = tc_expression(tp, (const TcTerm[]){p3s, anc_multi, px}, 3);
            TcTerm m4 = tc_expression(tp, (const TcTerm[]){p4s, anc_multi, px}, 3);
            TcTerm u1 = tc_expression(tp, (const TcTerm[]){p2s, anc_uniq, px}, 3);
            assert(tc_expression_parent(tc_node_ro(tp, anc_multi)->value) == m1);
            assert(tc_expression_has_slot(tc_node_ro(tp, anc_multi)->value));
            assert((TcTerm)tc_node_ro(tp, anc_uniq)->value == u1);
            assert(!tc_expression_has_slot(tc_node_ro(tp, anc_uniq)->value));

            /* ParentSiblings.Covers fast-miss on anc_uniq (bit 31 clear): u1 hits, distinct sibling misses cleanly. */
            TcTerms *ov_c = tc_terms_new_overlay(tp);
            assert(tc_expression(ov_c, (const TcTerm[]){p2s, anc_uniq, px}, 3) == u1);
            TcTerm ov_miss = tc_expression(ov_c, (const TcTerm[]){p3s, anc_uniq, px}, 3);
            assert(ov_miss >= tc_terms_extent(tp));
            assert(tc_expression(ov_c, (const TcTerm[]){p3s, anc_multi, px}, 3) == m3);
            assert(tc_expression(ov_c, (const TcTerm[]){p4s, anc_multi, px}, 3) == m4);
            tc_terms_free(ov_c);

            /* Drop m1, m2, and u1; keep anc_multi, anc_uniq, m3, m4. */
            (void)m1; (void)m2; (void)u1;
            TcTerm keep_m[] = {pf, p1s, p2s, p3s, p4s, px, anc_multi, anc_uniq, m3, m4};
            assert(tc_terms_collect(tp, 1u, keep_m, sizeof(keep_m) / sizeof(keep_m[0])));
            /* Unique-parent anchor vacates cleanly to 0; multi-sibling anchor holds tombstone+bit. */
            assert((TcTerm)tc_node_ro(tp, anc_uniq)->value == 0u);
            assert((TcTerm)tc_node_ro(tp, anc_multi)->value == (anc_multi | TC_PARENT_HAS_SLOT));
            assert(tc_expression(tp, (const TcTerm[]){p3s, anc_multi, px}, 3) == m3);
            assert(tc_expression(tp, (const TcTerm[]){p4s, anc_multi, px}, 3) == m4);
            TcTerms *ov_m2 = tc_terms_new_overlay(tp);
            assert(tc_expression(ov_m2, (const TcTerm[]){p3s, anc_multi, px}, 3) == m3);
            assert(tc_expression(ov_m2, (const TcTerm[]){p4s, anc_multi, px}, 3) == m4);
            tc_terms_free(ov_m2);

            /* Now drop m3 and m4 too (stale_hint): tombstone stays safe, overlay misses cleanly, re-intern works. */
            TcTerm keep_stale[] = {pf, p1s, p2s, p3s, p4s, px, anc_multi, anc_uniq};
            assert(tc_terms_collect(tp, 1u, keep_stale, sizeof(keep_stale) / sizeof(keep_stale[0])));
            assert((TcTerm)tc_node_ro(tp, anc_multi)->value == (anc_multi | TC_PARENT_HAS_SLOT));
            TcTerms *ov_st = tc_terms_new_overlay(tp);
            TcTerm ov_m3_new = tc_expression(ov_st, (const TcTerm[]){p3s, anc_multi, px}, 3);
            assert(ov_m3_new >= tc_terms_extent(tp));
            tc_terms_free(ov_st);
            TcTerm m3_reborn = tc_expression(tp, (const TcTerm[]){p3s, anc_multi, px}, 3);
            assert(m3_reborn != 0 && tc_expression(tp, (const TcTerm[]){p3s, anc_multi, px}, 3) == m3_reborn);

            /* 11d: Self-sentinel WITHOUT trustworthy TC_PARENT_HAS_SLOT bit (extra_indexed==false)
             * MUST NOT justify overlay fast-miss! */
            TcTerm anc_ss = tc_expression(tp, (const TcTerm[]){p4s, px}, 2);
            TcTerm ss_p1 = tc_expression(tp, (const TcTerm[]){p1s, anc_ss, px}, 3);
            TcTerm ss_p2 = tc_expression(tp, (const TcTerm[]){p2s, anc_ss, px}, 3);
            (void)ss_p1;
            assert(!tp->extra_indexed && !tp->digits);
            /* Simulate a self-sentinel with bit 31 cleared (no trustworthy bit). */
            tp->node[anc_ss].value = tc_expression_word(tc_expression_label(tp->node[anc_ss].value), anc_ss);
            assert((TcTerm)tc_node_ro(tp, anc_ss)->value == anc_ss);
            assert(!tc_expression_has_slot(tc_node_ro(tp, anc_ss)->value));
            TcTerms *ov_ss = tc_terms_new_overlay(tp);
            assert(tc_expression(ov_ss, (const TcTerm[]){p2s, anc_ss, px}, 3) == ss_p2);
            tc_terms_free(ov_ss);
            tc_terms_free(tp);

            /* 11b: Overflow of dirty_anchor list in tc_terms_collect_new (exercises full-scan
             * clear_dead_anchors_new with both TC_PARENT_HAS_SLOT set and clear). */
            TcTerms *to = tc_terms_new_compact(compact != 0);
            assert(to != NULL);
            TcTerm of = tc_symbol(to, "of", 2), og = tc_symbol(to, "og", 2), oh = tc_symbol(to, "oh", 2);
            TcTerm ox = tc_symbol(to, "ox", 2);
            enum { N_DIRTY = 1024 };
            TcTerm d_anc[N_DIRTY];
            TcTerm d_keep[N_DIRTY * 2];
            size_t d_keep_n = 0;
            for (int k = 0; k < N_DIRTY; ++k) {
                d_anc[k] = tc_expression(to, (const TcTerm[]){of, tc_integer(to, k)}, 2);
                d_keep[d_keep_n++] = d_anc[k];
            }
            /* Trigger track_new via one tiny collection before the overflow mark. */
            TcTermsMark m0 = tc_terms_mark(to);
            SliceRoots r0 = {d_keep, d_keep_n};
            assert(tc_terms_collect_new(to, &m0, retain_slice_cb, &r0));
            assert(to->track_new);
            TcTermsMark m_ovf = tc_terms_mark(to);
            TcTerm d_sib[N_DIRTY];
            for (int k = 0; k < N_DIRTY; ++k) {
                TcTerm dp = tc_expression(to, (const TcTerm[]){og, d_anc[k], ox}, 3);
                (void)dp;
                if (k & 1) {
                    d_sib[k] = tc_expression(to, (const TcTerm[]){oh, d_anc[k], ox}, 3);
                    d_keep[d_keep_n++] = d_sib[k];
                } else {
                    d_sib[k] = 0;
                }
            }
            assert(to->dirty_anchor_overflow);
            SliceRoots r_ovf = {d_keep, d_keep_n};
            assert(tc_terms_collect_new(to, &m_ovf, retain_slice_cb, &r_ovf));
            assert(!to->dirty_anchor_overflow);
            TcTerms *ov_d = tc_terms_new_overlay(to);
            for (int k = 0; k < N_DIRTY; ++k) {
                if (k & 1) {
                    assert((TcTerm)tc_node_ro(to, d_anc[k])->value == (d_anc[k] | TC_PARENT_HAS_SLOT));
                    assert(tc_expression(to, (const TcTerm[]){oh, d_anc[k], ox}, 3) == d_sib[k]);
                    assert(tc_expression(ov_d, (const TcTerm[]){oh, d_anc[k], ox}, 3) == d_sib[k]);
                } else {
                    assert((TcTerm)tc_node_ro(to, d_anc[k])->value == 0u);
                }
            }
            tc_terms_free(ov_d);
            tc_terms_free(to);
        }

        tc_binder_free(b);
        tc_terms_free(t);
    }
    printf("PASS: test_inline_small_and_parent_siblings_controls (default & bucket10)\n");
}

/* Every occurrence has a separate owner, including adjacent equal
 * requests. An early refusal can truncate an already assigned range. */
enum { CLAIM_JOBS = 8193 };
typedef struct {
    size_t previous[8];
    _Atomic unsigned char visited[CLAIM_JOBS];
    size_t first, second;
} ClaimTest;

static bool claim_init(uint32_t worker, void *ctx, void **out) {
    *out = &((ClaimTest *)ctx)->previous[worker];
    return true;
}

static bool claim_job(void *local, void *ctx, size_t index) {
    size_t *previous = local;
    ClaimTest *test = ctx;
    assert(index < CLAIM_JOBS && (*previous == SIZE_MAX || *previous < index));
    *previous = index;
    unsigned char seen = atomic_exchange_explicit(&test->visited[index], 1, memory_order_relaxed);
    assert(!seen);
    return index != test->first && index != test->second;
}

static void test_guided_claims(void) {
    assert(cetta_mam_parallel_claim_end(0, 4096, 8) == 256);
    assert(cetta_mam_parallel_claim_end(4093, 4096, 8) == 4094);
    assert(cetta_mam_parallel_claim_end(4096, 4096, 8) == 4096);
    assert(cetta_mam_parallel_claim_end(4096, 4030, 8) == 4096);
    assert(cetta_mam_parallel_claim_end(SIZE_MAX - 1, SIZE_MAX, 8) == SIZE_MAX);
    size_t full = SIZE_MAX / UINT32_MAX / 2u;
    assert(cetta_mam_parallel_claim_end(0, SIZE_MAX, UINT32_MAX) == (full ? full : 1u));
    for (uint32_t threads = 2; threads <= 8; threads *= 2) {
        ClaimTest test;
        for (size_t j = 0; j < CLAIM_JOBS; ++j) atomic_init(&test.visited[j], 0);
        CettaMamParallelPool *pool = cetta_mam_parallel_pool_create(threads, 0, &test, claim_init, NULL);
        assert(pool);
        const size_t stops[] = {SIZE_MAX, 0, 1, 255, 256, 4095, 8192, SIZE_MAX};
        for (size_t i = 0; i < sizeof stops / sizeof stops[0]; ++i) {
            for (size_t j = 0; j < threads; ++j) test.previous[j] = SIZE_MAX;
            test.first = stops[i];
            test.second = test.first < CLAIM_JOBS / 2 ? CLAIM_JOBS / 2 : SIZE_MAX;
            size_t fail = cetta_mam_parallel_wave_run(pool, CLAIM_JOBS, &test, claim_job);
            assert(fail == test.first);
            size_t next = atomic_load_explicit(&pool->next_job, memory_order_relaxed);
            assert(next <= CLAIM_JOBS && (fail == SIZE_MAX ? next == CLAIM_JOBS : next > fail));
            for (size_t j = 0; j < CLAIM_JOBS; ++j) {
                unsigned char seen = atomic_exchange_explicit(&test.visited[j], 0, memory_order_relaxed);
                if (j <= fail) assert(seen);
                if (j >= next) assert(!seen);
            }
        }
        cetta_mam_parallel_pool_destroy(pool);
    }
    puts("PASS: guided reservations, monotone worker prefixes and earliest refusal");
}

int main(void) {
    test_guided_claims();
    test_indep_parity_1_2_4_8();
    test_indep_hash_collision_distinct_names();
    test_indep_negative_read_and_epoch_recheck();
    test_indep_earliest_error_timing_skew();
    test_indep_oom_vs_refusal_and_atomic_rollback();
    test_indep_external_interruption();
    test_indep_serial_fallback();
    test_indep_speculative_refusal_counterexamples();

    test_tcalc_readonly_classifier();
    test_tcalc_batch_pure_readonly_parity();
    test_tcalc_batch_mixed_barriers_parity();
    test_tcalc_batch_earliest_error_and_atomic_wave();
    test_tcalc_batch_interrupt();
    test_tcterms_overlay_concurrent_default_and_bucket10();
    test_parent_index_and_label_controls();
    test_inline_small_and_parent_siblings_controls();
    printf("ALL tcalc_prefix_wave_test checks passed.\n");
    return 0;
}
