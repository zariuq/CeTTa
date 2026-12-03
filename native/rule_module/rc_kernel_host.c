/* rc_kernel_host.c - generic in-process C host for any rulec-compiled kernel module.
 *
 * Included by native/rule_module/rc_kernel_instance.inc after rc_rt.c, the generic
 * rule components, and the generated module C file.  Zero language-specific code.
 */
#include "rc_kernel_host.h"

#include <pthread.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

/* ── timing and RC_COUNT helpers ──────────────────────────────────────── */

bool rc_kh_timing = false;

uint64_t rc_kh_now_ns_slow(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * UINT64_C(1000000000) + (uint64_t)ts.tv_nsec;
}

void rc_kh_set_timing(bool on) {
    rc_kh_timing = on;
}

#ifdef RC_COUNT
static uint64_t g_kh_rule_counts[RC_NRULES];
static uint64_t g_kh_fail_counts[RC_NCTORS];
RC_HEAP_LOCAL uint64_t *rc_rule_count;
RC_HEAP_LOCAL uint64_t *rc_fail_count;

void rc_kh_count_init(void) {
    rc_rule_count = g_kh_rule_counts;
    rc_fail_count = g_kh_fail_counts;
}

uint64_t rc_kh_count_total(void) {
    uint64_t n = 0;
    for (int i = 0; i < RC_NRULES; ++i)
        n += g_kh_rule_counts[i];
    for (int i = 0; i < RC_NCTORS; ++i)
        n += g_kh_fail_counts[i];
    return n;
}
#else
void rc_kh_count_init(void) {}
uint64_t rc_kh_count_total(void) { return 0; }
#endif

void rc_kh_dump_profile(FILE *out) {
    if (!out)
        return;
    RcInternStats is = rc_intern_stats();
    fprintf(out, "kernel-intern: nodes=%llu bytes_live=%llu collections=%llu freed=%llu\n",
            (unsigned long long)is.nodes, (unsigned long long)is.bytes_live,
            (unsigned long long)is.collections, (unsigned long long)is.freed);
    RcMemoStats ms = rc_memo_stats();
    fprintf(out, "kernel-memo: hits=%llu misses=%llu clears=%llu live=%zu\n",
            (unsigned long long)ms.hits, (unsigned long long)ms.misses,
            (unsigned long long)ms.clears, ms.entries);
#ifdef RC_COUNT
    uint64_t by_head[RC_NCTORS];
    memset(by_head, 0, sizeof(by_head));
    uint64_t total = 0;
    for (int r = 0; r < RC_NRULES; ++r) {
        uint64_t c = g_kh_rule_counts[r];
        by_head[rc_rule_head[r]] += c;
        total += c;
    }
    fprintf(out, "kernel-hot-judgments (total=%llu rules):\n", (unsigned long long)total);
    for (int k = 0; k < 15; ++k) {
        int best = -1;
        for (int j = 0; j < RC_NCTORS; ++j) {
            if (by_head[j] && (best < 0 || by_head[j] > by_head[best]))
                best = j;
        }
        if (best < 0)
            break;
        fprintf(out, "  %-24s %12llu (%5.1f%%)\n", rc_ctor_name[best],
                (unsigned long long)by_head[best],
                total ? (100.0 * (double)by_head[best] / (double)total) : 0.0);
        by_head[best] = 0;
    }
#endif
}

/* ── generic pointer-keyed cache ──────────────────────────────────────── */

static void *kh_alloc(const RcPtrMap *m, size_t n) {
    return m->alloc.alloc ? m->alloc.alloc(n) : malloc(n);
}

static void kh_free(const RcPtrMap *m, void *p) {
    if (!p)
        return;
    if (m->alloc.free)
        m->alloc.free(p);
    else
        free(p);
}

void rc_ptrmap_init(RcPtrMap *m, RcAllocOps alloc) {
    m->slots = NULL;
    m->cap = 0;
    m->len = 0;
    m->alloc = alloc;
}

void rc_ptrmap_clear(RcPtrMap *m) {
    if (m->slots)
        memset(m->slots, 0, m->cap * sizeof(RcPtrSlot));
    m->len = 0;
}

void rc_ptrmap_free(RcPtrMap *m) {
    kh_free(m, m->slots);
    m->slots = NULL;
    m->cap = 0;
    m->len = 0;
}

bool rc_ptrmap_grow(RcPtrMap *m) {
    size_t ncap = m->cap ? m->cap * 2u : 256u;
    RcPtrSlot *ns = (RcPtrSlot *)kh_alloc(m, ncap * sizeof(RcPtrSlot));
    if (!ns)
        return false;
    memset(ns, 0, ncap * sizeof(RcPtrSlot));
    size_t nmask = ncap - 1u;
    for (size_t j = 0; j < m->cap; ++j) {
        if (!m->slots[j].key)
            continue;
        size_t i = rc_kh_ptr_hash(m->slots[j].key) & nmask;
        while (ns[i].key)
            i = (i + 1u) & nmask;
        ns[i] = m->slots[j];
    }
    kh_free(m, m->slots);
    m->slots = ns;
    m->cap = ncap;
    return true;
}

size_t rc_ptrmap_mark(const RcPtrMap *m, void (*mark)(T *v)) {
    size_t n = 0;
    for (size_t i = 0; i < m->cap; ++i) {
        if (m->slots[i].val) {
            if (mark)
                mark((T *)m->slots[i].val);
            ++n;
        }
    }
    return n;
}

/* ── global instance synchronization and lifecycle ────────────────────── */

static pthread_mutex_t g_kh_lock = PTHREAD_MUTEX_INITIALIZER;
static bool g_kh_inited = false;
static bool g_kh_use_tables = false;
static RcKhClient *g_kh_clients = NULL;

jmp_buf rc_kh_jmp;
static bool g_kh_jmp_active = false;
static const char *g_kh_fail_msg = NULL;

static size_t kh_held_hook(void (*mark)(T *v)) {
    size_t n = 0;
    for (RcKhClient *c = g_kh_clients; c; c = c->next) {
        if (c->mark_roots)
            n += c->mark_roots(c->state, mark);
    }
    if (g_kh_use_tables)
        n += rc_table_mark(mark);
    return n;
}

static _Noreturn void kh_on_fail(const char *what) {
    g_kh_fail_msg = what;
    if (g_kh_jmp_active)
        longjmp(rc_kh_jmp, 1);
    abort();
}

void rc_kh_lock(void) {
    pthread_mutex_lock(&g_kh_lock);
}

void rc_kh_unlock(void) {
    pthread_mutex_unlock(&g_kh_lock);
}

void rc_kh_init_locked(const RcKhConfig *cfg) {
    rc_kh_count_init();
    if (!g_kh_inited) {
        if (getenv("RC_KERNEL_PROFILE") || getenv("HOL_KERNEL_PROFILE") || getenv("MG_KERNEL_PROFILE") || getenv("MM0_KERNEL_PROFILE"))
            rc_kh_timing = true;
        g_kh_use_tables = cfg && cfg->use_tables;
        rc_fail_hook = kh_on_fail;
        rc_runtime_init((size_t)256 << 10);
        rc_components_init();
        rc_intern_begin();
        rc_intern_on_collect(rc_memo_clear);
        rc_intern_held_hook = kh_held_hook;
        rc_foreign_hook = rc_intern_safepoint;
        if (cfg && cfg->relation_hook)
            rc_relation_hook = cfg->relation_hook;
        if (g_kh_use_tables) {
            rc_table_reset();
            rc_extra_roots_hook = rc_table_roots;
        }
        g_kh_inited = true;
    } else if (!rc_intern_active()) {
        rc_intern_begin();
    }
}

void rc_kh_register_client_locked(RcKhClient *client) {
    client->next = g_kh_clients;
    g_kh_clients = client;
}

void rc_kh_unregister_client_locked(RcKhClient *client) {
    RcKhClient **pp = &g_kh_clients;
    while (*pp && *pp != client)
        pp = &(*pp)->next;
    if (*pp == client)
        *pp = client->next;
    client->next = NULL;
    if (!g_kh_clients && g_kh_inited) {
        if (g_kh_use_tables)
            rc_table_reset();
        rc_runtime_reset();
        rc_intern_free();
    }
}

static inline void kh_budget_disarm(void) {
    rc_budget_flush();
    rc_budget.countdown = rc_budget.tracing ? 1u : UINT64_MAX;
    rc_budget.chunk = 0u;
    rc_budget.used = NULL;
    rc_budget.weight = NULL;
}

void rc_kh_call_begin_locked(void) {
    g_kh_fail_msg = NULL;
    g_kh_jmp_active = false;
    if (__builtin_expect(rc_budget.chunk != 0u, 0))
        kh_budget_disarm();
}

void rc_kh_jmp_arm_locked(void) {
    g_kh_jmp_active = true;
}

_Noreturn void rc_kh_fail(const char *what) {
    kh_on_fail(what);
}

const char *rc_kh_fail_msg(void) {
    return g_kh_fail_msg;
}

void rc_kh_finish_locked(bool failed) {
    if (__builtin_expect(rc_budget.chunk != 0u, 0))
        kh_budget_disarm();
    g_kh_jmp_active = false;
    if (!g_kh_inited) {
        rc_runtime_reset();
        return;
    }
    if (__builtin_expect(g_kh_use_tables && !g_kh_clients, 0))
        rc_table_reset();
    rc_runtime_reset();
    if (!failed) {
        if (g_kh_clients)
            rc_intern_safepoint(0);
        else
            rc_intern_end();
    }
}

void rc_kh_budget_setup(uint64_t *used, uint64_t limit, uint64_t raw_limit,
                        const uint8_t *weight, bool (*interrupt_hook)(void)) {
    if (__builtin_expect((limit | raw_limit | (uint64_t)(uintptr_t)interrupt_hook) == 0u, 1)) {
        if (__builtin_expect(rc_budget.chunk != 0u, 0))
            kh_budget_disarm();
        return;
    }
    rc_budget.limit = limit;
    rc_budget.weight = weight;
    rc_budget.raw = 0u;
    rc_budget.raw_limit = raw_limit;
    rc_budget.interrupt_hook = interrupt_hook;
    if (weight) {
        rc_budget.used = used;
        rc_budget.chunk = 1u;
        rc_budget.countdown = 1u;
    } else if (limit == 0u && raw_limit == 0u) {
        /* Interrupt-only mode: poll every 1024 rules with zero per-rule fuel overhead. */
        rc_budget.used = NULL;
        rc_budget.chunk = rc_budget.tracing ? 1u : 1024u;
        rc_budget.countdown = rc_budget.chunk;
    } else {
        rc_budget.used = used;
        uint64_t ch = rc_budget.tracing ? 1u : 1024u;
        if (limit && used) {
            uint64_t u = *used;
            uint64_t rem = u < limit ? limit - u : 1u;
            if (rem < ch) ch = rem;
        }
        if (raw_limit && raw_limit + 1u < ch)
            ch = raw_limit + 1u;
        rc_budget.chunk = ch ? (uint32_t)ch : 1u;
        rc_budget.countdown = rc_budget.chunk;
    }
}

void rc_kh_init_head_weights(uint8_t *weights, const uint16_t *heads, size_t nheads) {
    memset(weights, 0, (size_t)RC_NRULES);
    for (int r = 0; r < RC_NRULES; ++r) {
        uint16_t h = rc_rule_head[r];
        for (size_t i = 0; i < nheads; ++i) {
            if (h == heads[i]) {
                weights[r] = 1u;
                break;
            }
        }
    }
}

/* Record-cursor hooks referenced by generated modules that declare
 * (rep SORT records) for streaming entry points (unused in per-judgment
 * kernel calls). */
uint64_t rc_record_count = 0;

bool rc_record_more(uint64_t i) {
    (void)i;
    return false;
}

T *rc_record_term(uint64_t i) {
    (void)i;
    rc_refinement_fail("record cursor outside stream feed");
}
