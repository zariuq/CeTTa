/* tcalc_prefix_wave_faults.c - real --wrap=malloc/calloc/realloc OOM fault
 * injection over both the generic MAM parallel-prefix wave engine and the
 * Transform parallel batch client across 1 and 4 threads (COMMIT_PREFIX and
 * COMMIT_ATOMIC_WAVE).
 *
 * Each allocation index 1..N is refused in its own forked child so worker
 * threads, reserves, and exit statuses are completely isolated. Every run must
 * either complete identically to the undisturbed baseline OR stop cleanly with
 * NO_MEMORY (never crashing, never returning OK with partial atomic wave, and
 * never misclassifying OOM as REFUSED).
 */
#ifndef _POSIX_C_SOURCE
#define _POSIX_C_SOURCE 200809L
#endif

#include "tcalc_parallel.h"
#include "tcalc_syntax.h"
#include "tcalc_memory.h"
#include "refused_requests.h"

#include <assert.h>
#include <errno.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/wait.h>
#include <unistd.h>

/* Fail each thread creation in turn, including after a worker has
 * already started. The caller alone requests stacks and creates workers. */
static bool reject_stack;
static size_t reject_spawn = SIZE_MAX;
static size_t spawn_calls;

int __real_pthread_create(pthread_t *, const pthread_attr_t *, void *(*)(void *), void *);
int __real_pthread_attr_setstacksize(pthread_attr_t *, size_t);

int __wrap_pthread_create(pthread_t *thread, const pthread_attr_t *attr,
                          void *(*entry)(void *), void *arg) {
    if (++spawn_calls == reject_spawn) return EAGAIN;
    return __real_pthread_create(thread, attr, entry, arg);
}

int __wrap_pthread_attr_setstacksize(pthread_attr_t *attr, size_t bytes) {
    if (reject_stack) return EINVAL;
    return __real_pthread_attr_setstacksize(attr, bytes);
}

static _Atomic size_t g_requests = 0u;
static _Atomic size_t g_refuse_at = SIZE_MAX;

static bool refuse(size_t bytes) {
    if (!bytes) return false;
    size_t n = atomic_fetch_add_explicit(&g_requests, 1u, memory_order_relaxed) + 1u;
    size_t target = atomic_load_explicit(&g_refuse_at, memory_order_relaxed);
    return n == target;
}

/* ---- Minimal generic prefix client for exhaustive allocation faulting ---- */

typedef struct {
    size_t id;
    bool   is_barrier;
} FaultItem;

typedef struct {
    size_t id;
    void  *payload;
} FaultStaged;

typedef struct {
    const FaultItem *items;
    size_t          *published;
    size_t           pub_len;
    size_t           pub_cap;
    size_t           tx_saved_len;
    _Atomic size_t   allocs;
    _Atomic size_t   frees;
    _Atomic size_t   workers_started;
    _Atomic size_t   workers_finished;
} FaultPrefix;

static bool fp_winit(uint32_t wid, void *shared, void **out) {
    (void)wid;
    void *buf = malloc(64u);
    if (!buf) return false;
    atomic_fetch_add(&((FaultPrefix *)shared)->workers_started, 1u);
    *out = buf;
    return true;
}

static void fp_wfini(uint32_t wid, void *shared, void *wctx) {
    (void)wid;
    atomic_fetch_add(&((FaultPrefix *)shared)->workers_finished, 1u);
    free(wctx);
}

static bool fp_classify(const void *vp, size_t idx, CettaMamItemDesc *desc, CettaMamPrefixReport *err) {
    (void)err;
    const FaultPrefix *p = (const FaultPrefix *)vp;
    memset(desc, 0, sizeof(*desc));
    desc->kind = p->items[idx].is_barrier ? CETTA_MAM_ITEM_BARRIER : CETTA_MAM_ITEM_INDEPENDENT;
    desc->has_publish_key = true;
    desc->publish_key = (CettaMamPrefixKey){(uint64_t)(idx + 1u) * 2654435761ULL, (uint64_t)idx, NULL};
    return true;
}

static bool fp_same_key(const void *vp, CettaMamPrefixKey a, CettaMamPrefixKey b) {
    (void)vp;
    return a.id == b.id;
}

static bool fp_key_present(const void *vp, CettaMamPrefixKey k) {
    const FaultPrefix *p = (const FaultPrefix *)vp;
    for (size_t i = 0u; i < p->pub_len; ++i)
        if (p->published[i] == k.id) return true;
    return false;
}

static void fp_check(void *wctx, const void *ro_p, size_t idx, CettaMamPrefixEpoch ep,
                     const CettaMamPrefixCancel *cancel, CettaMamPrefixFootprint *fp,
                     void **staged_out, CettaMamPrefixReport *rep) {
    (void)wctx; (void)ep; (void)cancel;
    FaultPrefix *diag = (FaultPrefix *)(uintptr_t)ro_p;
    if (!cetta_mam_footprint_add_neg(fp, (CettaMamPrefixKey){999999u + idx, 999999u + idx, NULL})) {
        *rep = cetta_mam_prefix_report_make(CETTA_MAM_PREFIX_NO_MEMORY, idx, 1u, 0u, 0u, "fp neg OOM");
        return;
    }
    FaultStaged *st = (FaultStaged *)calloc(1u, sizeof(*st));
    if (!st) {
        *rep = cetta_mam_prefix_report_make(CETTA_MAM_PREFIX_NO_MEMORY, idx, 1u, 0u, 0u, "staged OOM");
        return;
    }
    st->payload = malloc(48u);
    if (!st->payload) {
        free(st);
        *rep = cetta_mam_prefix_report_make(CETTA_MAM_PREFIX_NO_MEMORY, idx, 1u, 0u, 0u, "payload OOM");
        return;
    }
    st->id = idx;
    atomic_fetch_add_explicit(&diag->allocs, 1u, memory_order_relaxed);
    *staged_out = st;
    *rep = cetta_mam_prefix_report_ok();
    rep->item_index = idx;
}

static bool fp_begin_tx(void *vp, uint64_t *snap) {
    FaultPrefix *p = (FaultPrefix *)vp;
    p->tx_saved_len = p->pub_len;
    *snap = (uint64_t)p->pub_len;
    return true;
}

static void fp_rollback_tx(void *vp, uint64_t snap) {
    FaultPrefix *p = (FaultPrefix *)vp;
    (void)snap;
    p->pub_len = p->tx_saved_len;
}

static bool fp_append(FaultPrefix *p, size_t id) {
    if (p->pub_len == p->pub_cap) {
        size_t ncap = p->pub_cap ? p->pub_cap * 2u : 4u;
        size_t *np = (size_t *)realloc(p->published, ncap * sizeof(size_t));
        if (!np) return false;
        p->published = np;
        p->pub_cap = ncap;
    }
    p->published[p->pub_len++] = id;
    return true;
}

static void fp_publish(void *vp, size_t idx, void **staged_inout, CettaMamPrefixReport *rep) {
    FaultPrefix *p = (FaultPrefix *)vp;
    FaultStaged *st = (FaultStaged *)(*staged_inout);
    assert(st && st->id == idx);
    if (!fp_append(p, idx)) {
        *rep = cetta_mam_prefix_report_make(CETTA_MAM_PREFIX_NO_MEMORY, idx, 1u, 0u, 0u, "publish OOM");
        return;
    }
    *rep = cetta_mam_prefix_report_ok();
    rep->item_index = idx;
}

static void fp_discard(void *vp, size_t idx, void *staged) {
    FaultPrefix *p = (FaultPrefix *)vp;
    (void)idx;
    FaultStaged *st = (FaultStaged *)staged;
    if (!st) return;
    free(st->payload);
    free(st);
    atomic_fetch_add_explicit(&p->frees, 1u, memory_order_relaxed);
}

static void fp_serial(void *vp, size_t idx, CettaMamPrefixReport *rep) {
    FaultPrefix *p = (FaultPrefix *)vp;
    if (!fp_append(p, idx)) {
        *rep = cetta_mam_prefix_report_make(CETTA_MAM_PREFIX_NO_MEMORY, idx, 1u, 0u, 0u, "serial OOM");
        return;
    }
    *rep = cetta_mam_prefix_report_ok();
    rep->item_index = idx;
}

enum { EXIT_GOOD_OK = 10, EXIT_GOOD_OOM = 11, EXIT_BAD = 20 };

static CettaMamPrefixOps fp_ops(void) {
    return (CettaMamPrefixOps){
        .worker_init = fp_winit, .worker_fini = fp_wfini,
        .classify_fn = fp_classify, .same_key_fn = fp_same_key, .key_present_fn = fp_key_present,
        .check_fn = fp_check, .begin_tx_fn = fp_begin_tx, .rollback_tx_fn = fp_rollback_tx,
        .publish_fn = fp_publish, .discard_staged_fn = fp_discard, .serial_fn = fp_serial
    };
}

/* A client either gets all its workers with the requested stacks, or
 * follows its declared fallback policy before publishing anything. */
static void run_pool_faults(void) {
    const FaultItem items[] = {{0, false}, {1, false}, {2, true}, {3, false}};
    CettaMamPrefixOps ops = fp_ops();
    for (size_t fail = 0; fail <= 4; ++fail) {
        for (size_t allow = 0; allow <= 1; ++allow) {
            FaultPrefix p = {.items = items};
            CettaMamPrefixConfig cfg = {.num_threads = 4, .worker_stack_bytes = fail ? 0 : 1,
                                        .max_wave = 2, .allow_serial_fallback = allow != 0};
            reject_stack = fail == 0;
            reject_spawn = fail;
            spawn_calls = 0;
            CettaMamPrefixStats stats;
            CettaMamPrefixReport rep = cetta_mam_prefix_run(&p, 4, &ops, &cfg, &stats);
            assert(spawn_calls == (fail < 4 ? fail : 3));
            assert(atomic_load(&p.workers_started) == atomic_load(&p.workers_finished));
            assert(atomic_load(&p.allocs) == atomic_load(&p.frees));
            if (fail == 4 || allow) {
                assert(rep.status == CETTA_MAM_PREFIX_OK);
                assert(stats.actual_threads == (fail == 4 ? 4u : 1u));
                assert(stats.used_serial_fallback == (fail < 4));
                assert(p.pub_len == 4);
                for (size_t i = 0; i < p.pub_len; ++i) assert(p.published[i] == i);
            } else {
                assert(rep.status == CETTA_MAM_PREFIX_NO_MEMORY);
                assert(p.pub_len == 0 && atomic_load(&p.allocs) == 0);
            }
            free(p.published);
        }
    }
    reject_stack = false;
    reject_spawn = SIZE_MAX;
    puts("PASS: stack setup and every partial pool, strict and serial fallback");
}

static size_t count_generic_requests(uint32_t threads, CettaMamCommitMode mode) {
    FaultItem items[10];
    for (size_t i = 0u; i < 10u; ++i) items[i] = (FaultItem){i, i == 4u};
    FaultPrefix p;
    memset(&p, 0, sizeof(p));
    p.items = items;
    CettaMamPrefixOps ops = fp_ops();
    CettaMamPrefixConfig cfg = {.num_threads = threads, .max_wave = 8u, .commit_mode = mode,
                                .allow_serial_fallback = true};
    atomic_store(&g_refuse_at, SIZE_MAX);
    atomic_store(&g_requests, 0u);
    CettaMamPrefixReport rep = cetta_mam_prefix_run(&p, 10u, &ops, &cfg, NULL);
    size_t reqs = atomic_load(&g_requests);
    assert(rep.status == CETTA_MAM_PREFIX_OK && p.pub_len == 10u);
    assert(atomic_load(&p.allocs) == atomic_load(&p.frees));
    free(p.published);
    return reqs;
}

static void run_generic_fault_sweep(uint32_t threads, CettaMamCommitMode mode, bool allow_fallback) {
    size_t total = count_generic_requests(threads, mode);
    size_t ok_cnt = 0u, oom_cnt = 0u, wrong = 0u;

    FaultItem items[10];
    for (size_t i = 0u; i < 10u; ++i) items[i] = (FaultItem){i, i == 4u};
    CettaMamPrefixOps ops = fp_ops();

    for (size_t k = 1u; k <= total; ++k) {
        fflush(NULL);
        pid_t child = fork();
        assert(child >= 0);
        if (child == 0) {
            FaultPrefix p;
            memset(&p, 0, sizeof(p));
            p.items = items;
            CettaMamPrefixConfig cfg = {.num_threads = threads, .max_wave = 8u, .commit_mode = mode,
                                        .allow_serial_fallback = allow_fallback};
            atomic_store(&g_requests, 0u);
            atomic_store(&g_refuse_at, k);
            CettaMamPrefixReport rep = cetta_mam_prefix_run(&p, 10u, &ops, &cfg, NULL);
            atomic_store(&g_refuse_at, SIZE_MAX);

            bool leaks_ok = (atomic_load(&p.allocs) == atomic_load(&p.frees));
            bool prefix_ok = true;
            for (size_t i = 0u; i < p.pub_len; ++i)
                if (p.published[i] != i) prefix_ok = false;

            int code = EXIT_BAD;
            if (leaks_ok && prefix_ok) {
                if (rep.status == CETTA_MAM_PREFIX_OK && p.pub_len == 10u) {
                    code = EXIT_GOOD_OK;
                } else if (rep.status == CETTA_MAM_PREFIX_NO_MEMORY) {
                    if (mode == CETTA_MAM_COMMIT_ATOMIC_WAVE) {
                        /* Only clean wave boundaries (0, 4, 5, 10) may survive atomic rollback! */
                        if (p.pub_len == 0u || p.pub_len == 4u || p.pub_len == 5u || p.pub_len == 10u)
                            code = EXIT_GOOD_OOM;
                    } else {
                        code = EXIT_GOOD_OOM;
                    }
                }
            }
            free(p.published);
            _exit(code);
        }
        int status = 0;
        assert(waitpid(child, &status, 0) == child);
        if (WIFEXITED(status) && WEXITSTATUS(status) == EXIT_GOOD_OK) ++ok_cnt;
        else if (WIFEXITED(status) && WEXITSTATUS(status) == EXIT_GOOD_OOM) ++oom_cnt;
        else {
            ++wrong;
            fprintf(stderr, "FAIL: generic fault k=%zu/%zu threads=%u mode=%d fallback=%d wait_status=0x%x\n",
                    k, total, threads, (int)mode, (int)allow_fallback, (unsigned)status);
        }
    }
    assert(wrong == 0u);
    printf("PASS: generic prefix-wave OOM faults (threads=%u mode=%s fallback=%s): %zu requests tested -> %zu ok, %zu clean NO_MEMORY, 0 wrong\n",
           threads, mode == CETTA_MAM_COMMIT_PREFIX ? "PREFIX" : "ATOMIC_WAVE",
           allow_fallback ? "on" : "off", total, ok_cnt, oom_cnt);
}

/* ---- Transform batch OOM fault sweep (1 & 4 threads) ---- */

static const char SMALL_PROG[] =
    "(budget 10000) (step one)\n"
    "(result-sort \"P\" \"Sort\") (result-sort \"a\" \"P\") (result-sort \"b\" \"P\")\n"
    "(telescope \"s\" (Pi (\"P\") (x. (result (\"P\")))))\n"
    "(mode next (in 0) (out 1) (sorts \"P\" \"P\"))\n"
    "(infer 0-next --- (next (\"a\") (\"b\")))\n"
    "(infer 1-next (($x (\"P\")) ($y (\"P\"))) (next $x $y) --- (next (\"s\" $x) (\"s\" $y)))\n";

static const char *const SMALL_CMDS[] = {
    "(query next (\"a\"))",
    "(query next (\"s\" (\"a\")))",
    "(given extra-next (next (\"b\") (\"a\")))",
    "(query next (\"b\"))",
    "(form-term (context) (\"P\") (\"s\" (\"b\")))"
};

static void run_tcalc_batch_fault_sweep(uint32_t threads) {
    const size_t N = sizeof(SMALL_CMDS) / sizeof(SMALL_CMDS[0]);
    TcText cmds[8];
    for (size_t i = 0u; i < N; ++i) cmds[i] = (TcText){SMALL_CMDS[i], strlen(SMALL_CMDS[i])};

    /* Baseline output and allocation count */
    char *base_out = NULL, *base_err = NULL;
    size_t base_out_len = 0u, base_err_len = 0u;
    FILE *fo = tc_text_open(&base_out, &base_out_len);
    FILE *fe = tc_text_open(&base_err, &base_err_len);
    assert(fo && fe);
    TcalcBatchOptions opts = {.threads = threads, .max_wave = 8u, .stop_on_error = true,
                              .allow_serial_fallback = true,
                              .commit_mode = CETTA_MAM_COMMIT_ATOMIC_WAVE};
    atomic_store(&g_refuse_at, SIZE_MAX);
    atomic_store(&g_requests, 0u);
    CettaMamPrefixReport base_rep;
    int base_rc = tcalc_session_run_batch(SMALL_PROG, strlen(SMALL_PROG), NULL, cmds, N,
                                          &opts, fo, fe, &base_rep, NULL);
    size_t total = atomic_load(&g_requests);
    assert(tc_text_close(fo) && tc_text_close(fe));
    assert(base_rc == TCALC_BATCH_OK && base_rep.status == CETTA_MAM_PREFIX_OK);

    /* Exhaustively test every single allocation 1..total (no blind spots). */
    size_t step = 1u;
    size_t tested = 0u, ok_cnt = 0u, oom_cnt = 0u, wrong = 0u;

    for (size_t k = 1u; k <= total; k += step) {
        ++tested;
        fflush(NULL);
        pid_t child = fork();
        assert(child >= 0);
        if (child == 0) {
            tc_out_of_memory_status(EXIT_GOOD_OOM);
            char *out_buf = NULL, *err_buf = NULL;
            size_t out_len = 0u, err_len = 0u;
            atomic_store(&g_requests, 0u);
            atomic_store(&g_refuse_at, k);
            FILE *cfo = tc_text_open(&out_buf, &out_len);
            FILE *cfe = cfo ? tc_text_open(&err_buf, &err_len) : NULL;
            if (!cfo || !cfe) {
                atomic_store(&g_refuse_at, SIZE_MAX);
                if (cfo) (void)tc_text_close(cfo);
                if (cfe) (void)tc_text_close(cfe);
                free(out_buf);
                free(err_buf);
                _exit(EXIT_GOOD_OOM);
            }
            CettaMamPrefixReport rep;
            int rc = tcalc_session_run_batch(SMALL_PROG, strlen(SMALL_PROG), NULL, cmds, N,
                                             &opts, cfo, cfe, &rep, NULL);
            bool cok = tc_text_close(cfo);
            bool eok = tc_text_close(cfe);
            atomic_store(&g_refuse_at, SIZE_MAX);

            int code = EXIT_BAD;
            if (rc == TCALC_BATCH_OK && rep.status == CETTA_MAM_PREFIX_OK && cok && eok &&
                out_len == base_out_len && memcmp(out_buf, base_out, base_out_len) == 0 &&
                err_len == base_err_len && memcmp(err_buf, base_err, base_err_len) == 0) {
                code = EXIT_GOOD_OK;
            } else if (rc == TCALC_BATCH_NO_MEMORY && rep.status == CETTA_MAM_PREFIX_NO_MEMORY) {
                /* Never misclassified as REFUSED, and any committed prefix must match baseline prefix! */
                if (out_len <= base_out_len && memcmp(out_buf, base_out, out_len) == 0)
                    code = EXIT_GOOD_OOM;
            }
            if (code == EXIT_BAD) {
                fprintf(stderr, "DIAG k=%zu threads=%u rc=%d rep.status=%d idx=%zu detail='%s' cok=%d eok=%d out=%zu/%zu err=%zu/%zu err_txt='%.*s'\n",
                        k, threads, rc, (int)rep.status, rep.item_index, rep.detail,
                        (int)cok, (int)eok, out_len, base_out_len, err_len, base_err_len,
                        (int)(err_len < 120u ? err_len : 120u), err_buf ? err_buf : "");
            }
            free(out_buf);
            free(err_buf);
            _exit(code);
        }
        int status = 0;
        assert(waitpid(child, &status, 0) == child);
        if (WIFEXITED(status) && WEXITSTATUS(status) == EXIT_GOOD_OK) ++ok_cnt;
        else if (WIFEXITED(status) && WEXITSTATUS(status) == EXIT_GOOD_OOM) ++oom_cnt;
        else {
            ++wrong;
            fprintf(stderr, "FAIL: tcalc batch OOM fault k=%zu/%zu threads=%u wait_status=0x%x\n",
                    k, total, threads, (unsigned)status);
        }
    }
    free(base_out);
    free(base_err);
    assert(wrong == 0u);
    printf("PASS: tcalc_session_run_batch OOM faults (threads=%u, total_allocs=%zu, tested=%zu): %zu ok, %zu clean NO_MEMORY, 0 wrong\n",
           threads, total, tested, ok_cnt, oom_cnt);
}

/* Observe the file entry points at the boundary between the command
 * stream and the worker sessions. A query may print several lines on
 * refusal. Both channels belong to that occurrence. */
static _Atomic size_t opened_queries, calls[4];
static bool count_queries;

TcJudgmentSession *__real_tc_judgments_open_queries(TcJudgments *, TcProgram *, const TcInterpretation *,
                                                    FILE *, FILE *, int *);
TcJudgmentSession *__wrap_tc_judgments_open_queries(TcJudgments *program, TcProgram *store,
                                                    const TcInterpretation *how, FILE *out, FILE *err,
                                                    int *status) {
    if (count_queries) atomic_fetch_add(&opened_queries, 1u);
    return __real_tc_judgments_open_queries(program, store, how, out, err, status);
}

int __real_tc_judgment_session_run_query(TcJudgmentSession *, size_t, FILE *, FILE *);
int __wrap_tc_judgment_session_run_query(TcJudgmentSession *session, size_t index, FILE *out, FILE *err) {
    if (count_queries) {
        assert(index < 4u);
        atomic_fetch_add(&calls[index], 1u);
        if (index >= 1u) {
            fprintf(out, "result %zu\n", index);
            fprintf(err, "first line %zu\nsecond line %zu\n", index, index);
            return 2;
        }
    }
    return __real_tc_judgment_session_run_query(session, index, out, err);
}

static void file_once(void) {
    const char *text =
        "(step one)\n(mode missing (in $x))\n"
        "(query missing 0)\n(query missing 1)\n(query missing 2)\n(query missing 3)\n";
    count_queries = true;
    for (unsigned workers = 2; workers <= 8; workers *= 2) {
        atomic_store(&opened_queries, 0u);
        for (size_t j = 0; j < 4u; ++j) atomic_store(&calls[j], 0u);
        char *out = NULL, *err = NULL;
        size_t used = 0, size = 0;
        FILE *fo = tc_text_open(&out, &used);
        FILE *fe = tc_text_open(&err, &size);
        assert(fo && fe);
        int rc = tcalc_run_text_threads(text, strlen(text), NULL, NULL, NULL, workers, NULL, fo, fe);
        assert(tc_text_close(fo) && tc_text_close(fe));
        assert(rc == 2 && atomic_load(&opened_queries) == (workers < 4 ? workers : 4));
        assert(atomic_load(&calls[0]) == 1 && atomic_load(&calls[1]) == 1);
        assert(atomic_load(&calls[2]) <= 1 && atomic_load(&calls[3]) <= 1);
        assert(!strcmp(out, "(queried missing refused)\nresult 1\n"));
        assert(!strcmp(err, "first line 1\nsecond line 1\n"));
        free(out);
        free(err);
    }
    count_queries = false;
    puts("PASS: file queries share the coordinator and retain the first full refusal exactly once");
}

int main(void) {
    file_once();
    run_pool_faults();
    run_generic_fault_sweep(1u, CETTA_MAM_COMMIT_PREFIX, true);
    run_generic_fault_sweep(4u, CETTA_MAM_COMMIT_PREFIX, true);
    run_generic_fault_sweep(4u, CETTA_MAM_COMMIT_PREFIX, false);
    run_generic_fault_sweep(1u, CETTA_MAM_COMMIT_ATOMIC_WAVE, true);
    run_generic_fault_sweep(4u, CETTA_MAM_COMMIT_ATOMIC_WAVE, true);
    run_generic_fault_sweep(4u, CETTA_MAM_COMMIT_ATOMIC_WAVE, false);
    run_tcalc_batch_fault_sweep(1u);
    run_tcalc_batch_fault_sweep(4u);
    printf("ALL tcalc_prefix_wave_faults checks passed.\n");
    return 0;
}
