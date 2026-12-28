/* tcalc_parallel.c - Transform client for the shared MAM parallel-prefix wave engine. */
#ifndef _POSIX_C_SOURCE
#define _POSIX_C_SOURCE 200809L
#endif

#include "tcalc_parallel.h"
#include "tcalc_memory.h"

#include <ctype.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
    char  *data;
    size_t len;
    size_t cap;
} TcalcByteBuf;

static bool tcalc_buf_append(TcalcByteBuf *b, const char *src, size_t n) {
    if (!n) return true;
    if (n > SIZE_MAX - b->len) return false;
    size_t need = b->len + n;
    if (need > b->cap) {
        size_t ncap = b->cap ? b->cap : 256u;
        while (ncap < need) {
            if (ncap > SIZE_MAX / 2u) { ncap = need; break; }
            ncap *= 2u;
        }
        char *p = (char *)realloc(b->data, ncap);
        if (!p) return false;
        b->data = p;
        b->cap = ncap;
    }
    memcpy(b->data + b->len, src, n);
    b->len = need;
    return true;
}

static void tcalc_buf_free(TcalcByteBuf *b) {
    free(b->data);
    b->data = NULL;
    b->len = b->cap = 0u;
}

static bool tcalc_head_token(TcText command, const char **out_start, size_t *out_len) {
    const char *s = command.bytes;
    size_t n = command.length;
    size_t i = 0u;
    if (!s || !n) return false;

    for (;;) {
        while (i < n && isspace((unsigned char)s[i])) ++i;
        if (i < n && s[i] == ';') {
            while (i < n && s[i] != '\n') ++i;
            continue;
        }
        break;
    }
    if (i >= n || s[i] != '(') return false;
    ++i;
    for (;;) {
        while (i < n && isspace((unsigned char)s[i])) ++i;
        if (i < n && s[i] == ';') {
            while (i < n && s[i] != '\n') ++i;
            continue;
        }
        break;
    }
    size_t start = i;
    while (i < n && !isspace((unsigned char)s[i]) &&
           s[i] != '(' && s[i] != ')' && s[i] != '"' && s[i] != ';') {
        ++i;
    }
    if (i == start) return false;
    *out_start = s + start;
    *out_len = i - start;
    return true;
}

static bool tcalc_tok_eq(const char *s, size_t len, const char *lit) {
    size_t n = strlen(lit);
    return len == n && memcmp(s, lit, n) == 0;
}

bool tcalc_command_is_readonly(TcText command) {
    const char *tok = NULL;
    size_t len = 0u;
    if (!tcalc_head_token(command, &tok, &len)) return false;
    static const char *const READONLY[] = {
        "proof", "line", "query", "derive",
        "form-judgment", "derive-sequent", "form-sequent",
        "form-term", "read-judgment", "read-sequent"
    };
    for (size_t i = 0u; i < sizeof(READONLY) / sizeof(READONLY[0]); ++i) {
        if (tcalc_tok_eq(tok, len, READONLY[i])) return true;
    }
    return false;
}

uint32_t tcalc_parallel_default_threads(void) {
    const char *env = getenv("CETTA_TCALC_THREADS");
    if (!env || !*env) return 1u;
    char *end = NULL;
    unsigned long v = strtoul(env, &end, 10);
    if (!end || *end != '\0' || v < 1ul) return 1u;
    if (v > 64ul) v = 64ul;
    return (uint32_t)v;
}

typedef struct {
    char  *out_text;
    size_t out_len;
    char  *err_text;
    size_t err_len;
    int    cmd_status;
} TcalcStagedResult;

typedef struct {
    TcalcSession *session;
    FILE         *sink;
    size_t        synced_barriers;
    bool          owns_session;
    bool          broken;
} TcalcBatchWorker;

typedef struct {
    const char         *program;
    size_t              program_len;
    const char         *profile;
    const TcText       *commands;
    size_t              ncommands;
    bool                stop_on_error;
    bool                atomic_wave;
    FILE               *out;
    FILE               *err;

    TcalcSession       *master;
    CettaMamPrefixEpoch epoch;
    TcText             *barriers;
    size_t              barrier_count;
    size_t              barrier_cap;

    bool                in_wave_tx;
    TcalcByteBuf        wave_out;
    TcalcByteBuf        wave_err;
    int                 worst_status;
    int                 tx_saved_worst;
    size_t              first_refusal_index;
    size_t              tx_saved_refusal_index;
} TcalcBatchPrefix;

static void tcalc_extract_first_line(const char *text, size_t len, char *dst, size_t cap) {
    if (!cap) return;
    if (!text || !len) { dst[0] = '\0'; return; }
    size_t n = 0u;
    while (n < len && n + 1u < cap && text[n] != '\n' && text[n] != '\r') {
        dst[n] = text[n];
        ++n;
    }
    dst[n] = '\0';
}

static bool tcalc_batch_worker_init(uint32_t worker_id, void *shared_ctx, void **out_worker_ctx) {
    TcalcBatchPrefix *p = (TcalcBatchPrefix *)shared_ctx;
    TcalcBatchWorker *w = (TcalcBatchWorker *)calloc(1u, sizeof(*w));
    if (!w) return false;
    if (worker_id == 0u) {
        /* Worker 0 runs on the coordinator thread, never concurrently with
         * barriers or publish_fn, so it reuses master without duplicating
         * session open or barrier replay. */
        w->session = p->master;
        w->owns_session = false;
        *out_worker_ctx = w;
        return true;
    }
    w->sink = fopen("/dev/null", "wb");
    if (!w->sink) { free(w); return false; }
    int open_status = 0;
    uint64_t mem_ep = tc_memory_short_epoch();
    w->session = tcalc_session_open(p->program, p->program_len, p->profile,
                                    w->sink, w->sink, &open_status);
    if (!w->session || open_status == 1 || tc_memory_short() ||
        tc_memory_short_epoch() != mem_ep) {
        if (w->session) tcalc_session_close(w->session);
        fclose(w->sink);
        free(w);
        return false;
    }
    w->owns_session = true;
    *out_worker_ctx = w;
    return true;
}

static void tcalc_batch_worker_fini(uint32_t worker_id, void *shared_ctx, void *worker_ctx) {
    (void)worker_id;
    (void)shared_ctx;
    TcalcBatchWorker *w = (TcalcBatchWorker *)worker_ctx;
    if (!w) return;
    if (w->owns_session && w->session) tcalc_session_close(w->session);
    if (w->sink) fclose(w->sink);
    free(w);
}

static CettaMamPrefixStatus tcalc_batch_worker_sync(TcalcBatchWorker *w, const TcalcBatchPrefix *p) {
    if (w->broken || !w->session) return CETTA_MAM_PREFIX_FAULT;
    if (!w->owns_session) {
        w->synced_barriers = p->barrier_count;
        return CETTA_MAM_PREFIX_OK;
    }
    while (w->synced_barriers < p->barrier_count) {
        TcText b = p->barriers[w->synced_barriers];
        uint64_t mem_ep = tc_memory_short_epoch();
        int st = tcalc_session_command(w->session, b.bytes, b.length, w->sink, w->sink);
        if (st == 1 || tc_memory_short() || tc_memory_short_epoch() != mem_ep) {
            w->broken = true;
            return CETTA_MAM_PREFIX_NO_MEMORY;
        }
        if (st != 0) {
            w->broken = true;
            return CETTA_MAM_PREFIX_FAULT;
        }
        ++w->synced_barriers;
    }
    return CETTA_MAM_PREFIX_OK;
}

static CettaMamPrefixEpoch tcalc_batch_epoch(const void *vprefix) {
    const TcalcBatchPrefix *p = (const TcalcBatchPrefix *)vprefix;
    return p->epoch;
}

static bool tcalc_batch_classify(const void *vprefix, size_t item_idx,
                                 CettaMamItemDesc *out_desc, CettaMamPrefixReport *out_err) {
    (void)out_err;
    const TcalcBatchPrefix *p = (const TcalcBatchPrefix *)vprefix;
    memset(out_desc, 0, sizeof(*out_desc));
    out_desc->kind = tcalc_command_is_readonly(p->commands[item_idx])
        ? CETTA_MAM_ITEM_INDEPENDENT
        : CETTA_MAM_ITEM_BARRIER;
    return true;
}

static void tcalc_batch_check(void *worker_ctx, const void *ro_prefix, size_t item_idx,
                              CettaMamPrefixEpoch snapshot_epoch,
                              const CettaMamPrefixCancel *cancel,
                              CettaMamPrefixFootprint *footprint,
                              void **staged_out, CettaMamPrefixReport *report_out) {
    (void)snapshot_epoch;
    (void)footprint;
    TcalcBatchWorker *w = (TcalcBatchWorker *)worker_ctx;
    const TcalcBatchPrefix *p = (const TcalcBatchPrefix *)ro_prefix;

    if (cetta_mam_prefix_cancelled(cancel)) {
        *report_out = cetta_mam_prefix_report_make(CETTA_MAM_PREFIX_INTERRUPTED, item_idx,
                                                   0u, 0u, (uint64_t)item_idx + 1u,
                                                   "cancelled before command");
        return;
    }
    CettaMamPrefixStatus sync_st = tcalc_batch_worker_sync(w, p);
    if (sync_st != CETTA_MAM_PREFIX_OK) {
        *report_out = cetta_mam_prefix_report_make(
            sync_st, item_idx, sync_st == CETTA_MAM_PREFIX_NO_MEMORY ? 1u : 2u,
            0u, (uint64_t)item_idx + 1u,
            sync_st == CETTA_MAM_PREFIX_NO_MEMORY
                ? "worker barrier sync out of memory"
                : "worker barrier replay diverged from master");
        return;
    }

    TcalcStagedResult *res = (TcalcStagedResult *)calloc(1u, sizeof(*res));
    if (!res) {
        *report_out = cetta_mam_prefix_report_make(CETTA_MAM_PREFIX_NO_MEMORY, item_idx,
                                                   1u, 0u, (uint64_t)item_idx + 1u,
                                                   "staged result allocation");
        return;
    }

    FILE *out_f = tc_text_open(&res->out_text, &res->out_len);
    FILE *err_f = out_f ? tc_text_open(&res->err_text, &res->err_len) : NULL;
    if (!out_f || !err_f) {
        if (out_f) (void)tc_text_close(out_f);
        if (err_f) (void)tc_text_close(err_f);
        free(res->out_text);
        free(res->err_text);
        free(res);
        *report_out = cetta_mam_prefix_report_make(CETTA_MAM_PREFIX_NO_MEMORY, item_idx,
                                                   1u, 0u, (uint64_t)item_idx + 1u,
                                                   "worker stream allocation");
        return;
    }

    TcText cmd = p->commands[item_idx];
    uint64_t mem_ep = tc_memory_short_epoch();
    int st = tcalc_session_command(w->session, cmd.bytes, cmd.length, out_f, err_f);
    bool out_ok = tc_text_close(out_f);
    bool err_ok = tc_text_close(err_f);

    if (st == 1 || !out_ok || !err_ok || tc_memory_short() ||
        tc_memory_short_epoch() != mem_ep) {
        free(res->out_text);
        free(res->err_text);
        free(res);
        *report_out = cetta_mam_prefix_report_make(CETTA_MAM_PREFIX_NO_MEMORY, item_idx,
                                                   1u, 0u, (uint64_t)item_idx + 1u,
                                                   "out of memory");
        return;
    }

    res->cmd_status = st;
    if (st != 0 && p->stop_on_error) {
        char msg[128];
        tcalc_extract_first_line(res->err_text, res->err_len, msg, sizeof(msg));
        free(res->out_text);
        free(res->err_text);
        free(res);
        *report_out = cetta_mam_prefix_report_make(CETTA_MAM_PREFIX_REFUSED, item_idx,
                                                   (uint32_t)st, 0u, (uint64_t)item_idx + 1u,
                                                   msg[0] ? msg : "command refused");
        return;
    }

    *staged_out = res;
    *report_out = cetta_mam_prefix_report_ok();
    report_out->item_index = item_idx;
}

static bool tcalc_batch_begin_tx(void *vprefix, uint64_t *out_snapshot) {
    TcalcBatchPrefix *p = (TcalcBatchPrefix *)vprefix;
    if (!p->atomic_wave) {
        *out_snapshot = 0u;
        return true;
    }
    p->in_wave_tx = true;
    p->wave_out.len = 0u;
    p->wave_err.len = 0u;
    p->tx_saved_worst = p->worst_status;
    p->tx_saved_refusal_index = p->first_refusal_index;
    *out_snapshot = 1u;
    return true;
}

static bool tcalc_write_all(FILE *stream, const char *data, size_t len) {
    if (!stream || !len) return true;
    return fwrite(data, 1u, len, stream) == len && !ferror(stream);
}

static bool tcalc_batch_commit_tx(void *vprefix, uint64_t snapshot,
                                  CettaMamPrefixReport *report_out) {
    TcalcBatchPrefix *p = (TcalcBatchPrefix *)vprefix;
    if (!snapshot || !p->in_wave_tx) return true;
    p->in_wave_tx = false;
    bool ok = tcalc_write_all(p->out, p->wave_out.data, p->wave_out.len) &&
              tcalc_write_all(p->err, p->wave_err.data, p->wave_err.len);
    p->wave_out.len = 0u;
    p->wave_err.len = 0u;
    if (!ok) {
        *report_out = cetta_mam_prefix_report_make(CETTA_MAM_PREFIX_NO_MEMORY,
                                                   report_out ? report_out->item_index : SIZE_MAX,
                                                   1u, 0u, 0u, "output stream write failed");
        return false;
    }
    return true;
}

static void tcalc_batch_rollback_tx(void *vprefix, uint64_t snapshot) {
    TcalcBatchPrefix *p = (TcalcBatchPrefix *)vprefix;
    if (!snapshot || !p->in_wave_tx) return;
    p->in_wave_tx = false;
    p->wave_out.len = 0u;
    p->wave_err.len = 0u;
    p->worst_status = p->tx_saved_worst;
    p->first_refusal_index = p->tx_saved_refusal_index;
}

static void tcalc_batch_publish(void *vprefix, size_t item_idx, void **staged_inout,
                                CettaMamPrefixReport *report_out) {
    TcalcBatchPrefix *p = (TcalcBatchPrefix *)vprefix;
    TcalcStagedResult *res = (TcalcStagedResult *)(*staged_inout);
    if (!res) {
        *report_out = cetta_mam_prefix_report_make(CETTA_MAM_PREFIX_FAULT, item_idx,
                                                   0u, 0u, (uint64_t)item_idx + 1u,
                                                   "missing staged result");
        return;
    }

    bool ok = true;
    if (p->in_wave_tx) {
        ok = tcalc_buf_append(&p->wave_out, res->out_text, res->out_len) &&
             tcalc_buf_append(&p->wave_err, res->err_text, res->err_len);
    } else {
        ok = tcalc_write_all(p->out, res->out_text, res->out_len) &&
             tcalc_write_all(p->err, res->err_text, res->err_len);
    }

    if (!ok) {
        *report_out = cetta_mam_prefix_report_make(CETTA_MAM_PREFIX_NO_MEMORY, item_idx,
                                                   1u, 0u, (uint64_t)item_idx + 1u,
                                                   "publish stream write failed");
        return;
    }

    if (res->cmd_status > p->worst_status) {
        p->worst_status = res->cmd_status;
        if (p->first_refusal_index == SIZE_MAX) p->first_refusal_index = item_idx;
    }
    ++p->epoch.content;
    *report_out = cetta_mam_prefix_report_ok();
    report_out->item_index = item_idx;
}

static void tcalc_batch_discard(void *vprefix, size_t item_idx, void *staged) {
    (void)vprefix;
    (void)item_idx;
    TcalcStagedResult *res = (TcalcStagedResult *)staged;
    if (!res) return;
    free(res->out_text);
    free(res->err_text);
    free(res);
}

static bool tcalc_batch_record_barrier(TcalcBatchPrefix *p, TcText cmd) {
    if (p->barrier_count == p->barrier_cap) {
        size_t ncap = p->barrier_cap ? (p->barrier_cap <= SIZE_MAX / 2u ? p->barrier_cap * 2u : 0u) : 16u;
        if (!ncap || ncap > SIZE_MAX / sizeof(TcText)) return false;
        TcText *nb = (TcText *)realloc(p->barriers, ncap * sizeof(TcText));
        if (!nb) return false;
        p->barriers = nb;
        p->barrier_cap = ncap;
    }
    p->barriers[p->barrier_count++] = cmd;
    return true;
}

static void tcalc_batch_bump_barrier_epoch(TcalcBatchPrefix *p, TcText cmd) {
    ++p->epoch.content;
    const char *tok = NULL;
    size_t len = 0u;
    if (!tcalc_head_token(cmd, &tok, &len)) return;
    if (tcalc_tok_eq(tok, len, "extend") || tcalc_tok_eq(tok, len, "fire") ||
        tcalc_tok_eq(tok, len, "ask-command")) {
        ++p->epoch.equations;
    } else if (tcalc_tok_eq(tok, len, "given") || tcalc_tok_eq(tok, len, "lemma")) {
        ++p->epoch.permissions;
    }
}

static void tcalc_batch_serial(void *vprefix, size_t item_idx, CettaMamPrefixReport *report_out) {
    TcalcBatchPrefix *p = (TcalcBatchPrefix *)vprefix;
    TcText cmd = p->commands[item_idx];
    bool is_ro = tcalc_command_is_readonly(cmd);

    char *out_text = NULL;
    size_t out_len = 0u;
    char *err_text = NULL;
    size_t err_len = 0u;
    FILE *out_f = tc_text_open(&out_text, &out_len);
    FILE *err_f = out_f ? tc_text_open(&err_text, &err_len) : NULL;
    if (!out_f || !err_f) {
        if (out_f) (void)tc_text_close(out_f);
        if (err_f) (void)tc_text_close(err_f);
        free(out_text);
        free(err_text);
        *report_out = cetta_mam_prefix_report_make(CETTA_MAM_PREFIX_NO_MEMORY, item_idx,
                                                   1u, 0u, (uint64_t)item_idx + 1u,
                                                   "serial stream allocation");
        return;
    }

    uint64_t mem_ep = tc_memory_short_epoch();
    int st = tcalc_session_command(p->master, cmd.bytes, cmd.length, out_f, err_f);
    bool out_ok = tc_text_close(out_f);
    bool err_ok = tc_text_close(err_f);

    if (st == 1 || !out_ok || !err_ok || tc_memory_short() ||
        tc_memory_short_epoch() != mem_ep) {
        free(out_text);
        free(err_text);
        *report_out = cetta_mam_prefix_report_make(CETTA_MAM_PREFIX_NO_MEMORY, item_idx,
                                                   1u, 0u, (uint64_t)item_idx + 1u,
                                                   "out of memory");
        return;
    }

    if (st != 0 && p->stop_on_error) {
        char msg[128];
        tcalc_extract_first_line(err_text, err_len, msg, sizeof(msg));
        free(out_text);
        free(err_text);
        *report_out = cetta_mam_prefix_report_make(CETTA_MAM_PREFIX_REFUSED, item_idx,
                                                   (uint32_t)st, 0u, (uint64_t)item_idx + 1u,
                                                   msg[0] ? msg : "command refused");
        return;
    }

    if (!is_ro && st == 0) {
        if (!tcalc_batch_record_barrier(p, cmd)) {
            free(out_text);
            free(err_text);
            *report_out = cetta_mam_prefix_report_make(CETTA_MAM_PREFIX_NO_MEMORY, item_idx,
                                                       1u, 0u, (uint64_t)item_idx + 1u,
                                                       "barrier log allocation");
            return;
        }
        tcalc_batch_bump_barrier_epoch(p, cmd);
    } else {
        ++p->epoch.content;
    }

    bool write_ok = true;
    if (p->in_wave_tx) {
        write_ok = tcalc_buf_append(&p->wave_out, out_text, out_len) &&
                   tcalc_buf_append(&p->wave_err, err_text, err_len);
    } else {
        write_ok = tcalc_write_all(p->out, out_text, out_len) &&
                   tcalc_write_all(p->err, err_text, err_len);
    }
    free(out_text);
    free(err_text);

    if (!write_ok) {
        *report_out = cetta_mam_prefix_report_make(CETTA_MAM_PREFIX_NO_MEMORY, item_idx,
                                                   1u, 0u, (uint64_t)item_idx + 1u,
                                                   "serial stream write failed");
        return;
    }

    if (st > p->worst_status) {
        p->worst_status = st;
        if (p->first_refusal_index == SIZE_MAX) p->first_refusal_index = item_idx;
    }
    *report_out = cetta_mam_prefix_report_ok();
    report_out->item_index = item_idx;
}

int tcalc_session_run_batch(const char *program, size_t program_len, const char *profile,
                            const TcText *commands, size_t ncommands,
                            const TcalcBatchOptions *opts, FILE *out, FILE *err,
                            CettaMamPrefixReport *out_report, CettaMamPrefixStats *out_stats) {
    CettaMamPrefixReport rep = cetta_mam_prefix_report_ok();
    CettaMamPrefixStats stats;
    memset(&stats, 0, sizeof(stats));
    stats.actual_threads = 1u;

    if (!program && program_len > 0u) {
        rep = cetta_mam_prefix_report_make(CETTA_MAM_PREFIX_FAULT, SIZE_MAX, 0u, 0u, 0u,
                                           "null program text");
        if (out_report) *out_report = rep;
        if (out_stats) *out_stats = stats;
        return TCALC_BATCH_REFUSED;
    }

    int open_status = 0;
    uint64_t open_ep = tc_memory_short_epoch();
    TcalcSession *master = tcalc_session_open(program, program_len, profile, out, err, &open_status);
    if (!master || open_status == 1 || tc_memory_short() ||
        tc_memory_short_epoch() != open_ep) {
        if (master) tcalc_session_close(master);
        bool oom = (open_status == 1 || tc_memory_short() ||
                    tc_memory_short_epoch() != open_ep);
        rep = cetta_mam_prefix_report_make(oom ? CETTA_MAM_PREFIX_NO_MEMORY : CETTA_MAM_PREFIX_REFUSED,
                                           SIZE_MAX, (uint32_t)(oom ? 1 : open_status), 0u, 0u,
                                           oom ? "session open out of memory" : "session open refused");
        if (out_report) *out_report = rep;
        if (out_stats) *out_stats = stats;
        return oom ? TCALC_BATCH_NO_MEMORY : TCALC_BATCH_REFUSED;
    }

    if (ncommands == 0u) {
        tcalc_session_close(master);
        if (out_report) *out_report = rep;
        if (out_stats) *out_stats = stats;
        return TCALC_BATCH_OK;
    }

    TcalcBatchOptions o;
    if (opts) {
        o = *opts;
    } else {
        memset(&o, 0, sizeof(o));
        o.allow_serial_fallback = true;
    }
    uint32_t threads = o.threads ? o.threads : tcalc_parallel_default_threads();

    TcalcBatchPrefix prefix;
    memset(&prefix, 0, sizeof(prefix));
    prefix.program = program;
    prefix.program_len = program_len;
    prefix.profile = profile;
    prefix.commands = commands;
    prefix.ncommands = ncommands;
    prefix.stop_on_error = o.stop_on_error;
    prefix.atomic_wave = (o.commit_mode == CETTA_MAM_COMMIT_ATOMIC_WAVE);
    prefix.out = out;
    prefix.err = err;
    prefix.master = master;
    prefix.first_refusal_index = SIZE_MAX;
    prefix.tx_saved_refusal_index = SIZE_MAX;

    CettaMamPrefixConfig cfg;
    memset(&cfg, 0, sizeof(cfg));
    cfg.num_threads = threads;
    cfg.max_wave = o.max_wave ? o.max_wave : 64u;
    cfg.worker_stack_bytes = o.worker_stack_bytes;
    cfg.commit_mode = o.commit_mode;
    cfg.allow_serial_fallback = o.allow_serial_fallback;
    cfg.interrupt_fn = o.interrupt_fn;
    cfg.interrupt_ctx = o.interrupt_ctx;

    CettaMamPrefixOps ops;
    memset(&ops, 0, sizeof(ops));
    ops.worker_init = tcalc_batch_worker_init;
    ops.worker_fini = tcalc_batch_worker_fini;
    ops.epoch_fn = tcalc_batch_epoch;
    ops.classify_fn = tcalc_batch_classify;
    ops.check_fn = tcalc_batch_check;
    ops.begin_tx_fn = prefix.atomic_wave ? tcalc_batch_begin_tx : NULL;
    ops.commit_tx_fn = prefix.atomic_wave ? tcalc_batch_commit_tx : NULL;
    ops.rollback_tx_fn = prefix.atomic_wave ? tcalc_batch_rollback_tx : NULL;
    ops.publish_fn = tcalc_batch_publish;
    ops.discard_staged_fn = tcalc_batch_discard;
    ops.serial_fn = tcalc_batch_serial;

    rep = cetta_mam_prefix_run(&prefix, ncommands, &ops, &cfg, &stats);

    int worst = prefix.worst_status;
    tcalc_buf_free(&prefix.wave_out);
    tcalc_buf_free(&prefix.wave_err);
    free(prefix.barriers);
    tcalc_session_close(master);

    if (out_report) *out_report = rep;
    if (out_stats) *out_stats = stats;

    switch (rep.status) {
        case CETTA_MAM_PREFIX_OK:
            return worst ? worst : TCALC_BATCH_OK;
        case CETTA_MAM_PREFIX_NO_MEMORY:
            return TCALC_BATCH_NO_MEMORY;
        case CETTA_MAM_PREFIX_INTERRUPTED:
            return TCALC_BATCH_INTERRUPTED;
        case CETTA_MAM_PREFIX_REFUSED:
        case CETTA_MAM_PREFIX_FAULT:
        default:
            return TCALC_BATCH_REFUSED;
    }
}
