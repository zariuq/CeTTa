typedef enum {
    ORDER_WORK, ORDER_SATISFIED, ORDER_EXHAUSTED,
    ORDER_DEPTH_LIMIT, ORDER_UNAVAILABLE, ORDER_STALE, ORDER_INVALID
} OrderStatus;

static OrderStatus order_read_stop(TbCallRunStatus status) {
    switch (status) {
    case TB_CALL_RUN_PENDING: return ORDER_WORK;
    case TB_CALL_RUN_UNAVAILABLE:
    case TB_CALL_RUN_STORAGE: return ORDER_UNAVAILABLE;
    case TB_CALL_RUN_STALE: return ORDER_STALE;
    case TB_CALL_RUN_DONE:
    case TB_CALL_RUN_INVALID: return ORDER_INVALID;
    }
    return ORDER_INVALID;
}

#if PC_WORD_FRONTIER
#include "private_call_frontier.inc"
#endif

typedef struct {
    RetainedCalls calls;
    TbTerm sort, subject;
    uint64_t quota;
    uint32_t depth, sent;
    TbList published;
    OrderStatus status;
#if PC_WORD_FRONTIER
    WordFrontier frontier;
#endif
} RetainedOrder;

static inline void retained_order_init(RetainedOrder *run, Observation *owner,
                                       TbTerm sort, TbTerm subject, uint64_t quota) {
    *run = (RetainedOrder){.sort = sort, .subject = subject, .quota = quota,
        .status = quota ? ORDER_WORK : ORDER_SATISFIED};
    retained_calls_init(&run->calls, owner);
}

#if !PC_WORD_FRONTIER
static OrderStatus retained_order_tables(RetainedOrder *run) {
    RetainedCalls *calls = &run->calls;
    pc_Ctx *ctx = calls->owner->ctx;
    TbCallRun *table = &calls->table;
    while (run->depth <= TB_IMM_PAY) {
        if (!table->root) {
#if PC_EVALUATE_TAKES_DEPTH
            bool started = pc_start_ask_evaluate(ctx, table, TB_INT(0), TB_INT(run->depth), run->sort, run->subject);
#else
            bool started = pc_start_ask_evaluate(ctx, table, TB_INT(run->depth), run->sort, run->subject);
#endif
            if (!started) return order_read_stop(table->failure);
        }
        TbList wave;
        TbCallRunStatus status = retained_calls_take(calls, &wave);
        if (status != TB_CALL_RUN_DONE) return order_read_stop(status);
        bool more;
        WaveStatus ordered = order_wave(&ctx->S, &wave, run->depth, run->quota, &run->published, &more);
        if (ordered != WAVE_ORDERED) {
            tb_list_free(&wave);
            return ordered == WAVE_UNAVAILABLE ? ORDER_UNAVAILABLE : ORDER_INVALID;
        }
        tb_list_free(&run->published);
        run->published = wave;
        ++run->depth;
        if (!tb_call_run_current(table)) return order_read_stop(table->failure);
        if (wave.len == run->quota) return ORDER_SATISFIED;
        if (!more) return ORDER_EXHAUSTED;
    }
    return ORDER_DEPTH_LIMIT;
}
#endif

static inline OrderStatus retained_order_advance(RetainedOrder *run, uint64_t more) {
    if (run->status != ORDER_WORK || !more) return run->status;
    TbCallRunStatus opened = retained_calls_open_slice(&run->calls, more);
    if (opened != TB_CALL_RUN_DONE) return run->status = order_read_stop(opened);
#if PC_WORD_FRONTIER
    run->status = word_advance(&run->frontier, &run->calls, run->sort, run->subject, run->quota, &run->published);
#else
    run->status = retained_order_tables(run);
#endif
    retained_calls_close_slice(&run->calls);
    if (run->status == ORDER_WORK && run->calls.clamped) run->status = ORDER_UNAVAILABLE;
    return run->status;
}

static inline void retained_order_free(RetainedOrder *run) {
#if PC_WORD_FRONTIER
    word_frontier_free(&run->frontier);
#endif
    retained_calls_free(&run->calls);
    tb_list_free(&run->published);
}

/* A pending publication sends the newly committed interval and its
 * remaining bound. Completion supplies the ordinary full report. */
static bool retained_order_report(RetainedOrder *run, bool interval, char **response, size_t *size) {
    FILE *out = open_memstream(response, size);
    if (!out) return false;
    bool pending = run->status == ORDER_WORK;
    TbList answers = run->published;
    bool written = true;
    if (pending && interval) {
#if PC_WORD_FRONTIER
        fprintf(out, "[\"ordered-frontier\",%" PRIu32 ",", run->sent);
        written = word_write_bound(out, &run->frontier) && fputc(',', out) != EOF;
#else
        fprintf(out, "[\"ordered-prefix\",%" PRIu32 ",%" PRIu32 ",", run->sent, run->depth - 1u);
#endif
        answers.items += run->sent;
        answers.len -= run->sent;
    }
    const char *status = pending ? "pending" : run->status == ORDER_SATISFIED ? "satisfied" : "exhausted";
    written = written && write_report(out, &run->calls.owner->ctx->S, &answers, run->calls.paid, 4u, false, status, NULL);
    if (pending && interval && fputc(']', out) == EOF) written = false;
    if (fclose(out)) written = false;
    if (!written) {
        free(*response);
        *response = NULL;
        *size = 0;
    }
    return written;
}

static int retained_order_fault(const RetainedOrder *run, char **response, size_t *size) {
    char report[128];
    if (run->status == ORDER_INVALID)
        return literal_report("[\"refused\",\"invalid ordered answer or prefix\"]", response, size);
    if (run->status == ORDER_STALE)
        snprintf(report, sizeof report, "[\"stale\",%" PRIu64 ",\"ordered source\"]", run->calls.paid);
    else {
        const char *reason = run->status == ORDER_DEPTH_LIMIT ? "guest depth representation" :
            retained_source_unavailable(&run->calls) ? "ordered source" : "ordered answer storage";
        snprintf(report, sizeof report, "[\"unavailable\",%" PRIu64 ",\"%s\"]", run->calls.paid, reason);
    }
    return literal_report(report, response, size);
}

static CettaSourceExecutionStatusV1 retained_order_step(RetainedOrder *run, uint64_t allowance,
        uint64_t *used, char **response, size_t *size) {
    uint64_t before = run->calls.paid;
    OrderStatus status = retained_order_advance(run, allowance);
    *used = run->calls.paid - before;
    if (status == ORDER_WORK && run->sent == run->published.len) return CETTA_SOURCE_PAUSED_V1;
    if (status == ORDER_WORK || status == ORDER_SATISFIED || status == ORDER_EXHAUSTED) {
        if (retained_order_report(run, true, response, size)) {
            TbCallRun *table = &run->calls.table;
            if (!table->owner || tb_call_run_current(table)) {
                run->sent = run->published.len;
                return status == ORDER_WORK ? CETTA_SOURCE_PAUSED_V1 : CETTA_SOURCE_DONE_V1;
            }
            free(*response);
            *response = NULL;
            *size = 0;
            run->status = order_read_stop(table->failure);
        } else run->status = ORDER_UNAVAILABLE;
    }
    return retained_order_fault(run, response, size) ? CETTA_SOURCE_DONE_V1 : CETTA_SOURCE_UNAVAILABLE_V1;
}

#if PC_WORD_FRONTIER
static int observe_word_frontier(Observation *owner, TbTerm sort, TbTerm subject, uint64_t allowance,
                                  uint64_t quota, char **response, size_t *size) {
    *response = NULL;
    *size = 0;
    pc_bind_read_closed_miss(owner->ctx, tb_pinned_read_stamp);
    RetainedOrder run;
    retained_order_init(&run, owner, sort, subject, quota);
    OrderStatus status = retained_order_advance(&run, allowance);
    if (status == ORDER_WORK || status == ORDER_SATISFIED || status == ORDER_EXHAUSTED) {
        if (!retained_order_report(&run, false, response, size)) run.status = ORDER_UNAVAILABLE;
        else if (tb_call_run_current(&run.calls.table)) {
            retained_order_free(&run);
            return 1;
        } else {
            free(*response);
            *response = NULL;
            *size = 0;
            run.status = order_read_stop(run.calls.table.failure);
        }
    }
    int observed = retained_order_fault(&run, response, size);
    retained_order_free(&run);
    return observed;
}
#endif
