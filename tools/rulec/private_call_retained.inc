/* A source query owns the spent work, the input cut and its current
 * private table. A closed-miss probe has its own queue, while using the
 * same clock and read set as its enclosing table. */
typedef struct {
    Observation *owner;
    TbCallRun table;
    ClosedProbe probe;
    uint64_t paid;
    bool clamped;
} RetainedCalls;

static inline void retained_calls_init(RetainedCalls *calls, Observation *owner) {
    *calls = (RetainedCalls){.owner = owner, .probe.status = TB_CALL_RUN_PENDING};
    calls->probe.parent = &calls->table;
}

static inline TbCallRunStatus retained_calls_open_slice(RetainedCalls *calls, uint64_t more) {
    Observation *owner = calls->owner;
    pc_Ctx *ctx = owner->ctx;
    if (owner->probe || ctx->calls || ctx->host_ud != owner || ctx->rel_closed_miss != closed_miss)
        return TB_CALL_RUN_INVALID;
    if (calls->paid == UINT64_MAX) return TB_CALL_RUN_UNAVAILABLE;
    uint64_t room = UINT64_MAX - calls->paid;
    calls->clamped = more > room;
    ctx->S.work_limit = calls->paid + (calls->clamped ? room : more);
    ctx->S.work_used = calls->paid;
    ctx->S.exhausted = false;
    owner->probe = &calls->probe;
    return TB_CALL_RUN_DONE;
}

static inline TbCallRunStatus retained_calls_settle(RetainedCalls *calls) {
    TbCallRunStatus status = pc_advance(calls->owner->ctx, &calls->table);
    TbCallRunStatus probe = calls->probe.status;
    if (probe != TB_CALL_RUN_PENDING && probe != TB_CALL_RUN_DONE) return probe;
    if (status != TB_CALL_RUN_DONE) return status;
    if (calls->probe.run.root) return TB_CALL_RUN_INVALID;
    return TB_CALL_RUN_DONE;
}

static inline TbCallRunStatus retained_calls_take(RetainedCalls *calls, TbList *answers) {
    *answers = (TbList){0};
    TbCallRunStatus status = retained_calls_settle(calls);
    return status == TB_CALL_RUN_DONE ? tb_call_run_take_answers(&calls->table, answers) : status;
}

static inline void retained_calls_close_slice(RetainedCalls *calls) {
    calls->owner->probe = NULL;
    const TbStore *store = &calls->owner->ctx->S;
    /* A denied attempt changes the raw meter. Only successful charges
     * belong to the total carried into the next slice. */
    calls->paid = store->work_used > store->work_limit ? store->work_limit : store->work_used;
}

static inline bool retained_source_unavailable(const RetainedCalls *calls) {
    return calls->probe.status == TB_CALL_RUN_UNAVAILABLE || calls->table.failure == TB_CALL_RUN_UNAVAILABLE;
}

static inline void retained_calls_free(RetainedCalls *calls) {
    tb_call_run_free(&calls->probe.run);
    tb_call_run_free(&calls->table);
}
