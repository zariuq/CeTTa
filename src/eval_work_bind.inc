/* One retained query per active side of a bind. The producer's arena
 * outlives every answer of the consumer. Only the next pull can reset it.
 * A work allowance is shared across both sides, including empty results. */
typedef struct {
    CettaEvalQuery *query;
    Arena arena;
    ArenaMark mark;
    Bindings environment;
    EvalWorkFlow *flow;
} WorkQuery;

struct EvalWorkFlow {
    CettaOwnedExecution execution;
    CettaOwnedBind bind;
    WorkQuery source;
    WorkQuery body;
    CettaEvalEpisode episode;
    uint64_t remaining;
    Atom *consumer;
    SymbolId replacement;
};

static void work_query_release(void *context) {
    WorkQuery *q = context;
    if (!q->query) return;
    eval_query_close(q->query);
    q->query = NULL;
    bindings_free(&q->environment);
    arena_free(&q->arena);
}

static void eval_work_flow_free(EvalWorkFlow *flow) {
    if (!flow) return;
    cetta_owned_execution_cancel(&flow->execution);
    free(flow);
}

static CettaEvalQueryStep work_query_step(WorkQuery *q, EvalOutcome *outcome,
                                          CettaEvalQueryAnswer *packet, uint64_t *used);

static CettaOwnedExecutionStep work_query_next(void *context,
        CettaOwnedReturn *returned, CettaEvalCompletion *completion) {
    WorkQuery *q = context;
    if (!q->flow->remaining) return CETTA_OWNED_EXECUTION_PAUSED;
    bindings_free(&q->environment);
    bindings_init(&q->environment);
    arena_reset(&q->arena, q->mark);
    EvalOutcome result;
    eval_outcome_init(&result);
    CettaEvalQueryAnswer packet;
    uint64_t used = 0;
    CettaEvalQueryStep step = work_query_step(q, &result, &packet, &used);
    assert(used <= q->flow->remaining);
    q->flow->remaining -= used;
    CettaOwnedExecutionStep next = CETTA_OWNED_EXECUTION_INTERRUPTED;
    if (result.completion != CETTA_EVAL_COMPLETE) {
        cetta_eval_completion_record(completion, result.completion);
    } else if (step == CETTA_QUERY_EXHAUSTED) {
        next = CETTA_OWNED_EXECUTION_COMPLETE;
    } else if (step == CETTA_QUERY_PAUSED) {
        next = CETTA_OWNED_EXECUTION_PAUSED;
    } else if (step == CETTA_QUERY_ANSWER && result.results.len == 1u &&
               (result.petta_raised_error ||
                (packet.bindings && bindings_restore_captured_value(
                    packet.bindings, &q->environment)))) {
        Atom *value = result.results.items[0];
        returned->environment = &q->environment;
        returned->outcome = result.petta_raised_error ? cetta_call_raised(value)
            : packet.delayed ? cetta_call_suspended(value, packet.delayed)
                             : cetta_call_completed_value(value);
        next = CETTA_OWNED_EXECUTION_RETURN;
    } else {
        cetta_eval_completion_record(completion, CETTA_EVAL_INCOMPLETE_HOST_FAILURE);
    }
    eval_outcome_free(&result);
    return next;
}

static bool work_query_open(WorkQuery *q, EvalWorkFlow *flow, EvalWork *work,
                            Atom *source, bool values, CettaOwnedExecution *out) {
    CettaEvalQuery *query = (values ? eval_query_open_values : eval_query_open)(
        work->space, eval_persistent_arena(), g_registry, source, work->fuel);
    if (!query || !eval_query_has_retained_driver(query)) {
        eval_query_close(query);
        return false;
    }
    q->query = query;
    q->flow = flow;
    bindings_init(&q->environment);
    arena_init_detached(&q->arena);
    q->mark = arena_mark(&q->arena);
    cetta_owned_execution_init(out, q, work_query_next, work_query_release);
    return true;
}

/* This explicit boundary always hands the unopened body to the caller.
 * The bind still owns the producer packet until the body retires. */
static bool work_defer_consumer(void *context, const CettaOwnedReturn *packet,
                                CettaOwnedExecution *body) {
    (void)context; (void)packet; (void)body;
    return false;
}

static bool work_flow_open(EvalWork *work, Atom *consumer) {
    EvalWorkFlow *flow = calloc(1u, sizeof(*flow));
    if (!flow) return false;
    CettaOwnedExecution producer = {0};
    flow->episode = cetta_eval_episode_begin(NULL, work->fuel);
    flow->consumer = consumer ? atom_deep_copy(&work->storage, consumer) : NULL;
    if ((consumer && !flow->consumer) ||
        !work_query_open(&flow->source, flow, work, work->source, false, &producer)) {
        free(flow);
        return false;
    }
    if (consumer) {
        if (!cetta_owned_bind_open(&flow->execution, &flow->bind,
                                   &producer, work_defer_consumer, NULL)) {
            cetta_owned_execution_cancel(&producer);
            free(flow);
            return false;
        }
    } else {
        flow->execution = producer;
    }
    work->flow = flow;
    work->route = EVAL_WORK_ROUTE_RETAINED;
    return true;
}

static bool work_unary_equation(EvalWork *work, Atom *head) {
    CettaExprLen lo = 0, hi = 0;
    bool exact = false;
    return head && head->kind == ATOM_SYMBOL &&
        eval_rule_head_arity_bounds(work->space, atom_symbol_current_id(head), &lo, &hi, &exact, 1u) &&
        exact;
}

static bool work_same_interface(EvalWork *work, Arena *a, Atom *head);

static bool work_start_consumer(EvalWork *work, Arena *a,
                                const CettaOwnedReturn *input) {
    EvalWorkFlow *flow = work->flow;
    Atom *head = flow->replacement ? atom_symbol_id(a, flow->replacement) : flow->consumer;
    if (flow->replacement ? !work_same_interface(work, a, head)
                          : !work_unary_equation(work, head))
        return false;
    Atom *call = atom_expr2(a, head, input->outcome.term);
    CettaOwnedExecution body = {0};
    if (!call || !work_query_open(&flow->body, flow, work, call, true, &body))
        return false;
    if (!cetta_owned_bind_resume(&flow->execution, &flow->bind, &body)) {
        cetta_owned_execution_cancel(&body);
        return false;
    }
    flow->replacement = SYMBOL_ID_NONE;
    return true;
}

static void work_flow_advance(EvalWork *work, Arena *a, uint64_t limit,
                               Atom ***values, size_t *len, size_t *cap) {
    EvalWorkFlow *flow = work->flow;
    uint64_t allowance = work->budget ? work->budget : UINT64_MAX;
    flow->remaining = allowance;
    const CettaOwnedReturn *input = cetta_owned_bind_pending(&flow->bind);
    if (input && !work_start_consumer(work, a, input)) {
        work->state = EVAL_WORK_FAILED;
        work->failure = atom_symbol(&work->storage, "WorkInvalidated");
        return;
    }
    while (limit && work->state == EVAL_WORK_LIVE) {
        const CettaOwnedReturn *answer = NULL;
        CettaOwnedExecutionStep step = cetta_owned_execution_loan(&flow->execution, &answer);
        if (step == CETTA_OWNED_EXECUTION_COMPLETE) {
            work->state = EVAL_WORK_COMPLETE;
            break;
        }
        if (step == CETTA_OWNED_EXECUTION_HANDOFF) {
            input = cetta_owned_bind_pending(&flow->bind);
            if (input && !input->outcome.delayed) {
                work->pauses++;
                break;
            }
        }
        if (step == CETTA_OWNED_EXECUTION_PAUSED) {
            /* The sequence can retire a body without publishing a value. */
            if (flow->remaining && !flow->bind.has_body && flow->consumer) continue;
            work->pauses++;
            break;
        }
        if (step != CETTA_OWNED_EXECUTION_RETURN || answer->outcome.delayed) {
            work->failure_completion = flow->execution.completion;
            work->state = EVAL_WORK_FAILED;
            work->failure = atom_symbol(&work->storage,
                work->failure_completion == CETTA_EVAL_COMPLETE
                ? "WorkPendingObligations" : eval_completion_reason(work->failure_completion));
            break;
        }
        Atom *value = answer->outcome.term;
        if (answer->outcome.kind == CETTA_CALL_RAISED) {
            work->state = EVAL_WORK_FAILED;
            work->raised_failure = true;
            work->failure = atom_deep_copy(&work->storage, value);
        }
        if (work->counting) {
            work->counted++;
        } else {
            if (atom_has_vars(value)) value = rename_vars_except(a, value, work->caller_variables);
            value = value ? atom_deep_copy(a, value) : NULL;
            if (!value) {
                work->failure = atom_symbol(&work->storage, "WorkCapacity");
                work->state = EVAL_WORK_FAILED;
                break;
            }
            if (*len == *cap) {
                *cap = *cap ? *cap * 2u : 8u;
                *values = cetta_realloc(*values, *cap * sizeof(**values));
            }
            (*values)[(*len)++] = value;
        }
        cetta_owned_execution_accept(&flow->execution);
        limit--;
    }
    work->transitions += allowance - flow->remaining;
}
