/* Relay receives values from the embedding's existing owned provider.
 * Install its owner before entering host code. A queued return is
 * accepted only after it has a detached payload and a continuation.
 * A failure to allocate cannot re-enter a callback already invoked. */
static bool relay_enter_provider(TmMachine *m, TmBranch *b, Atom *call) {
    if (m->read_only || m->transaction || b->collector->caller) {
        raise_error(m, call, "ReadOnlyEffect");
        return true;
    }
    CettaOwnedExecution *provider = work(m, sizeof *provider);
    if (!provider) return false;
    b->provider = provider;
    b->code = NULL;
    b->value = NULL;
    if (atom_has_vars(call)) m->escaped_locals = true;
    CettaInvocation invocation = {.head = binding_value_from_atom(call->expr.elems[0]),
        .supplied = {.atoms = call->expr.elems + 1, .count = call->expr.len - 1}};
    CettaEvalCompletion status = CETTA_EVAL_COMPLETE;
    if (!cetta_foreign_provider_open(m->space, &invocation, provider, &status) ||
        status != CETTA_EVAL_COMPLETE) {
        m->episode.completion = status == CETTA_EVAL_COMPLETE ?
            CETTA_EVAL_INCOMPLETE_HOST_FAILURE : status;
    }
    return true;
}

static bool relay_pull_provider(TmMachine *m, TmBranch *b) {
    CettaOwnedExecution *p = b->provider;
    const CettaOwnedReturn *item = NULL;
    CettaOwnedExecutionStep step = cetta_owned_execution_loan(p, &item);
    if (step == CETTA_OWNED_EXECUTION_PAUSED) return true;
    if (step == CETTA_OWNED_EXECUTION_COMPLETE) return finish_branch(m, b, false);
    if (step != CETTA_OWNED_EXECUTION_RETURN || !item || item->environment ||
        !cetta_call_outcome_shape_valid(item->outcome)) {
        m->episode.completion = p->completion == CETTA_EVAL_COMPLETE ?
            CETTA_EVAL_INCOMPLETE_HOST_FAILURE : p->completion;
        return true;
    }
    CettaCallOutcome value;
    if (!cetta_foreign_provider_copy_return(&m->arena, item->outcome, &value)) return false;
    switch (value.kind) {
    case CETTA_CALL_FAILURE:
        return finish_branch(m, b, false);
    case CETTA_CALL_RAISED:
        m->error = value.term;
        return true;
    case CETTA_CALL_INTERRUPTED:
        m->episode.completion = CETTA_EVAL_INCOMPLETE_HOST_FAILURE;
        return true;
    case CETTA_CALL_SUSPENDED:
        m->episode.completion = CETTA_EVAL_INCOMPLETE_SUSPENDED;
        return true;
    case CETTA_CALL_VALUE:
        break;
    }
    if (value.result_form != CETTA_CALL_RESULT_COMPLETED_VALUE) {
        m->episode.completion = CETTA_EVAL_INCOMPLETE_HOST_FAILURE;
        return true;
    }
    TmBranch *more = clone_branch(m, b);
    if (!more) return false;
    if (!cetta_owned_execution_accept(p)) {
        drop_branch(m, more);
        m->episode.completion = CETTA_EVAL_INCOMPLETE_HOST_FAILURE;
        return true;
    }
    b->provider = NULL;
    b->value = value.term;
    if (p->terminal) {
        drop_branch(m, more);
        cetta_owned_execution_cancel(p);
    } else {
        more->provider = p;
        schedule(m, more);
    }
    return true;
}
