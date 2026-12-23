/* ── The turns of the rules that are ready ──────────────────────────────────
 *
 * A form of the program has been evaluated, or waits for something outside, and
 * the rules that are ready (waiting_rules.h) have their turns.  One thread gives
 * them one after another.  Where the program has more, every rule has its turn as
 * soon as one of them is free, and so has every rule that becomes ready meanwhile:
 * it is over once no rule is ready and none has its turn.  The program's own
 * thread works too, and a further one is called when a rule finds none free.
 * Included by eval.c. */

/* ── One turn ── */

static bool eval_turn_failed(const EvalOutcome *turn) {
    bool failed = turn->completion != CETTA_EVAL_COMPLETE ||
        cetta_eval_session_process_exit_requested(&g_library_context->session) ||
        turn->petta_raised_error;
    for (CettaCount i = 0u; !failed && !turn->petta_raise_known &&
                            i < turn->results.len; i++)
        failed = atom_is_error(turn->results.items[i]);
    return failed;
}

/* OUTCOME is what a turn gave: told if the turn has failed. */
static EvalTurnsThen eval_turn_told(EvalOutcome *outcome, Arena *keep,
                                    EvalTurnObserver observe, void *context) {
    if (!eval_turn_failed(outcome))
        return EVAL_TURNS_GO_ON;
    for (CettaCount i = 0u; i < outcome->results.len; i++)
        outcome->results.items[i] = atom_deep_copy(keep, outcome->results.items[i]);
    EvalTurnsThen then = observe(context, outcome);
    return then == EVAL_TURNS_REST &&
            cetta_eval_session_process_exit_requested(&g_library_context->session)
        ? EVAL_TURNS_END : then;
}

/* What TURN gives is evaluated as a form of the program in SPACE: its rule looks,
 * with what follows from its firing, or else that is what one of several firings
 * has left. */
static void eval_turn_evaluate(WaitingTurn *turn, TermUniverse *universe,
                               Space *space, Registry *registry, Arena *arena,
                               Arena *persistent, EvalOutcome *outcome) {
    EvalFirings *left = (EvalFirings *)turn->work, *leaves = NULL;
    EvalFirings **outer = g_eval_firings;
    g_eval_firings = &leaves;
    Atom *form = left ? eval_firings_next(left, universe)
                      : eval_waiting_call(arena, turn->rule);
    if (!form)
        outcome->completion = CETTA_EVAL_INCOMPLETE_CAPACITY;
    else if (eval_current_language_id() == CETTA_LANGUAGE_PETTA)
        eval_top_with_registry_petta_plan_outcome(space, arena, persistent,
            registry, form, NULL, outcome);
    else
        eval_top_with_registry_outcome(space, arena, persistent, registry,
            form, outcome, NULL, NULL);
    g_eval_firings = outer;
    waiting_turn_end(turn);
    if (left)
        eval_firings_release(&left->work);
    if (leaves)
        waiting_work_stand(&leaves->work, universe);
}

/* Whoever is first in line has its turn on this thread. */
static EvalTurnGiven eval_give_turn(TermUniverse *universe, Space *space,
                                    Registry *registry, Arena *keep,
                                    Arena *persistent, EvalTurnObserver observe,
                                    void *context) {
    WaitingTurn turn;
    if (!waiting_turn_begin(&turn, universe))
        return EVAL_TURN_NONE;
    /* What it reads is let go with it. */
    TermUniverseDecodeHolder reads = TERM_UNIVERSE_DECODE_HOLDER_INIT;
    term_universe_decode_holder_push(&reads);
    term_universe_decode_top_level_begin(universe);
    Arena arena;
    arena_init_detached(&arena);
    arena_set_runtime_kind(&arena, CETTA_ARENA_RUNTIME_KIND_EVAL);
    EvalOutcome outcome;
    eval_outcome_init(&outcome);
    eval_turn_evaluate(&turn, universe, space, registry, &arena, persistent, &outcome);
    EvalTurnsThen then = eval_turn_told(&outcome, keep, observe, context);
    eval_outcome_free(&outcome);
    arena_free(&arena);
    term_universe_decode_holder_pop(&reads);
    eval_release_temporary_spaces();
    return then == EVAL_TURNS_GO_ON ? EVAL_TURN_GIVEN : EVAL_TURN_STOPS;
}

/* ── Several at once ── */

typedef struct {
    EvalWorker worker;
    Registry *states;            /* the named states this thread had before */
    /* The program's names, and what the others name meanwhile; what they mean is
     * kept in MEANINGS.  Its own, made for its first rule. */
    Registry names;
    Arena meanings;
    bool named;
} EvalTurnsWorker;

typedef struct {
    EvalLent lent;
    CettaParallelExecutor workers;
    EvalTurnsWorker *each;
    uint32_t count;
    CettaEvalResources *own;     /* what the program's thread makes meanwhile */
    TermUniverse *universe;
    Space *space;
    Registry *registry, *states; /* the program's names, and its named states */
    _Atomic bool given;
    /* One failure is told after another, and none once one has ended the program. */
    pthread_mutex_t telling;
    bool ended;
    _Atomic bool rests;          /* nobody has a further turn */
    Arena *keep;
    EvalTurnObserver observe;
    void *context;
} EvalTurns;

static void eval_turns_enter(CettaParallelWorker *worker, void *user) {
    EvalTurns *turns = user;
    uint32_t index = cetta_parallel_worker_index(worker);
    EvalTurnsWorker *self = &turns->each[index];
    eval_worker_begin(&self->worker, &turns->lent, turns->count,
                      index ? NULL : turns->own);
    self->states = g_petta_worker_named_state;
    g_petta_worker_named_state = turns->states;
}

static void eval_turns_leave(CettaParallelWorker *worker, void *user) {
    EvalTurns *turns = user;
    EvalTurnsWorker *self = &turns->each[cetta_parallel_worker_index(worker)];
    g_petta_worker_named_state = self->states;
    if (self->named) {
        registry_free(&self->names);
        arena_free(&self->meanings);
    }
    eval_worker_end(&self->worker);
}

static bool eval_turns_named(EvalTurns *turns, EvalTurnsWorker *self) {
    if (self->named)
        return true;
    arena_init_detached(&self->meanings);
    self->named = true;
    return registry_share(&self->names, turns->registry, &turns->lent.names,
                          &self->meanings);
}

static void eval_turns_tell(EvalTurns *turns, EvalOutcome *outcome) {
    pthread_mutex_lock(&turns->telling);
    EvalTurnsThen then = turns->ended ? EVAL_TURNS_REST
        : eval_turn_told(outcome, turns->keep, turns->observe, turns->context);
    if (then != EVAL_TURNS_GO_ON)
        atomic_store_explicit(&turns->rests, true, memory_order_release);
    if (then == EVAL_TURNS_END) {
        turns->ended = true;
        eval_lent_stop(&turns->lent, &turns->workers);
    }
    pthread_mutex_unlock(&turns->telling);
}

/* Somebody was announced; who has waited longest is seen now. */
static bool eval_turns_give(CettaParallelWorker *worker, void *task, void *user) {
    (void)task;
    EvalTurns *turns = user;
    EvalTurnsWorker *self = &turns->each[cetta_parallel_worker_index(worker)];
    WaitingTurn turn;
    if (atomic_load_explicit(&turns->rests, memory_order_acquire) ||
        !waiting_turn_begin(&turn, turns->universe))
        return true;
    atomic_store_explicit(&turns->given, true, memory_order_relaxed);
    TermUniverseDecodeHolder reads = TERM_UNIVERSE_DECODE_HOLDER_INIT;
    term_universe_decode_holder_push(&reads);
    EvalOutcome outcome;
    eval_outcome_init(&outcome);
    HyperposeStorageOwner *storage = hyperpose_storage_owner_new();
    if (storage && eval_turns_named(turns, self)) {
        EvalStorageScope scope;
        eval_storage_enter(&scope, storage);
        eval_turn_evaluate(&turn, turns->universe, turns->space, &self->names,
                           &storage->eval_arena, &storage->persistent_arena, &outcome);
        if (!self->worker.own)
            petta_eval_raise_storage_free();
        if (!hyperpose_adopt_tracked_spaces(storage))
            outcome.completion = CETTA_EVAL_INCOMPLETE_CAPACITY;
        eval_release_temporary_spaces();
        eval_storage_leave(&scope);
    } else {
        waiting_turn_end(&turn);
        if (turn.work)
            waiting_work_stand(turn.work, turns->universe);
        outcome.completion = CETTA_EVAL_INCOMPLETE_CAPACITY;
    }
    /* Out of the storage, so that what is kept of a failure keeps it too. */
    if (eval_turn_failed(&outcome))
        eval_turns_tell(turns, &outcome);
    eval_outcome_free(&outcome);
    term_universe_decode_holder_pop(&reads);
    if (storage)
        hyperpose_storage_owner_release(storage);
    return true;
}

static void eval_turns_announce(void *context) {
    EvalTurns *turns = context;
    (void)cetta_parallel_executor_push(&turns->workers, turns);
}

static bool eval_turns_interrupted(void *context) {
    EvalTurns *turns = context;
    return eval_lent_interrupted(&turns->lent);
}

/* On how many threads the program's rules may have their turns at once.  Prepared
 * for it are PeTTa's evaluator, unlimited, and values that belong to no thread. */
static uint32_t eval_turns_threads(void) {
    return eval_current_language_id() == CETTA_LANGUAGE_PETTA &&
            current_eval_fuel_limit() < 0 && !eval_failure_values() &&
            !cetta_parallel_worker_active() &&
            !cetta_foreign_provider_has_thread_affine()
        ? eval_current_num_threads() : 1u;
}

/* Every rule that is ready, and every one that becomes so, has its turn. */
static EvalTurnGiven eval_give_turns(uint32_t count, TermUniverse *universe,
                                     Space *space, Registry *registry, Arena *keep,
                                     Arena *persistent, EvalTurnObserver observe,
                                     void *context) {
    EvalTurns turns = {
        .each = calloc(count, sizeof(*turns.each)),
        .count = count,
        .own = eval_resources_new(),
        .universe = universe,
        .space = space,
        .registry = registry,
        .states = petta_named_state_registry(registry),
        .telling = PTHREAD_MUTEX_INITIALIZER,
        .keep = keep,
        .observe = observe,
        .context = context,
    };
    CettaParallelExecutorConfig config = {
        .thread_count = count,
        .stack_size_bytes = CETTA_EVAL_WORKER_STACK_BYTES,
        .prefer_persistent_workers = true,
        .caller_works = true,
        .user = &turns,
        .task_fn = eval_turns_give,
        .worker_enter = eval_turns_enter,
        .worker_leave = eval_turns_leave,
        .interrupt = eval_turns_interrupted,
        .worker_failure_message = "a worker of the waiting rules failed",
    };
    eval_lent_init(&turns.lent, registry, universe);
    if (turns.each && turns.own &&
        cetta_parallel_executor_init(&turns.workers, &config)) {
        if (eval_lent_begin(&turns.lent)) {
            waiting_rules_announce(universe, eval_turns_announce, &turns);
            (void)cetta_parallel_executor_run(&turns.workers);
            waiting_rules_announce(universe, NULL, NULL);
            if (!eval_lent_end(&turns.lent, registry, persistent))
                eval_mark_incomplete(CETTA_EVAL_INCOMPLETE_CAPACITY);
        }
        cetta_parallel_executor_free(&turns.workers);
    }
    eval_lent_free(&turns.lent);
    eval_resources_free(turns.own, NULL, NULL, NULL);
    free(turns.each);
    pthread_mutex_destroy(&turns.telling);
    if (atomic_load_explicit(&turns.rests, memory_order_relaxed))
        return EVAL_TURN_STOPS;
    /* Without the others, or stopped before any had begun, there is this thread. */
    return atomic_load_explicit(&turns.given, memory_order_relaxed)
        ? EVAL_TURN_GIVEN
        : eval_give_turn(universe, space, registry, keep, persistent, observe, context);
}

/* ── For those who evaluate a program's forms ── */

static EvalTurnGiven eval_turns(Space *space, Registry *registry, Arena *keep,
                                Arena *persistent, EvalTurnObserver observe,
                                void *context) {
    CettaLibraryContext *program = g_library_context;
    TermUniverse *universe = program ? cetta_library_context_universe(program) : NULL;
    if (!waiting_rules_ready(universe) || !space || program->session.speculative ||
        cetta_shared_transition_scope_active() || cetta_guard_any_held() ||
        petta_eval_active_transaction())
        return EVAL_TURN_NONE;
    uint32_t count = eval_turns_threads();
    return count > 1u
        ? eval_give_turns(count, universe, space, registry, keep, persistent,
                          observe, context)
        : eval_give_turn(universe, space, registry, keep, persistent, observe,
                         context);
}

EvalTurnGiven eval_waiting_turn(Space *space, Registry *registry, Arena *keep,
                                Arena *persistent, EvalTurnObserver observe,
                                void *context) {
    return g_eval_execution && g_eval_execution->scoped ? EVAL_TURN_NONE
        : eval_turns(space, registry, keep, persistent, observe, context);
}

bool eval_waiting_turns(Space *space, Registry *registry, Arena *keep,
                        Arena *persistent, EvalTurnObserver observe, void *context) {
    EvalTurnGiven given;
    do
        given = eval_waiting_turn(space, registry, keep, persistent, observe, context);
    while (given == EVAL_TURN_GIVEN);
    return given == EVAL_TURN_NONE;
}

bool eval_waiting_turns_inside(Arena *keep, EvalTurnObserver observe, void *context) {
    /* An HE module's own code runs in the module's space. */
    CettaLibraryContext *program = g_library_context;
    bool module = program && program->top_module_space;
    EvalTurnGiven given;
    do
        given = eval_turns(
            module ? (Space *)program->top_module_space : g_eval_root_space,
            module ? program->top_module_registry : g_registry, keep,
            eval_current_persistent_arena(), observe, context);
    while (given == EVAL_TURN_GIVEN);
    return given == EVAL_TURN_NONE;
}
