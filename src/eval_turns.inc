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
 * with what follows from its firing, or else the work that stood in its place is
 * done, as what one of several firings has left. */
static void eval_turn_evaluate(WaitingTurn *turn, TermUniverse *universe,
                               Space *space, Registry *registry, Arena *arena,
                               Arena *persistent, EvalOutcome *outcome) {
    EvalFirings *leaves = NULL;
    EvalFirings **outer = g_eval_firings;
    g_eval_firings = &leaves;
    Atom *form = turn->work ? turn->work->form(turn->work, arena, universe)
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
    if (turn->work)
        turn->work->drop(turn->work);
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
    /* What it reads is let go with it: whoever keeps something of the turn
     * has a copy. */
    TERM_UNIVERSE_DECODE_RUN_SCOPE(reads);
    TermUniverseDecodeMark nothing_read = term_universe_decode_mark_now();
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
    term_universe_decode_restore(nothing_read);
    eval_release_temporary_spaces();
    return then == EVAL_TURNS_GO_ON ? EVAL_TURN_GIVEN : EVAL_TURN_STOPS;
}

/* ── What comes from outside ── */

static CettaIoRuntime *eval_outside_requests(void) {
    return g_library_context ? g_library_context->io_runtime : NULL;
}

/* What has come for a space of the program is taken there in the next turn. */
static void eval_outside_look(void) {
    CettaIoRuntime *requests = eval_outside_requests();
    if (!cetta_io_addressed(requests))
        return;
    CETTA_SCOPED_OUTSIDE_OPERATION(operation);
    cetta_io_turn_take(requests);
    cetta_io_look(requests);
}

bool eval_waiting_rest(void) {
    CettaIoRuntime *requests = eval_outside_requests();
    if (!cetta_io_addressed(requests))
        return false;
    CETTA_SCOPED_OUTSIDE_OPERATION(operation);
    cetta_io_turn_take(requests);
    return cetta_io_rest(requests);
}

/* ── Several at once ── */

typedef struct {
    EvalTask task;               /* whoever is first in line has its turn */
    EvalTeam team;
    TermUniverse *universe;
    Space *space;
    Registry *states;            /* the program's named states */
    _Atomic bool given;
    _Atomic uint32_t busy;       /* turns that read the program's store */
    _Atomic uint32_t alone;      /* somebody has it to himself, or asks for it */
    _Atomic uint64_t next;       /* not before then does anybody ask again */
    bool clears;                 /* there the store can be cleared */
    /* One failure is told after another, and none once one has ended the program. */
    pthread_mutex_t telling;
    bool ended;
    _Atomic bool rests;          /* nobody has a further turn */
    EvalTurnSpaces spaces;       /* that the turns have made */
    Arena *keep;
    EvalTurnObserver observe;
    void *context;
} EvalTurns;

static void eval_turns_tell(EvalTurns *turns, EvalOutcome *outcome) {
    pthread_mutex_lock(&turns->telling);
    EvalTurnsThen then = turns->ended ? EVAL_TURNS_REST
        : eval_turn_told(outcome, turns->keep, turns->observe, turns->context);
    if (then != EVAL_TURNS_GO_ON)
        atomic_store_explicit(&turns->rests, true, memory_order_release);
    if (then == EVAL_TURNS_END) {
        turns->ended = true;
        eval_lent_stop(&turns->team.lent, &turns->team.workers);
    }
    pthread_mutex_unlock(&turns->telling);
}

static void eval_turns_announce(void *context) {
    EvalTurns *turns = context;
    (void)eval_team_push(&turns->team, &turns->task);
}

/* What the turns leave behind in the program's store can go once nobody reads it.  A
 * turn does, but it lets go of the store between the outermost steps of its machine
 * (petta_machine_offer_collection), at the polls of a compiled program that such a
 * step runs (eval_rest_at_poll), and for as long as the step waits for something
 * outside.  So when it is time, one thread asks for the store, the others let go of
 * it as soon as they can, and it is cleared.  One that cannot let go for more than a
 * moment makes that vain: the others then go on, and the next asks when that moment
 * is a small part of the time since. */
#define EVAL_TURNS_MOMENT_NS UINT64_C(20000000)
#define EVAL_TURNS_MOMENTS_APART 32u

static void eval_turns_let_go(EvalTurns *turns) {
    atomic_fetch_sub(&turns->busy, 1u);
    if (atomic_load(&turns->alone))
        cetta_outside_wake(&turns->busy);
}

static void eval_turns_take(EvalTurns *turns) {
    for (;;) {
        atomic_fetch_add(&turns->busy, 1u);
        if (!atomic_load(&turns->alone))
            return;
        eval_turns_let_go(turns);
        while (atomic_load(&turns->alone))
            cetta_outside_rest(&turns->alone, 1u);
    }
}

/* The calling thread has let go of the store. */
static void eval_turns_clear(EvalTurns *turns) {
    uint32_t nobody = 0u, busy;
    uint64_t now;
    if (!turns->clears || atomic_load(&turns->alone) ||
        !term_universe_clearing_due(turns->universe) ||
        (now = eval_monotonic_ns()) < atomic_load(&turns->next) ||
        !atomic_compare_exchange_strong(&turns->alone, &nobody, 1u))
        return;
    uint64_t end = now + EVAL_TURNS_MOMENT_NS;
    while ((busy = atomic_load(&turns->busy)) && now < end) {
        cetta_outside_rest_for(&turns->busy, busy, (int)((end - now) / 1000000u) + 1);
        now = eval_monotonic_ns();
    }
    bool cleared = false;
    if (!busy) {
        /* As the program's own thread does it between two forms. */
        EvalTurnSpaces *spaces = g_turn_spaces;
        void *resource_scope = arena_set_resource_scope(NULL);
        unsigned scope = cetta_shared_transition_scope_suspend();
        g_turn_spaces = &turns->spaces;
        turns->spaces.alone = true;
        (void)eval_release_unheld_spaces();
        cleared = term_universe_clear(turns->universe);
        turns->spaces.alone = false;
        g_turn_spaces = spaces;
        cetta_shared_transition_scope_resume(scope);
        (void)arena_set_resource_scope(resource_scope);
    }
    if (!cleared)
        atomic_store(&turns->next, eval_monotonic_ns() +
                                       EVAL_TURNS_MOMENT_NS * EVAL_TURNS_MOMENTS_APART);
    atomic_store(&turns->alone, 0u);
    cetta_outside_wake(&turns->alone);
}

/* What the turn on this thread does when it is asked for the store, or waits. */
typedef struct {
    CettaRest rest;
    EvalTurns *turns;
} EvalTurnRest;

/* A rule that looks knows by their ids what its questions have changed. */
static bool eval_turn_can_rest(void) {
    return !cetta_guard_any_held() && !(cetta_look && cetta_look->rule);
}

static void eval_turn_rest(CettaRest *rest) {
    EvalTurns *turns = ((EvalTurnRest *)rest)->turns;
    if (!eval_turn_can_rest())
        return;
    eval_turns_let_go(turns);
    /* A transaction may be undone, and what it asks others wait for. */
    if (!petta_eval_active_transaction())
        eval_turns_clear(turns);
    eval_turns_take(turns);
}

static bool eval_turn_leave(CettaRest *rest) {
    if (!eval_step_works(EVAL_STEP_CALLS) || !eval_turn_can_rest())
        return false;
    eval_turns_let_go(((EvalTurnRest *)rest)->turns);
    return true;
}

static void eval_turn_come_back(CettaRest *rest) {
    eval_turns_take(((EvalTurnRest *)rest)->turns);
}

/* Who is first in line has its turn. */
static void eval_turns_give_one(EvalTurns *turns) {
    WaitingTurn turn;
    eval_outside_look();
    if (!waiting_turn_begin(&turn, turns->universe))
        return;
    atomic_store_explicit(&turns->given, true, memory_order_relaxed);
    Registry *names = eval_team_names(), *states = g_petta_worker_named_state;
    g_petta_worker_named_state = turns->states;
    TERM_UNIVERSE_DECODE_RUN_SCOPE(reads);
    TermUniverseDecodeMark nothing_read = term_universe_decode_mark_now();
    EvalOutcome outcome;
    eval_outcome_init(&outcome);
    HyperposeStorageOwner *storage = names ? hyperpose_storage_owner_new() : NULL;
    if (storage) {
        EvalStorageScope scope;
        eval_storage_enter(&scope, storage);
        g_turn_spaces = &turns->spaces;
        EvalTurnRest rest = {.turns = turns, .rest = {
            .asked = &turns->alone,
            .often = turns->universe->collection_eager ? 1u : 1024u,
            .rest = eval_turn_rest, .leave = eval_turn_leave,
            .come_back = eval_turn_come_back}};
        cetta_rest = &rest.rest;
        eval_turn_evaluate(&turn, turns->universe, turns->space, names,
                           &storage->eval_arena, &storage->persistent_arena, &outcome);
        cetta_rest = NULL;
        if (!g_team.worker.own)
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
    if (storage)
        hyperpose_storage_owner_release(storage);
    term_universe_decode_restore(nothing_read);
    g_petta_worker_named_state = states;
}

/* Somebody was announced; who has waited longest is seen now. */
static void eval_turns_give(EvalTask *task) {
    EvalTurns *turns = (EvalTurns *)task;
    if (atomic_load_explicit(&turns->rests, memory_order_acquire))
        return;
    eval_turns_clear(turns);
    eval_turns_take(turns);
    eval_turns_give_one(turns);
    eval_turns_let_go(turns);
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
        .task = {.run = eval_turns_give},
        .universe = universe,
        .space = space,
        .states = petta_named_state_registry(registry),
        .telling = PTHREAD_MUTEX_INITIALIZER,
        .clears = petta_machine_steps_open() == 0u,
        .spaces = {.universe = universe, .program = &g_listed_spaces},
        .keep = keep,
        .observe = observe,
        .context = context,
    };
    if (eval_team_open(&turns.team, registry, universe, count)) {
        waiting_rules_announce(universe, eval_turns_announce, &turns);
        eval_team_run(&turns.team);
        waiting_rules_announce(universe, NULL, NULL);
        if (!eval_team_close(&turns.team, registry, persistent))
            eval_mark_incomplete(CETTA_EVAL_INCOMPLETE_CAPACITY);
        eval_take_turn_spaces(&turns.spaces);
    }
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
    /* Between most forms no rule is ready, and nothing outside has an answer to give. */
    if (!universe || (!waiting_rules_ready(universe) &&
                      !cetta_io_addressed(eval_outside_requests())))
        return EVAL_TURN_NONE;
    if (!space || program->session.speculative ||
        cetta_shared_transition_scope_active() || cetta_guard_any_held() ||
        petta_eval_active_transaction())
        return EVAL_TURN_NONE;
    /* What others do is no part of a question that waits here meanwhile. */
    CettaEvalReadScope *asking = g_eval_read_scopes;
    uint32_t told = space_changes_told;
    g_eval_read_scopes = NULL;
    space_changes_told = 0u;
    EvalTurnGiven given = EVAL_TURN_NONE;
    eval_outside_look();
    if (waiting_rules_ready(universe)) {
        uint32_t count = eval_turns_threads();
        given = count > 1u
            ? eval_give_turns(count, universe, space, registry, keep, persistent,
                              observe, context)
            : eval_give_turn(universe, space, registry, keep, persistent, observe,
                             context);
    }
    g_eval_read_scopes = asking;
    space_changes_told = told;
    return given;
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
