/* ── Threads that work for one program ──────────────────────────────────────
 *
 * The branches of hyperpose and the rules that are ready (eval_turns.inc) are
 * evaluated by several threads at once.  They share the program: its spaces, its
 * definitions, its names.  Each task is one thread's, and what it makes for
 * itself lives in a storage of its own.  Those of a PeTTa program are a team.
 * Included by eval.c. */

#define CETTA_EVAL_WORKER_STACK_BYTES (16u * 1024u * 1024u)

/* What the thread that calls the others lends them until all are done, and what
 * they tell it. */
typedef struct {
    CettaLibraryContext *library_context;
    const CettaImportAlias *import_aliases;
    const PettaProgramPrivateScope *program_scope;
    /* What they change is the file's that the caller is loading. */
    struct CettaOwnChanges *loading;
    /* PeTTa: what the caller derived, for their changes to end; and the names
     * they give. */
    const PettaSpecializationRecords *derivations;
    PettaSpecializerPublicationWatch published;
    SharedNames names;
    _Atomic bool cancel_requested;
    _Atomic bool unsafe_result;
} EvalLent;

/* PROGRAM's names are what the others' become, and a space they name is made in
 * UNIVERSE. */
static void eval_lent_init(EvalLent *lent, const Registry *program,
                           TermUniverse *universe) {
    *lent = (EvalLent){
        .library_context = g_library_context,
        .import_aliases = g_cetta_import_aliases,
        .program_scope = petta_program_private_scope_current(),
        .loading = cetta_library_loading(),
        .derivations = petta_specializer_lend(),
    };
    shared_names_init(&lent->names, program, universe);
}

static void eval_lent_free(EvalLent *lent) {
    shared_names_free(&lent->names);
}

/* For the caller while it waits: whether its host, or whoever waits for it, asks
 * for an end, which it then passes on. */
static bool eval_lent_interrupted(EvalLent *lent) {
    bool interrupted = (cetta_host_poll_immediate && cetta_host_poll_immediate()) ||
        eval_cancel_check();
    if (interrupted)
        atomic_store_explicit(&lent->cancel_requested, true, memory_order_release);
    return interrupted;
}

static PettaProgram *eval_lent_program(const EvalLent *lent) {
    return lent->library_context ? lent->library_context->petta_program : NULL;
}

/* PeTTa: the others are about to begin. */
static bool eval_lent_begin(EvalLent *lent) {
    if (!petta_specializer_capture_publications(eval_lent_program(lent),
                                                &lent->published))
        return false;
    petta_program_begin_sharing(eval_lent_program(lent));
    return true;
}

/* PeTTa: they are done.  What they defined is the program's, and so is what they
 * named: PROGRAM gets the names, with what they mean in STORAGE. */
static bool eval_lent_end(EvalLent *lent, Registry *program, Arena *storage) {
    petta_specializer_finish_publications(&lent->published);
    Registry *previous = g_registry;
    g_registry = program;
    bool named = petta_adopt_shared_names(storage, &lent->names);
    g_registry = previous;
    return named;
}

/* The work is given up. */
static void eval_lent_stop(EvalLent *lent, CettaParallelExecutor *workers) {
    atomic_store_explicit(&lent->cancel_requested, true, memory_order_release);
    cetta_parallel_executor_cancel(workers);
}

/* ── One of them ── */

typedef struct {
    const PettaProgramPrivateScope *program_scope;
    CettaLoading loading;
    const PettaSpecializationRecords *derivations;
    CettaLibraryContext *library_context;
    const CettaImportAlias *import_aliases;
    HashConsTable *hashcons;
    _Atomic bool *unsafe_result;
    CettaEvalCancellationScope cancellation;
    CettaPreparedPrograms prepared; /* a pooled thread's */
    /* The thread that called the others works too, and takes up again what it was
     * doing: the spaces it has made (RESOURCES) stay apart from those it makes
     * meanwhile (OWN, whose end is the caller's), and so do the collectors. */
    CettaEvalResources *own, *resources;
    CettaEvalGc *collector;
} EvalWorker;

/* This thread works for LENT's program from now on, one of SHARES that divide
 * what each would have for itself.  OWN for the thread that called the others. */
static void eval_worker_begin(EvalWorker *worker, EvalLent *lent, uint32_t shares,
                              CettaEvalResources *own) {
    *worker = (EvalWorker){
        .program_scope = petta_program_private_scope_swap(lent->program_scope),
        .loading = cetta_library_loading_begin(lent->loading),
        .derivations = petta_specializer_borrow(lent->derivations),
        .library_context = g_library_context,
        .import_aliases = g_cetta_import_aliases,
        .hashcons = g_hashcons,
        .unsafe_result =
            eval_set_hyperpose_thread_unsafe_token(&lent->unsafe_result),
        .own = own,
    };
    if (own) {
        eval_resources_set_native_memory(own, eval_native_memory_owner());
        worker->resources = eval_resources_exchange(own);
        worker->collector =
            eval_collector_exchange(eval_resources_collector(own));
    }
    if (g_library_context != lent->library_context)
        (void)eval_swap_library_context(lent->library_context);
    g_cetta_import_aliases = lent->import_aliases;
    g_hashcons = NULL;
    /* What it compiles of the program serves its next tasks too, where all work
     * in the program's own space. */
    if (eval_current_language_id() == CETTA_LANGUAGE_PETTA && lent->library_context)
        g_worker_prepared = own ? &lent->library_context->prepared
                                : &worker->prepared;
    g_eval_parallel_resource_share_count = shares ? shares : 1u;
    g_eval_options_source = EVAL_OPTIONS_COPY;
    g_eval_branch_options_changes = 0u;
    /* What could cancel this thread's work before still can. */
    eval_cancellation_enter_query(&worker->cancellation, &lent->cancel_requested);
    cetta_shared_transition_scope_enter();
}

void eval_cleanup_owned_new_spaces_for_current_thread(void);

static void eval_worker_end(EvalWorker *worker) {
    g_worker_prepared = NULL;
    cetta_prepared_programs_free(&worker->prepared);
    eval_cancellation_leave(&worker->cancellation);
    g_hashcons = worker->hashcons;
    g_cetta_import_aliases = worker->import_aliases;
    if (g_library_context != worker->library_context)
        (void)eval_swap_library_context(worker->library_context);
    (void)eval_set_hyperpose_thread_unsafe_token(worker->unsafe_result);
    (void)petta_specializer_borrow(worker->derivations);
    (void)petta_program_private_scope_swap(worker->program_scope);
    cetta_library_loading_end(worker->loading);
    if (worker->own) {
        (void)eval_resources_exchange(worker->resources);
        (void)eval_collector_exchange(worker->collector);
    } else {
        /* What was published has left every evaluator region.  The survivor must
         * release its leases before the thread goes idle. */
        if (g_eval_gc.ready) {
            assert(!g_eval_gc.roots && g_eval_gc.region_depth == 0u &&
                   g_eval_gc.external_owner_depth == 0u);
            eval_gc_survivor_reset();
        }
        /* A space made in a task and not handed on ends before the storage its
         * atoms are in. */
        eval_cleanup_owned_new_spaces_for_current_thread();
        eval_match_decision_cache_free_for_current_thread();
        eval_profiled_type_cache_free_for_current_thread();
        space_execution_analysis_cache_free_for_current_thread();
        bindings_thread_cache_free();
        /* What a task published it has copied, so nothing this thread read of
         * the universe's decoded copies outlives it: it keeps no epoch. */
        term_universe_decode_worker_leave();
    }
    cetta_shared_transition_scope_leave();
    g_eval_options_source = EVAL_OPTIONS_SESSION;
    g_eval_parallel_resource_share_count = 1u;
}

/* ── One task ── */

/* What this thread makes lives in STORAGE until the scope is left: all its terms
 * go to the storage's own universe, even while its reads and its effects address
 * the program's spaces.  So do the spaces it makes, if they are not to be the
 * program's (EvalTurnSpaces), which is said once the scope is entered. */
typedef struct {
    bool active;
    void *resource_scope;
    EvalTurnSpaces *spaces;
    Arena *fallback_persistent;
    EvalTermUniverseScope universe;
    CettaGuardStats guards;
} EvalStorageScope;

static void eval_storage_enter(EvalStorageScope *scope,
                               HyperposeStorageOwner *storage) {
    *scope = (EvalStorageScope){
        .active = true,
        .resource_scope = arena_set_resource_scope(storage),
        .spaces = g_turn_spaces,
        .fallback_persistent = g_eval_fallback_universe.persistent_arena,
        .guards = cetta_guard_stats_current_thread(),
    };
    if (__builtin_expect(g_cetta_typing_stack_watch == 0u, 0))
        cetta_typing_stack_watch_from(cetta_native_stack_here());
    g_turn_spaces = NULL;
    eval_term_universe_scope_enter(&scope->universe, &storage->term_universe);
    term_universe_set_persistent_arena(&g_eval_fallback_universe,
                                       &storage->persistent_arena);
}

static void eval_storage_leave(EvalStorageScope *scope) {
    if (!scope->active)
        return;
    scope->active = false;
    term_universe_set_persistent_arena(&g_eval_fallback_universe,
                                       scope->fallback_persistent);
    eval_term_universe_scope_leave(&scope->universe);
    g_turn_spaces = scope->spaces;
    (void)arena_set_resource_scope(scope->resource_scope);
    cetta_guard_stats_report(&scope->guards);
}

/* ── A team ──
 *
 * The threads that evaluate for one PeTTa program together: the one that has the
 * work, and those that are called when a task finds none of them free.  It is over
 * once every task is done, those that came meanwhile too. */

typedef struct EvalTask {
    void (*run)(struct EvalTask *task);
    /* It will never run. */
    void (*drop)(struct EvalTask *task);
} EvalTask;

typedef struct {
    EvalLent lent;
    CettaParallelExecutor workers;
    const Registry *names;       /* the program's */
    uint32_t count;              /* how many work at once */
    CettaEvalResources *own;     /* what the thread that has the work makes meanwhile */
} EvalTeam;

/* This thread's part in it. */
typedef struct {
    EvalTeam *team;
    EvalWorker worker;
    /* The program's names, and what the others name meanwhile; what they mean is
     * kept in MEANINGS.  Made for the first task that asks. */
    Registry names;
    Arena meanings;
    bool named;
} EvalTeamWorker;
static _Thread_local EvalTeamWorker g_team;

/* One that waits lets another work, so there may be more of them than work at
 * once. */
#define EVAL_TEAM_WORKERS 1024u

static void eval_team_enter(CettaParallelWorker *place, void *user) {
    EvalTeam *team = user;
    g_team = (EvalTeamWorker){.team = team};
    eval_worker_begin(&g_team.worker, &team->lent, team->count,
                      cetta_parallel_worker_index(place) ? NULL : team->own);
}

static void eval_team_leave(CettaParallelWorker *place, void *user) {
    (void)place;
    (void)user;
    if (g_team.named) {
        registry_free(&g_team.names);
        arena_free(&g_team.meanings);
    }
    eval_worker_end(&g_team.worker);
    g_team.team = NULL;
}

/* The names as this thread's tasks read and give them; NULL where there is no
 * memory for them. */
static Registry *eval_team_names(void) {
    if (!g_team.named) {
        arena_init_detached(&g_team.meanings);
        g_team.named = registry_share(&g_team.names, g_team.team->names,
                                      &g_team.team->lent.names, &g_team.meanings);
        if (!g_team.named)
            arena_free(&g_team.meanings);
    }
    return g_team.named ? &g_team.names : NULL;
}

static bool eval_team_do(CettaParallelWorker *place, void *task, void *user) {
    (void)place;
    (void)user;
    ((EvalTask *)task)->run(task);
    return true;
}

static void eval_team_drop(void *task, void *user) {
    (void)user;
    if (((EvalTask *)task)->drop)
        ((EvalTask *)task)->drop(task);
}

static bool eval_team_interrupted(void *user) {
    EvalTeam *team = user;
    return eval_lent_interrupted(&team->lent);
}

/* A team of at most COUNT at work for the program whose names are NAMES; a space
 * they name is made in UNIVERSE.  Where there can be none, nothing is left of it. */
static bool eval_team_open(EvalTeam *team, const Registry *names,
                           TermUniverse *universe, uint32_t count) {
    *team = (EvalTeam){
        .names = names,
        .count = count,
        .own = eval_resources_new(),
    };
    CettaParallelExecutorConfig config = {
        .thread_count = count,
        .stack_size_bytes = CETTA_EVAL_WORKER_STACK_BYTES,
        .prefer_persistent_workers = true,
        .caller_works = true,
        .worker_limit = count > EVAL_TEAM_WORKERS ? count : EVAL_TEAM_WORKERS,
        .user = team,
        .task_fn = eval_team_do,
        .worker_enter = eval_team_enter,
        .worker_leave = eval_team_leave,
        .interrupt = eval_team_interrupted,
        .task_discard = eval_team_drop,
        .worker_failure_message = "a thread of the program failed",
    };
    eval_lent_init(&team->lent, names, universe);
    if (team->own && cetta_parallel_executor_init(&team->workers, &config)) {
        if (eval_lent_begin(&team->lent))
            return true;
        cetta_parallel_executor_free(&team->workers);
    }
    eval_lent_free(&team->lent);
    eval_resources_free(team->own, NULL, NULL, NULL);
    return false;
}

static bool eval_team_push(EvalTeam *team, EvalTask *task) {
    return cetta_parallel_executor_push(&team->workers, task);
}

static void eval_team_run(EvalTeam *team) {
    (void)cetta_parallel_executor_run(&team->workers);
}

/* What they defined and named is the program's: PROGRAM gets the names, with what
 * they mean in STORAGE.  False where it can't. */
static bool eval_team_close(EvalTeam *team, Registry *program, Arena *storage) {
    cetta_parallel_executor_free(&team->workers);
    bool named = eval_lent_end(&team->lent, program, storage);
    eval_lent_free(&team->lent);
    eval_resources_free(team->own, NULL, NULL, NULL);
    return named;
}
