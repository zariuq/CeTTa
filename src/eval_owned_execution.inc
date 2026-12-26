/* Owned native return and sequencing for closed, untyped, pure answer
 * producers. HE and PeTTa supply demand and representation adapters; both
 * use the same cursor owner, pending-return state and residual transfer. */
static size_t prepared_pure_nursery_budget_bytes(void);
static uint64_t petta_eval_machine_diagnostic_transition_limit(void);
typedef enum {
    EVAL_OWNED_DATA,
    EVAL_OWNED_NUMBER,
    EVAL_OWNED_BOOLEAN,
} EvalOwnedShape;

typedef struct {
    SymbolId head;
    CettaExprLen arity;
    EvalOwnedShape shape;
    uint64_t numeric_arguments, boolean_arguments;
} EvalOwnedHead;

typedef struct {
    VarId variable;
    EvalOwnedShape shape;
} EvalOwnedParameter;

typedef struct {
    Space *space;
    SpaceReadToken read;
    EvalOwnedHead *heads;
    size_t len, cap;
    /* The terms of the producer found to have a shape, with that shape. */
    AtomPairMemory found;
} EvalOwnedAdmission;

static bool eval_owned_is_number(const Atom *value) {
    return value && value->kind == ATOM_GROUNDED &&
        (value->ground.gkind == GV_INT || value->ground.gkind == GV_FLOAT);
}

/* A conservative first-order demand check for the direct consumers. Each
 * parameter retains its admitted argument shape; arithmetic operands must be
 * numeric and guards Boolean. Division, foreign calls, effects, free variables and
 * typed calls keep the ordinary dialect boundary before delivery starts.
 * Recursive components preserve these shapes; they need not terminate. */
static bool eval_owned_shape(EvalOwnedAdmission *admission, Atom *term,
    const EvalOwnedParameter *variables, size_t variable_count, EvalOwnedShape shape,
    unsigned depth);

/* Failed probes must not leave recursive admission assumptions available to
 * a weaker probe. Numeric producers retain their single-probe path. */
static bool eval_owned_argument_shape(EvalOwnedAdmission *admission, Atom *term,
    const EvalOwnedParameter *variables, size_t variable_count,
    EvalOwnedShape *shape, unsigned depth) {
    static const EvalOwnedShape candidates[] = {
        EVAL_OWNED_NUMBER, EVAL_OWNED_BOOLEAN, EVAL_OWNED_DATA,
    };
    size_t checkpoint = admission->len, found = admission->found.used;
    for (size_t i = 0u; i < sizeof(candidates) / sizeof(candidates[0]); i++) {
        if (eval_owned_shape(admission, term, variables, variable_count,
                             candidates[i], depth)) {
            *shape = candidates[i];
            return true;
        }
        admission->len = checkpoint;
        if (admission->found.used != found) {
            atom_pair_memory_end(&admission->found);
            admission->found = (AtomPairMemory){0};
            found = 0u;
        }
    }
    return false;
}

/* A successful pattern match refines repeated variables. Constructor fields
 * have the data shape unless another occurrence establishes a narrower one. */
static bool eval_owned_pattern_parameters(Atom *pattern, EvalOwnedShape shape,
    EvalOwnedParameter *parameters, size_t *count, unsigned depth) {
    if (!pattern || depth > 256u)
        return false;
    if (pattern->kind == ATOM_VAR) {
        for (size_t i = 0u; i < *count; i++) {
            if (!var_id_eq(parameters[i].variable, pattern->var_id))
                continue;
            if (parameters[i].shape == EVAL_OWNED_DATA)
                parameters[i].shape = shape;
            return shape == EVAL_OWNED_DATA || parameters[i].shape == shape;
        }
        if (*count == 64u)
            return false;
        parameters[(*count)++] = (EvalOwnedParameter){pattern->var_id, shape};
        return true;
    }
    if (pattern->kind == ATOM_SYMBOL || eval_owned_is_number(pattern) ||
        (pattern->kind == ATOM_GROUNDED && pattern->ground.gkind == GV_BOOL))
        return true;
    if (pattern->kind != ATOM_EXPR)
        return false;
    if (pattern->expr.len && pattern->expr.elems[0]->kind != ATOM_SYMBOL)
        return false;
    for (CettaExprIndex i = 1u; i < pattern->expr.len; i++)
        if (!eval_owned_pattern_parameters(pattern->expr.elems[i], EVAL_OWNED_DATA,
                                            parameters, count, depth + 1u))
            return false;
    return true;
}

static bool eval_owned_application_shape(EvalOwnedAdmission *admission, Atom *term,
    const EvalOwnedParameter *variables, size_t variable_count, EvalOwnedShape shape,
    unsigned depth);

static bool eval_owned_shape(EvalOwnedAdmission *admission, Atom *term,
    const EvalOwnedParameter *variables, size_t variable_count, EvalOwnedShape shape,
    unsigned depth) {
    if (!term || depth > 256u)
        return false;
    if (eval_owned_is_number(term))
        return shape != EVAL_OWNED_BOOLEAN;
    if (term->kind == ATOM_VAR) {
        for (size_t i = 0u; i < variable_count; i++)
            if (var_id_eq(variables[i].variable, term->var_id))
                return shape == EVAL_OWNED_DATA || variables[i].shape == shape;
        return false;
    }
    if (term->kind == ATOM_GROUNDED && term->ground.gkind == GV_BOOL)
        return shape != EVAL_OWNED_NUMBER;
    if (term->kind == ATOM_SYMBOL)
        return shape == EVAL_OWNED_DATA ||
            (shape == EVAL_OWNED_BOOLEAN &&
             (atom_is_symbol_id(term, g_builtin_syms.true_text) ||
              atom_is_symbol_id(term, g_builtin_syms.false_text)));
    if (term->kind != ATOM_EXPR || term->expr.len == 0u)
        return shape == EVAL_OWNED_DATA && term->kind == ATOM_EXPR;
    if (variables)
        return eval_owned_application_shape(admission, term, variables,
                                            variable_count, shape, depth);
    /* The producer's own terms stay where they are.  A value among them may
     * hold one part many times, which is asked once. */
    AtomPair asked = {.left = (uint64_t)(uintptr_t)term, .left_context = shape};
    if (atom_pair_memory_knows(&admission->found, asked))
        return true;
    uint64_t begun = atom_pair_memory_begin(&admission->found, term->expr.len);
    if (!eval_owned_application_shape(admission, term, NULL, 0u, shape, depth))
        return false;
    atom_pair_memory_finish(&admission->found, asked, begun);
    return true;
}

static bool eval_owned_application_shape(EvalOwnedAdmission *admission, Atom *term,
    const EvalOwnedParameter *variables, size_t variable_count, EvalOwnedShape shape,
    unsigned depth) {
    SymbolId head = atom_head_symbol_id(term);
    CettaExprLen arity = expr_nargs(term);
    if (head == g_builtin_syms.empty_form && arity == 0u)
        return true;
    if (head == g_builtin_syms.if_text && arity == 3u)
        return eval_owned_shape(admission, expr_arg(term, 0u), variables,
                   variable_count, EVAL_OWNED_BOOLEAN, depth + 1u) &&
               eval_owned_shape(admission, expr_arg(term, 1u), variables,
                   variable_count, shape, depth + 1u) &&
               eval_owned_shape(admission, expr_arg(term, 2u), variables,
                   variable_count, shape, depth + 1u);
    bool arithmetic = head == g_builtin_syms.op_plus ||
        head == g_builtin_syms.op_minus || head == g_builtin_syms.op_mul;
    bool comparison = head == g_builtin_syms.op_lt ||
        head == g_builtin_syms.op_gt || head == g_builtin_syms.op_le ||
        head == g_builtin_syms.op_ge;
    if (arithmetic || comparison) {
        if (arity != 2u || !prepared_fold_register_program(head, arity) ||
            space_equations_may_match_known_head(admission->space, head) ||
            (arithmetic && shape == EVAL_OWNED_BOOLEAN) ||
            (comparison && shape == EVAL_OWNED_NUMBER))
            return false;
        return eval_owned_shape(admission, expr_arg(term, 0u), variables,
                   variable_count, EVAL_OWNED_NUMBER, depth + 1u) &&
               eval_owned_shape(admission, expr_arg(term, 1u), variables,
                   variable_count, EVAL_OWNED_NUMBER, depth + 1u);
    }
    if (head == SYMBOL_ID_NONE || is_grounded_op(head) ||
        symbol_id_is_builtin_for(head, eval_current_language_id()) ||
        (eval_current_language_id() == CETTA_LANGUAGE_PETTA &&
         petta_program_head_is_intrinsic(head)))
        return false;
    bool defined = space_equations_may_match_known_head(admission->space, head);
    if (!defined) {
        if (shape != EVAL_OWNED_DATA)
            return false;
        for (CettaExprIndex i = 1u; i < term->expr.len; i++)
            if (!eval_owned_shape(admission, term->expr.elems[i], variables,
                                 variable_count, EVAL_OWNED_DATA, depth + 1u))
                return false;
        return true;
    }
    if (arity > 64u || space_head_declares_type(admission->space, head))
        return false;
    EvalOwnedShape argument_shapes[64];
    uint64_t numeric_arguments = 0u, boolean_arguments = 0u;
    for (CettaExprIndex i = 1u; i < term->expr.len; i++) {
        if (!eval_owned_argument_shape(admission, term->expr.elems[i], variables,
                variable_count, &argument_shapes[i - 1u], depth + 1u))
            return false;
        if (argument_shapes[i - 1u] == EVAL_OWNED_NUMBER)
            numeric_arguments |= UINT64_C(1) << (i - 1u);
        else if (argument_shapes[i - 1u] == EVAL_OWNED_BOOLEAN)
            boolean_arguments |= UINT64_C(1) << (i - 1u);
    }
    for (size_t i = 0u; i < admission->len; i++)
        if (admission->heads[i].head == head &&
            admission->heads[i].arity == arity &&
            admission->heads[i].shape == shape &&
            admission->heads[i].numeric_arguments == numeric_arguments &&
            admission->heads[i].boolean_arguments == boolean_arguments)
            return true;
    if (admission->len == admission->cap) {
        size_t cap = admission->cap ? admission->cap * 2u : 16u;
        if (cap < admission->cap || cap > SIZE_MAX / sizeof(*admission->heads))
            return false;
        admission->heads = cetta_realloc(admission->heads,
                                         cap * sizeof(*admission->heads));
        admission->cap = cap;
    }
    admission->heads[admission->len++] = (EvalOwnedHead){
        head, arity, shape, numeric_arguments, boolean_arguments};
    SpaceEquationCursor cursor;
    if (!space_equation_cursor_init(admission->space, head, &cursor))
        return false;
    bool found = false;
    for (;;) {
        SpaceEquationOccurrenceId id;
        SpaceEquationCursorStep next = space_equation_cursor_next(&cursor, &id);
        if (next == SPACE_EQUATION_CURSOR_END)
            return found && space_read_token_is_current(admission->read);
        SpaceEquationOccurrence occurrence;
        if (next != SPACE_EQUATION_CURSOR_ITEM ||
            !space_equation_occurrence_resolve(id, &occurrence) ||
            occurrence.lhs->kind != ATOM_EXPR || occurrence.lhs->expr.len == 0u ||
            atom_head_symbol_id(occurrence.lhs) != head ||
            expr_nargs(occurrence.lhs) != arity)
            return false;
        EvalOwnedParameter parameters[64];
        size_t parameter_count = 0u;
        for (CettaExprIndex i = 1u; i < occurrence.lhs->expr.len; i++) {
            if (!eval_owned_pattern_parameters(occurrence.lhs->expr.elems[i],
                    argument_shapes[i - 1u], parameters, &parameter_count, 0u))
                return false;
        }
        if (!eval_owned_shape(admission, occurrence.rhs, parameters,
                              parameter_count, shape, depth + 1u))
            return false;
        found = true;
    }
}

static bool eval_owned_producer_admitted(Space *space, Atom *producer,
                                         EvalOwnedShape shape) {
    EvalOwnedAdmission admission = {.space = space, .read = space_read_token(space)};
    bool admitted = eval_owned_shape(&admission, producer, NULL, 0u, shape, 0u) &&
        space_read_token_is_current(admission.read);
    free(admission.heads);
    atom_pair_memory_end(&admission.found);
    return admitted;
}
typedef struct {
    CettaLanguageId language;
    CettaPreparedPureBooleanValue boolean_value;
    CettaPreparedPureConstructValue construct_value;
    CettaPreparedPureConstructsExpression constructs_expression;
    CettaPreparedPureOpaqueValue opaque_value;
    CettaPreparedPureRegisterViewFn register_view;
    CettaPreparedPurePatternViewFn pattern_view;
    CettaPreparedPureExpressionViewFn expression_view;
} EvalOwnedDemandAdapter;

static CettaPreparedPureProgram *eval_owned_answer_program(
    Space *space, Atom *call, const EvalOwnedDemandAdapter *adapter,
    const CettaPreparedPureSourceView *source_view);

static bool petta_eval_machine_answer_program_admitted(
    CettaLibraryContext *library, CettaPreparedPureProgram *program);

static EvalOwnedDemandAdapter eval_owned_demand_adapter(void) {
    CettaLanguageId language = eval_current_language_id();
    bool petta = language == CETTA_LANGUAGE_PETTA;
    return (EvalOwnedDemandAdapter){
        .language = language,
        .boolean_value = petta ? petta_semantics_boolean_value : atom_bool,
        .construct_value = petta ? petta_semantics_construct_value : atom_expr,
        .constructs_expression = petta
            ? petta_semantics_construct_value_is_expression
            : cetta_prepared_pure_constructs_expression_always,
        .opaque_value = petta ? petta_semantics_is_opaque_runtime_value : NULL,
        .register_view = petta
            ? petta_prepared_pure_register_view : cetta_prepared_pure_register_view,
        .pattern_view = petta ? petta_prepared_pure_pattern_view : NULL,
        .expression_view = prepared_pure_expression_view_for_language(language),
    };
}

static CettaOwnedExecutionStep prepared_pure_next_return(Space *space,
    CettaPreparedPureAnswerCursor *cursor, uint64_t transition_refill,
    CettaOwnedReturn *returned, CettaEvalCompletion *completion);

typedef struct {
    Arena captures;
    CettaPreparedPureProgram *program;
    CettaOwnedExecution execution;
    CettaPreparedPureAnswerCursor *cursor;
    Space *space;
    CettaLibraryContext *library;
    CettaLibPrologReadToken foreign;
    uint64_t admission_revision;
    uint64_t foreign_capability_revision;
    CettaLibraryMask active_mask;
    uint64_t transition_refill;
    EvalOwnedDemandAdapter adapter;
    bool captures_ready;
} EvalOwnedAnswers;

static bool eval_owned_answers_authority_current(const void *context) {
    const EvalOwnedAnswers *answers = context;
    /* The program's dependencies and the library revisions are one
     * observation of the shared space. */
    CETTA_SCOPED_SPACE_OBSERVE(owned_answers_authority, answers->space);
    CettaLibraryContext *library = answers->library;
    if (library != g_library_context || !cetta_prepared_pure_program_is_current(answers->program))
        return false;
    if (!library)
        return true;
    CettaLibPrologReadToken foreign = cetta_lib_prolog_read_token(library->lib_prolog);
    return library->active_mask == answers->active_mask &&
        cetta_library_petta_admission_revision(library) == answers->admission_revision &&
        foreign.instance_id == answers->foreign.instance_id &&
        foreign.revision == answers->foreign.revision &&
        (!library->lib_prolog || petta_libpl_capability_revision(library->lib_prolog) ==
                                answers->foreign_capability_revision);
}

static void eval_owned_answers_capture_authority(EvalOwnedAnswers *answers) {
    /* Read as the check reads it: under an observation Prolog's revisions
     * are the published ones. */
    CETTA_SCOPED_SPACE_OBSERVE(owned_answers_capture, answers->space);
    answers->library = g_library_context;
    if (answers->library) {
        answers->active_mask = answers->library->active_mask;
        answers->admission_revision = cetta_library_petta_admission_revision(answers->library);
        answers->foreign = cetta_lib_prolog_read_token(answers->library->lib_prolog);
        answers->foreign_capability_revision = answers->library->lib_prolog
            ? petta_libpl_capability_revision(answers->library->lib_prolog) : 0u;
    }
}

static CettaOwnedExecutionStep eval_owned_answers_next(void *context,
    CettaOwnedReturn *returned, CettaEvalCompletion *completion) {
    EvalOwnedAnswers *answers = context;
    return prepared_pure_next_return(answers->space, answers->cursor,
        answers->transition_refill, returned, completion);
}

static bool eval_owned_answers_final_is_current(void *context) {
    EvalOwnedAnswers *answers = context;
    return cetta_prepared_pure_answer_cursor_frontier_is_complete(answers->cursor);
}

static void eval_owned_answers_release(void *context) {
    EvalOwnedAnswers *answers = context;
    cetta_prepared_pure_answer_cursor_close(answers->cursor);
    answers->cursor = NULL;
}

static inline void eval_owned_answers_note_storage(const EvalOwnedAnswers *answers) {
#if CETTA_BUILD_WITH_RUNTIME_STATS
    CettaPreparedPureCursorStorage storage =
        cetta_prepared_pure_answer_cursor_storage(answers->cursor);
    cetta_runtime_stats_update_max(CETTA_RUNTIME_COUNTER_OWNED_EXECUTION_STORAGE_PEAK,
        storage.live_bytes + arena_accounted_live_bytes(&answers->captures));
#else
    (void)answers;
#endif
}

static void eval_owned_answers_close(EvalOwnedAnswers *answers) {
    cetta_owned_execution_cancel(&answers->execution);
    cetta_prepared_pure_program_free(answers->program);
    if (answers->captures_ready)
        arena_free(&answers->captures);
    memset(answers, 0, sizeof(*answers));
}

static bool eval_owned_answers_open(
    EvalOwnedAnswers *answers,
    Space *space, Atom *producer, const Bindings *environment, int fuel,
    EvalOwnedShape shape);
static inline __attribute__((always_inline)) bool eval_owned_answers_open_kernel(
    EvalOwnedAnswers *answers,
    Space *space, Atom *producer, const Bindings *environment, int fuel,
    EvalOwnedShape shape, bool observe_boundaries) {
    memset(answers, 0, sizeof(*answers));
    CettaLanguageId language = eval_current_language_id();
    if (!space || !producer || fuel >= 0 ||
        (language != CETTA_LANGUAGE_HE && language != CETTA_LANGUAGE_PETTA) ||
        g_eval_payload_transactional || observe_boundaries ||
        g_active_search_controller_requested || g_active_search_controller_auto ||
        petta_eval_machine_diagnostic_transition_limit() != 0u ||
        active_search_table_mode() != CETTA_TABLE_MODE_NONE ||
        hyperpose_atom_has_thread_local_resource(producer) ||
        atom_has_identity_grounded(producer))
        return false;
    arena_init_detached(&answers->captures);
    answers->captures_ready = true;
    arena_set_runtime_kind(&answers->captures, CETTA_ARENA_RUNTIME_KIND_SCRATCH);
    Atom *closed = environment
        ? bindings_apply_if_vars(environment, &answers->captures, producer)
        : producer;
    closed = closed ? atom_deep_copy(&answers->captures, closed) : NULL;
    if (!closed || atom_has_vars(closed) || closed->kind != ATOM_EXPR ||
        closed->expr.len == 0u || atom_has_identity_grounded(closed) ||
        hyperpose_atom_has_thread_local_resource(closed))
        goto declined;
    answers->space = space;
    answers->adapter = eval_owned_demand_adapter();
    EvalOwnedDemandAdapter *adapter = &answers->adapter;
    {
        /* The producer's admission, its arguments' normal forms and its
         * compilation read the program as one observation of the shared
         * space; the cursor checks the program's token again where it
         * continues. */
        CETTA_SCOPED_SPACE_DEFINITIONS(owned_producer_admission, space);
        if (!eval_owned_producer_admitted(space, closed, shape))
            goto declined;
        /* Only already-completed entry arguments cross this boundary. A source
         * expression requiring interpretation keeps the dialect's original path. */
        for (CettaExprIndex index = 1u; index < closed->expr.len; index++) {
            if (!atom_is_constructor_normal_form(space, &answers->captures,
                                                 closed->expr.elems[index], fuel))
                goto declined;
        }
        CettaPreparedPureSourceView source_view =
            prepared_pure_source_view_for_language(language, closed);
        answers->program = eval_owned_answer_program(space, closed, adapter, &source_view);
        if (!answers->program ||
            (language == CETTA_LANGUAGE_PETTA &&
             (!g_library_context || !petta_eval_machine_answer_program_admitted(
                 g_library_context, answers->program))))
            goto declined;
    }
    size_t scratch_budget = prepared_pure_nursery_budget_bytes();
    if (scratch_budget == 0u)
        scratch_budget = 256u * ARENA_BLOCK_SIZE;
    CettaPreparedPureAnswerCursorOptions options = {
        .limits = {
            .max_transitions = UINT64_MAX,
            .max_scratch_bytes = scratch_budget,
            .construct_allocation_bound = language == CETTA_LANGUAGE_PETTA
                ? petta_semantics_construct_value_allocation_bound
                : atom_expr_allocation_bound,
        },
        .unmatched_call = language == CETTA_LANGUAGE_HE
            ? CETTA_PREPARED_PURE_UNMATCHED_REDUCES_TO_ITSELF
            : CETTA_PREPARED_PURE_UNMATCHED_FAILS,
        .interrupt_poll = eval_prepared_pure_interrupt_poll,
        .interrupt_poll_interval = 64u,
        .allow_continuations = true,
        .continuation_current = eval_owned_answers_authority_current,
        .continuation_context = answers,
    };
    CettaPreparedPureAnswerCursor *cursor =
        cetta_prepared_pure_answer_cursor_open(answers->program, &options);
    cetta_prepared_pure_program_clear_closed_entry_call(answers->program);
    if (!cursor)
        goto declined;
    answers->cursor = cursor;
    eval_owned_answers_capture_authority(answers);
    cetta_owned_execution_init(&answers->execution, answers,
                              eval_owned_answers_next, eval_owned_answers_release);
    answers->execution.final_is_current = eval_owned_answers_final_is_current;
    /* Entry values already live in captures until after the cursor closes.
     * Its frontier can borrow them without copying the whole input again. */
    cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_OWNED_EXECUTION_ADMISSION);
    return true;
declined:
    eval_owned_answers_close(answers);
    return false;
}

CETTA_PREPARED_ENTRY(bool, eval_owned_answers_open,
    (EvalOwnedAnswers *answers,
    Space *space, Atom *producer, const Bindings *environment, int fuel,
    EvalOwnedShape shape),
    (answers, space, producer, environment, fuel, shape))

typedef struct {
    EvalOwnedAnswers *answers;
    Arena *arena;
    Atom *resumption;
    Atom *hole;
    const Bindings *captures;
    CettaOwnedReturnConsumer consume;
    void *consumer;
    bool ok;
} EvalOwnedResidual;

static Atom *eval_owned_residual_import(void *context, Atom *value) {
    return atom_deep_copy_session_copy(context, value);
}

static Atom *eval_owned_prime_captures(EvalOwnedResidual *residual,
        Atom *continuation, Bindings *environment) {
    BindingsIterator iterator={.bindings=residual->captures};
    Binding capture;
    while (continuation && residual->captures && bindings_iterator_next(&iterator,&capture)) {
        Atom *port=capture.name_key
            ? atom_var_with_name_key(residual->arena,capture.name_key,capture.var_id)
            : atom_var_with_id(residual->arena,"__captured",capture.var_id);
        Atom *value=binding_value_materialize(residual->arena,capture.value);
        continuation=port && value ? prime_substitute_returned_value(
            residual->arena,continuation,port,value,environment,CETTA_CALL_RESULT_COMPLETED_VALUE) : NULL;
    }
    return continuation;
}

/* An ordinary residual worker retains its body, bindings and answer images.
 * Values are materialized at the same publication boundary as the former
 * recursive residual interpreter, not when a source packet changes workers. */
typedef struct {
    EvalOwnedResidual *residual;
    Atom *body;
    const Bindings *bindings;
    OutcomeSet values;
    CettaCount position;
    CettaEvalCompletion completion;
    BindingsBuilder selected;
    bool owns_selected;
    /* A Prime continuation's environment may gain the returned value's need
     * cell while the value is substituted into its body. */
    Bindings selected_env;
    bool owns_selected_env;
    bool started;
    bool caller_entry;
    bool normalize_result;
} EvalOwnedResidualWork;

/* Establish the private result image before either residual caller can
 * consume it. One child episode preserves completion even without an outer
 * tracker, and settles only the source work actually performed. */
static CettaEvalCompletion eval_owned_residual_evaluate(
        EvalOwnedResidual *residual, Atom *body, const Bindings *bindings,
        bool caller_entry, bool normalize_result, OutcomeSet *values) {
    __attribute__((cleanup(eval_gc_external_owner_guard_leave)))
    EvalGcExternalOwnerGuard borrowed = {0};
    eval_gc_external_owner_guard_enter(&borrowed);
    __attribute__((cleanup(petta_host_branch_leave)))
    PettaHostBranchGuard branch = petta_host_branch_enter();
    CettaEvalEpisode episode;
    eval_completion_child_begin(&episode);
    if (caller_entry)
        eval_for_caller(residual->answers->space, residual->arena, NULL,
            body, -1, bindings, normalize_result, values);
    else
        metta_call_with_env(residual->answers->space, residual->arena,
            body, NULL, -1, bindings, values);
    return eval_completion_child_end(&episode);
}

/* The source evaluator has established these atoms as values. Projection
 * retains each atom's context and obligations; it never executes the value. */
static inline CettaOwnedExecutionStep eval_owned_residual_project(
        EvalOwnedResidual *residual, Outcome *outcome,
        CettaOwnedReturn *returned, CettaEvalCompletion *completion) {
    eval_take_answer(outcome);
    Atom *value = outcome_atom_materialize(residual->arena, outcome);
    if (!value) {
        cetta_eval_completion_record(completion, CETTA_EVAL_INCOMPLETE_HOST_FAILURE);
        return CETTA_OWNED_EXECUTION_INTERRUPTED;
    }
    if (atom_is_legacy_empty_sentinel(value))
        return CETTA_OWNED_EXECUTION_PAUSED;
    CettaCallOutcome projected=outcome->delayed
        ?cetta_call_suspended(value,outcome->delayed):cetta_call_value(value);
    if(!outcome->delayed)projected.result_form=outcome->result_form;
    *returned = (CettaOwnedReturn){.outcome=projected,
        .environment = &outcome->env};
    return CETTA_OWNED_EXECUTION_RETURN;
}

static CettaOwnedExecutionStep eval_owned_residual_next(void *context,
        CettaOwnedReturn *returned, CettaEvalCompletion *completion) {
    EvalOwnedResidualWork *work = context;
    if (!work->started) {
        work->started = true;
        work->completion = eval_owned_residual_evaluate(work->residual,
            work->body, work->bindings, work->caller_entry,
            work->normalize_result, &work->values);
    }
    /* An interrupted buffered producer has no published occurrence. Its
     * effects remain entered, while the private value prefix is retired. */
    if (work->completion != CETTA_EVAL_COMPLETE) {
        cetta_eval_completion_record(completion, work->completion);
        return CETTA_OWNED_EXECUTION_INTERRUPTED;
    }
    if (work->position == work->values.len)
        return CETTA_OWNED_EXECUTION_COMPLETE;
    Outcome *outcome = &work->values.items[work->position++];
    CettaOwnedExecutionStep step = eval_owned_residual_project(
        work->residual, outcome, returned, completion);
    if (step == CETTA_OWNED_EXECUTION_RETURN && work->normalize_result &&
        !outcome->delayed &&
        outcome->result_form == CETTA_CALL_RESULT_EXPRESSION)
        returned->outcome.result_form = CETTA_CALL_RESULT_COMPLETED_VALUE;
    return step;
}

static void eval_owned_residual_release(void *context) {
    EvalOwnedResidualWork *work = context;
    outcome_set_free(&work->values);
    if (work->owns_selected) {
        bindings_builder_free(&work->selected);
        work->owns_selected = false;
    }
    if (work->owns_selected_env) {
        bindings_free(&work->selected_env);
        work->owns_selected_env = false;
    }
}

static void eval_owned_residual_open(EvalOwnedResidualWork *work,
        EvalOwnedResidual *residual, Atom *body, const Bindings *bindings,
        CettaOwnedExecution *execution) {
    *work = (EvalOwnedResidualWork){.residual = residual, .body = body,
        .bindings = bindings};
    outcome_set_init(&work->values);
    cetta_owned_execution_init(execution, work, eval_owned_residual_next,
                               eval_owned_residual_release);
}

typedef struct {
    EvalOwnedResidual *residual;
    EvalOwnedResidualWork child;
    EvalOwnedResidualWork normalization;
    CettaOwnedBind normalized_bind;
} EvalOwnedResidualBind;

static bool eval_owned_residual_continue_ready(void *context,
        const CettaOwnedReturn *returned, CettaOwnedExecution *execution, bool normalized) {
    EvalOwnedResidualBind *bind = context;
    EvalOwnedResidual *residual = bind->residual;
    CettaCallResultForm form = returned->outcome.result_form;
    /* This adapter has no delay service. A conditional row cannot run its
     * caller as though its conditions were discharged, nor retry its source. */
    if (returned->outcome.delayed ||
        (form != CETTA_CALL_RESULT_EXPRESSION &&
         form != CETTA_CALL_RESULT_COMPLETED_VALUE)) {
        eval_mark_interrupted(CETTA_EVAL_INCOMPLETE_HOST_FAILURE);
        residual->ok = false;
        return false;
    }
    Atom *value = returned->outcome.term;
    CettaOwnedExecution proposed;
    if (eval_current_language_id() == CETTA_LANGUAGE_PRIME) {
        /* The returned value is substituted into the caller as a completed
         * value; its expression-shaped hole must not reactivate it. */
        eval_owned_residual_open(&bind->child, residual, NULL, NULL, &proposed);
        if (!bindings_clone(&bind->child.selected_env, returned->environment)) {
            residual->ok = false;
            cetta_owned_execution_cancel(&proposed);
            eval_mark_incomplete(CETTA_EVAL_INCOMPLETE_CAPACITY);
            return false;
        }
        bind->child.owns_selected_env = true;
        Atom *continuation = prime_substitute_returned_value(
            residual->arena, residual->resumption, residual->hole, value,
            &bind->child.selected_env, form);
        continuation=eval_owned_prime_captures(residual,continuation,&bind->child.selected_env);
        if (!continuation) {
            residual->ok = false;
            cetta_owned_execution_cancel(&proposed);
            return false;
        }
        bind->child.body = continuation;
        bind->child.bindings = &bind->child.selected_env;
        bind->child.caller_entry = true;
        *execution = proposed;
        return true;
    }
    /* HE already has an explicit completed-value representation. Copy the
     * mark onto the returned value; never mutate the producer's syntax. */
    if (form == CETTA_CALL_RESULT_COMPLETED_VALUE &&
        eval_current_language_id() == CETTA_LANGUAGE_HE) {
        value=he_answer_as_value(residual->arena,value);
        if (!value) {
            residual->ok=false;eval_mark_incomplete(CETTA_EVAL_INCOMPLETE_CAPACITY);
            return false;
        }
    }
    /* Other source adapters retain their existing admission boundary. */
    if (eval_current_language_id() != CETTA_LANGUAGE_HE &&
        !normalized && form == CETTA_CALL_RESULT_COMPLETED_VALUE &&
        !atom_is_constructor_normal_form(
            residual->answers->space, residual->arena, value, -1)) {
        eval_mark_interrupted(CETTA_EVAL_INCOMPLETE_HOST_FAILURE);
        residual->ok = false;
        return false;
    }
    eval_owned_residual_open(&bind->child, residual, residual->resumption,
                             NULL, &proposed);
    if (!bindings_builder_init(&bind->child.selected, returned->environment))
        goto refused;
    bind->child.owns_selected = true;
    BindingsIterator captures = {.bindings = residual->captures};
    Binding capture;
    while (residual->captures && bindings_iterator_next(&captures, &capture)) {
        Atom *captured=binding_value_materialize(residual->arena,capture.value);
        if (eval_current_language_id()==CETTA_LANGUAGE_HE)
            captured=he_answer_as_value(residual->arena,captured);
        if (!captured || !bindings_builder_add_id_fresh(&bind->child.selected,
                capture.var_id, capture.spelling, captured)) goto refused;
    }
    if (!bindings_builder_add_var_fresh(&bind->child.selected,
            residual->hole,value)) goto refused;
    bind->child.bindings = bindings_builder_bindings(&bind->child.selected);
    if (form == CETTA_CALL_RESULT_EXPRESSION) {
        /* Source syntax is inserted before the caller interprets it. A
         * completed value instead stays in its ready binding below. */
        bind->child.body = bindings_apply_if_vars(bind->child.bindings,
            residual->arena, residual->resumption);
        if (!bind->child.body)
            goto refused;
    }
    *execution = proposed;
    return true;
refused:
    residual->ok = false;
    cetta_owned_execution_cancel(&proposed);
    eval_mark_incomplete(CETTA_EVAL_INCOMPLETE_CAPACITY);
    return false;
}

/* Normalization executes only the newly returned source. Captured values
 * join its earned answers afterward, so they never become source again. */
static bool eval_owned_residual_normalized(void *context,
        const CettaOwnedReturn *returned,CettaOwnedExecution *execution) {
    return eval_owned_residual_continue_ready(context,returned,execution,true);
}

static bool eval_owned_residual_continue(void *context,
        const CettaOwnedReturn *returned,CettaOwnedExecution *execution) {
    EvalOwnedResidualBind *bind=context;
    if (eval_current_language_id()!=CETTA_LANGUAGE_PRIME &&
        returned->outcome.kind==CETTA_CALL_VALUE && !returned->outcome.delayed &&
        returned->outcome.result_form==CETTA_CALL_RESULT_EXPRESSION) {
        CettaOwnedExecution producer={0};
        eval_owned_residual_open(&bind->normalization,bind->residual,
            returned->outcome.term,returned->environment,&producer);
        bind->normalization.caller_entry=true;
        bind->normalization.normalize_result=true;
        if (cetta_owned_bind_open(execution,&bind->normalized_bind,&producer,
                eval_owned_residual_normalized,bind)) return true;
        cetta_owned_execution_cancel(&producer);
        bind->residual->ok=false;
        eval_mark_incomplete(CETTA_EVAL_INCOMPLETE_CAPACITY);
        return false;
    }
    return eval_owned_residual_continue_ready(context,returned,execution,false);
}

static bool eval_owned_residual_body(Atom *body, const Bindings *bindings,
                                    void *context);

/* The ordinary evaluator owns a declined equation body. Its already-decoded
 * caller becomes an owned child computation. Source acceptance and context
 * retirement are shared with compiled workers. Explicit source/child owners
 * replace the local recursive publication loop. */
static bool eval_owned_residual_body(Atom *body, const Bindings *bindings,
                                    void *context) {
    EvalOwnedResidual *residual = context;
    if (!residual->resumption) {
        /* A whole-call collector over values is the native leaf. No child
         * computation or resumable ownership boundary is needed here. */
        OutcomeSet values;
        outcome_set_init(&values);
        CettaEvalCompletion completion = eval_owned_residual_evaluate(
            residual, body, bindings, false, false, &values);
        for (CettaCount index = 0u; completion == CETTA_EVAL_COMPLETE &&
                residual->ok && index < values.len; index++) {
            CettaOwnedReturn returned;
            CettaOwnedExecutionStep step = eval_owned_residual_project(
                residual, &values.items[index], &returned, &completion);
            if (step == CETTA_OWNED_EXECUTION_RETURN)
                residual->ok = residual->consume(residual->consumer, &returned);
        }
        if (completion != CETTA_EVAL_COMPLETE) {
            eval_mark_incomplete(completion);
            residual->ok = false;
        }
        outcome_set_free(&values);
        return residual->ok && !eval_unwinding();
    }
    EvalOwnedResidualWork source;
    CettaOwnedExecution producer, execution;
    eval_owned_residual_open(&source, residual, body, bindings, &producer);
    EvalOwnedResidualBind child = {.residual = residual};
    CettaOwnedBind bind;
    if (!cetta_owned_bind_open(&execution, &bind, &producer,
                              eval_owned_residual_continue, &child)) {
        cetta_owned_execution_cancel(&producer);
        residual->ok = false;
        return false;
    }
    CettaOwnedExecutionStep step;
    do {
        step = cetta_owned_execution_sequence(&execution, UINT64_MAX,
            residual->consume, residual->consumer);
    } while (step == CETTA_OWNED_EXECUTION_PAUSED && !execution.has_pending);
    CettaEvalCompletion completion = execution.completion;
    cetta_owned_execution_cancel(&execution);
    if (completion != CETTA_EVAL_COMPLETE)
        eval_mark_incomplete(completion);
    residual->ok = step == CETTA_OWNED_EXECUTION_COMPLETE &&
                   completion == CETTA_EVAL_COMPLETE;
    return residual->ok && !eval_unwinding();
}

/* Transfer just the undelivered frontier, innermost first. Accepted returns
 * never re-enter the producer. Stale authority and cancellation are terminal
 * observations, never ordinary exhaustion or permission to read retained code. */
static bool eval_owned_answers_finish_residual(EvalOwnedAnswers *answers,
    CettaOwnedReturnConsumer consume, void *consumer) {
    CettaOwnedExecution *execution = &answers->execution;
    if (execution->stop == CETTA_OWNED_EXECUTION_COMPLETE)
        return true;
    if (execution->stop != CETTA_OWNED_EXECUTION_HANDOFF ||
        execution->completion == CETTA_EVAL_INCOMPLETE_INVALIDATED ||
        !eval_owned_answers_authority_current(answers)) {
        if (execution->completion != CETTA_EVAL_COMPLETE)
            eval_mark_incomplete(execution->completion);
        return false;
    }
    CettaPreparedPureAnswerCursor *cursor = answers->cursor;
    cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_OWNED_EXECUTION_RESIDUAL);
    size_t count = cetta_prepared_pure_answer_cursor_frame_count(cursor);
    CettaReadPath reads = eval_reads_place();
    for (size_t index = count; index-- > 0u;) {
        CettaPreparedPureAnswerFrame frame;
        if (!cetta_prepared_pure_answer_cursor_frame(cursor, index, &frame))
            return false;
        if (frame.next_ordinal >= frame.equation_count)
            continue;
        Arena arena;
        arena_init_detached(&arena);
        Bindings captures;
        bindings_init(&captures);
        arena_set_runtime_kind(&arena, CETTA_ARENA_RUNTIME_KIND_SCRATCH);
        AtomDeepCopySession *copy = atom_deep_copy_session_new(&arena);
        Atom *query = atom_expr_builder_begin(&arena, frame.arity + 1u);
        bool ok = copy && query;
        if (ok)
            query->expr.elems[0] = atom_symbol_id(&arena, frame.head);
        for (uint32_t argument = 0u; ok && argument < frame.arity; argument++) {
            query->expr.elems[argument + 1u] =
                atom_deep_copy_session_copy(copy, frame.arguments[argument]);
            ok = query->expr.elems[argument + 1u] != NULL;
        }
        query = ok ? atom_expr_builder_finish(&arena, query) : NULL;
        EvalOwnedResidual residual = {
            .answers = answers, .arena = &arena, .consume = consume,
            .consumer = consumer, .captures = &captures, .ok = query != NULL,
        };
        if (residual.ok && frame.resumes_continuation) {
            residual.hole = atom_var_with_id(&arena, "__owned_return", fresh_var_id());
            residual.ok = residual.hole &&
                cetta_prepared_pure_answer_cursor_frame_resumption(
                    cursor, index, &arena, residual.hole,
                    eval_owned_residual_import, copy, &captures, &residual.resumption);
        }
        atom_deep_copy_session_free(copy);
        for (uint32_t ordinal = frame.next_ordinal;
             residual.ok && ordinal < frame.equation_count; ordinal++) {
            Atom *equation = cetta_prepared_pure_answer_cursor_frame_equation(
                cursor, index, ordinal);
            if (!equation) {
                residual.ok = false;
                eval_mark_incomplete(CETTA_EVAL_INCOMPLETE_INVALIDATED);
                break;
            }
            eval_reads_go(reads);
            (void)query_equation_visit(equation, query, &arena,
                eval_owned_residual_body, &residual);
            if (eval_unwinding()) residual.ok = false;
        }
        ok = residual.ok;
        bindings_free(&captures);
        arena_free(&arena);
        if (!ok)
            return false;
    }
    execution->stop = CETTA_OWNED_EXECUTION_COMPLETE;
    execution->completion = CETTA_EVAL_COMPLETE;
    return true;
}

typedef struct {
    PettaMachineBorrowedItemConsumer consume;
    void *context;
    EvalOwnedAnswers *answers;
} EvalOwnedItemConsumer;

static bool eval_owned_consume_item(void *context, const CettaOwnedReturn *returned) {
    EvalOwnedItemConsumer *consumer = context;
    eval_owned_answers_note_storage(consumer->answers);
    bool accepted = returned->outcome.kind == CETTA_CALL_VALUE &&
           returned->outcome.result_form == CETTA_CALL_RESULT_COMPLETED_VALUE &&
           !returned->outcome.delayed &&
           consumer->consume(consumer->context, returned->outcome.term);
    if (accepted)
        cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_OWNED_EXECUTION_RETURN);
    return accepted;
}

static bool eval_owned_count_item(void *context, Atom *value) {
    uint64_t *count = context;
    (void)value;
    if (*count >= INT64_MAX)
        return false;
    (*count)++;
    return true;
}

static PreparedFoldResult eval_owned_collapsed_consume(
    Space *space, Atom *collapsed, const Bindings *environment, int fuel,
    PettaMachineBorrowedItemConsumer consume, void *context) {
    if (!collapsed || !expr_head_is_id(collapsed, g_builtin_syms.collapse) ||
        expr_nargs(collapsed) != 1u)
        return PREPARED_FOLD_NOT_APPLICABLE;
    EvalOwnedAnswers answers;
    if (!eval_owned_answers_open(&answers, space, expr_arg(collapsed, 0u),
                                 environment, fuel, EVAL_OWNED_DATA))
        return PREPARED_FOLD_NOT_APPLICABLE;
    EvalOwnedItemConsumer consumer = {consume, context, &answers};
    CettaOwnedExecutionStep step = cetta_owned_execution_sequence(
        &answers.execution, UINT64_MAX, eval_owned_consume_item, &consumer);
    bool complete = step == CETTA_OWNED_EXECUTION_COMPLETE ||
        eval_owned_answers_finish_residual(&answers, eval_owned_consume_item, &consumer);
#if CETTA_BUILD_WITH_RUNTIME_STATS
    CettaPreparedPureCursorStorage storage =
        cetta_prepared_pure_answer_cursor_storage(answers.cursor);
    cetta_runtime_stats_add(CETTA_RUNTIME_COUNTER_OWNED_EXECUTION_COPY_BYTES,
        storage.copied_bytes);
#endif
    if (complete)
        cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_OWNED_EXECUTION_COMMIT);
    eval_owned_answers_close(&answers);
    return complete ? PREPARED_FOLD_VALUE : PREPARED_FOLD_INTERRUPTED;
}

typedef struct {
    EvalOwnedAnswers *answers;
    CettaPreparedPureProgram *step;
    Arena carry[2];
    Arena nursery;
    ArenaMark carry_origin[2];
    ArenaMark nursery_origin;
    Atom *accumulator;
    unsigned active;
} EvalOwnedFold;

static bool eval_owned_fold_return(void *context, const CettaOwnedReturn *returned) {
    EvalOwnedFold *fold = context;
    eval_owned_answers_note_storage(fold->answers);
    if (returned->outcome.kind != CETTA_CALL_VALUE ||
        returned->outcome.result_form != CETTA_CALL_RESULT_COMPLETED_VALUE ||
        returned->outcome.delayed)
        return false;
    arena_reset(&fold->nursery, fold->nursery_origin);
    CettaCallOutcome completed = {0};
    bool step_current = false;
    {
        /* Each step reads its program's dependencies as one observation of
         * the shared space. */
        CETTA_SCOPED_SPACE_OBSERVE(owned_fold_step_authority, fold->answers ? fold->answers->space : NULL);
        step_current = cetta_prepared_pure_program_is_current(fold->step);
    }
    CettaEvalCompletion completion = CETTA_EVAL_COMPLETE;
    bool executed = step_current &&
        cetta_prepared_pure_program_execute_controlled(fold->step, &fold->nursery,
            fold->accumulator, returned->outcome.term,
            eval_prepared_pure_interrupt_poll, NULL, &completed, &completion);
    if (completion != CETTA_EVAL_COMPLETE) eval_mark_interrupted(completion);
    if (!executed || completion != CETTA_EVAL_COMPLETE || completed.kind != CETTA_CALL_VALUE ||
        completed.result_form != CETTA_CALL_RESULT_COMPLETED_VALUE ||
        !completed.term || atom_is_error(completed.term))
        return false;
    Atom *candidate = completed.term;
    unsigned destination = fold->active ^ 1u;
    arena_reset(&fold->carry[destination], fold->carry_origin[destination]);
    Atom *owned = atom_deep_copy(&fold->carry[destination], candidate);
    if (!owned)
        return false;
    arena_reset(&fold->carry[fold->active], fold->carry_origin[fold->active]);
    fold->accumulator = owned;
    fold->active = destination;
    cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_OWNED_EXECUTION_FOLD_STEP);
    cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_OWNED_EXECUTION_RETURN);
#if CETTA_BUILD_WITH_RUNTIME_STATS
    CettaPreparedPureCursorStorage storage = cetta_prepared_pure_answer_cursor_storage(
        fold->answers->cursor);
    cetta_runtime_stats_update_max(CETTA_RUNTIME_COUNTER_OWNED_EXECUTION_STORAGE_PEAK,
        storage.live_bytes + arena_accounted_live_bytes(&fold->answers->captures) +
        arena_accounted_live_bytes(&fold->carry[0]) +
        arena_accounted_live_bytes(&fold->carry[1]) +
        arena_accounted_live_bytes(&fold->nursery));
#endif
    return true;
}

typedef struct {
    Arena *arena;
    Atom **items;
    size_t len, cap;
} EvalOwnedTail;

static bool eval_owned_tail_return(void *context, const CettaOwnedReturn *returned) {
    EvalOwnedTail *tail = context;
    if (returned->outcome.kind != CETTA_CALL_VALUE || returned->outcome.delayed ||
        returned->outcome.result_form != CETTA_CALL_RESULT_COMPLETED_VALUE)
        return false;
    if (tail->len == tail->cap) {
        size_t cap = tail->cap ? tail->cap * 2u : 16u;
        if (cap < tail->cap || cap > SIZE_MAX / sizeof(*tail->items))
            return false;
        tail->items = cetta_realloc(tail->items, cap * sizeof(*tail->items));
        tail->cap = cap;
    }
    Atom *value = atom_deep_copy(tail->arena, returned->outcome.term);
    if (!value)
        return false;
    tail->items[tail->len++] = value;
    return true;
}

/* Direct sequencing of a numeric producer and a single-result lexical fold.
 * A declined step retains its pending item and prior accumulator. Only the
 * undelivered suffix is materialized for the canonical fold; the original
 * producer and accepted prefix are never restarted. */
static bool eval_owned_collapsed_fold(Space *space, Arena *arena, Atom *collapsed,
    Atom *initial, Atom *accumulator_binder, Atom *item_binder, Atom *body,
    const Bindings *environment, int fuel, CettaCallOutcome *result) {
    if (!collapsed || !expr_head_is_id(collapsed, g_builtin_syms.collapse) ||
        expr_nargs(collapsed) != 1u || !initial || !body ||
        !accumulator_binder || accumulator_binder->kind != ATOM_VAR ||
        !item_binder || item_binder->kind != ATOM_VAR ||
        var_id_eq(accumulator_binder->var_id, item_binder->var_id) || !result)
        return false;
    Atom *closed_initial = environment
        ? bindings_apply_if_vars(environment, arena, initial) : initial;
    Atom *closed_body = environment
        ? bindings_apply_if_vars(environment, arena, body) : body;
    EvalOwnedParameter variables[2] = {
        {accumulator_binder->var_id, EVAL_OWNED_NUMBER},
        {item_binder->var_id, EVAL_OWNED_NUMBER},
    };
    EvalOwnedAdmission admission = {.space = space};
    bool safe = false;
    {
        /* The body's shape is read from the program against one read
         * token: one observation of the shared space. */
        CETTA_SCOPED_SPACE_OBSERVE(owned_fold_admission, space);
        admission.read = space_read_token(space);
        safe = eval_owned_is_number(closed_initial) &&
            eval_owned_shape(&admission, closed_body, variables, 2u,
                              EVAL_OWNED_NUMBER, 0u) &&
            space_read_token_is_current(admission.read);
    }
    free(admission.heads);
    if (!safe)
        return false;
    EvalOwnedAnswers answers;
    if (!eval_owned_answers_open(&answers, space, expr_arg(collapsed, 0u),
                                  environment, fuel, EVAL_OWNED_NUMBER))
        return false;
    closed_body = atom_deep_copy(&answers.captures, closed_body);
    EvalOwnedDemandAdapter *adapter = &answers.adapter;
    CettaGsltPureCallMode mode = CETTA_GSLT_PURE_CALL_CALL_BY_NEED;
    CettaPreparedPureSourceView source_view =
        prepared_pure_source_view_for_language(adapter->language, body);
    CettaPreparedPureProgram *step = NULL;
    {
        /* Compilation reads the step's equations and declarations, and the
         * program token each step validates, in one observation. */
        CETTA_SCOPED_SPACE_OBSERVE(owned_fold_step_compilation, space);
        step = cetta_prepared_pure_program_compile(
            space, closed_body, variables[0].variable, variables[1].variable, mode,
            adapter->boolean_value, adapter->construct_value,
            adapter->constructs_expression, adapter->opaque_value,
            adapter->register_view, adapter->expression_view, adapter->pattern_view,
            &source_view,
            active_composition_uses_total_structural_eq(),
            prepared_pure_match_decision_semantics(mode));
    }
    if (!step) {
        eval_owned_answers_close(&answers);
        return false;
    }
    EvalOwnedFold fold = {.answers = &answers, .step = step};
    for (unsigned index = 0u; index < 2u; index++) {
        arena_init_detached(&fold.carry[index]);
        arena_set_runtime_kind(&fold.carry[index], CETTA_ARENA_RUNTIME_KIND_SURVIVOR);
        fold.carry_origin[index] = arena_mark(&fold.carry[index]);
    }
    arena_init_detached(&fold.nursery);
    arena_set_runtime_kind(&fold.nursery, CETTA_ARENA_RUNTIME_KIND_SCRATCH);
    fold.nursery_origin = arena_mark(&fold.nursery);
    fold.accumulator = atom_deep_copy(&fold.carry[0], closed_initial);
    CettaOwnedExecutionStep stop = fold.accumulator
        ? cetta_owned_execution_sequence(&answers.execution, UINT64_MAX,
                                         eval_owned_fold_return, &fold)
        : CETTA_OWNED_EXECUTION_INTERRUPTED;
    bool complete = stop == CETTA_OWNED_EXECUTION_COMPLETE;
    *result = cetta_call_interrupted();
    if (complete) {
        *result = cetta_call_completed_value(atom_deep_copy(arena, fold.accumulator));
        cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_OWNED_EXECUTION_COMMIT);
    } else if (!eval_unwinding() && !eval_cancel_check() &&
               (stop == CETTA_OWNED_EXECUTION_PAUSED ||
                stop == CETTA_OWNED_EXECUTION_HANDOFF)) {
        EvalOwnedTail tail = {.arena = arena};
        if (stop == CETTA_OWNED_EXECUTION_PAUSED)
            stop = cetta_owned_execution_sequence(&answers.execution, UINT64_MAX,
                                                   eval_owned_tail_return, &tail);
        bool finished = stop == CETTA_OWNED_EXECUTION_COMPLETE ||
            eval_owned_answers_finish_residual(&answers, eval_owned_tail_return, &tail);
        if (finished) {
            Atom *items = atom_expr(arena, tail.items, tail.len);
            Atom *accumulator = atom_deep_copy(arena, fold.accumulator);
            Atom *elements[6] = {atom_symbol_id(arena, g_builtin_syms.foldl_atom),
                items, accumulator, accumulator_binder, item_binder,
                atom_deep_copy(arena, closed_body)};
            *result = cetta_call_value(atom_expr(arena, elements, 6u));
        }
        free(tail.items);
    }
    if (result->kind == CETTA_CALL_INTERRUPTED && !eval_unwinding())
        eval_mark_incomplete(answers.execution.completion != CETTA_EVAL_COMPLETE
            ? answers.execution.completion : CETTA_EVAL_INCOMPLETE_HOST_FAILURE);
#if CETTA_BUILD_WITH_RUNTIME_STATS
    CettaPreparedPureCursorStorage storage =
        cetta_prepared_pure_answer_cursor_storage(answers.cursor);
    cetta_runtime_stats_add(CETTA_RUNTIME_COUNTER_OWNED_EXECUTION_COPY_BYTES,
                            storage.copied_bytes);
#endif
    cetta_prepared_pure_program_free(step);
    arena_free(&fold.nursery);
    arena_free(&fold.carry[1]);
    arena_free(&fold.carry[0]);
    eval_owned_answers_close(&answers);
    return true;
}

/* Ordinary completion of a retained prepared invocation result. */
typedef struct PreparedNativeContinuation PreparedNativeContinuation;
static PreparedNativeContinuation *prepared_native_continuation_new(
    Space *space, Arena *arena, CettaPreparedPureAnswerCursor *cursor,
    const CettaOwnedReturn *returned);
static CettaOwnedExecutionStep prepared_native_continuation_next(
    PreparedNativeContinuation *work, CettaOwnedReturn *returned,
    CettaEvalCompletion *completion);
static void prepared_native_continuation_free(PreparedNativeContinuation *work);

typedef struct {
    Arena arena;
    EvalOwnedAnswers answers;
    EvalOwnedResidual residual;
    EvalOwnedResidualWork values;
    CettaInvocation invocation;
    Atom *arguments[64];
    CettaCallOutcome packet;
    CettaCallReturnCursor terminal;
    Bindings empty;
    const Bindings *environment;
    bool entered;
    bool started;
    bool has_terminal;
    PreparedNativeContinuation *continuation;
} PreparedNativeCompletion;

static CettaOwnedExecutionStep prepared_native_completion_next(void *context,
        CettaOwnedReturn *returned, CettaEvalCompletion *completion) {
    PreparedNativeCompletion *work = context;
    if (work->continuation) {
        cetta_eval_completion_record(completion, work->values.completion);
        CettaOwnedExecutionStep step = prepared_native_continuation_next(
            work->continuation, returned, completion);
        cetta_eval_completion_record(completion, work->values.completion);
        return step == CETTA_OWNED_EXECUTION_COMPLETE && *completion != CETTA_EVAL_COMPLETE
            ? CETTA_OWNED_EXECUTION_INTERRUPTED : step;
    }
    if (!work->started) {
        work->started = true;
        __attribute__((cleanup(eval_gc_external_owner_guard_leave)))
        EvalGcExternalOwnerGuard borrowed = {0};
        eval_gc_external_owner_guard_enter(&borrowed);
        /* Invocation and delivery are one owned computation. The enclosing
         * diagnostic is settled separately from this phase's actual cause. */
        CettaEvalEpisode native;
        eval_completion_child_begin(&native);
        if (native.interrupted)
            goto native_finished;
        CettaCallOutcome packet = work->packet;
        if (!work->entered) {
            CettaExprLen arity;
            if (!cetta_invocation_arity(&work->invocation, &arity) || arity > UINT32_MAX) {
                eval_mark_interrupted(CETTA_EVAL_INCOMPLETE_HOST_FAILURE);
                goto native_finished;
            }
            EvalNativeCallPlan plan = {work->invocation.head.skeleton,
                (uint32_t)arity, EVAL_NATIVE_CLOSED_READY_ARGUMENTS};
            CettaEvalEpisode invocation_episode;
            eval_completion_child_begin(&invocation_episode);
            bool handled = !invocation_episode.interrupted &&
                eval_native_callee_admitted(work->answers.space, plan.head, arity,
                    EVAL_NATIVE_CLOSED_READY_ARGUMENTS) &&
                eval_native_invocation_on(work->answers.space, &work->arena,
                    &plan, &work->invocation, NULL, work->environment, -1, &packet);
            cetta_eval_completion_record(&work->values.completion,
                eval_completion_child_end(&invocation_episode));
            if (!handled && work->values.completion != CETTA_EVAL_COMPLETE) {
                packet = cetta_call_interrupted();
            } else if (!handled) {
                /* No definition or native owns this internal head. Its ready
                 * operands remain data in the unknown application. */
                packet = cetta_call_completed_value(
                    cetta_invocation_materialize(&work->arena, &work->invocation));
            }
            Atom *raised = petta_eval_take_raise();
            if (raised)
                packet = cetta_call_raised(raised);
        }
        if (native.completion != CETTA_EVAL_COMPLETE)
            goto native_finished;
        if (!cetta_call_outcome_shape_valid(packet)) {
            eval_mark_interrupted(CETTA_EVAL_INCOMPLETE_HOST_FAILURE);
            goto native_finished;
        }
        if (packet.kind == CETTA_CALL_RAISED || packet.kind == CETTA_CALL_INTERRUPTED) {
            work->has_terminal = true;
            work->terminal = (CettaCallReturnCursor){.outcome = packet,
                .environment = work->environment};
        } else {
            Atom *expression = NULL;
            if (!sequence_native_call(work->answers.space, &work->arena, packet,
                    false, NULL, work->environment, &work->values.values, &expression) && expression)
                eval_for_caller(work->answers.space, &work->arena, NULL,
                    expression, -1, work->environment, false, &work->values.values);
            Atom *raised = petta_eval_take_raise();
            if (raised) {
                work->has_terminal = true;
                work->terminal = (CettaCallReturnCursor){.outcome = cetta_call_raised(raised)};
            }
        }
native_finished:
        cetta_eval_completion_record(&work->values.completion,
            eval_completion_child_end(&native));
    }
    if (work->values.completion != CETTA_EVAL_COMPLETE) {
        cetta_eval_completion_record(completion, work->values.completion);
        return CETTA_OWNED_EXECUTION_INTERRUPTED;
    }
    if (work->has_terminal) {
        cetta_eval_completion_record(completion, work->values.completion);
        return cetta_call_return_next(&work->terminal, returned, completion);
    }
    return eval_owned_residual_next(&work->values, returned, completion);
}

static void prepared_native_completion_release(void *context) {
    PreparedNativeCompletion *work = context;
    prepared_native_continuation_free(work->continuation);
    eval_owned_residual_release(&work->values);
    bindings_free(&work->empty);
    arena_free(&work->arena);
    free(work);
}

static bool prepared_native_completion_open(Space *space,
        CettaPreparedPureAnswerCursor *cursor,
        const CettaInvocation *invocation, bool entered,
        const CettaOwnedReturn *returned, CettaEvalCompletion producer_completion,
        CettaOwnedExecution *execution,
        bool *completes_callers) {
    *completes_callers = false;
    if (entered && !returned)
        return false;
    bool contextual = entered &&
        (cetta_prepared_pure_answer_cursor_owns_native_frontier(cursor) ||
         returned->outcome.kind == CETTA_CALL_SUSPENDED ||
         (returned->outcome.kind == CETTA_CALL_VALUE &&
          returned->outcome.result_form == CETTA_CALL_RESULT_COMPLETED_VALUE &&
          returned->outcome.term && atom_has_vars(returned->outcome.term)));
    if ((contextual && eval_current_language_id() != CETTA_LANGUAGE_PETTA) ||
        (entered &&
         (atom_has_thread_local_resource(returned->outcome.term) ||
          atom_has_thread_local_resource(returned->outcome.delayed))))
        return false;
    CettaExprLen arity;
    if (!cetta_invocation_arity(invocation, &arity) || arity > 64u)
        return false;
    PreparedNativeCompletion *work = calloc(1u, sizeof(*work));
    if (!work)
        return false;
    arena_init_detached(&work->arena);
    arena_set_runtime_kind(&work->arena, CETTA_ARENA_RUNTIME_KIND_SCRATCH);
    arena_set_hashcons(&work->arena, NULL);
    work->answers.space = space;
    work->residual = (EvalOwnedResidual){.answers = &work->answers, .arena = &work->arena};
    /* The cursor retains the producer's cause at native entry. This
     * allocation may occur in a later, unrelated receiver episode. */
    work->values = (EvalOwnedResidualWork){.residual = &work->residual, .started = true,
        .completion = entered ? producer_completion : CETTA_EVAL_COMPLETE};
    outcome_set_init(&work->values.values);
    work->entered = entered;
    work->packet = entered ? returned->outcome : (CettaCallOutcome){0};
    bindings_init(&work->empty);
    if (contextual) {
        work->continuation = prepared_native_continuation_new(
            space, &work->arena, cursor, returned);
        if (!work->continuation) {
            prepared_native_completion_release(work);
            return false;
        }
        *completes_callers = true;
        cetta_owned_execution_init(execution, work, prepared_native_completion_next,
                                   prepared_native_completion_release);
        return true;
    }
    work->environment = entered && returned->environment
        ? returned->environment : &work->empty;
    for (CettaExprIndex index = 0u; index < arity; index++) {
        BindingValue argument = cetta_invocation_argument(invocation, index);
        work->arguments[index] = binding_value_materialize(&work->arena, argument);
        if (!work->arguments[index]) {
            prepared_native_completion_release(work);
            return false;
        }
    }
    work->invocation = (CettaInvocation){.head = invocation->head,
        .supplied = {.atoms = work->arguments, .count = arity}};
    cetta_owned_execution_init(execution, work, prepared_native_completion_next,
                               prepared_native_completion_release);
    return true;
}

/* Shared typed delivery for an ordinary owner or a search-machine borrower.
 * Native completion continues the retained packet and caller, never the
 * entrance expression. Physical refills remain separate from source fuel. */
static CettaOwnedExecutionStep prepared_pure_next_return(Space *space,
        CettaPreparedPureAnswerCursor *cursor, uint64_t transition_refill,
        CettaOwnedReturn *returned, CettaEvalCompletion *completion) {
    /* Entry values may still belong to the caller. Reentrant completion
     * cannot relocate that owner until this pull returns its typed result. */
    __attribute__((cleanup(eval_gc_external_owner_guard_leave)))
    EvalGcExternalOwnerGuard borrowed = {0};
    eval_gc_external_owner_guard_enter(&borrowed);
    for (;;) {
        CettaOwnedExecutionStep step = cetta_prepared_pure_answer_cursor_return(
            cursor, returned, completion);
        if (step != CETTA_OWNED_EXECUTION_HANDOFF ||
            *completion != CETTA_EVAL_COMPLETE)
            return step;
        if (cetta_prepared_pure_answer_cursor_refill_transitions(
                cursor, transition_refill, completion))
            continue;
        if (cetta_prepared_pure_answer_cursor_handoff_reason(cursor) !=
                CETTA_PREPARED_PURE_HANDOFF_NATIVE_RETURN)
            return step;
        CettaInvocation invocation;
        bool entered;
        CettaEvalCompletion producer_completion;
        CettaOwnedReturn pending;
        CettaOwnedExecution replacement = {0};
        bool completes_callers = false;
        bool resumed = cetta_prepared_pure_answer_cursor_native_boundary(
                cursor, &invocation, &entered, &pending, &producer_completion) &&
            prepared_native_completion_open(space, cursor, &invocation, entered,
                entered ? &pending : NULL, producer_completion,
                &replacement, &completes_callers) &&
            cetta_prepared_pure_answer_cursor_complete_native(
                cursor, &replacement, completes_callers);
        cetta_owned_execution_cancel(&replacement);
        if (!resumed)
            return CETTA_OWNED_EXECUTION_HANDOFF;
    }
}
