/* Minimal instructions consume raw invocation results, not the ordinary
 * interpreter's return-type continuation.  The instruction protocol remains
 * local: a raw RHS is data unless it is a function delimiter, and a function
 * consumes a return-shaped value without interpreting the payload. */
static bool he_minimal_instruction(Atom *atom) {
    SymbolId head = atom_head_symbol_id(atom);
    return head == g_builtin_syms.eval || head == g_builtin_syms.evalc ||
           head == g_builtin_syms.chain || head == g_builtin_syms.function ||
           head == g_builtin_syms.unify || head == g_builtin_syms.metta ||
           head == g_builtin_syms.context_space || head == g_builtin_syms.call_native ||
           head == g_builtin_syms.cons_atom || head == g_builtin_syms.decons_atom ||
           head == g_builtin_syms.collapse_bind || head == g_builtin_syms.superpose_bind;
}

/* HE's function runs its body as minimal MeTTa in every HE profile, as Rust
 * HE does: a non-instruction body is data, and only (return X) returns. */
static bool he_function_is_minimal(void) {
    return eval_current_language_id() == CETTA_LANGUAGE_HE ||
        active_profile_uses_rust_he_compat_semantics();
}

static bool he_not_reducible(Atom *atom) {
    return atom_is_symbol_id(atom, g_builtin_syms.not_reducible);
}

/* The minimal protocol admits these source controls. Other HE operations
 * keep their own context, typing and raw-invocation policies. */
static CettaControlOperationPlan he_instruction_control_plan(Atom *atom) {
    SymbolId head = atom_head_symbol_id(atom);
    CettaExprLen arity = atom && atom->kind == ATOM_EXPR && atom->expr.len
        ? expr_nargs(atom) : 0u;
    if (head == g_builtin_syms.collapse_bind && arity == 1u)
        head = g_builtin_syms.collapse;
    else if (head != g_builtin_syms.eval && head != g_builtin_syms.chain &&
             head != g_builtin_syms.function)
        return (CettaControlOperationPlan){0};
    CettaControlOperationPlan plan = {0};
    cetta_control_operation_decode(head, arity, &plan, &g_builtin_syms);
    return plan;
}

static bool he_instruction_control_valid(CettaControlOperationPlan plan,
                                         CettaExprLen arity) {
    if (plan.operation == CETTA_CONTROL_NONE)
        return true;
    if (plan.operation == CETTA_CONTROL_SEQUENCE)
        return arity == 3u && plan.source < arity && plan.first < arity &&
            plan.last < arity && plan.source != plan.first &&
            plan.source != plan.last && plan.first != plan.last;
    return (plan.operation == CETTA_CONTROL_FORCE ||
            plan.operation == CETTA_CONTROL_RETURN_SCOPE ||
            plan.operation == CETTA_CONTROL_COLLECT) &&
        arity == 1u && plan.source == 0u &&
        plan.first == CETTA_CONTROL_OPERAND_ABSENT &&
        plan.last == CETTA_CONTROL_OPERAND_ABSENT;
}

static Atom *he_instruction_refusal_readback(Atom *syntax, Atom *carrier,
                                             CettaControlOperationPlan control) {
    if (active_profile_uses_rust_he_compat_semantics())
        return syntax;
    if (control.operation == CETTA_CONTROL_FORCE)
        return expr_arg(carrier, control.source);
    if (control.operation == CETTA_CONTROL_NONE &&
        atom_head_symbol_id(syntax) == g_builtin_syms.evalc && expr_nargs(syntax) == 2u)
        return expr_arg(syntax, 0u);
    return syntax;
}

/* The public instruction boundary removes raw Empty events; a delimiter
 * keeps them for ordinary completion. NotReducible restores the saved
 * source image. A returned function must acquire its own public codomain
 * before its body runs, so it cannot use the generic tail carrier. */
typedef enum {
    HE_INSTRUCTION_OMIT,
    HE_INSTRUCTION_REFUSAL,
    HE_INSTRUCTION_HELD,
    HE_INSTRUCTION_INTERPRET,
    HE_INSTRUCTION_TAIL,
} HeInstructionCompletion;

static HeInstructionCompletion he_instruction_completion(Arena *arena,
    Atom *value, Atom *expected, CettaControlOperation operation,
    bool public_instruction, bool allow_tail) {
    if (!value || (public_instruction && atom_is_legacy_empty_sentinel(value)))
        return HE_INSTRUCTION_OMIT;
    if (he_not_reducible(value))
        return HE_INSTRUCTION_REFUSAL;
    /* A function has already removed its return delimiter. A nested return
     * in that payload is data at this boundary. */
    if (operation == CETTA_CONTROL_RETURN_SCOPE &&
        value->kind == ATOM_EXPR && value->expr.len == 2u &&
        atom_head_symbol_id(value) == g_builtin_syms.return_text &&
        eval_uses_fork_he_laws())
        return HE_INSTRUCTION_HELD;
    if (allow_tail && atom_head_symbol_id(value) != g_builtin_syms.function &&
        eval_atom_type_demand(arena, value, expected) == HE_TYPE_INTERPRET)
        return HE_INSTRUCTION_TAIL;
    return HE_INSTRUCTION_INTERPRET;
}

/* (chain <nested> $v <template>) binds $v in <template>, and function and
 * collapse-bind carry code.  An environment reaches a chain's nested
 * computation at once and its template only after the selected result has
 * replaced $v, so an outer binding of the destination's variable never
 * reaches the destination's occurrences.  Every other atom takes the
 * environment as it stands. */
static Atom *he_instruction_apply_env(Arena *a, const Bindings *env,
                                      Atom *atom, CettaControlOperationPlan control);

static Atom *he_instruction_source_env(Arena *a, const Bindings *env, Atom *atom) {
    CettaControlOperationPlan control = atom_has_vars(atom)
        ? he_instruction_control_plan(atom) : (CettaControlOperationPlan){0};
    return he_instruction_apply_env(a, env, atom, control);
}

static Atom *he_instruction_apply_env(Arena *a, const Bindings *env,
                                      Atom *atom, CettaControlOperationPlan control) {
    CettaExprLen arity = atom && atom->kind == ATOM_EXPR && atom->expr.len
        ? expr_nargs(atom) : 0u;
    if (!he_instruction_control_valid(control, arity))
        return NULL;
    if (!atom || atom->kind != ATOM_EXPR || !atom_has_vars(atom))
        return bindings_apply_if_vars(env, a, atom);
    if (control.operation == CETTA_CONTROL_SEQUENCE &&
        expr_arg(atom, control.first)->kind == ATOM_VAR) {
        Atom *nested = he_instruction_source_env(a, env, expr_arg(atom, control.source));
        if (!nested)
            return NULL;
        if (nested == expr_arg(atom, control.source))
            return atom;
        Atom *elems[] = {atom->expr.elems[0], atom->expr.elems[1],
                         atom->expr.elems[2], atom->expr.elems[3]};
        elems[(CettaExprIndex)control.source + 1u] = nested;
        return atom_expr(a, elems, 4u);
    }
    if (control.operation == CETTA_CONTROL_RETURN_SCOPE ||
        control.operation == CETTA_CONTROL_COLLECT) {
        Atom *body = he_instruction_source_env(a, env, expr_arg(atom, control.source));
        if (!body)
            return NULL;
        return body == expr_arg(atom, control.source)
            ? atom : atom_expr2(a, atom->expr.elems[0], body);
    }
    return bindings_apply_if_vars(env, a, atom);
}

static void he_minimal_run(Space *s, Arena *a, Atom *atom, int fuel,
                           const Bindings *prefix, OutcomeSet *os);

typedef struct {
    Arena *arena;
    const Bindings *prefix;
    OutcomeSet *outcomes;
} HeRawQuery;

static bool he_raw_query_result(Atom *result, const Bindings *bindings,
                                void *context) {
    HeRawQuery *query = context;
    outcome_set_add_prefixed(query->arena, query->outcomes, result,
                            bindings, query->prefix, true);
    return !eval_unwinding();
}

static void he_raw_collect(Space *s, Arena *a, Atom *atom, int fuel,
                          const Bindings *prefix, OutcomeSet *os) {
    __attribute__((cleanup(bindings_free))) Bindings env;
    bindings_init(&env);
    if (prefix && !bindings_copy(&env, prefix)) {
        eval_mark_incomplete(CETTA_EVAL_INCOMPLETE_CAPACITY);
        return;
    }
    atom = resolve_registry_refs(a, bindings_apply_if_vars(&env, a, atom));
    __attribute__((cleanup(eval_gc_root_frame_leave)))
    EvalGcRootFrame lexical = {0};
    Atom *unused_type = NULL;
    eval_gc_root_frame_enter(&lexical, &atom, &env, &unused_type);
    OutcomeSet raw;
    outcome_set_init(&raw);
    __attribute__((cleanup(eval_gc_outcome_suspension_end)))
    EvalGcOutcomeSuspension suspension = {0};
    Atom *live[] = {atom};
    eval_gc_outcome_suspension_begin_with_atoms(
        &suspension, &lexical, os, &raw, live, 1u);


    SymbolId head = atom_head_symbol_id(atom);
    CettaExprLen nargs = atom->kind == ATOM_EXPR && atom->expr.len
        ? expr_nargs(atom) : 0u;
    CettaControlOperationPlan control = {0};
    cetta_control_operation_decode(head, nargs, &control, &g_builtin_syms);
    bool invoked = false;
    CettaCallOutcome worker;
    if (prepared_minimal_worker_call(s, a, atom, &env, fuel, &worker)) {
        if (!cetta_call_outcome_shape_valid(worker)) {
            eval_mark_interrupted(CETTA_EVAL_INCOMPLETE_HOST_FAILURE);
            outcome_set_free(&raw);
            return;
        }
        if (worker.kind != CETTA_CALL_VALUE) {
            outcome_set_free(&raw);
            return;
        }
        Atom *prepared = prepared_minimal_worker_readback(a, worker);
        if (!prepared) {
            eval_mark_interrupted(CETTA_EVAL_INCOMPLETE_HOST_FAILURE);
            outcome_set_free(&raw);
            return;
        }
        outcome_set_add(&raw, prepared, &env);
        invoked = true;
    } else if ((head == g_builtin_syms.get_type &&
                (nargs == 1u || nargs == 2u)) ||
               (head == g_builtin_syms.get_type_space && nargs == 2u)) {
        /* get-type-space is HE's grounded (-> SpaceType Atom Atom): its
         * space first, then the atom it types there. */
        bool spaced = head == g_builtin_syms.get_type_space;
        Space *typed_space = s;
        Atom *error = NULL;
        if (nargs == 2u)
            typed_space = eval_get_type_space_argument(
                a, atom, expr_arg(atom, spaced ? 0u : 1u), &error);
        if (!typed_space && spaced)
            error = atom_error(a, atom, atom_symbol(a,
                "get-type-space expects a space as the first argument"));
        Atom **types = NULL;
        uint32_t count = 0u;
        CettaEvalCompletion completion = CETTA_EVAL_INCOMPLETE_HOST_FAILURE;
        if (!typed_space) {
            outcome_set_add(&raw, error, &env);
        } else if (!eval_get_type_intrinsic_answers(
                typed_space, a, expr_arg(atom, spaced ? 1u : 0u), NULL, fuel,
                &types, &count, &completion)) {
            free(types);
            outcome_set_free(&raw);
            eval_mark_incomplete(completion);
            return;
        }
        for (uint32_t i = 0u; i < count; i++)
            outcome_set_add(&raw, types[i], &env);
        free(types);
        invoked = true;
    } else if (control.operation == CETTA_CONTROL_ORDERED_CHOICE) {
        Atom *list = expr_arg(atom, control.source);
        Atom *const *elements;
        CettaExprLen count;
        if (!atom_sequence_view(list, &elements, &count)) {
            outcome_set_add(&raw, call_signature_error(
                a, atom, "(superpose (: <alternatives> Expression))"), &env);
        } else if (count == 0u) {
            outcome_set_add(&raw, legacy_empty_sentinel(a), &env);
        } else {
            Atom frontier = {.kind = ATOM_EXPR, .expr = {
                .elems = (Atom **)elements, .len = count}};
            CettaCallReturnCursor cursor = {
                .outcome = cetta_call_expression_frontier(&frontier),
                .environment = &env,
                .select_expressions = true,
            };
            CettaOwnedReturn returned;
            CettaEvalCompletion completion = CETTA_EVAL_COMPLETE;
            while (cetta_call_return_next(&cursor, &returned, &completion) ==
                    CETTA_OWNED_EXECUTION_RETURN)
                outcome_set_add(&raw, returned.outcome.term, returned.environment);
            if (completion != CETTA_EVAL_COMPLETE)
                eval_mark_incomplete(completion);
        }
        invoked = true;
    } else if (head == g_builtin_syms.match && nargs == 3u && g_registry) {
        Space *target = resolve_single_space_arg(
            s, a, expr_arg(atom, 0), fuel);
        if (!target) {
            outcome_set_add(&raw, call_signature_error(
                a, atom, "(match <space> <pattern> <template>)"), &env);
        } else {
            BindingSet solutions;
            binding_set_init(&solutions);
            match_query_bindings(target, a, expr_arg(atom, 1), &env, &solutions);
            MatchVisibleVarSet visible;
            match_visible_var_set_init(&visible);
            collect_match_visible_vars_rec(atom, &visible);
            for (CettaIndex i = 0u; i < solutions.len; i++) {
                Bindings projected;
                bindings_init(&projected);
                if (project_match_visible_bindings(a, &visible,
                                                   &solutions.items[i], &projected)) {
                    Atom *result = bindings_apply_if_vars(
                        &projected, a, expr_arg(atom, 2));
                    outcome_set_add_prefixed(a, &raw, result,
                                            &projected, &env, true);
                }
                bindings_free(&projected);
            }
            match_visible_var_set_free(&visible);
            binding_set_free(&solutions);
            if (raw.len == 0u)
                outcome_set_add(&raw, legacy_empty_sentinel(a), &env);
        }
        invoked = true;
    } else if (head == g_builtin_syms.lib_fs_with_open_read &&
               he_canonical_reader_schedule(s, a, atom, fuel, &env, os)) {
        outcome_set_free(&raw);
        return;
    } else if (atom->kind == ATOM_EXPR && atom->expr.len > 0u) {
        Atom *op = materialize_runtime_token(s, a, atom->expr.elems[0]);
        invoked = dispatch_foreign_outcomes(
            s, a, op, atom->expr.elems + 1u, nargs, atom_symbol(a, "Atom"),
            fuel, &env, false, true, NULL, NULL, NULL, &raw);
        if (!invoked) {
            CettaCallOutcome outcome;
            invoked = dispatch_native_invocation(s, a,
                &(CettaInvocation){.head = binding_value_from_atom(op),
                    .supplied = {.atoms = atom->expr.elems + 1u, .count = nargs}},
                false, &outcome);
            if (invoked) {
                Atom *result = NULL;
                if (sequence_native_call(s, a, outcome, false,
                        atom_symbol(a, "Atom"), &env, os, &result)) {
                    outcome_set_free(&raw);
                    return;
                }
                if (result)
                    outcome_set_add(&raw, result, &env);
            }
        }
    }
    if (!invoked) {
        HeRawQuery query = {a, &env, &raw};
        if (!he_operation_is_open(atom))
            query_equations_visit(s, atom, a, he_raw_query_result, &query);
        if (raw.len == 0u)
            outcome_set_add(&raw,
                atom_symbol_id(a, g_builtin_syms.not_reducible), &env);
    }
    for (CettaCount i = 0u; i < raw.len && !eval_unwinding(); i++)
        outcome_set_add_existing_move(os, &raw.items[i]);
    outcome_set_free(&raw);
}

/* Raw instructions and delimiter resumptions use the same intrusive owned
 * stack as the need evaluator. Operand frontiers close before their consumer
 * branches; a function can forward each completed return from an open body.
 * Saved environments and pending occurrences remain moving-GC roots. */
typedef enum {
    HE_INSTRUCTION_RUN,
    HE_INSTRUCTION_RAW,
} HeInstructionKind;

typedef enum {
    HE_INSTRUCTION_ENTER,
    HE_INSTRUCTION_DONE,
    HE_INSTRUCTION_CHAIN,
    HE_INSTRUCTION_FUNCTION,
    HE_INSTRUCTION_COLLAPSE,
    HE_INSTRUCTION_RAW_RETURNS,
} HeInstructionPhase;

typedef struct HeInstructionFrame {
    CettaOwnedFrameLink continuation;
    HeInstructionKind kind;
    HeInstructionPhase phase;
    Space *space;
    Arena *arena;
    Atom *atom;
    Atom *syntax;
    Bindings env;
    OutcomeSet inner;
    OutcomeSet *target;
    CettaCount index;
    int fuel;
    CettaControlOperationPlan control;
    EvalGcRootFrame lexical;
    EvalGcRootFrame pending;
    struct HeInstructionFrame *target_owner;
} HeInstructionFrame;

static void he_instruction_push(CettaOwnedFrameStack *stack,
    HeInstructionKind kind, Space *space, Arena *arena, Atom *source,
    int fuel, const Bindings *prefix, OutcomeSet *target,
    const CettaControlOperationPlan *control, Atom *syntax) {
    HeInstructionFrame *frame = malloc(sizeof(*frame));
    if (!frame) {
        eval_mark_interrupted(CETTA_EVAL_INCOMPLETE_CAPACITY);
        return;
    }
    memset(frame, 0, sizeof(*frame));
    frame->kind = kind;
    frame->space = space;
    frame->arena = arena;
    frame->atom = source;
    frame->syntax = syntax ? syntax : source;
    if (control)
        frame->control = *control;
    frame->fuel = fuel;
    frame->target = target;
    HeInstructionFrame *parent = (HeInstructionFrame *)stack->top;
    frame->target_owner = parent && target == parent->target ? parent->target_owner : parent;
    bindings_init(&frame->env);
    outcome_set_init(&frame->inner);
    if (prefix && !bindings_copy(&frame->env, prefix)) {
        bindings_free(&frame->env);
        free(frame);
        eval_mark_incomplete(CETTA_EVAL_INCOMPLETE_CAPACITY);
        return;
    }
    eval_gc_root_frame_enter(&frame->lexical, &frame->atom,
                            &frame->env, &frame->syntax);
    eval_gc_root_frame_suspend_precisely(&frame->lexical);
    eval_gc_root_frame_enter_outcome_continuation(
        &frame->pending, NULL, 0u, &frame->inner, target);
    cetta_owned_frame_push(stack, &frame->continuation);
}

static void he_instruction_pop(CettaOwnedFrameStack *stack) {
    HeInstructionFrame *frame = (HeInstructionFrame *)
        cetta_owned_frame_pop(stack);
    eval_gc_root_frame_leave(&frame->pending);
    eval_gc_root_frame_leave(&frame->lexical);
    outcome_set_free(&frame->inner);
    bindings_free(&frame->env);
    free(frame);
}

static void he_instruction_publish_return(OutcomeSet *target, const Outcome *source, Atom *value) {
    CettaCount before = target->len;
    outcome_set_add(target, value, &source->env);
    if (target->len > before)
        outcome_set_delay_last(target, source->delayed);
}

/* An open producer already supplied a value. Applying the caller's
 * expected type is still necessary. Reinterpreting it as a new call
 * can both lose its conditions and repeat an effect. */
static bool he_instruction_complete_open(Space *s, Arena *a, Outcome *source,
        Atom *value, Atom *type, OutcomeSet *target) {
    if (!source->delayed)
        return false;
    emit_completed_native_call(s, a, cetta_call_suspended(value, source->delayed),
                               value, type, &source->env, target);
    return true;
}

/* Pure function-handler cases may finish before later body alternatives.
 * Embedded instructions still enter through the instruction machine. */
static bool he_instruction_complete_function_return(HeInstructionFrame *frame,
        const Outcome *source, Atom *result) {
    Atom *value;
    if (atom_head_symbol_id(result) == g_builtin_syms.return_text && result->expr.len == 2u)
        value = result->expr.elems[1];
    else if (he_minimal_instruction(result))
        return false;
    else if (active_profile_uses_rust_he_compat_semantics() && !eval_he_dtt_active() &&
             he_minimal_instruction(frame->syntax))
        value = atom_var_with_id(frame->arena, "result", fresh_var_id());
    else
        value = atom_error(frame->arena, eval_he_dtt_active() && he_minimal_instruction(frame->syntax)
            ? result : frame->syntax, atom_symbol(frame->arena, "NoReturn"));
    he_instruction_publish_return(frame->target, source, value);
    return true;
}

/* A function's completed return occurrence crosses its handler independently
 * of later body alternatives. Other instruction/source frontiers keep their
 * ordinary sequencing policy. */
static void he_instruction_forward_returns(HeInstructionFrame *frame) {
    /* A suspended metta instruction has already handed its target to
     * the child. Delivery may reach the owning function before the child
     * closes, even though this forwarding frame is still on the stack. */
    if (frame && frame->phase == HE_INSTRUCTION_DONE)
        frame = frame->target_owner;
    while (frame && frame->phase == HE_INSTRUCTION_FUNCTION) {
        CettaCount before = frame->target->len;
        while (frame->index < frame->inner.len) {
            Outcome *item = &frame->inner.items[frame->index];
            Atom *result = outcome_atom_materialize(frame->arena, item);
            if (!result || !he_instruction_complete_function_return(frame, item, result))
                break;
            frame->index++;
            outcome_free_fields(item);
        }
        if (frame->index == frame->inner.len) {
            outcome_set_clear(&frame->inner);
            frame->index = 0u;
        }
        if (before == frame->target->len) break;
        frame = frame->target_owner;
    }
}

static void he_instruction_resume(CettaOwnedFrameStack *stack) {
    HeInstructionFrame *frame = (HeInstructionFrame *)stack->top;
    Space *s = frame->space;
    Arena *a = frame->arena;
    OutcomeSet *os = frame->target;
    int child_fuel = frame->fuel > 0 ? frame->fuel - 1 : frame->fuel;
    if (frame->phase == HE_INSTRUCTION_DONE) {
        he_instruction_pop(stack);
        return;
    }
    if (frame->phase == HE_INSTRUCTION_RAW_RETURNS ||
        frame->phase == HE_INSTRUCTION_CHAIN ||
        frame->phase == HE_INSTRUCTION_FUNCTION) {
        while (frame->index < frame->inner.len && !eval_unwinding()) {
            Outcome *item = &frame->inner.items[frame->index++];
            Atom *result = outcome_atom_materialize(a, item);
            if (!result)
                continue;
            if (frame->phase == HE_INSTRUCTION_RAW_RETURNS) {
                if (atom_head_symbol_id(result) == g_builtin_syms.function) {
                    he_instruction_push(stack, HE_INSTRUCTION_RUN, s, a,
                        result, frame->fuel, &item->env, os, NULL, NULL);
                    return;
                }
                he_instruction_publish_return(frame->target, item, result);
            } else if (frame->phase == HE_INSTRUCTION_CHAIN) {
                /* The result replaces the destination first; the template
                 * takes the result's environment when it runs. */
                Atom *body = instantiate_template_variable_once(a,
                    expr_arg(frame->atom, frame->control.last),
                    expr_arg(frame->atom, frame->control.first)->var_id, result);
                he_instruction_push(stack, HE_INSTRUCTION_RUN, s, a,
                    body, child_fuel, &item->env, os, NULL, NULL);
                return;
            } else if (!he_instruction_complete_function_return(frame, item, result)) {
                he_instruction_push(stack, HE_INSTRUCTION_RUN, s, a,
                    result, child_fuel, &item->env, &frame->inner, NULL, NULL);
                return;
            }
        }
        he_instruction_pop(stack);
        return;
    }
    if (frame->phase == HE_INSTRUCTION_COLLAPSE) {
        Atom **pairs = arena_alloc(a, sizeof(*pairs) *
            (frame->inner.len ? frame->inner.len : 1u));
        CettaExprLen count = 0u;
        for (CettaCount i = 0u; i < frame->inner.len; i++) {
            Outcome *item = &frame->inner.items[i];
            Atom *result = outcome_atom_materialize(a, item);
            if (!result || atom_is_legacy_empty_sentinel(result))
                continue;
            pairs[count++] = atom_expr2(a, result,
                bindings_capture_value(a, &item->env));
        }
        outcome_set_add(os, atom_expr(a, pairs, count), &frame->env);
        he_instruction_pop(stack);
        return;
    }
    if (frame->kind == HE_INSTRUCTION_RUN) {
        if (!eval_completion_step()) {
            he_instruction_pop(stack);
            return;
        }
        if (frame->fuel == 0) {
            eval_mark_incomplete(CETTA_EVAL_INCOMPLETE_FUEL);
            he_instruction_pop(stack);
            return;
        }
    }
    Atom *before = frame->atom;
    if (frame->control.operation == CETTA_CONTROL_NONE)
        frame->control = he_instruction_control_plan(before);
    CettaControlOperationPlan control = frame->control;
    Atom *mapped = frame->kind == HE_INSTRUCTION_RUN
        ? he_instruction_apply_env(a, &frame->env, before, control)
        : bindings_apply_if_vars(&frame->env, a, before);
    frame->atom = mapped ? resolve_registry_refs(a, mapped) : NULL;
    if (frame->syntax == before) {
        frame->syntax = frame->atom;
    } else {
        Atom *syntax = frame->kind == HE_INSTRUCTION_RUN
            ? he_instruction_source_env(a, &frame->env, frame->syntax)
            : bindings_apply_if_vars(&frame->env, a, frame->syntax);
        frame->syntax = syntax ? resolve_registry_refs(a, syntax) : NULL;
    }
    if (!frame->atom || !frame->syntax) {
        eval_mark_interrupted(CETTA_EVAL_INCOMPLETE_HOST_FAILURE);
        he_instruction_pop(stack);
        return;
    }
    Atom *atom = frame->atom;
    SymbolId head = atom_head_symbol_id(atom);
    CettaExprLen nargs = atom->kind == ATOM_EXPR && atom->expr.len
        ? expr_nargs(atom) : 0u;
    if (frame->control.operation == CETTA_CONTROL_NONE && atom != before)
        frame->control = he_instruction_control_plan(atom);
    control = frame->control;
    if (!he_instruction_control_valid(control, nargs)) {
        eval_mark_interrupted(CETTA_EVAL_INCOMPLETE_HOST_FAILURE);
        he_instruction_pop(stack);
        return;
    }
    if (frame->kind == HE_INSTRUCTION_RAW) {
        if (control.operation != CETTA_CONTROL_NONE || he_minimal_instruction(atom)) {
            frame->phase = HE_INSTRUCTION_DONE;
            he_instruction_push(stack, HE_INSTRUCTION_RUN, s, a,
                atom, frame->fuel, &frame->env, os, &control, frame->syntax);
        } else {
            he_raw_collect(s, a, atom, frame->fuel, &frame->env, &frame->inner);
            frame->phase = HE_INSTRUCTION_RAW_RETURNS;
        }
        return;
    }
    bool contextual_force = control.operation == CETTA_CONTROL_NONE &&
        head == g_builtin_syms.evalc && nargs == 2u;
    if (control.operation == CETTA_CONTROL_FORCE || contextual_force) {
        Space *target = s;
        if (contextual_force)
            target = g_registry ? resolve_single_space_arg(
                s, a, expr_arg(atom, 1), child_fuel) : NULL;
        frame->phase = HE_INSTRUCTION_DONE;
        if (target)
            he_instruction_push(stack, HE_INSTRUCTION_RAW, target, a,
                expr_arg(frame->atom, control.operation == CETTA_CONTROL_FORCE
                    ? control.source : 0u), child_fuel, &frame->env, os, NULL, NULL);
        else
            outcome_set_add(os, call_signature_error(a, frame->syntax,
                "(evalc <atom> <space>)"), &frame->env);
    } else if (control.operation == CETTA_CONTROL_SEQUENCE) {
        if (expr_arg(atom, control.first)->kind != ATOM_VAR) {
            outcome_set_add(os, atom_error(a, frame->syntax,
                atom_symbol(a, "IncorrectNumberOfArguments")), &frame->env);
        } else {
            frame->phase = HE_INSTRUCTION_CHAIN;
            he_instruction_push(stack, HE_INSTRUCTION_RUN, s, a,
                expr_arg(atom, control.source), child_fuel, &frame->env, &frame->inner, NULL, NULL);
        }
    } else if (control.operation == CETTA_CONTROL_RETURN_SCOPE) {
        if (expr_arg(atom, control.source)->kind != ATOM_EXPR) {
            outcome_set_add(os, atom_error(a, frame->syntax,
                atom_symbol(a, "IncorrectNumberOfArguments")), &frame->env);
        } else {
            frame->phase = HE_INSTRUCTION_FUNCTION;
            Atom *body = expr_arg(atom, control.source);
            if (!he_function_is_minimal() && !he_minimal_instruction(body) &&
                atom_head_symbol_id(body) != g_builtin_syms.return_text)
                eval_for_caller(s, a, NULL, body, child_fuel,
                    &frame->env, true, &frame->inner);
            else
                he_instruction_push(stack, HE_INSTRUCTION_RUN, s, a,
                    body, child_fuel, &frame->env, &frame->inner, NULL, NULL);
        }
    } else if (control.operation == CETTA_CONTROL_COLLECT) {
        frame->phase = HE_INSTRUCTION_COLLAPSE;
        he_instruction_push(stack, HE_INSTRUCTION_RUN, s, a,
            expr_arg(atom, control.source), child_fuel, &frame->env, &frame->inner, NULL, NULL);
    } else if (head == g_builtin_syms.metta && nargs == 3u && g_registry) {
        Space *target = resolve_single_space_arg(
            s, a, expr_arg(atom, 2), child_fuel);
        if (target)
            eval_metta_outcomes(target, a, expr_arg(frame->atom, 1),
                expr_arg(frame->atom, 0), child_fuel, &frame->env, true, os);
        else
            outcome_set_add(os, call_signature_error(a, frame->syntax,
                "(metta <atom> <type> <space>)"), &frame->env);
        frame->phase = HE_INSTRUCTION_DONE;
    } else if (head == g_builtin_syms.context_space && nargs == 0u) {
        /* The interpreter's context, the space of the running evaluation:
         * evalc and metta choose the space that looks up equations. */
        outcome_set_add(os, atom_space(a,
            cetta_library_logical_module_space(g_library_context,
                g_eval_root_space ? g_eval_root_space : s)),
            &frame->env);
        frame->phase = HE_INSTRUCTION_DONE;
    } else if (head == g_builtin_syms.call_native) {
        outcome_set_add(os, call_signature_error(a, frame->syntax,
            "(call-native func args)"), &frame->env);
        frame->phase = HE_INSTRUCTION_DONE;
    } else if (head == g_builtin_syms.unify && nargs == 4u) {
        Atom *left = expr_arg(atom, 0), *right = expr_arg(atom, 1);
        if (atom_has_identity_grounded(left) || atom_has_identity_grounded(right)) {
            __attribute__((cleanup(binding_set_free))) BindingSet paths = {0};
            if (he_space_matches(a, left, right, &frame->env, &paths)) {
                /* Choose before running any continuation. A successful
                 * branch can subsequently produce zero answers. */
                if (!paths.len && !eval_unwinding())
                    outcome_set_add(os, expr_arg(atom, 3), &frame->env);
                for (CettaCount i = 0u; i < paths.len && !eval_unwinding(); ++i) {
                    Bindings *row = &paths.items[i];
                    Atom *answer = bindings_apply_if_vars(row, a, expr_arg(atom, 2));
                    if (!answer) {
                        eval_mark_interrupted(CETTA_EVAL_INCOMPLETE_CAPACITY);
                        break;
                    }
                    outcome_set_add_move(os, answer, row);
                }
                he_instruction_pop(stack);
                return;
            }
        }
        Bindings matched;
        bindings_init(&matched);
        bool success = match_atoms(left, right, &matched, a);
        if (success) {
            Bindings merged;
            const Bindings *effective = NULL;
            if (bindings_effective_merge(&merged, &effective, &frame->env, &matched, true)) {
                Atom *result = bindings_apply_if_vars(effective, a, expr_arg(atom, 2));
                outcome_set_add(os, result, effective ? effective : &frame->env);
                if (effective == &merged) bindings_free(&merged);
            }
        } else {
            outcome_set_add(os, expr_arg(atom, 3), &frame->env);
        }
        bindings_free(&matched);
    } else if (head == g_builtin_syms.cons_atom && nargs == 2u) {
        Atom *tail = expr_arg(atom, 1);
        Atom *const *elems;
        CettaExprLen len;
        if (atom_sequence_view(tail, &elems, &len)) {
            Atom **result = arena_alloc(a, sizeof(*result) * (len + 1u));
            result[0] = expr_arg(atom, 0);
            for (CettaExprIndex i = 0u; i < len; i++) result[i + 1u] = elems[i];
            outcome_set_add(os, atom_sequence_like(a, tail, result, len + 1u), &frame->env);
        } else {
            outcome_set_add(os, call_signature_error(
                a, atom, "(cons-atom <head> (: <tail> Expression))"), &frame->env);
        }
    } else if (head == g_builtin_syms.decons_atom && nargs == 1u) {
        Atom *input = expr_arg(atom, 0);
        Atom *const *elems;
        CettaExprLen len;
        if (atom_sequence_view(input, &elems, &len) && len > 0u) {
            Atom *tail = atom_sequence_like(a, input, elems + 1u, len - 1u);
            outcome_set_add(os, atom_expr2(a, elems[0], tail), &frame->env);
        } else {
            outcome_set_add(os, call_signature_error(
                a, atom, "(decons-atom (: <expr> Expression))"), &frame->env);
        }
    } else if (head == g_builtin_syms.superpose_bind && nargs == 1u) {
        Atom *list = expr_arg(atom, 0);
        Atom *refusal = he_dtt_superpose_bind_refusal(a, atom, list);
        if (refusal) {
            outcome_set_add(os, refusal, &frame->env);
        } else if (list->kind == ATOM_EXPR) {
            for (CettaExprIndex i = 0u; i < list->expr.len; i++) {
                Atom *pair = list->expr.elems[i];
                if (pair->kind != ATOM_EXPR || pair->expr.len != 2u) continue;
                Bindings restored;
                if (!bindings_from_atom_scoped(pair->expr.elems[1], pair->expr.elems[0],
                                               &frame->env, &restored)) continue;
                outcome_set_add_prefixed(a, os, pair->expr.elems[0],
                                        &restored, &frame->env, true);
                bindings_free(&restored);
            }
        } else {
            outcome_set_add(os, call_signature_error(
                a, atom, "(superpose-bind (: <alternatives> Expression))"), &frame->env);
        }
    } else if (he_minimal_instruction(atom) && head != g_builtin_syms.return_text) {
        outcome_set_add(os, atom_error(a, frame->syntax, atom_symbol(a, "IncorrectNumberOfArguments")), &frame->env);
    } else {
        outcome_set_add(os, atom, &frame->env);
    }

    if (stack->top == &frame->continuation &&
        frame->phase == HE_INSTRUCTION_ENTER)
        he_instruction_pop(stack);
}

static void he_instruction_run(HeInstructionKind kind, Space *s, Arena *a,
    Atom *atom, int fuel, const Bindings *prefix, OutcomeSet *os,
    const CettaControlOperationPlan *control, Atom *syntax) {
    CettaOwnedFrameStack stack = {0};
    he_instruction_push(&stack, kind, s, a, atom, fuel, prefix, os, control, syntax);
    while (stack.top && !eval_unwinding() && !eval_cancel_check())
        he_instruction_resume(&stack);
    while (stack.top)
        he_instruction_pop(&stack);
}

static void he_minimal_run(Space *s, Arena *a, Atom *atom, int fuel,
    const Bindings *prefix, OutcomeSet *os) {
    he_instruction_run(HE_INSTRUCTION_RUN, s, a, atom, fuel, prefix, os, NULL, NULL);
}

static void he_raw_invoke(Space *s, Arena *a, Atom *atom, int fuel,
    const Bindings *prefix, OutcomeSet *os) {
    he_instruction_run(HE_INSTRUCTION_RAW, s, a, atom, fuel, prefix, os, NULL, NULL);
}

static bool he_eval_typed_instruction(Space *s, Arena *a, Atom *atom, Atom *codomain,
                                   int fuel, const Bindings *prefix,
                                   bool preserve_bindings, bool allow_tail,
                                   Atom **tail_next, Atom **tail_type,
                                   Bindings *tail_env, OutcomeSet *os) {
    __attribute__((cleanup(bindings_free))) Bindings env;
    bindings_init(&env);
    if (prefix && !bindings_copy(&env, prefix)) {
        eval_mark_incomplete(CETTA_EVAL_INCOMPLETE_CAPACITY);
        return false;
    }
    __attribute__((cleanup(eval_gc_root_frame_leave)))
    EvalGcRootFrame lexical = {0};
    eval_gc_root_frame_enter(&lexical, &atom, &env, &codomain);
    OutcomeSet minimal;
    outcome_set_init(&minimal);
    __attribute__((cleanup(eval_gc_outcome_suspension_end)))
    EvalGcOutcomeSuspension suspension = {0};
    Atom *live[] = {atom, codomain};
    eval_gc_outcome_suspension_begin_with_atoms(
        &suspension, &lexical, os, &minimal, live, 2u);
    SymbolId head = atom_head_symbol_id(atom);
    CettaControlOperationPlan control = he_instruction_control_plan(atom);
    if (control.operation == CETTA_CONTROL_SEQUENCE &&
        expr_arg(atom, control.first)->kind == ATOM_VAR &&
        !he_minimal_instruction(expr_arg(atom, control.source)) &&
        !active_profile_uses_rust_he_compat_semantics()) {
        /* The public extended-HE chain also accepts an ordinary source
         * computation.  Minimal instructions inside a delimiter retain
         * their separate raw-source contract. */
        OutcomeSet sources;
        outcome_set_init(&sources);
        __attribute__((cleanup(eval_gc_root_frame_leave)))
        EvalGcRootFrame sources_root = {0};
        eval_gc_root_frame_enter_outcome_continuation(
            &sources_root, NULL, 0u, &sources, &minimal);
        eval_for_caller(s, a, NULL, expr_arg(live[0], control.source), fuel,
                        &env, true, &sources);
        for (CettaCount i = 0u; i < sources.len && !eval_unwinding(); i++) {
            Atom *result = outcome_atom_materialize(a, &sources.items[i]);
            if (!result) continue;
            Atom *body = instantiate_template_variable_once(
                a, expr_arg(live[0], control.last),
                expr_arg(live[0], control.first)->var_id, result);
            he_minimal_run(s, a, body, fuel, &sources.items[i].env, &minimal);
        }
        outcome_set_free(&sources);
    } else if (head == g_builtin_syms.superpose) {
        he_raw_invoke(s, a, atom, fuel, &env, &minimal);
    } else {
        he_minimal_run(s, a, atom, fuel, &env, &minimal);
    }
    /* A single continuation uses the existing evaluator tail carrier after
     * applicability and raw invocation. It keeps deep public instructions
     * off the C stack without giving them a separate execution path. */
    if (allow_tail && minimal.len == 1u && !minimal.items[0].delayed && !eval_unwinding()) {
        Atom *result = outcome_atom_materialize(a, &minimal.items[0]);
        if (he_instruction_completion(a, result, live[1], control.operation,
                                       true, true) ==
                HE_INSTRUCTION_TAIL) {
            bool copied = bindings_copy(tail_env, &minimal.items[0].env);
            if (copied) {
                *tail_next = result;
                *tail_type = live[1];
            } else {
                eval_mark_incomplete(CETTA_EVAL_INCOMPLETE_CAPACITY);
            }
            outcome_set_free(&minimal);
            return copied;
        }
    }
    for (CettaCount i = 0u; i < minimal.len && !eval_unwinding(); i++) {
        Atom *result = outcome_atom_materialize(a, &minimal.items[i]);
        HeInstructionCompletion completion = he_instruction_completion(
            a, result, live[1], control.operation, true, false);
        if (completion == HE_INSTRUCTION_OMIT) continue;
        if (completion == HE_INSTRUCTION_REFUSAL) {
            result = he_instruction_refusal_readback(live[0], live[0], control);
            he_instruction_publish_return(os, &minimal.items[i], result);
        } else if (completion == HE_INSTRUCTION_HELD) {
            outcome_set_add_prefixed_outcome(
                a, os, &minimal.items[i], NULL, preserve_bindings);
        } else if (!he_instruction_complete_open(s, a, &minimal.items[i], result, live[1], os)) {
            eval_for_caller(s, a, live[1],
                            result, fuel, &minimal.items[i].env,
                            preserve_bindings, os);
        }
    }
    /* This is the full interpreter's completed frontier. Zero remains zero;
     * raw minimal instructions retain their own internal Empty events. */
    outcome_set_free(&minimal);
    return false;
}

static void he_eval_invocation_delimiter(Space *s, Arena *a, Atom *atom,
                                        Atom *invocation, Atom *type, int fuel,
                                        const Bindings *prefix,
                                        bool preserve_bindings, OutcomeSet *os) {
    __attribute__((cleanup(bindings_free))) Bindings env;
    bindings_init(&env);
    if (prefix && !bindings_copy(&env, prefix)) {
        eval_mark_incomplete(CETTA_EVAL_INCOMPLETE_CAPACITY);
        return;
    }
    __attribute__((cleanup(eval_gc_root_frame_leave)))
    EvalGcRootFrame lexical = {0};
    eval_gc_root_frame_enter(&lexical, &atom, &env, &type);
    OutcomeSet returned;
    outcome_set_init(&returned);
    __attribute__((cleanup(eval_gc_outcome_suspension_end)))
    EvalGcOutcomeSuspension suspension = {0};
    Atom *live[] = {atom, type};
    eval_gc_outcome_suspension_begin_with_atoms(
        &suspension, &lexical, os, &returned, live, 2u);
    CettaControlOperation operation = he_instruction_control_plan(atom).operation;
    he_instruction_run(HE_INSTRUCTION_RUN, s, a, atom, fuel, &env, &returned,
                       NULL, operation == CETTA_CONTROL_RETURN_SCOPE ? invocation : NULL);
    for (CettaCount i = 0u; i < returned.len && !eval_unwinding(); i++) {
        Atom *result = outcome_atom_materialize(a, &returned.items[i]);
        HeInstructionCompletion completion = he_instruction_completion(
            a, result, live[1], operation, false, false);
        if (completion == HE_INSTRUCTION_REFUSAL)
            he_instruction_publish_return(os, &returned.items[i], result);
        else if (completion == HE_INSTRUCTION_HELD)
            outcome_set_add_prefixed_outcome(
                a, os, &returned.items[i], NULL, preserve_bindings);
        else if (completion != HE_INSTRUCTION_OMIT &&
                 !he_instruction_complete_open(s, a, &returned.items[i], result, live[1], os))
            eval_for_caller(s, a, live[1], result, fuel,
                            &returned.items[i].env, preserve_bindings, os);
    }
    outcome_set_free(&returned);
}
