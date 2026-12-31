#include "eval.h"
#include "generated/he_profiled_type_inference_core_source_binding_v1.generated.h"
#include "generated/he_typing_closed_ground_core_source_binding_v1.generated.h"
#include "generated/he_typing_consistency_core_source_binding_v1.generated.h"
#include "he_typing_authority.h"
#include "he_type_policy.h"
#include "match.h"
#include "space.h"
#include "stats.h"
#include "symbol.h"

#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static bool type_list_has_symbol(
    Atom **types, uint32_t count, const char *name) {
    for (uint32_t index = 0u; index < count; index++) {
        if (atom_is_symbol(types[index], name))
            return true;
    }
    return false;
}

static bool type_list_matches_symbols(
    Atom **types, uint32_t count, const char *const *names,
    uint32_t expected_count) {
    if (count != expected_count)
        return false;
    for (uint32_t index = 0u; index < count; index++) {
        if (!atom_is_symbol(types[index], names[index]))
            return false;
    }
    return true;
}

static bool type_list_is_drawn_from(
    Atom **types, uint32_t count, const char *const *names,
    uint32_t name_count) {
    for (uint32_t index = 0u; index < count; index++) {
        bool found = false;
        for (uint32_t candidate = 0u; candidate < name_count; candidate++) {
            if (atom_is_symbol(types[index], names[candidate])) {
                found = true;
                break;
            }
        }
        if (!found)
            return false;
    }
    return true;
}

static CettaTypeInferenceBudget inference_budget(uint32_t type_capacity) {
    return (CettaTypeInferenceBudget){
        .steps_limited = false,
        .steps_remaining = 0u,
        .steps_spent = 0u,
        .work_steps_observed = 0u,
        .type_capacity = type_capacity,
        .max_depth_observed = 0u,
        .complete = true,
        .type_capacity_exhausted = false,
        .evaluator_stack_exhausted = false,
        .evaluator_capacity_exhausted = false,
        .allow_marked_user_type_functions = true,
    };
}

typedef struct {
    Space *space;
    Arena *arena;
} PolicyTestInference;

static uint32_t policy_test_infer(void *context, Atom *subject, Atom ***types) {
    PolicyTestInference *inference = context;
    return get_atom_types(inference->space, inference->arena, subject, types);
}

static void test_he_type_policy_component(Arena *arena) {
    Atom *top = atom_symbol_id(arena, g_builtin_syms.atom);
    Atom *expression = atom_symbol_id(arena, g_builtin_syms.expression);
    Atom *undefined = atom_undefined_type(arena);
    Atom *number = atom_symbol(arena, "Number");
    Atom *text = atom_symbol(arena, "String");
    Atom *source = atom_expr3(arena, atom_symbol(arena, "+"),
                               atom_int(arena, 2), atom_int(arena, 4));
    assert(he_type_demand(source, expression, get_meta_type(arena, source)) ==
           HE_TYPE_KEEP);
    assert(he_type_demand(source, top, get_meta_type(arena, source)) == HE_TYPE_KEEP);
    assert(he_type_demand(source, undefined, get_meta_type(arena, source)) ==
           HE_TYPE_INTERPRET);
    Atom *value = atom_int(arena, 6);
    assert(he_type_demand(value, number, get_meta_type(arena, value)) == HE_TYPE_CAST);
    Atom *variable = atom_var(arena, "$he-policy-type");
    assert(he_type_demand(variable, number, get_meta_type(arena, variable)) ==
           HE_TYPE_KEEP);
    assert(he_type_argument_check(top) == HE_TYPE_ARGUMENT_ANY);
    assert(he_type_argument_check(undefined) == HE_TYPE_ARGUMENT_ANY);
    assert(he_type_argument_check(expression) == HE_TYPE_ARGUMENT_METATYPE);
    assert(he_type_argument_check(variable) == HE_TYPE_ARGUMENT_INFER);
    assert(atom_eq(he_type_result_demand(arena, expression), undefined));
    assert(he_type_result_demand(arena, top) == top);

    HeTypeCall call;
    assert(he_type_call_open(atom_expr2(arena, atom_symbol_id(arena, g_builtin_syms.arrow), top), &call));
    assert(call.arity == 0u && call.result_type == top);
    assert(!he_type_call_open(atom_expr2(arena, atom_symbol(arena, "-[det]->"), top), NULL));
    Atom *telescope = atom_expr3(arena, atom_symbol_id(arena, g_builtin_syms.colon), variable, number);
    assert(he_type_domain(telescope, false).formal == telescope);
    assert(!he_type_domain(telescope, false).binder);
    assert(he_type_domain(telescope, true).binder == variable);
    assert(he_type_domain(telescope, true).formal == number);

    Bindings bindings;
    bindings_init(&bindings);
    assert(he_type_refine(top, number, &bindings, arena));
    assert(he_type_refine(number, top, &bindings, arena));
    assert(he_type_refine(undefined, number, &bindings, arena));
    assert(!he_type_refine(text, number, &bindings, arena));
    assert(!he_type_refine(atom_expr2(arena, atom_symbol(arena, "Box"), top),
                          atom_expr2(arena, atom_symbol(arena, "Box"), number),
                          &bindings, arena));
    /* Inside a type Atom is a name, and %Undefined% leaves its place open. */
    assert(he_type_refine(atom_expr2(arena, atom_symbol(arena, "Box"), undefined),
                         atom_expr2(arena, atom_symbol(arena, "Box"), number),
                         &bindings, arena));
    assert(!match_types(top, number, &bindings, arena));
    assert(he_type_refine(number, variable, &bindings, arena));
    assert(atom_eq(bindings_apply_if_vars(&bindings, arena, variable), number));
    bindings_free(&bindings);

    BindingsBuilder builder;
    assert(bindings_builder_init(&builder, NULL));
    assert(he_type_refine_builder(top, number, &builder, arena));
    assert(bindings_logically_empty(bindings_builder_bindings(&builder)));
    assert(he_type_refine_builder(number, variable, &builder, arena));
    assert(atom_eq(bindings_apply_if_vars(bindings_builder_bindings(&builder), arena, variable), number));
    bindings_builder_free(&builder);

    Space space;
    space_init(&space);
    Atom *first = atom_symbol(arena, "he-policy-first");
    Atom *second = atom_symbol(arena, "he-policy-second");
    Atom *colon = atom_symbol_id(arena, g_builtin_syms.colon);
    space_add(&space, atom_expr3(arena, colon, first, number));
    space_add(&space, atom_expr3(arena, colon, first, text));
    space_add(&space, atom_expr3(arena, colon, second, text));
    Atom *signature = atom_expr(arena, (Atom *[]){
        atom_symbol_id(arena, g_builtin_syms.arrow), variable, variable, variable}, 4u);
    Atom *application = atom_expr3(arena, atom_symbol(arena, "he-policy-pair"), first, second);
    PolicyTestInference inference = {&space, arena};
    HeTypeApplicationServices services = {.context = &inference, .infer = policy_test_infer};
    HeTypeErrors errors;
    HeTypeContracts contracts;
    he_type_errors_init(&errors);
    he_type_contracts_init(&contracts);
    /* The second argument refines the first argument's alternatives. */
    assert(he_type_call_applicable(arena, application, signature, undefined,
                                  false, &services, &errors, &contracts) == HE_TYPE_APPLICABLE);
    assert(contracts.len == 1u && atom_eq(contracts.items[0], text));
    assert(errors.len == 1u);
    he_type_errors_free(&errors);
    he_type_contracts_free(&contracts);
    assert(he_type_call_applicable(arena, application, signature, number,
                                  false, &services, &errors, &contracts) == HE_TYPE_INAPPLICABLE);
    assert(contracts.len == 0u && errors.len == 2u);
    he_type_errors_free(&errors);
    he_type_contracts_free(&contracts);
    Atom *unknown = atom_symbol(arena, "he-policy-untyped");
    Atom *expression_signature = atom_expr3(
        arena, atom_symbol_id(arena, g_builtin_syms.arrow), expression, top);
    Atom *expression_call = atom_expr2(
        arena, atom_symbol(arena, "he-policy-expression"), unknown);
    assert(he_type_call_applicable(arena, expression_call, expression_signature,
                                  undefined, false, &services, &errors,
                                  &contracts) == HE_TYPE_INAPPLICABLE);
    assert(errors.len == 1u && contracts.len == 0u);
    he_type_errors_free(&errors);
    he_type_contracts_free(&contracts);
    services.infer_after_metatype_mismatch = true;
    assert(he_type_call_applicable(arena, expression_call, expression_signature,
                                  undefined, false, &services, &errors,
                                  &contracts) == HE_TYPE_APPLICABLE);
    assert(errors.len == 0u && contracts.len == 1u);
    he_type_errors_free(&errors);
    he_type_contracts_free(&contracts);
    services.infer = NULL;
    assert(he_type_call_applicable(arena, application, signature, undefined,
                                  false, &services, &errors, &contracts) == HE_TYPE_APPLICATION_INCOMPLETE);
    assert(errors.len == 0u && contracts.len == 0u);
    space_free(&space);
    puts("PASS: HE type interface preserves demands, wildcard refinement and ordered applicability paths");
}

static void test_grounded_profile_inference(
    const CettaHeProfiledTypeInferenceDirectServiceV1 *service) {
    Arena arena;
    arena_init(&arena);
    arena_set_hashcons(&arena, NULL);
    Space space;
    space_init(&space);
    Atom *huge;
#if CETTA_BUILD_WITH_GMP
    mpz_t value;
    mpz_init_set_ui(value, 3u);
    mpz_mul_2exp(value, value, 32768u);
    mpz_add_ui(value, value, 7u);
    huge = atom_bigint_from_mpz(&arena, value);
    mpz_clear(value);
#else
    huge = atom_bigint(&arena, "314159265358979323846264338327950288419716939937510");
#endif
    assert(huge && huge->ground.gkind == GV_BIGINT && huge->hash_cache == 0u);
    Atom *values[] = {huge,
#if CETTA_BUILD_WITH_GMP
        atom_rational(&arena, "123456789123456789/1000000007"),
#endif
        atom_int(&arena, 42), atom_float(&arena, 1.25),
        atom_bool(&arena, true), atom_string(&arena, "grounded")};
    const char *expected[] = {"Number",
#if CETTA_BUILD_WITH_GMP
        "Number",
#endif
        "Number", "Number", "Bool", "String"};
    for (unsigned repeat = 0u; repeat < 3u; repeat++) {
        for (unsigned i = 0u; i < sizeof(values) / sizeof(values[0]); i++) {
            Atom **types = NULL, **reference = NULL;
            uint32_t count = service->infer(&space, &arena, values[i], &types);
            uint32_t reference_count = service->infer_transient(
                &space, &arena, values[i], &reference);
            assert(count == 1u && reference_count == count);
            assert(atom_is_symbol(types[0], expected[i]));
            assert(atom_eq(types[0], reference[0]));
            free(types);
            free(reference);
            CettaTypeInferenceBudget budget = inference_budget(1u);
            count = service->infer_budgeted(
                &space, &arena, values[i], &types, &budget);
            assert(budget.complete && count == 1u &&
                   atom_is_symbol(types[0], expected[i]));
            free(types);
        }
    }
    /* Asking for an intrinsic type must not serialize/hash its huge value. */
    assert(huge->hash_cache == 0u);
    Atom *number = atom_symbol(&arena, "Number");
    Atom *string = atom_symbol(&arena, "String");
    Atom *annotation = atom_expr3(&arena, atom_symbol(&arena, ":"), huge, string);
    space_add(&space, annotation);
    Atom **types = NULL;
    uint32_t count = service->infer(&space, &arena, huge, &types);
    assert(count == 1u && atom_eq(types[0], number));
    free(types);
    assert(space_remove(&space, annotation));

    StateCell cell = {.value = atom_int(&arena, 1), .content_type = number};
    Atom *state = atom_state(&arena, &cell);
    uint64_t revision = space_revision(&space);
    count = service->infer(&space, &arena, state, &types);
    assert(count == 1u && atom_eq(types[0], atom_expr2(
        &arena, atom_symbol(&arena, "StateMonad"), number)));
    free(types);
    cell.content_type = string;
    count = service->infer(&space, &arena, state, &types);
    assert(space_revision(&space) == revision);
    assert(count == 1u && atom_eq(types[0], atom_expr2(
        &arena, atom_symbol(&arena, "StateMonad"), string)));
    free(types);
    /* HE types a state whose value has no type (StateMonad %Undefined%),
     * which get-state's (StateMonad $t) reads. */
    cell.content_type = NULL;
    count = service->infer(&space, &arena, state, &types);
    assert(count == 1u && atom_eq(types[0], atom_expr2(
        &arena, atom_symbol(&arena, "StateMonad"),
        atom_symbol(&arena, "%Undefined%"))));
    free(types);
    eval_profiled_type_cache_free_for_current_thread();
    space_free(&space);
    arena_free(&arena);
    puts("PASS: grounded type inference preserves intrinsic, budgeted and mutable type authority without value hashing");
}

static void test_shared_profile_cache_admission(
    const CettaHeProfiledTypeInferenceDirectServiceV1 *service) {
    Arena arena;
    arena_init(&arena);
    arena_set_hashcons(&arena, NULL);
    Space space;
    space_init(&space);
    Atom *node = atom_symbol(&arena, "cache-admission-node");
    Atom *dag = atom_int(&arena, 1);
    for (unsigned depth = 0u; depth < 40u; depth++)
        dag = atom_expr3(&arena, node, dag, dag);

    eval_profiled_type_cache_free_for_current_thread();
#if CETTA_BUILD_WITH_RUNTIME_STATS
    cetta_runtime_stats_reset();
    cetta_runtime_stats_enable();
#endif
    /* The expanded tree is huge, but its immutable graph is small. Input
     * admission uses constructor summaries; compare both cached queries to
     * the independent transient service. */
    for (unsigned repeat = 0u; repeat < 2u; repeat++) {
        Atom **types = NULL, **reference = NULL;
        uint32_t count = service->infer(&space, &arena, dag, &types);
        uint32_t reference_count = service->infer_transient(
            &space, &arena, dag, &reference);
        assert(count == reference_count);
        for (uint32_t i = 0u; i < count; i++)
            assert(atom_eq(types[i], reference[i]));
        free(types);
        free(reference);
    }
#if CETTA_BUILD_WITH_RUNTIME_STATS
    CettaRuntimeStats stats;
    cetta_runtime_stats_snapshot(&stats);
    cetta_runtime_stats_disable();
    assert(stats.counters[CETTA_RUNTIME_COUNTER_HE_PROFILED_TYPE_CACHE_HIT] == 1u);
    assert(stats.counters[CETTA_RUNTIME_COUNTER_HE_PROFILED_TYPE_CACHE_MISS] == 1u);
#endif

    /* A small input may have a large shared result. Declining its store must
     * preserve the ordered result from the transient service. */
    Atom *type = atom_symbol(&arena, "cache-admission-leaf");
    for (unsigned depth = 0u; depth < 8u; depth++)
        type = atom_expr3(&arena, node, type, type);
    Atom *subject = atom_symbol(&arena, "cache-admission-subject");
    space_add(&space, atom_expr3(
        &arena, atom_symbol_id(&arena, g_builtin_syms.colon), subject, type));
    eval_profiled_type_cache_free_for_current_thread();
#if CETTA_BUILD_WITH_RUNTIME_STATS
    cetta_runtime_stats_reset();
    cetta_runtime_stats_enable();
#endif
    for (unsigned repeat = 0u; repeat < 2u; repeat++) {
        Atom **types = NULL, **reference = NULL;
        uint32_t count = service->infer(&space, &arena, subject, &types);
        uint32_t reference_count = service->infer_transient(
            &space, &arena, subject, &reference);
        assert(count == 1u && reference_count == count);
        assert(atom_eq(types[0], type) && atom_eq(types[0], reference[0]));
        free(types);
        free(reference);
    }
#if CETTA_BUILD_WITH_RUNTIME_STATS
    cetta_runtime_stats_snapshot(&stats);
    cetta_runtime_stats_disable();
    assert(stats.counters[CETTA_RUNTIME_COUNTER_HE_PROFILED_TYPE_CACHE_HIT] == 0u);
    assert(stats.counters[CETTA_RUNTIME_COUNTER_HE_PROFILED_TYPE_CACHE_MISS] == 2u);
#endif

    /* Repeated aliases of a mutable cell are not stable cache keys, even
     * when its content type changes without a Space revision. */
    Atom *number = atom_symbol(&arena, "Number");
    Atom *string = atom_symbol(&arena, "String");
    StateCell cell = {.value = atom_int(&arena, 1), .content_type = number};
    Atom *state = atom_state(&arena, &cell);
    Atom *same = atom_symbol(&arena, "cache-admission-same");
    Atom *variable = atom_var(&arena, "$cache-admission-type");
    space_add(&space, atom_expr3(
        &arena, atom_symbol_id(&arena, g_builtin_syms.colon), same,
        atom_expr(&arena, (Atom *[]){atom_symbol_id(&arena, g_builtin_syms.arrow),
                                   variable, variable, variable}, 4u)));
    Atom *application = atom_expr3(&arena, same, state, state);
    uint64_t revision = space_revision(&space);
    for (unsigned repeat = 0u; repeat < 2u; repeat++) {
        cell.content_type = repeat == 0u ? number : string;
        Atom **types = NULL, **reference = NULL;
        uint32_t count = service->infer(&space, &arena, application, &types);
        uint32_t reference_count = service->infer_transient(
            &space, &arena, application, &reference);
        assert(space_revision(&space) == revision);
        assert(count == 1u && reference_count == count);
        assert(atom_eq(types[0], reference[0]));
        assert(atom_eq(types[0], atom_expr2(
            &arena, atom_symbol(&arena, "StateMonad"), cell.content_type)));
        free(types);
        free(reference);
    }
    eval_profiled_type_cache_free_for_current_thread();
    space_free(&space);
    arena_free(&arena);
    puts("PASS: bounded type-cache admission preserves shared inputs, result lists and mutable aliases");
}

typedef struct {
    Space *space;
    Arena *arena;
    unsigned solves;
    /* A provider that knows the first typing and cannot give the others. */
    bool first_row_only;
} TupleInference;

static uint32_t tuple_leading(void *context, Atom *subject, Atom ***types,
                              bool *more) {
    TupleInference *inference = context;
    SpaceHeTypings read;
    space_he_typings(inference->space, inference->arena, subject, true, &read);
    assert(!read.exhausted);
    free(read.errors);
    *types = read.types;
    *more = read.more;
    if (!inference->first_row_only || read.type_count < 2u)
        return read.type_count;
    *more = true;
    return 1u;
}

static uint32_t tuple_types(void *context, Atom *subject, Atom ***types) {
    TupleInference *inference = context;
    if (inference->first_row_only && subject->kind == ATOM_EXPR)
        return HE_TYPES_UNREAD;
    return space_he_type_answers(inference->space, inference->arena, subject, types);
}

static uint32_t tuple_solve(void *context, Arena *arena, Atom *call,
                            Atom *signature, Atom ***types,
                            Atom ***errors, uint32_t *error_count) {
    TupleInference *inference = context;
    ++inference->solves;
    bool limited = false;
    uint32_t count = space_he_call_types(inference->space, arena, call, signature,
                                         types, &limited, errors, error_count);
    return limited ? HE_TYPES_UNREAD : count;
}

/* The first path that applies, in the order of HE's search, whether the
 * leading typings of an argument decide it or only all of them do; every
 * path's error where none applies. */
static void test_tuple_applicability(Arena *arena) {
    Space space;
    space_init(&space);
    Atom *colon = atom_symbol_id(arena, g_builtin_syms.colon);
    Atom *arrow = atom_symbol_id(arena, g_builtin_syms.arrow);
    Atom *any = atom_undefined_type(arena);
    Atom *t = atom_var(arena, "$tuple-type");
    Atom *a = atom_symbol(arena, "A"), *b = atom_symbol(arena, "B");
    Atom *ab = atom_expr2(arena, a, b), *bb = atom_expr2(arena, b, b);
    Atom *field = atom_expr(arena, (Atom *[]){atom_symbol(arena, "field")}, 1u);
    Atom *right = atom_symbol(arena, "right");
    Atom *row = atom_expr2(arena, field, right);
    Atom *earlier = atom_symbol(arena, "earlier");
    space_add(&space, atom_expr3(arena, colon, field, atom_expr2(arena, arrow, a)));
    space_add(&space, atom_expr3(arena, colon, field, b));
    space_add(&space, atom_expr3(arena, colon, field, a));
    space_add(&space, atom_expr3(arena, colon, right, b));
    space_add(&space, atom_expr3(arena, colon, earlier, ab));
    space_add(&space, atom_expr3(arena, colon, earlier, bb));

    TupleInference inference = {.space = &space, .arena = arena};
    HeTypeApplicationServices services = {
        .context = &inference, .infer = tuple_types, .infer_leading = tuple_leading,
        .first_applicable = true, .depth_first_errors = true,
    };
    HeTypeErrors errors;
    HeTypeContracts contracts;
    he_type_errors_init(&errors);
    he_type_contracts_init(&contracts);
    Atom *op = atom_symbol(arena, "choose");
    Atom *call = atom_expr2(arena, op, row);
    Atom *both = atom_expr3(arena, arrow, t, t);
    /* A head arrow is not the first tuple coordinate. */
    assert(he_type_call_applicable(arena, call, both, any, false,
                                  &services, &errors, &contracts) == HE_TYPE_APPLICABLE);
    assert(!errors.len && contracts.len == 1u && atom_eq(contracts.items[0], bb));
    he_type_contracts_free(&contracts);

    /* The next formal is independent. A shared type variable instead
     * needs the rest of the product when only the later row fits. */
    Atom *two = atom_expr3(arena, op, row, earlier);
    Atom *independent = atom_expr(arena,
        (Atom *[]){arrow, t, atom_symbol(arena, "Atom"), b}, 4u);
    assert(he_type_call_applicable(arena, two, independent, any, false,
                                  &services, &errors, &contracts) == HE_TYPE_APPLICABLE);
    assert(!errors.len && contracts.len == 1u && atom_eq(contracts.items[0], b));
    he_type_contracts_free(&contracts);

    Atom *related = atom_expr(arena, (Atom *[]){arrow, t, t, t}, 4u);
    Atom *only_ab = atom_symbol(arena, "only-ab");
    space_add(&space, atom_expr3(arena, colon, only_ab, ab));
    two = atom_expr3(arena, op, row, only_ab);
    assert(he_type_call_applicable(arena, two, related, any, false,
                                  &services, &errors, &contracts) == HE_TYPE_APPLICABLE);
    assert(!errors.len && contracts.len == 1u && atom_eq(contracts.items[0], ab));
    he_type_contracts_free(&contracts);

    /* A leading reading is the beginning of HE's list, and says when the
     * list goes on. */
    Atom *fields[34];
    for (size_t j = 0; j < 34; ++j) fields[j] = field;
    Atom *six = atom_expr(arena, fields, 6u);
    SpaceHeTypings all, leading;
    space_he_typings(&space, arena, six, false, &all);
    /* Its head takes part with its two values, the others also as functions. */
    assert(all.type_count == 2u * 3u * 3u * 3u * 3u * 3u && !all.more && !all.exhausted);
    space_he_typings(&space, arena, six, true, &leading);
    assert(leading.type_count && leading.more && !leading.exhausted);
    for (uint32_t j = 0u; j < leading.type_count; j++)
        assert(atom_eq(leading.types[j], all.types[j]));
    space_he_typings_free(&all);
    space_he_typings_free(&leading);

    /* With three types per field, all typings together do not fit in a
     * uint32_t. The leading ones can still be read, and where all are asked
     * for, those come with the word that they are not all. */
    Atom *wide = atom_expr(arena, fields, 34u);
    space_he_typings(&space, arena, wide, true, &leading);
    assert(leading.type_count && leading.more && !leading.exhausted);
    assert(leading.types[0]->expr.len == 34u);
    space_he_typings(&space, arena, wide, false, &all);
    assert(all.limited && !all.more && !all.exhausted && !all.error_count);
    assert(all.type_count == leading.type_count);
    for (uint32_t j = 0u; j < all.type_count; j++)
        assert(atom_eq(all.types[j], leading.types[j]));
    space_he_typings_free(&all);
    space_he_typings_free(&leading);

    /* A later return constraint can disqualify an earlier match. The
     * entire search must run before solving for a different signature. */
    services.call_types = tuple_solve;
    assert(he_type_call_applicable(arena, call, both, ab, false,
                                  &services, &errors, &contracts) == HE_TYPE_APPLICABLE);
    assert(!inference.solves);
    assert(!errors.len && contracts.len == 1u && atom_eq(contracts.items[0], ab));
    services.call_types = NULL;
    he_type_contracts_free(&contracts);
    assert(he_type_call_applicable(arena, call, both, a, false,
                                  &services, &errors, &contracts) == HE_TYPE_INAPPLICABLE);
    assert(errors.len == 2u && !contracts.len);
    he_type_errors_free(&errors);

    /* A provider that cannot give the remaining typings: that the first
     * one fails is no negative answer. */
    inference.first_row_only = true;
    assert(he_type_call_applicable(arena, call, both, ab, false,
                                  &services, &errors, &contracts) == HE_TYPE_APPLICATION_INCOMPLETE);
    assert(!errors.len && !contracts.len);
    /* The first one alone does decide where it applies. */
    assert(he_type_call_applicable(arena, call, both, bb, false,
                                  &services, &errors, &contracts) == HE_TYPE_APPLICABLE);
    assert(!errors.len && contracts.len == 1u && atom_eq(contracts.items[0], bb));
    he_type_contracts_free(&contracts);
    inference.first_row_only = false;

    /* The older path's second choice precedes the newer path's first: AB,
     * not BB. */
    Atom *pair = atom_expr3(arena, op, earlier, row);
    assert(he_type_call_applicable(arena, pair, related, any, false,
                                  &services, &errors, &contracts) == HE_TYPE_APPLICABLE);
    assert(!errors.len && contracts.len == 1u);
    assert(atom_eq(contracts.items[0], ab));
    he_type_contracts_free(&contracts);
    /* Where the older path's second choice is not known, the newer path's
     * first is no answer either. */
    inference.first_row_only = true;
    assert(he_type_call_applicable(arena, pair, related, any, false,
                                  &services, &errors, &contracts) == HE_TYPE_APPLICATION_INCOMPLETE);
    assert(!errors.len && !contracts.len);
    inference.first_row_only = false;

    services.first_applicable = false;
    assert(he_type_call_applicable(arena, call, both, any, false,
                                  &services, &errors, &contracts) == HE_TYPE_APPLICABLE);
    assert(!errors.len && contracts.len == 2u);
    assert(atom_eq(contracts.items[0], bb) && atom_eq(contracts.items[1], ab));
    he_type_contracts_free(&contracts);
    he_type_errors_free(&errors);
    space_free(&space);
    puts("PASS: leading and complete typings choose the first applicable path and reject a call in full");
}


int main(void) {
    Arena persistent;
    TermUniverse universe;
    Space space;
    SymbolTable symbols;
    VarInternTable variables;

    arena_init(&persistent);
    arena_set_runtime_kind(
        &persistent, CETTA_ARENA_RUNTIME_KIND_PERSISTENT);
    term_universe_init(&universe);
    term_universe_set_persistent_arena(&universe, &persistent);
    symbol_table_init(&symbols);
    symbol_table_init_builtins(&symbols, &g_builtin_syms);
    var_intern_init(&variables);
    g_symbols = &symbols;
    g_var_intern = &variables;
    space_init_with_universe(&space, &universe);
    test_he_type_policy_component(&persistent);
    test_tuple_applicability(&persistent);

    const CettaHeTypingCoreDirectServiceV1 *core_service =
        &cetta_he_typing_core_direct_service_v1;
    assert(cetta_he_typing_core_direct_service_v1_is_valid(core_service));
    assert(core_service->authority ==
        &cetta_he_typing_core_direct_authority_v1);
    assert(core_service->classify_consistency ==
        he_typing_classify_consistency);
    assert(core_service->normalize_type ==
        he_typing_normalize_type_status_budgeted);
    assert(core_service->check_refinement ==
        he_typing_check_refinement_status_budgeted);
    assert(core_service->check_term ==
        he_typing_check_term_outcome_budgeted);

    const CettaHeProfiledTypeInferenceDirectServiceV1 *profile_service =
        &cetta_he_profiled_type_inference_direct_service_v1;
    assert(cetta_he_profiled_type_inference_direct_service_v1_is_valid(
        profile_service));
    assert(profile_service->authority ==
        &cetta_he_profiled_type_inference_direct_authority_v1);
    assert(profile_service->infer == eval_get_atom_types_profiled);
    assert(profile_service->infer_transient ==
        eval_get_atom_types_profiled_transient);
    assert(profile_service->infer_budgeted ==
        eval_get_atom_types_profiled_budgeted);
    assert(profile_service->infer_structural ==
        eval_get_atom_types_structural_profiled);
    assert(profile_service->infer_structural_budgeted ==
        eval_get_atom_types_structural_profiled_budgeted);
    test_grounded_profile_inference(profile_service);
    test_shared_profile_cache_admission(profile_service);

    assert(cetta_he_inference_contracts_v1_are_valid());
    static const char *const inference_names[] = {
        "eval_get_atom_types_profiled",
        "eval_get_atom_types_profiled_transient",
        "eval_get_atom_types_profiled_budgeted",
        "eval_get_atom_types_structural_profiled",
        "eval_get_atom_types_structural_profiled_budgeted",
    };
    for (unsigned index = 0u; index < CETTA_HE_INFERENCE_API_V1_COUNT;
         index++) {
        const CettaHeCollectionContractV1 *contract =
            cetta_he_inference_contract_v1((CettaHeInferenceApiV1)index);
        assert(contract);
        assert((unsigned)contract->api == index);
        assert(strcmp(contract->name, inference_names[index]) == 0);
        assert(contract->order_semantic);
        assert(contract->multiplicity_semantic);
    }
    assert(cetta_he_inference_contract_v1(
               CETTA_HE_INFERENCE_API_V1_COUNT) == NULL);

    assert(!cetta_he_outcome_is_budget_sensitive(
        CETTA_NIK_OUTCOME_ESTABLISHED));
    assert(!cetta_he_outcome_is_budget_sensitive(
        CETTA_NIK_OUTCOME_REFUTED));
    assert(!cetta_he_outcome_is_budget_sensitive(
        CETTA_NIK_OUTCOME_OUTSIDE_FRAGMENT));
    assert(cetta_he_outcome_is_budget_sensitive(
        CETTA_NIK_OUTCOME_INCOMPLETE));
    assert(!cetta_he_normalize_status_is_exhaustion(
        CETTA_HE_NORMALIZE_COMPLETE));
    assert(cetta_he_normalize_status_is_exhaustion(
        CETTA_HE_NORMALIZE_RESOURCE));
    assert(cetta_he_normalize_status_is_exhaustion(
        CETTA_HE_NORMALIZE_DEPTH));
    assert(!cetta_he_normalize_status_is_exhaustion(
        CETTA_HE_NORMALIZE_AMBIGUOUS));
    assert(!cetta_he_normalize_status_is_exhaustion(
        CETTA_HE_NORMALIZE_NO_RESULT));
    assert(!cetta_he_normalize_status_is_exhaustion(
        CETTA_HE_NORMALIZE_INADMISSIBLE));
    assert(!cetta_he_normalize_status_is_exhaustion(
        CETTA_HE_NORMALIZE_PROVISIONAL));

    assert(cetta_he_search_strategy_contracts_v1_are_valid());
    static const char *const search_names[] = {
        "search-inhabitants",
        "search-first-inhabitant",
        "type-forward-step",
        "type-forward-closure",
    };
    for (unsigned index = 0u; index < CETTA_HE_SEARCH_STRATEGY_V1_COUNT;
         index++) {
        const CettaHeSearchStrategyContractV1 *contract =
            cetta_he_search_strategy_contract_v1(
                (CettaHeSearchStrategyApiV1)index);
        assert(contract);
        assert((unsigned)contract->api == index);
        assert(strcmp(contract->name, search_names[index]) == 0);
        assert(!contract->exhaustion_may_reject);
        assert(contract->exhaustive_empty_may_reject ==
               (index == CETTA_HE_SEARCH_FIRST_INHABITANT_V1));
    }
    assert(cetta_he_search_strategy_contract_v1(
               CETTA_HE_SEARCH_STRATEGY_V1_COUNT) == NULL);

    const CettaNikDirectSourceBindingV1 *source =
        &he_typing_consistency_core_source_binding_v1;
    assert(cetta_nik_direct_source_binding_v1_is_valid(source));
    assert(source->authority == core_service->authority);
    assert(source->authority != profile_service->authority);
    assert(strcmp(source->schema_id, "finite-horn-gslt-v1") == 0);
    assert(strcmp(
        source->presentation_id, "he-typing-consistency-core") == 0);
    assert(strcmp(
        source->semantic_scope, "he.typing.consistency-core") == 0);
    assert(source->coverage ==
        CETTA_NIK_DIRECT_SOURCE_AUTHORED_FRAGMENT);

    const CettaNikDirectSourceBindingV1 *profile_source =
        &he_profiled_type_inference_core_source_binding_v1;
    assert(cetta_nik_direct_source_binding_v1_is_valid(profile_source));
    assert(profile_source->authority == profile_service->authority);
    assert(profile_source->authority != core_service->authority);
    assert(strcmp(profile_source->schema_id, "finite-horn-gslt-v1") == 0);
    assert(strcmp(
        profile_source->presentation_id,
        "he-profiled-type-inference-core") == 0);
    assert(strcmp(
        profile_source->semantic_scope,
        "he.profiled-type-inference.ground-declaration-application-core") == 0);
    assert(profile_source->coverage ==
        CETTA_NIK_DIRECT_SOURCE_AUTHORED_FRAGMENT);

    const CettaNikDirectSourceBindingV1 *closed_ground_source =
        &he_typing_closed_ground_core_source_binding_v1;
    assert(cetta_nik_direct_source_binding_v1_is_valid(
        closed_ground_source));
    assert(closed_ground_source->authority == core_service->authority);
    assert(closed_ground_source->authority != profile_service->authority);
    assert(strcmp(
        closed_ground_source->schema_id, "finite-horn-gslt-v1") == 0);
    assert(strcmp(
        closed_ground_source->presentation_id,
        "he-typing-closed-ground-core-v1") == 0);
    assert(strcmp(
        closed_ground_source->semantic_scope,
        "he.typing.closed-ground-decision-core") == 0);
    assert(closed_ground_source->coverage ==
        CETTA_NIK_DIRECT_SOURCE_AUTHORED_FRAGMENT);

    CettaNikDirectSourceBindingV1 invalid_source = *source;
    invalid_source.semantic_scope = "";
    assert(!cetta_nik_direct_source_binding_v1_is_valid(&invalid_source));
    invalid_source = *profile_source;
    invalid_source.authority = NULL;
    assert(!cetta_nik_direct_source_binding_v1_is_valid(&invalid_source));
    invalid_source = *profile_source;
    invalid_source.coverage = (CettaNikDirectSourceCoverageV1)0;
    assert(!cetta_nik_direct_source_binding_v1_is_valid(&invalid_source));
    invalid_source = *closed_ground_source;
    invalid_source.presentation_id = "";
    assert(!cetta_nik_direct_source_binding_v1_is_valid(&invalid_source));
    invalid_source = *source;
    invalid_source.source_sha256 = "short";
    assert(!cetta_nik_direct_source_binding_v1_is_valid(&invalid_source));
    invalid_source = *source;
    invalid_source.package_sha256 = "short";
    assert(!cetta_nik_direct_source_binding_v1_is_valid(&invalid_source));

    Atom *number = atom_symbol(&persistent, "Number");
    Atom *string = atom_symbol(&persistent, "String");
    Atom *dynamic = atom_symbol(&persistent, "%Undefined%");
    assert(number && string && dynamic);
    assert(core_service->classify_consistency(number, number, 64u) ==
        CETTA_HE_EDGE_EXACT);
    assert(core_service->classify_consistency(number, string, 64u) ==
        he_typing_classify_consistency(number, string, 64u));
    assert(core_service->classify_consistency(number, string, 64u) ==
        CETTA_HE_EDGE_NONE);
    Atom *space_kind = atom_symbol(&persistent, "SpaceType");
    Atom *space_value_type = atom_expr2(
        &persistent, atom_symbol(&persistent, "Space"),
        atom_symbol(&persistent, "Atom"));
    Bindings space_match;
    bindings_init(&space_match);
    assert(match_types(space_value_type, space_kind, &space_match, &persistent));
    assert(space_match.len == 0u);
    assert(match_types(space_kind, space_value_type, &space_match, &persistent));
    assert(space_match.len == 0u);
    assert(core_service->classify_consistency(
               space_value_type, space_kind, 64u) ==
           CETTA_HE_EDGE_STRUCTURAL);
    assert(core_service->classify_consistency(
               space_kind, space_value_type, 64u) ==
           CETTA_HE_EDGE_STRUCTURAL);
    Atom *space_lookalike = atom_symbol(&persistent, "SpaceTypo");
    assert(!type_match_uses_space_class_bridge(
        space_value_type, space_lookalike));
    bindings_free(&space_match);

    Atom *list_number = atom_expr2(
        &persistent, atom_symbol(&persistent, "List"), number);
    Atom *normalized = NULL;
    CettaHeTypingBudget direct_budget;
    he_typing_budget_init(&direct_budget, 0u);
    assert(core_service->normalize_type(
               &persistent, &space, list_number,
               &direct_budget, &normalized) ==
           CETTA_HE_NORMALIZE_COMPLETE);
    assert(normalized == list_number);
    assert(direct_budget.work_steps_observed > 0u);

    Atom *refinement_detail = NULL;
    he_typing_budget_init_unbounded(&direct_budget);
    assert(core_service->check_refinement(
               &persistent, &space, list_number,
               &direct_budget, &refinement_detail) ==
           CETTA_HE_REFINEMENT_VALID);
    assert(refinement_detail == NULL);

    Atom *typing_detail = NULL;
    CettaHeTypingEdge typing_edge = CETTA_HE_EDGE_NONE;
    he_typing_budget_init_unbounded(&direct_budget);
    assert(core_service->check_term(
               &persistent, &space, atom_int(&persistent, 7), number,
               &direct_budget, false, &typing_edge, &typing_detail) ==
           CETTA_NIK_OUTCOME_ESTABLISHED);
    assert(typing_edge == CETTA_HE_EDGE_EXACT);

    typing_detail = NULL;
    typing_edge = CETTA_HE_EDGE_UNKNOWN;
    he_typing_budget_init_unbounded(&direct_budget);
    assert(core_service->check_term(
               &persistent, &space, atom_int(&persistent, 7), string,
               &direct_budget, false, &typing_edge, &typing_detail) ==
           CETTA_NIK_OUTCOME_REFUTED);
    assert(typing_edge == CETTA_HE_EDGE_NONE);

    typing_detail = NULL;
    typing_edge = CETTA_HE_EDGE_NONE;
    he_typing_budget_init_unbounded(&direct_budget);
    assert(core_service->check_term(
               &persistent, &space, atom_int(&persistent, 7), dynamic,
               &direct_budget, false, &typing_edge, &typing_detail) ==
           CETTA_NIK_OUTCOME_ESTABLISHED);
    assert(typing_edge == CETTA_HE_EDGE_DYNAMIC);

    typing_detail = NULL;
    typing_edge = CETTA_HE_EDGE_NONE;
    he_typing_budget_init_unbounded(&direct_budget);
    assert(core_service->check_term(
               &persistent, &space, atom_int(&persistent, 7), dynamic,
               &direct_budget, true, &typing_edge, &typing_detail) ==
           CETTA_NIK_OUTCOME_OUTSIDE_FRAGMENT);
    assert(typing_edge == CETTA_HE_EDGE_DYNAMIC);

    Atom **inferred_types = NULL;
    uint32_t inferred_count = profile_service->infer(
        &space, &persistent, atom_int(&persistent, 7), &inferred_types);
    bool inferred_number = type_list_has_symbol(
        inferred_types, inferred_count, "Number");
    free(inferred_types);
    assert(inferred_count > 0u && inferred_number);

    Atom *subject = atom_symbol(&persistent, "typed-subject");
    inferred_types = NULL;
    inferred_count = profile_service->infer(
        &space, &persistent, subject, &inferred_types);
    assert(!type_list_has_symbol(inferred_types, inferred_count, "String"));
    free(inferred_types);
    space_add(
        &space,
        atom_expr3(
            &persistent, atom_symbol(&persistent, ":"), subject, string));
    inferred_types = NULL;
    inferred_count = profile_service->infer(
        &space, &persistent, subject, &inferred_types);
    assert(type_list_has_symbol(inferred_types, inferred_count, "String"));
    free(inferred_types);

    Atom *inferred_id = atom_symbol(&persistent, "inferred-id");
    Atom *number_to_number = atom_expr3(
        &persistent, atom_symbol(&persistent, "->"), number, number);
    assert(inferred_id && number_to_number);
    space_add(
        &space,
        atom_expr3(
            &persistent, atom_symbol(&persistent, ":"),
            inferred_id, number_to_number));
    Atom *accepted_application = atom_expr2(
        &persistent, inferred_id, atom_int(&persistent, 7));
    inferred_types = NULL;
    inferred_count = profile_service->infer(
        &space, &persistent, accepted_application, &inferred_types);
    assert(type_list_has_symbol(inferred_types, inferred_count, "Number"));
    free(inferred_types);

    Atom *refuted_application = atom_expr2(
        &persistent, inferred_id, atom_string(&persistent, "wrong"));
    inferred_types = NULL;
    inferred_count = profile_service->infer(
        &space, &persistent, refuted_application, &inferred_types);
    assert(!type_list_has_symbol(inferred_types, inferred_count, "Number"));
    free(inferred_types);

    /* The five list-valued operations are sequence/bag APIs.  Direct
       annotations and inferred result types retain logical order and repeated
       occurrences; the budgeted forms may return only a sound prefix (or the
       empty prefix) and must lower `complete` when capacity prevents the full
       sequence. */
    Atom *type_one = atom_symbol(&persistent, "ContractTypeOne");
    Atom *type_two = atom_symbol(&persistent, "ContractTypeTwo");
    Atom *contract_subject = atom_symbol(&persistent, "contract-subject");
    assert(type_one && type_two && contract_subject);
    space_add(&space, atom_expr3(
        &persistent, atom_symbol(&persistent, ":"), contract_subject,
        type_one));
    space_add(&space, atom_expr3(
        &persistent, atom_symbol(&persistent, ":"), contract_subject,
        type_two));
    space_add(&space, atom_expr3(
        &persistent, atom_symbol(&persistent, ":"), contract_subject,
        type_one));
    static const char *const direct_sequence[] = {
        "ContractTypeOne", "ContractTypeTwo", "ContractTypeOne",
    };

    inferred_types = NULL;
    inferred_count = profile_service->infer(
        &space, &persistent, contract_subject, &inferred_types);
    assert(type_list_matches_symbols(
        inferred_types, inferred_count, direct_sequence, 3u));
    free(inferred_types);

    /* The second call is served by the profiled memo and must preserve the
       same ordered multiplicity. */
    inferred_types = NULL;
    inferred_count = profile_service->infer(
        &space, &persistent, contract_subject, &inferred_types);
    assert(type_list_matches_symbols(
        inferred_types, inferred_count, direct_sequence, 3u));
    free(inferred_types);

    inferred_types = NULL;
    inferred_count = profile_service->infer_transient(
        &space, &persistent, contract_subject, &inferred_types);
    assert(type_list_matches_symbols(
        inferred_types, inferred_count, direct_sequence, 3u));
    free(inferred_types);

    CettaTypeInferenceBudget complete_inference = inference_budget(3u);
    inferred_types = NULL;
    inferred_count = profile_service->infer_budgeted(
        &space, &persistent, contract_subject, &inferred_types,
        &complete_inference);
    assert(complete_inference.complete);
    assert(!complete_inference.type_capacity_exhausted);
    assert(type_list_matches_symbols(
        inferred_types, inferred_count, direct_sequence, 3u));
    free(inferred_types);

    CettaTypeInferenceBudget partial_inference = inference_budget(2u);
    inferred_types = NULL;
    inferred_count = profile_service->infer_budgeted(
        &space, &persistent, contract_subject, &inferred_types,
        &partial_inference);
    assert(!partial_inference.complete);
    assert(partial_inference.type_capacity_exhausted);
    assert(type_list_is_drawn_from(
        inferred_types, inferred_count, direct_sequence, 3u));
    free(inferred_types);

    Atom *reverse_subject = atom_symbol(&persistent, "reverse-subject");
    assert(reverse_subject);
    space_add(&space, atom_expr3(
        &persistent, atom_symbol(&persistent, ":"), reverse_subject,
        type_two));
    space_add(&space, atom_expr3(
        &persistent, atom_symbol(&persistent, ":"), reverse_subject,
        type_one));
    static const char *const reverse_sequence[] = {
        "ContractTypeTwo", "ContractTypeOne",
    };
    inferred_types = NULL;
    inferred_count = profile_service->infer_transient(
        &space, &persistent, reverse_subject, &inferred_types);
    assert(type_list_matches_symbols(
        inferred_types, inferred_count, reverse_sequence, 2u));
    free(inferred_types);

    Atom *argument_type = atom_symbol(&persistent, "ContractArgument");
    Atom *contract_argument = atom_symbol(&persistent, "contract-argument");
    Atom *contract_operator = atom_symbol(&persistent, "contract-operator");
    assert(argument_type && contract_argument && contract_operator);
    space_add(&space, atom_expr3(
        &persistent, atom_symbol(&persistent, ":"), contract_argument,
        argument_type));
    space_add(&space, atom_expr3(
        &persistent, atom_symbol(&persistent, ":"), contract_operator,
        atom_expr3(&persistent, atom_symbol(&persistent, "->"),
                   argument_type, type_one)));
    space_add(&space, atom_expr3(
        &persistent, atom_symbol(&persistent, ":"), contract_operator,
        atom_expr3(&persistent, atom_symbol(&persistent, "->"),
                   argument_type, type_two)));
    space_add(&space, atom_expr3(
        &persistent, atom_symbol(&persistent, ":"), contract_operator,
        atom_expr3(&persistent, atom_symbol(&persistent, "->"),
                   argument_type, type_one)));
    Atom *contract_application = atom_expr2(
        &persistent, contract_operator, contract_argument);
    inferred_types = NULL;
    inferred_count = profile_service->infer_structural(
        &space, &persistent, contract_application, &inferred_types);
    assert(type_list_matches_symbols(
        inferred_types, inferred_count, direct_sequence, 3u));
    free(inferred_types);

    CettaTypeInferenceBudget structural_budget = inference_budget(3u);
    inferred_types = NULL;
    inferred_count = profile_service->infer_structural_budgeted(
        &space, &persistent, contract_application, &inferred_types,
        &structural_budget);
    assert(structural_budget.complete);
    assert(!structural_budget.type_capacity_exhausted);
    assert(type_list_matches_symbols(
        inferred_types, inferred_count, direct_sequence, 3u));
    free(inferred_types);

    /* Capacity exhaustion is an incomplete judgment, never a refutation. */
    typing_detail = NULL;
    typing_edge = CETTA_HE_EDGE_NONE;
    he_typing_budget_init_unbounded(&direct_budget);
    direct_budget.type_capacity = 2u;
    assert(core_service->check_term(
               &persistent, &space, contract_subject, type_one,
               &direct_budget, false, &typing_edge, &typing_detail) ==
           CETTA_NIK_OUTCOME_INCOMPLETE);
    assert(direct_budget.type_capacity_exhausted);

    typing_detail = NULL;
    typing_edge = CETTA_HE_EDGE_NONE;
    he_typing_budget_init_unbounded(&direct_budget);
    direct_budget.type_capacity = 3u;
    assert(core_service->check_term(
               &persistent, &space, contract_subject, type_one,
               &direct_budget, false, &typing_edge, &typing_detail) ==
           CETTA_NIK_OUTCOME_ESTABLISHED);
    assert(!direct_budget.type_capacity_exhausted);

#if CETTA_BUILD_WITH_RUNTIME_STATS
    Atom *cached_subject = atom_symbol(&persistent, "cached-subject");
    Atom *cached_number_annotation = atom_expr3(
        &persistent, atom_symbol(&persistent, ":"),
        cached_subject, number);
    Atom *cached_string_annotation = atom_expr3(
        &persistent, atom_symbol(&persistent, ":"),
        cached_subject, string);
    assert(cached_subject);
    assert(cached_number_annotation && cached_string_annotation);
    space_add(&space, cached_number_annotation);
    eval_profiled_type_cache_free_for_current_thread();
    cetta_runtime_stats_reset();
    cetta_runtime_stats_enable();
    const uint32_t repeated_queries = 100000u;
    for (uint32_t query = 0u; query < repeated_queries; query++) {
        inferred_types = NULL;
        inferred_count = profile_service->infer(
            &space, &persistent, cached_subject, &inferred_types);
        assert(type_list_has_symbol(
            inferred_types, inferred_count, "Number"));
        free(inferred_types);
    }
    CettaRuntimeStats cache_stats;
    cetta_runtime_stats_snapshot(&cache_stats);
    assert(cache_stats.counters[
        CETTA_RUNTIME_COUNTER_HE_PROFILED_TYPE_CACHE_MISS] <= 1u);

    assert(space_remove(&space, cached_number_annotation));
    space_add(&space, cached_string_annotation);
    inferred_types = NULL;
    inferred_count = profile_service->infer(
        &space, &persistent, cached_subject, &inferred_types);
    assert(!type_list_has_symbol(inferred_types, inferred_count, "Number"));
    assert(type_list_has_symbol(inferred_types, inferred_count, "String"));
    free(inferred_types);
    cetta_runtime_stats_snapshot(&cache_stats);
    cetta_runtime_stats_disable();
    assert(cache_stats.counters[
        CETTA_RUNTIME_COUNTER_HE_PROFILED_TYPE_CACHE_MISS] <= 2u);

    /* The four other APIs are deliberately transient. */
    cetta_runtime_stats_reset();
    cetta_runtime_stats_enable();
    inferred_types = NULL;
    inferred_count = profile_service->infer_transient(
        &space, &persistent, cached_subject, &inferred_types);
    free(inferred_types);
    inferred_types = NULL;
    inferred_count = profile_service->infer_structural(
        &space, &persistent, cached_subject, &inferred_types);
    free(inferred_types);
    CettaTypeInferenceBudget transient_budget = inference_budget(0u);
    inferred_types = NULL;
    inferred_count = profile_service->infer_budgeted(
        &space, &persistent, cached_subject, &inferred_types,
        &transient_budget);
    free(inferred_types);
    transient_budget = inference_budget(0u);
    inferred_types = NULL;
    inferred_count = profile_service->infer_structural_budgeted(
        &space, &persistent, cached_subject, &inferred_types,
        &transient_budget);
    free(inferred_types);
    cetta_runtime_stats_snapshot(&cache_stats);
    cetta_runtime_stats_disable();
    assert(cache_stats.counters[
        CETTA_RUNTIME_COUNTER_HE_PROFILED_TYPE_CACHE_MISS] == 0u);
    assert(cache_stats.counters[
        CETTA_RUNTIME_COUNTER_HE_PROFILED_TYPE_CACHE_HIT] == 0u);
#endif

    CettaNikDirectAuthorityTokenV1 pure_core_token;
    assert(cetta_he_typing_core_direct_authority_token_v1(
        NULL, 7u, &pure_core_token));
    assert(pure_core_token.length ==
        CETTA_NIK_DIRECT_AUTHORITY_TOKEN_BASE_WORDS);
    assert(cetta_he_typing_core_direct_authority_token_v1_is_current(
        &pure_core_token, NULL, 7u));
    assert(!cetta_he_typing_core_direct_authority_token_v1_is_current(
        &pure_core_token, NULL, 8u));

    CettaNikDirectAuthorityTokenV1 pure_profile_token;
    assert(cetta_he_profiled_type_inference_direct_authority_token_v1(
        NULL, 7u, &pure_profile_token));
    assert(cetta_he_profiled_type_inference_direct_authority_token_v1_is_current(
        &pure_profile_token, NULL, 7u));
    assert(!cetta_he_profiled_type_inference_direct_authority_token_v1_is_current(
        &pure_profile_token, NULL, 8u));
    assert(!cetta_nik_direct_authority_token_v1_equal(
        &pure_core_token, &pure_profile_token));

    CettaNikDirectAuthorityTokenV1 profile_space_token;
    assert(cetta_he_profiled_type_inference_direct_authority_token_v1(
        &space, 9u, &profile_space_token));
    assert(profile_space_token.length ==
        CETTA_NIK_DIRECT_AUTHORITY_TOKEN_BASE_WORDS + 3u);
    assert(cetta_he_profiled_type_inference_direct_authority_token_v1_is_current(
        &profile_space_token, &space, 9u));
    space_add(&space, atom_symbol(&persistent, "authority-mutation"));
    assert(!cetta_he_profiled_type_inference_direct_authority_token_v1_is_current(
        &profile_space_token, &space, 9u));

    /* An overlay's own revision does not change when its visible base is
     * mutated.  Profiled inference nevertheless reads that base, so the
     * admitted result must be invalidated by the authority-wide mutation
     * epoch rather than by the overlay revision alone. */
    Space overlay_base;
    Space overlay;
    space_init_with_universe(&overlay_base, &universe);
    Atom *overlay_subject = atom_symbol(&persistent, "overlay-subject");
    Atom *overlay_filler = atom_symbol(&persistent, "overlay-filler");
    Atom *number_annotation = atom_expr3(
        &persistent, atom_symbol(&persistent, ":"),
        overlay_subject, number);
    Atom *string_annotation = atom_expr3(
        &persistent, atom_symbol(&persistent, ":"),
        overlay_subject, string);
    assert(overlay_subject && overlay_filler &&
           number_annotation && string_annotation);
    space_add(&overlay_base, number_annotation);
    space_add(&overlay_base, overlay_filler);
    space_init_overlay(&overlay, &overlay_base);
    uint64_t overlay_revision = space_revision(&overlay);

    inferred_types = NULL;
    inferred_count = profile_service->infer(
        &overlay, &persistent, overlay_subject, &inferred_types);
    assert(type_list_has_symbol(inferred_types, inferred_count, "Number"));
    free(inferred_types);

    assert(space_remove(&overlay_base, number_annotation));
    space_add(&overlay_base, string_annotation);
    assert(space_revision(&overlay) == overlay_revision);
    inferred_types = NULL;
    inferred_count = profile_service->infer(
        &overlay, &persistent, overlay_subject, &inferred_types);
    assert(!type_list_has_symbol(inferred_types, inferred_count, "Number"));
    assert(type_list_has_symbol(inferred_types, inferred_count, "String"));
    free(inferred_types);

    space_free(&overlay);
    space_free(&overlay_base);

    CettaHeTypingCoreDirectServiceV1 invalid_core = *core_service;
    invalid_core.check_term = NULL;
    assert(!cetta_he_typing_core_direct_service_v1_is_valid(
        &invalid_core));
    invalid_core = *core_service;
    invalid_core.authority = NULL;
    assert(!cetta_he_typing_core_direct_service_v1_is_valid(
        &invalid_core));

    CettaHeProfiledTypeInferenceDirectServiceV1 invalid_profile =
        *profile_service;
    invalid_profile.infer = NULL;
    assert(!cetta_he_profiled_type_inference_direct_service_v1_is_valid(
        &invalid_profile));

    eval_profiled_type_cache_free_for_current_thread();
    space_free(&space);
    g_symbols = NULL;
    g_var_intern = NULL;
    var_intern_free(&variables);
    symbol_table_free(&symbols);
    term_universe_free(&universe);
    arena_free(&persistent);

    puts("PASS: HE outcomes and five list-inference contracts are live certificate-free NIK authorities");
    return 0;
}
