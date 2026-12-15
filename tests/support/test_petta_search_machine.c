#define _GNU_SOURCE

#include "open_equation_machine.h"
#include "eval.h"
#include "generated/petta_typecheck_v2_boundary_core_source_binding_v1.generated.h"
#include "generated/petta_typecheck_v2_source_binding_v1.generated.h"
#include "grounded.h"
#include "he_typing.h"
#include "library.h"
#include "parser.h"
#include "parallel_executor.h"
#include "shared_transition.h"
#include "match.h"
#include "petta_program.h"
#include "petta_runtime.h"
#include "petta_search_machine.h"
#include "runtime_names.h"
#include "search_control_advice.h"
#include "shared_transition.h"
#include "stats.h"
#include "petta_semantics.h"
#include "petta_type_policy.h"
#include "petta_typecheck.h"
#include "symbol.h"
#include "variant_shape.h"
#include "term_graph.h"
#include "binding/frame_identity.h"

#include <assert.h>
#include <inttypes.h>
#include <pthread.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/resource.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <unistd.h>

static Atom *parse_one(Arena *arena, const char *source) {
    Atom **forms = NULL;
    int count = parse_metta_text(source, arena, &forms);
    Atom *result = count == 1 && forms ? forms[0] : NULL;
    free(forms);
    return result;
}

static bool collection_offer_permit(void *context, const CettaSourceStep *step) {
    (void)step;
    return *(bool *)context;
}

static void collection_offer_visit(const TermUniverse *universe,
        TermUniverseRootVisit visit, void *visit_context, void *context) {
    (void)universe; (void)visit; (void)visit_context;
    (*(unsigned *)context)++;
}

static void test_tiny_collection_policy_offers(void) {
    const char *modes[] = {"off", "reclaim", "reclaim-every", "shadow-every"};
    const char *setting = getenv("CETTA_TERM_UNIVERSE_COLLECTION");
    char *saved = setting ? strdup(setting) : NULL;
    assert(!setting || saved);
    unsigned checks = 0u;
    for (unsigned mode = 0u; mode < 4u; mode++)
    for (unsigned measured = 0u; measured < 2u; measured++) {
        assert(setenv("CETTA_TERM_UNIVERSE_COLLECTION", modes[mode], 1) == 0);
        Arena persistent[2], answers[2];
        TermUniverse universes[2];
        Space spaces[2];
        PettaMachine machines[2];
        unsigned visits[2] = {0u};
        bool permit = false;
        PettaMachineHost host = {.context = &permit,
            .permit_transition = collection_offer_permit, .measure_stats = measured != 0u};
        for (unsigned owner = 0u; owner < 2u; owner++) {
            arena_init(&persistent[owner]);
            arena_init(&answers[owner]);
            term_universe_init(&universes[owner]);
            assert(universes[owner].collection_eager ==
                (mode >= 2u || CETTA_BUILD_WITH_TERM_UNIVERSE_COLLECTION_CHECKS));
            assert(universes[owner].collection_mode == (mode == 0u
                ? TERM_UNIVERSE_COLLECTION_OFF : mode == 3u
                    ? TERM_UNIVERSE_COLLECTION_SHADOW : TERM_UNIVERSE_COLLECTION_RECLAIM));
            term_universe_set_persistent_arena(&universes[owner], &persistent[owner]);
            assert(term_universe_add_root_provider(&universes[owner],
                collection_offer_visit, &visits[owner]));
            space_init_with_universe(&spaces[owner], &universes[owner]);
            space_add(&spaces[owner], parse_one(&persistent[owner], "(alive 7)"));
            assert(petta_machine_init(&machines[owner], &spaces[owner], &answers[owner],
                atom_int(&persistent[owner], 7), NULL, &host));
            assert(universes[owner].len < 64u && !visits[owner]);
            if (mode == 0u)
                assert(!term_universe_collect_at_safe_point(&universes[owner], NULL) && !visits[owner]);
        }
        term_universe_collection_inhibit_enter(&universes[0]);
        for (unsigned poll = 0u; poll < 16u; poll++) {
            unsigned owner = poll % 2u;
            if (poll == 4u)
                term_universe_collection_inhibit_leave(&universes[0]);
            if (poll == 8u)
                cetta_shared_transition_scope_enter();
            if (poll == 12u)
                cetta_shared_transition_scope_leave();
            unsigned before = visits[owner];
            Atom *answer = NULL;
            Bindings bindings;
            assert(petta_machine_next(&machines[owner], &answer, &bindings) ==
                PETTA_MACHINE_STEP_SUSPENDED && !answer);
            bindings_free(&bindings);
            bool expected = mode != 0u &&
                (mode >= 2u || CETTA_BUILD_WITH_TERM_UNIVERSE_COLLECTION_CHECKS) &&
                (owner != 0u || poll >= 4u) && (poll < 8u || poll >= 12u);
            if ((visits[owner] > before) != expected)
                fprintf(stderr, "tiny collection mode=%s measured=%u owner=%u poll=%u visits=%u/%u eager=%u\n",
                    modes[mode], measured, owner, poll, before, visits[owner],
                    universes[owner].collection_eager);
            assert((visits[owner] > before) == expected);
            assert(universes[owner].len < 64u);
            assert(atom_eq(space_get_at64(&spaces[owner], 0u),
                parse_one(&answers[owner], "(alive 7)")));
            checks++;
        }
        permit = true;
        for (unsigned owner = 0u; owner < 2u; owner++) {
            Atom *answer = NULL;
            Bindings bindings;
            assert(petta_machine_next(&machines[owner], &answer, &bindings) ==
                PETTA_MACHINE_STEP_ANSWER && atom_eq(answer, atom_int(&answers[owner], 7)));
            bindings_free(&bindings);
            petta_machine_destroy(&machines[owner]);
            space_free(&spaces[owner]);
            term_universe_remove_root_provider(&universes[owner],
                collection_offer_visit, &visits[owner]);
            term_universe_free(&universes[owner]);
            arena_free(&answers[owner]);
            arena_free(&persistent[owner]);
        }
    }
    if (saved) {
        assert(setenv("CETTA_TERM_UNIVERSE_COLLECTION", saved, 1) == 0);
        free(saved);
    } else {
        assert(unsetenv("CETTA_TERM_UNIVERSE_COLLECTION") == 0);
    }
    printf("PASS: %u tiny-universe policy offers preserve eager reachability, off mode and safe scopes\n", checks);
}

static void test_interleaved_collection_offers(void) {
    for (unsigned measured = 0u; measured < 2u; measured++) {
        Arena persistent[2], answers[2];
        TermUniverse universes[2];
        Space spaces[2];
        PettaMachine machines[2];
        uint64_t before[2];
        bool permit = false;
        PettaMachineHost host = {.context = &permit,
            .permit_transition = collection_offer_permit, .measure_stats = measured != 0u};
        for (unsigned owner = 0u; owner < 2u; owner++) {
            arena_init(&persistent[owner]);
            arena_init(&answers[owner]);
            term_universe_init(&universes[owner]);
            term_universe_set_persistent_arena(&universes[owner], &persistent[owner]);
            term_universe_set_collection_mode(&universes[owner], TERM_UNIVERSE_COLLECTION_RECLAIM);
            assert(term_universe_collect(&universes[owner], NULL) && universes[owner].counting);
            space_init_with_universe(&spaces[owner], &universes[owner]);
            assert(petta_machine_init(&machines[owner], &spaces[owner], &answers[owner],
                atom_int(&persistent[owner], 7), NULL, &host));
            before[owner] = universes[owner].counting_collections;
        }
        /* Zero source allowance keeps both live callers suspended. Each
         * universe still owes reclamation, regardless of interleaving. */
        for (unsigned poll = 0u; poll < 256u; poll++) {
            unsigned owner = poll % 2u;
            universes[owner].collection_due = 0u;
            Atom *answer = NULL;
            Bindings bindings;
            assert(petta_machine_next(&machines[owner], &answer, &bindings) ==
                PETTA_MACHINE_STEP_SUSPENDED && !answer);
            bindings_free(&bindings);
        }
        permit = true;
        for (unsigned owner = 0u; owner < 2u; owner++) {
            uint64_t after = universes[owner].counting_collections;
            if (after < before[owner] + 128u)
                fprintf(stderr, "collection offers measured=%u owner=%u before=%" PRIu64
                    " after=%" PRIu64 "\n", measured, owner, before[owner], after);
            assert(after >= before[owner] + 128u);
            Atom *answer = NULL;
            Bindings bindings;
            assert(petta_machine_next(&machines[owner], &answer, &bindings) ==
                PETTA_MACHINE_STEP_ANSWER && atom_eq(answer, atom_int(&answers[owner], 7)));
            bindings_free(&bindings);
            assert(petta_machine_next(&machines[owner], &answer, &bindings) ==
                PETTA_MACHINE_STEP_EXHAUSTED);
            bindings_free(&bindings);
            petta_machine_destroy(&machines[owner]);
            space_free(&spaces[owner]);
            term_universe_free(&universes[owner]);
            arena_free(&answers[owner]);
            arena_free(&persistent[owner]);
        }
    }
    puts("PASS: interleaved suspended callers offer collection to both universes with and without statistics");
}

/* Existing structural controls project values only after checking the
 * cursor's return tag. No syntax test can convert a completed answer into
 * another invocation; host events have no answer to project. */
static CettaOpenEquationStep test_open_cursor_value_continue(
        CettaOpenEquationCursor *cursor, Atom *const *query_vars, uint32_t base,
        Atom **value, Atom ***query_values) {
    CettaCallOutcome returned = cetta_call_failure();
    CettaOpenEquationStep step = cetta_open_equation_cursor_continue(
        cursor, query_vars, base, &returned, query_values);
    *value = NULL;
    if (step == CETTA_OPEN_EQUATION_ANSWER) {
        assert(returned.kind == CETTA_CALL_VALUE &&
               returned.result_form == CETTA_CALL_RESULT_COMPLETED_VALUE &&
               cetta_call_outcome_shape_valid(returned));
        *value = returned.term;
    } else if (step == CETTA_OPEN_EQUATION_RAISE) {
        assert(returned.kind == CETTA_CALL_RAISED &&
               cetta_call_outcome_shape_valid(returned));
        *value = returned.term;
    }
    return step;
}

static CettaOpenEquationStep test_open_cursor_value_next(
        CettaOpenEquationCursor *cursor, Atom *const *query_vars,
        Atom **value, Atom ***query_values) {
    return test_open_cursor_value_continue(cursor, query_vars, 0u,
                                           value, query_values);
}

static void test_choice_collection_retry_threshold(void) {
    assert(petta_machine_choice_collection_retry_threshold(100u, 64u) == 164u);
    assert(petta_machine_choice_collection_retry_threshold(100u, 0u) == 100u);
    assert(petta_machine_choice_collection_retry_threshold(
               SIZE_MAX - 7u, 8u) == SIZE_MAX);
    assert(petta_machine_choice_collection_retry_threshold(
               SIZE_MAX, 1u) == SIZE_MAX);
    puts("PASS: unsupported choice-heap collection retries are windowed and saturating");
}

static bool transient_plan_is_value(PettaProgram *program, Atom *atom,
                                    PettaTranslationEnvironment *environment) {
    const PettaPlanNode *plan = petta_program_plan_transient(program, atom, environment);
    assert(plan);
    return plan->role == PETTA_PLAN_VALUE;
}

static void test_transient_value_plan_lifetime(void) {
    Arena young, old, syntax;
    arena_init_detached(&young); arena_init_detached(&old); arena_init_detached(&syntax);
    const Arena *sources[] = {&young, &old};
    PettaTranslationEnvironment env = {
        .source_arenas = sources, .source_arena_count = 2,
        .host_identity = g_symbols,
        .symbol_table_instance = symbol_table_instance_id(g_symbols),
    };
    PettaProgram *program = petta_program_new(); assert(program);
    Space space; space_init(&space);
    assert(petta_program_synchronize_space(program, &space));

    Atom *node = atom_symbol(&young, "node");
    Atom *plus = atom_symbol(&young, "+");
    Atom *one = atom_int(&young, 1), *two = atom_int(&young, 2);
    ArenaMark mark = arena_mark(&young);
    Atom *before = atom_expr3(&young, node, one, two);
    assert(transient_plan_is_value(program, before, &env));
    assert(transient_plan_is_value(program, before, &env));
    arena_reset(&young, mark);
    Atom *after = atom_expr3(&young, plus, one, two);
    assert(before == after);
    assert(!transient_plan_is_value(program, after, &env));

    Atom *tail = parse_one(&old, "(node 3 (node 2 (node 1 ())))");
    assert(transient_plan_is_value(program, tail, &env));
    arena_reset(&young, mark);
    assert(transient_plan_is_value(program, tail, &env));
    assert(transient_plan_is_value(program, atom_expr3(&young, node, one, tail), &env));

    Atom *later = parse_one(&old, "(becomes-callable 7)");
    assert(transient_plan_is_value(program, later, &env));
    space_add(&space, parse_one(&syntax, "(= (becomes-callable $x) (+ $x 1))"));
    assert(petta_program_synchronize_space(program, &space));
    assert(!transient_plan_is_value(program, later, &env));
    assert(!transient_plan_is_value(program, atom_expr3(&young, node, one, later), &env));
    assert(!transient_plan_is_value(program, parse_one(&old, "($f 1)"), &env));
    assert(!transient_plan_is_value(program, parse_one(&old, "(node (size (a b)))"), &env));
    assert(!transient_plan_is_value(program, parse_one(&old, "(node (eval (quote (+ 1 2))))"), &env));

    /* Recreating an arena at the same address is a distinct owner. */
    arena_free(&old); arena_init_detached(&old);
    assert(!transient_plan_is_value(program, parse_one(&old, "(node (+ 1 2))"), &env));

    /* No C recursion in admission, even before any memo is warm. */
    Atom *deep = atom_expr(&old, NULL, 0);
    Atom *box = atom_symbol(&old, "opaque-box");
    for (int i = 0; i < 100000; i++) deep = atom_expr2(&old, box, deep);
    assert(transient_plan_is_value(program, deep, &env));
    assert(transient_plan_is_value(program, deep, &env));

    /* Runtime translation keeps a certified value argument opaque instead
     * of rebuilding its plan.  A nested call prevents that collapse. */
    space_add(&space, parse_one(
        &syntax, "(= (runtime-call $value) $value)"));
    assert(petta_program_synchronize_space(program, &space));
    Atom *runtime_head = atom_symbol(&young, "runtime-call");
    Atom *runtime_value = atom_expr2(&young, runtime_head, deep);
    const PettaPlanNode *runtime_plan =
        petta_program_plan_transient(program, runtime_value, &env);
    assert(runtime_plan && runtime_plan->role == PETTA_PLAN_STATIC_CALL);
    assert(runtime_plan->child_count == 2u);
    assert(runtime_plan->children[1u].role == PETTA_PLAN_VALUE);
    assert(runtime_plan->children[1u].child_count == 0u);
    Atom *active_value = parse_one(&old, "(opaque-box (+ 1 2))");
    const PettaPlanNode *active_plan = petta_program_plan_transient(
        program, atom_expr2(&young, runtime_head, active_value), &env);
    assert(active_plan && active_plan->child_count == 2u);
    assert(active_plan->children[1u].role != PETTA_PLAN_VALUE);
    assert(active_plan->children[1u].contains_call);
    const PettaPlanNode *without_environment =
        petta_program_plan_transient(program, runtime_value, NULL);
    assert(without_environment &&
           without_environment->role == PETTA_PLAN_STATIC_CALL);
    petta_program_free(program);
    space_free(&space);
    arena_free(&syntax); arena_free(&old); arena_free(&young);
    puts("PASS: translation certificates reject address reuse and changed definitions; two generations and deep values remain valid");
}

static void test_transient_plan_keys_own_their_storage(void) {
    HashConsTable shared;
    hashcons_init_compact(&shared);
    HashConsTable *saved = g_hashcons;
    g_hashcons = &shared;
    Arena source;
    arena_init_detached(&source);
    Space space;
    space_init(&space);
    PettaProgram *program = petta_program_new();
    assert(program);
    assert(petta_program_enable_callability_refresh(program));
    assert(petta_program_synchronize_space(program, &space));
    const Arena *sources[] = {&source};
    PettaTranslationEnvironment environment = {
        .source_arenas = sources, .source_arena_count = 1,
        .host_identity = g_symbols,
        .symbol_table_instance = symbol_table_instance_id(g_symbols),
    };
    Atom *head = atom_symbol(&source, "+");
    ArenaMark mark = arena_mark(&source);
    const PettaPlanNode *first = petta_program_plan_transient(
        program, atom_expr3(&source, head,
            atom_var_with_id(&source, "memo", fresh_var_id()),
            atom_int(&source, 0)), &environment);
    assert(first && first->role != PETTA_PLAN_VALUE);
    assert(first->child_count == 3u && first->children[2u].role == PETTA_PLAN_VALUE);
    CettaStorageCensus warm = {0};
    petta_program_storage_census(program, &warm);
    cetta_storage_finish(&warm);
    assert(!warm.incomplete && !warm.overflow);
    size_t memo_bytes = warm.bytes;
    cetta_storage_census_free(&warm);
    /* Fresh variable identities are alpha-equivalent. A broken memo must
     * not pass merely because detached keys no longer grow the global pool. */
    for (unsigned index = 0u; index < 2000u; index++) {
        arena_reset(&source, mark);
        assert(petta_program_plan_transient(program,
            atom_expr3(&source, head,
                atom_var_with_id(&source, "memo", fresh_var_id()),
                atom_int(&source, 0)), &environment) == first);
    }
    CettaStorageCensus repeated = {0};
    petta_program_storage_census(program, &repeated);
    cetta_storage_finish(&repeated);
    assert(!repeated.incomplete && !repeated.overflow);
    assert(repeated.bytes == memo_bytes);
    cetta_storage_census_free(&repeated);
    uint32_t baseline = shared.used;
    /* Cross several memo evictions. The caller reuses its arena addresses;
     * The changing integer prevents an alpha-equivalent memo hit. Fresh
     * variables copied into memo keys must not become global pool roots. */
    for (int64_t value = 1; value <= 20000; value++) {
        arena_reset(&source, mark);
        const PettaPlanNode *plan = petta_program_plan_transient(
            program, atom_expr3(&source, head,
                atom_var_with_id(&source, "memo", fresh_var_id()),
                atom_int(&source, value)), &environment);
        assert(plan && plan->role == first->role);
    }
    assert(shared.used == baseline);
    petta_program_free(program);
    space_free(&space);
    arena_free(&source);
    g_hashcons = saved;
    hashcons_free(&shared);
    puts("PASS: transient plan keys retire with their memo instead of growing the global pool");
}

static void test_type_policy_component(Arena *arena) {
    PettaTypeCall call;
    assert(petta_type_call_open(parse_one(arena, "(-> Number Atom Expression)"), 2u, &call));
    assert(call.guard_result && !call.hold_result);
    assert(!petta_type_call_open(call.signature, 1u, NULL));
    assert(!petta_type_call_open(parse_one(arena, "(-[det]-> Number Atom)"), 1u, NULL));
    PettaTypeCall fresh;
    assert(call.source_refinement == NULL &&
           petta_type_call_instantiate(arena, &call, &fresh));
    Bindings applicability;
    bindings_init(&applicability);
    assert(bindings_add_var(&applicability, parse_one(arena, "$caller-type"),
                            parse_one(arena, "Number")));
    call.source_refinement = bindings_capture_value(arena, &applicability);
    bindings_free(&applicability);
    assert(call.source_refinement &&
           !petta_type_call_instantiate(arena, &call, &fresh));
    call.source_refinement = NULL;
    assert(petta_type_argument(call.signature->expr.elems[1], false).demand ==
           PETTA_TYPE_TRANSLATE_AND_GUARD);
    assert(petta_type_argument(call.signature->expr.elems[2], false).demand == PETTA_TYPE_RAW);
    assert(petta_type_demand(parse_one(arena, "%Undefined%")) == PETTA_TYPE_TRANSLATE);
    assert(petta_type_demand(parse_one(arena, "_")) == PETTA_TYPE_TRANSLATE);
    assert(petta_type_literal_proves(parse_one(arena, "6"), parse_one(arena, "Number")));
    assert(!petta_type_literal_proves(parse_one(arena, "6"), parse_one(arena, "Grounded")));
    Atom *number_prefix = atom_symbol_id(arena, symbol_intern_bytes(
        g_symbols, (const uint8_t *)"Number\0X", 8u));
    Atom *underscore_prefix = atom_symbol_id(arena, symbol_intern_bytes(
        g_symbols, (const uint8_t *)"_\0X", 3u));
    assert(!petta_type_literal_proves(parse_one(arena, "6"), number_prefix));
    assert(petta_type_demand(underscore_prefix) == PETTA_TYPE_TRANSLATE_AND_GUARD);
    Atom *number = parse_one(arena, "6");
    Atom *number_type = parse_one(arena, "Number");
    size_t before = arena_accounted_live_bytes(arena);
    assert(petta_type_literal_proves(number, number_type));
    assert(arena_accounted_live_bytes(arena) == before);
    Atom *formal = parse_one(arena, "$type");
    PettaTypeArgument frozen = petta_type_argument(formal, false);
    Bindings bindings;
    bindings_init(&bindings);
    assert(match_atoms(formal, parse_one(arena, "Atom"), &bindings, arena));
    assert(frozen.demand == PETTA_TYPE_TRANSLATE_AND_GUARD);
    bindings_free(&bindings);

    PettaTypeCall telescope;
    assert(petta_type_call_compile(parse_one(arena, "(-> (: $x Atom) Atom)"), &telescope));
    PettaTypeArgument literal = petta_type_call_argument(&telescope, 1u, false);
    PettaTypeArgument dependent = petta_type_call_argument(&telescope, 1u, true);
    assert(!literal.binder && literal.demand == PETTA_TYPE_TRANSLATE_AND_GUARD);
    assert(atom_eq(literal.formal, telescope.signature->expr.elems[1]));
    assert(dependent.binder && dependent.demand == PETTA_TYPE_RAW);
    assert(atom_is_symbol_id(dependent.formal, g_builtin_syms.atom));

    Atom *types[] = {
        parse_one(arena, "(-> $a $a Atom)"),
        parse_one(arena, "(-> $b $b Atom)"),
        parse_one(arena, "(-> $c $d Atom)"),
    };
    assert(petta_type_unique_signatures(types, 3u) == 2u);
    assert(petta_type_body_is_data(types, 2u));
    assert(atom_alpha_eq(types[0], parse_one(arena, "(-> $x $x Atom)")));
    assert(atom_alpha_eq(types[1], parse_one(arena, "(-> $x $y Atom)")));

    Space space;
    space_init(&space);
    Atom **answers = NULL;
    uint32_t count = 0u;
    Atom *subject_variable = parse_one(arena, "$subject");
    Atom *shared_requirement = parse_one(arena, "(Required $shared $shared)");
    assert(petta_type_intrinsic_answers(&space, arena, subject_variable,
                                       shared_requirement, &answers, &count, NULL));
    assert(count == 1u && atom_eq(answers[0], shared_requirement));
    free(answers);
    Bindings resolved_subject;
    bindings_init(&resolved_subject);
    assert(match_atoms(subject_variable, number, &resolved_subject, arena));
    assert(petta_type_intrinsic_answers(&space, arena,
        bindings_apply_if_vars(&resolved_subject, arena, subject_variable),
        parse_one(arena, "AbsentType"), &answers, &count, NULL));
    assert(count == 0u);
    free(answers);
    bindings_free(&resolved_subject);
    assert(petta_type_intrinsic_answers(&space, arena, parse_one(arena, "6"),
                                       NULL, &answers, &count, NULL));
    assert(count == 1u && atom_eq(answers[0], parse_one(arena, "Number")));
    free(answers);
    Atom *output_type = parse_one(arena, "$pcg_type");
    assert(petta_type_intrinsic_answers(&space, arena, parse_one(arena, "6"),
                                       output_type, &answers, &count, NULL));
    assert(count == 1u && atom_eq(answers[0], number_type));
    Bindings output_bindings;
    bindings_init(&output_bindings);
    assert(match_atoms(answers[0], output_type, &output_bindings, arena));
    assert(atom_eq(bindings_apply_if_vars(&output_bindings, arena, output_type), number_type));
    bindings_free(&output_bindings);
    free(answers);
    assert(petta_type_intrinsic_answers(&space, arena, parse_one(arena, "6"),
                                       parse_one(arena, "%Undefined%"), &answers, &count, NULL));
    assert(count == 0u);
    free(answers);
    assert(petta_type_intrinsic_answers(&space, arena, parse_one(arena, "untyped-leaf"),
                                       parse_one(arena, "%Undefined%"), &answers, &count, NULL));
    assert(count == 1u && atom_eq(answers[0], parse_one(arena, "%Undefined%")));
    free(answers);
    assert(petta_type_intrinsic_answers(&space, arena, parse_one(arena, "6"),
                                       parse_one(arena, "Grounded"), &answers, &count, NULL));
    assert(count == 0u);
    free(answers);
    assert(petta_type_intrinsic_answers(&space, arena, parse_one(arena, "(a 6)"),
                                       parse_one(arena, "(%Undefined% %Undefined%)"),
                                       &answers, &count, NULL));
    assert(count == 0u);
    free(answers);
    space_add(&space, parse_one(arena, "(: branch-value Number)"));
    space_add(&space, parse_one(arena, "(: branch-value String)"));
    assert(petta_type_intrinsic_answers(&space, arena,
        parse_one(arena, "(branch-value 6)"), parse_one(arena, "($shared $shared)"),
        &answers, &count, NULL));
    assert(count == 1u && atom_eq(answers[0], parse_one(arena, "(Number Number)")));
    free(answers);
    Atom *closed_tuple = parse_one(arena, "(box 6)");
    Atom *expression_type = parse_one(arena, "Expression");
    before = arena_accounted_live_bytes(arena);
    assert(petta_type_intrinsic_answers(&space, arena, closed_tuple,
                                       expression_type, &answers, &count, NULL));
    assert(count == 0u);
    assert(arena_accounted_live_bytes(arena) == before);
    free(answers);
    /* Shape rejection must not skip an explicit scalar declaration. */
    space_add(&space, parse_one(arena, "(: (box 6) Expression)"));
    assert(petta_type_intrinsic_answers(&space, arena, closed_tuple,
                                       expression_type, &answers, &count, NULL));
    assert(count == 1u && atom_eq(answers[0], expression_type));
    free(answers);
    /* Nor may it skip an applicable function result. */
    space_add(&space, parse_one(arena, "(: pcg-constructor (-> Number Expression))"));
    assert(petta_type_intrinsic_answers(&space, arena,
                                       parse_one(arena, "(pcg-constructor 6)"),
                                       expression_type, &answers, &count, NULL));
    assert(count == 1u && atom_eq(answers[0], expression_type));
    free(answers);
    space_free(&space);
    puts("PASS: PeTTa type component separates literal demands, variants and bound queries");
}

static void test_type_bound_rows(Arena *arena) {
    Space space;
    space_init(&space);
    space_add(&space, parse_one(arena, "(: row-choice Number)"));
    space_add(&space, parse_one(arena, "(: row-choice String)"));
    space_add(&space, parse_one(arena, "(: row-dependent (-> Number Number))"));
    space_add(&space, parse_one(arena, "(: box (-> $a (Box $a)))"));
    const struct {
        const char *query;
        const char *expected;
    } cases[] = {
        {"((row-choice row-choice) ($t $t))", "((Number Number) (String String))"},
        {"((row-choice row-choice) ($a $b))",
         "((Number Number) (Number String) (String Number) (String String))"},
        {"(($open row-choice) ($t $t))", "((Number Number) (String String))"},
        {"(($shared 6) (Number $shared))", "((Number Number))"},
        {"((box $t) $t)", "((Box $fresh))"},
        {"((row-dependent $shared) $shared)", "(Number)"},
        {"((6 7) (Number String))", "()"},
        {"((6 7) (Number))", "()"},
        {"(() ())", "(())"},
    };
    for (size_t i = 0u; i < sizeof(cases) / sizeof(cases[0]); i++) {
        /* Parse together so subject and requirement retain shared IDs. */
        Atom *query = parse_one(arena, cases[i].query);
        Atom *expected = parse_one(arena, cases[i].expected);
        Atom **answers = NULL;
        uint32_t count = 0u;
        assert(petta_type_intrinsic_answers(&space, arena,
            query->expr.elems[0], query->expr.elems[1], &answers, &count, NULL));
        assert(count == expected->expr.len);
        for (uint32_t j = 0u; j < count; j++)
            assert(atom_alpha_eq(answers[j], expected->expr.elems[j]));
        free(answers);
    }
    /* An applicable function type suppresses the structural row even when
     * its result does not match that row's incoming requirement. */
    space_add(&space, parse_one(arena, "(: row-constructor (-> Number Atom))"));
    Atom **answers = NULL;
    uint32_t count = 0u;
    assert(petta_type_intrinsic_answers(&space, arena,
        parse_one(arena, "(row-constructor 6)"), parse_one(arena, "($a $b)"),
        &answers, &count, NULL));
    assert(count == 0u);
    free(answers);
    /* A successful function candidate never needs the argument's structural
     * type product. The row below has more combinations than a result vector
     * can represent, but the literal wildcard omits that premise. */
    space_add(&space, parse_one(arena, "(: row-first (-> %Undefined% Number))"));
    Atom *choices[33];
    for (size_t i = 0u; i < sizeof(choices) / sizeof(choices[0]); i++)
        choices[i] = atom_symbol(arena, "row-choice");
    Atom *wide = atom_expr2(arena, atom_symbol(arena, "row-first"),
        atom_expr(arena, choices, sizeof(choices) / sizeof(choices[0])));
    assert(petta_type_intrinsic_answers(&space, arena, wide, NULL, &answers, &count, NULL));
    assert(count == 1u && atom_eq(answers[0], atom_symbol(arena, "Number")));
    free(answers);
    /* Confirming Undefined is not an instruction to enumerate all 2^33
     * structural combinations. Their positive existence already refutes it. */
    CettaEvalCompletion wide_confirmation = CETTA_EVAL_INCOMPLETE_HOST_FAILURE;
    assert(petta_type_intrinsic_answers(&space, arena, wide->expr.elems[1],
        atom_undefined_type(arena), &answers, &count, &wide_confirmation));
    assert(wide_confirmation == CETTA_EVAL_COMPLETE && count == 0u);
    free(answers);

    space_add(&space, parse_one(arena, "(: row-failure (-> String Number))"));
    space_add(&space, parse_one(arena, "(: row-order (-> Number Number))"));
    space_add(&space, parse_one(arena, "(: row-order (-> Number String))"));
    space_add(&space, parse_one(arena, "(: (row-order 6) ExtraType)"));
    const struct {
        const char *subject;
        const char *expected;
    } fresh_cases[] = {
        {"(row-failure 6)", "(((-> String Number) Number))"},
        {"(row-order 6)", "(Number String ExtraType)"},
    };
    for (size_t i = 0u; i < sizeof(fresh_cases) / sizeof(fresh_cases[0]); i++) {
        Atom *expected = parse_one(arena, fresh_cases[i].expected);
        assert(petta_type_intrinsic_answers(&space, arena,
            parse_one(arena, fresh_cases[i].subject), NULL, &answers, &count, NULL));
        assert(count == expected->expr.len);
        for (uint32_t j = 0u; j < count; j++)
            assert(atom_alpha_eq(answers[j], expected->expr.elems[j]));
        free(answers);
    }
    /* A deterministic row consumes constant C stack even when every field
     * needs a bound query. Variable fields take the same iterative tail. */
    const CettaExprLen width = 50000u;
    Atom **values = malloc(sizeof(*values) * width);
    Atom **requirements = malloc(sizeof(*requirements) * width);
    assert(values && requirements);
    Atom *number = atom_symbol(arena, "Number");
    Atom *value = atom_int(arena, 6);
    for (CettaExprIndex i = 0u; i < width; i++) {
        values[i] = value;
        requirements[i] = number;
    }
    Atom *wide_subject = atom_expr(arena, values, width);
    Atom *wide_required = atom_expr(arena, requirements, width);
    CettaEvalCompletion completion = CETTA_EVAL_INCOMPLETE_HOST_FAILURE;
    assert(petta_type_intrinsic_answers(&space, arena, wide_subject, wide_required,
                                       &answers, &count, &completion));
    assert(completion == CETTA_EVAL_COMPLETE);
    assert(count == 1u && atom_eq(answers[0], wide_required));
    free(answers);
    requirements[width - 1u] = atom_symbol(arena, "String");
    assert(petta_type_intrinsic_answers(&space, arena, wide_subject,
        atom_expr(arena, requirements, width), &answers, &count, &completion));
    assert(completion == CETTA_EVAL_COMPLETE && count == 0u);
    free(answers);
    Atom *open = parse_one(arena, "$wide-open");
    for (CettaExprIndex i = 0u; i < width; i++)
        values[i] = open;
    assert(petta_type_intrinsic_answers(&space, arena,
        atom_expr(arena, values, width), wide_required, &answers, &count, &completion));
    assert(completion == CETTA_EVAL_COMPLETE);
    assert(count == 1u && atom_eq(answers[0], wide_required));
    free(answers);

    /* A mismatched ordinary row still checks its available prefix, but
     * must not allocate a copy of every successive suffix. An open source
     * field prevents a whole-query fact from hiding work on the second pass. */
    const CettaExprLen mismatch_width = 4096u;
    for (CettaExprIndex i = 0u; i <= mismatch_width; i++) {
        values[i] = value;
        requirements[i] = number;
    }
    values[0] = open;
    for (unsigned longer = 0u; longer < 2u; longer++) {
        Atom *subject = atom_expr(arena, values, mismatch_width + (1u - longer));
        Atom *required = atom_expr(arena, requirements, mismatch_width + longer);
        for (unsigned pass = 0u; pass < 2u; pass++) {
            size_t before = arena_accounted_live_bytes(arena);
            assert(petta_type_intrinsic_answers(&space, arena, subject, required,
                                               &answers, &count, &completion));
            assert(completion == CETTA_EVAL_COMPLETE && count == 0u);
            size_t growth = arena_accounted_live_bytes(arena) - before;
            assert(growth <= 8u * (mismatch_width + 1u) *
                             (sizeof(Atom) + sizeof(Atom *)));
            free(answers);
        }
    }
    /* A cons prefix can finish in an ordinary tuple. Its tuple position
     * must survive each branch while later fields see shared refinements. */
    Atom *shared = atom_var_with_id(arena, "row-tail-shared", fresh_var_id());
    Atom *mixed_required = petta_semantics_open_cons_value(
        arena, shared, atom_expr2(arena, shared, number));
    assert(petta_type_intrinsic_answers(&space, arena,
        parse_one(arena, "(row-choice row-choice 6)"), mixed_required,
        &answers, &count, &completion));
    assert(completion == CETTA_EVAL_COMPLETE && count == 2u);
    assert(atom_alpha_eq(answers[0], parse_one(arena, "(Number Number Number)")));
    assert(atom_alpha_eq(answers[1], parse_one(arena, "(String String Number)")));
    free(answers);
    free(requirements);
    free(values);
    space_free(&space);
    puts("PASS: bound type rows preserve shared refinements and ordered alternatives");
}

static void test_type_fact_reuse(Arena *arena) {
#if CETTA_BUILD_WITH_RUNTIME_STATS
    bool stats_enabled = cetta_runtime_stats_is_enabled();
    cetta_runtime_stats_enable();
    CettaRuntimeStats before_reuse, after_reuse;
    cetta_runtime_stats_snapshot(&before_reuse);
#endif
    Space space;
    space_init(&space);
    space_add(&space, parse_one(arena, "(: reused-poly (-> $t $t))"));
    Atom *subject = parse_one(arena, "reused-poly");
    Atom **first = NULL, **second = NULL;
    uint32_t first_count = 0u, second_count = 0u;
    assert(petta_type_intrinsic_answers(&space, arena, subject, NULL,
                                        &first, &first_count, NULL));
    assert(petta_type_intrinsic_answers(&space, arena, subject, NULL,
                                        &second, &second_count, NULL));
    assert(first_count == 1u && second_count == 1u);
    assert(atom_alpha_eq(first[0], second[0]));
    assert(atom_eq(first[0]->expr.elems[1], first[0]->expr.elems[2]));
    assert(atom_eq(second[0]->expr.elems[1], second[0]->expr.elems[2]));
    assert(!atom_eq(first[0]->expr.elems[1], second[0]->expr.elems[1]));
#if CETTA_BUILD_WITH_RUNTIME_STATS
    cetta_runtime_stats_snapshot(&after_reuse);
    assert(after_reuse.counters[CETTA_RUNTIME_COUNTER_PETTA_TYPE_FACT_HIT] >
           before_reuse.counters[CETTA_RUNTIME_COUNTER_PETTA_TYPE_FACT_HIT]);
#endif
    /* Hash-cons atoms can belong to a borrowed domain, not only the
     * request arena's table. Reclamation must invalidate pointer keys. */
    HashConsTable reclaimed;
    hashcons_init_compact(&reclaimed);
    (void)hashcons_get(&reclaimed, parse_one(arena, "borrowed-type-subject"));
    uint64_t before_reclamation = hashcons_reclamation_epoch();
    hashcons_free(&reclaimed);
    assert(hashcons_reclamation_epoch() > before_reclamation);
    Atom **after_reclamation = NULL;
    uint32_t reclaimed_count = 0u;
    assert(petta_type_intrinsic_answers(&space, arena, subject, NULL,
        &after_reclamation, &reclaimed_count, NULL));
    assert(reclaimed_count == 1u && atom_alpha_eq(first[0], after_reclamation[0]));
    free(after_reclamation);
#if CETTA_BUILD_WITH_RUNTIME_STATS
    cetta_runtime_stats_snapshot(&before_reuse);
    assert(before_reuse.counters[CETTA_RUNTIME_COUNTER_PETTA_TYPE_FACT_HIT] ==
           after_reuse.counters[CETTA_RUNTIME_COUNTER_PETTA_TYPE_FACT_HIT]);
    assert(before_reuse.counters[CETTA_RUNTIME_COUNTER_PETTA_TYPE_FACT_MISS] >
           after_reuse.counters[CETTA_RUNTIME_COUNTER_PETTA_TYPE_FACT_MISS]);
#endif
    petta_type_facts_free_for_current_thread();
    /* An emitted answer is independent of cache reclamation. */
    assert(atom_eq(first[0]->expr.elems[1], first[0]->expr.elems[2]));
    assert(atom_eq(second[0]->expr.elems[1], second[0]->expr.elems[2]));
    free(first);
    free(second);

    ArenaMark reuse_mark = arena_mark(arena);
    assert(petta_type_intrinsic_answers(&space, arena, subject, NULL,
                                        &first, &first_count, NULL));
    free(first);
    assert(petta_type_intrinsic_answers(&space, arena, subject, NULL,
                                        &second, &second_count, NULL));
    free(second);
#if CETTA_BUILD_WITH_RUNTIME_STATS
    cetta_runtime_stats_snapshot(&before_reuse);
#endif
    arena_reset(arena, reuse_mark);
    assert(petta_type_intrinsic_answers(&space, arena, subject, NULL,
                                        &first, &first_count, NULL));
    assert(first_count == 1u);
    assert(atom_eq(first[0]->expr.elems[1], first[0]->expr.elems[2]));
#if CETTA_BUILD_WITH_RUNTIME_STATS
    cetta_runtime_stats_snapshot(&after_reuse);
    assert(after_reuse.counters[CETTA_RUNTIME_COUNTER_PETTA_TYPE_FACT_HIT] ==
           before_reuse.counters[CETTA_RUNTIME_COUNTER_PETTA_TYPE_FACT_HIT]);
    assert(after_reuse.counters[CETTA_RUNTIME_COUNTER_PETTA_TYPE_FACT_MISS] >
           before_reuse.counters[CETTA_RUNTIME_COUNTER_PETTA_TYPE_FACT_MISS]);
#endif
    free(first);

    Atom *closed = parse_one(arena, "(reused-data (6 7) (8 9))");
    Atom *variable = parse_one(arena, "$reused_open");
    Atom *mixed = atom_expr2(arena, variable, closed);
    assert(petta_type_intrinsic_answers(&space, arena, mixed, NULL,
                                        &first, &first_count, NULL));
#if CETTA_BUILD_WITH_RUNTIME_STATS
    cetta_runtime_stats_snapshot(&before_reuse);
#endif
    assert(petta_type_intrinsic_answers(&space, arena, mixed, NULL,
                                        &second, &second_count, NULL));
#if CETTA_BUILD_WITH_RUNTIME_STATS
    cetta_runtime_stats_snapshot(&after_reuse);
    assert(after_reuse.counters[CETTA_RUNTIME_COUNTER_PETTA_TYPE_OPEN_VISIT] >
           before_reuse.counters[CETTA_RUNTIME_COUNTER_PETTA_TYPE_OPEN_VISIT]);
    assert(after_reuse.counters[CETTA_RUNTIME_COUNTER_PETTA_TYPE_CLOSED_VISIT] ==
           before_reuse.counters[CETTA_RUNTIME_COUNTER_PETTA_TYPE_CLOSED_VISIT]);
    assert(after_reuse.counters[CETTA_RUNTIME_COUNTER_PETTA_TYPE_FACT_HIT] >
           before_reuse.counters[CETTA_RUNTIME_COUNTER_PETTA_TYPE_FACT_HIT]);
#endif
    assert(first_count == second_count && first_count == 1u);
    assert(atom_alpha_eq(first[0], second[0]));
    assert(!atom_eq(first[0]->expr.elems[0], second[0]->expr.elems[0]));
    free(first);
    free(second);

    /* Two occurrences of one cached symbol activate its scheme independently;
     * only the sharing inside each individual arrow survives. */
    Atom *repeated = atom_expr3(arena, variable, subject, subject);
    assert(petta_type_intrinsic_answers(&space, arena, repeated, NULL,
                                        &first, &first_count, NULL));
#if CETTA_BUILD_WITH_RUNTIME_STATS
    cetta_runtime_stats_snapshot(&before_reuse);
#endif
    assert(petta_type_intrinsic_answers(&space, arena, repeated, NULL,
                                        &second, &second_count, NULL));
    assert(first_count == 1u && second_count == 1u);
    Atom **instances[] = {first, second};
    for (unsigned invocation = 0u; invocation < 2u; invocation++) {
        Atom *row = instances[invocation][0];
        assert(row->kind == ATOM_EXPR && row->expr.len == 3u);
        for (CettaExprIndex position = 1u; position < 3u; position++) {
            Atom *arrow = row->expr.elems[position];
            assert(arrow->kind == ATOM_EXPR && arrow->expr.len == 3u);
            assert(atom_is_symbol_id(arrow->expr.elems[0], g_builtin_syms.arrow));
            assert(arrow->expr.elems[1]->kind == ATOM_VAR);
            assert(atom_eq(arrow->expr.elems[1], arrow->expr.elems[2]));
        }
        assert(!atom_eq(row->expr.elems[1]->expr.elems[1],
                        row->expr.elems[2]->expr.elems[1]));
    }
    assert(atom_alpha_eq(first[0], second[0]));
    for (CettaExprIndex position = 1u; position < 3u; position++)
        assert(!atom_eq(first[0]->expr.elems[position]->expr.elems[1],
                        second[0]->expr.elems[position]->expr.elems[1]));
#if CETTA_BUILD_WITH_RUNTIME_STATS
    cetta_runtime_stats_snapshot(&after_reuse);
    assert(after_reuse.counters[CETTA_RUNTIME_COUNTER_PETTA_TYPE_FACT_HIT] >=
           before_reuse.counters[CETTA_RUNTIME_COUNTER_PETTA_TYPE_FACT_HIT] + 2u);
    assert(after_reuse.counters[CETTA_RUNTIME_COUNTER_PETTA_TYPE_CLOSED_VISIT] ==
           before_reuse.counters[CETTA_RUNTIME_COUNTER_PETTA_TYPE_CLOSED_VISIT]);
#endif
    free(first);
    free(second);

    Atom *number = parse_one(arena, "6");
    Atom *foo = parse_one(arena, "ReuseFoo");
    assert(petta_type_intrinsic_answers(&space, arena, number, foo,
                                        &first, &first_count, NULL) && first_count == 0u);
    free(first);
    space_add(&space, parse_one(arena, "(: 6 ReuseFoo)"));
    assert(petta_type_intrinsic_answers(&space, arena, number, foo,
                                        &first, &first_count, NULL) && first_count == 0u);
    free(first);
    assert(petta_type_intrinsic_answers(&space, arena, number, NULL,
                                        &first, &first_count, NULL) && first_count == 1u);
    assert(atom_eq(first[0], parse_one(arena, "Number")));
    free(first);

    /* Revision invalidation still applies to an ordinary declared subject;
     * a primitive's intrinsic commitment is independent of annotations. */
    Atom *label = parse_one(arena, "reuse-label");
    assert(petta_type_intrinsic_answers(&space, arena, label, foo,
                                        &first, &first_count, NULL) && first_count == 0u);
    free(first);
    space_add(&space, parse_one(arena, "(: reuse-label ReuseFoo)"));
    assert(petta_type_intrinsic_answers(&space, arena, label, foo,
                                        &first, &first_count, NULL) && first_count == 1u);
    assert(atom_eq(first[0], foo));
    free(first);

    Space other;
    space_init(&other);
    assert(petta_type_intrinsic_answers(&other, arena, number, foo,
                                        &first, &first_count, NULL) && first_count == 0u);
    free(first);
    assert(petta_type_intrinsic_answers(&other, arena, label, foo,
                                        &first, &first_count, NULL) && first_count == 0u);
    free(first);
    space_free(&other);
    space_free(&space);
    petta_type_facts_free_for_current_thread();
#if CETTA_BUILD_WITH_RUNTIME_STATS
    if (!stats_enabled)
        cetta_runtime_stats_disable();
#endif
    puts("PASS: intrinsic facts freshen shared schemes, reuse mixed closed children and survive cache reclamation without crossing owners or query modes");
}

static void test_type_fact_warm_boundary(void) {
    Arena arena;
    arena_init_detached(&arena);
    Space space;
    space_init(&space);
    Atom *closed = atom_int(&arena, 7);
    for (unsigned depth = 0u; depth < 96u; depth++) {
        Atom *element[] = {closed};
        closed = atom_expr(&arena, element, 1u);
    }
    Atom *open = atom_var_with_id(&arena, "frontier", fresh_var_id());
    Atom *mixed = atom_expr2(&arena, open, closed);
    petta_type_facts_free_for_current_thread();
#if CETTA_BUILD_WITH_RUNTIME_STATS
    bool stats_enabled = cetta_runtime_stats_is_enabled();
    cetta_runtime_stats_enable();
    CettaRuntimeStats before, after;
#endif
    Atom **first = NULL, **second = NULL;
    uint32_t first_count = 0u, second_count = 0u;
    assert(petta_type_intrinsic_answers(&space, &arena, mixed, NULL,
                                        &first, &first_count, NULL));
#if CETTA_BUILD_WITH_RUNTIME_STATS
    cetta_runtime_stats_snapshot(&before);
#endif
    assert(petta_type_intrinsic_answers(&space, &arena, mixed, NULL,
                                        &second, &second_count, NULL));
    assert(first_count == 1u && second_count == 1u);
    assert(atom_alpha_eq(first[0], second[0]));
    assert(!atom_eq(first[0]->expr.elems[0], second[0]->expr.elems[0]));
#if CETTA_BUILD_WITH_RUNTIME_STATS
    cetta_runtime_stats_snapshot(&after);
    assert(after.counters[CETTA_RUNTIME_COUNTER_PETTA_TYPE_FACT_HIT] ==
           before.counters[CETTA_RUNTIME_COUNTER_PETTA_TYPE_FACT_HIT] + 1u);
    assert(after.counters[CETTA_RUNTIME_COUNTER_PETTA_TYPE_CLOSED_VISIT] ==
           before.counters[CETTA_RUNTIME_COUNTER_PETTA_TYPE_CLOSED_VISIT]);
    assert(after.counters[CETTA_RUNTIME_COUNTER_PETTA_TYPE_FACT_MISS] ==
           before.counters[CETTA_RUNTIME_COUNTER_PETTA_TYPE_FACT_MISS]);
    assert(after.counters[CETTA_RUNTIME_COUNTER_PETTA_TYPE_OPEN_VISIT] ==
           before.counters[CETTA_RUNTIME_COUNTER_PETTA_TYPE_OPEN_VISIT] + 2u);
#endif
    free(first);
    free(second);

    /* Equal syntax is not a resident concrete boundary. A separately owned
     * copy must inspect its source instead of reusing a pointer-keyed fact. */
    Arena other;
    arena_init_detached(&other);
    Atom *copy = atom_deep_copy(&other, closed);
    assert(copy && copy != closed && atom_eq(copy, closed));
#if CETTA_BUILD_WITH_RUNTIME_STATS
    cetta_runtime_stats_snapshot(&before);
#endif
    assert(petta_type_intrinsic_answers(&space, &arena, copy, NULL,
                                        &first, &first_count, NULL));
    assert(first_count == 1u);
#if CETTA_BUILD_WITH_RUNTIME_STATS
    cetta_runtime_stats_snapshot(&after);
    assert(after.counters[CETTA_RUNTIME_COUNTER_PETTA_TYPE_CLOSED_VISIT] >
           before.counters[CETTA_RUNTIME_COUNTER_PETTA_TYPE_CLOSED_VISIT]);
    assert(after.counters[CETTA_RUNTIME_COUNTER_PETTA_TYPE_FACT_HIT] ==
           before.counters[CETTA_RUNTIME_COUNTER_PETTA_TYPE_FACT_HIT]);
#endif
    free(first);
    arena_free(&other);
    petta_type_facts_free_for_current_thread();
    space_free(&space);
    arena_free(&arena);
#if CETTA_BUILD_WITH_RUNTIME_STATS
    if (!stats_enabled)
        cetta_runtime_stats_disable();
#endif
    puts("PASS: a resident closed boundary prunes its interior while foreign ownership restores inspection");
}

static void test_type_fact_request_transport(void) {
    Arena request, published, foreign;
    arena_init_detached(&request);
    arena_init_detached(&published);
    arena_init_detached(&foreign);
    Space space;
    space_init(&space);
    Atom *subject = parse_one(&request, "((1 2) (3 4))");
    Atom *expected = parse_one(&published, "((Number Number) (Number Number))");
    ArenaMark before_answers = arena_mark(&request);
    petta_type_facts_free_for_current_thread();
    Atom **first = NULL, **second = NULL;
    uint32_t count = 0u;
    assert(petta_type_intrinsic_answers(&space, &request, subject, NULL,
                                        &first, &count, NULL));
    assert(count == 1u && atom_eq(first[0], expected));
    assert(atom_graph_is_closed_for_arena(&request, first[0]));
    size_t before_hit = arena_accounted_live_bytes(&request);
    assert(petta_type_intrinsic_answers(&space, &request, subject, NULL,
                                        &second, &count, NULL));
    assert(count == 1u && second[0] == first[0]);
    assert(arena_accounted_live_bytes(&request) == before_hit);
    Atom *exported = atom_deep_copy(&published, second[0]);
    free(second);
    petta_type_facts_free_for_current_thread();
    assert(atom_eq(first[0], expected));
    free(first);

    /* The same globally owned key is valid in either request. Its cached
       answer is not: arena identity must still select the receiving owner. */
    HashConsTable canonical;
    hashcons_init_compact(&canonical);
    Atom *leaves[4], *pairs[2];
    for (unsigned i = 0u; i < 4u; i++)
        leaves[i] = hashcons_get(&canonical, atom_int(&request, i + 1));
    for (unsigned i = 0u; i < 2u; i++)
        pairs[i] = hashcons_get(&canonical,
            atom_expr(&request, &leaves[2u * i], 2u));
    Atom *shared_subject = hashcons_get(&canonical,
        atom_expr(&request, pairs, 2u));
    assert(shared_subject && shared_subject->arena_id == 0u);
    assert(petta_type_intrinsic_answers(&space, &request, shared_subject, NULL,
                                        &first, &count, NULL));
    assert(count == 1u && atom_graph_is_closed_for_arena(&request, first[0]));
    free(first);
    assert(petta_type_intrinsic_answers(&space, &foreign, shared_subject, NULL,
                                        &first, &count, NULL));
    assert(count == 1u && atom_eq(first[0], expected));
    assert(atom_graph_is_closed_for_arena(&foreign, first[0]));
    arena_reset(&request, before_answers);
    assert(atom_eq(first[0], expected) && atom_eq(exported, expected));
    free(first);

    /* Reuse the same subject address across rollback. Epoch validation
       must reject the old fact before accessing its discarded children. */
    assert(petta_type_intrinsic_answers(&space, &request, subject, NULL,
                                        &first, &count, NULL));
    assert(count == 1u && atom_eq(first[0], expected));
    free(first);
    arena_reset(&request, before_answers);
    size_t after_reset = arena_accounted_live_bytes(&request);
    assert(petta_type_intrinsic_answers(&space, &request, subject, NULL,
                                        &second, &count, NULL));
    assert(count == 1u && atom_eq(second[0], expected));
    assert(arena_accounted_live_bytes(&request) > after_reset);
    free(second);
    petta_type_facts_free_for_current_thread();
    hashcons_free(&canonical);
    space_free(&space);
    arena_free(&request);
    arena_free(&foreign);
    assert(atom_eq(exported, expected));
    arena_free(&published);
    puts("PASS: resident type answers avoid transport, survive cache release and reject reset or foreign ownership");
}

static void test_type_fact_retention(void) {
    enum { SUBJECTS = 768, VARIABLES = 96, FIELDS = 1 + 2 * VARIABLES };
    Arena arena;
    arena_init_detached(&arena);
    Space space;
    space_init(&space);
    Atom *subjects[SUBJECTS];
    Atom *fields[FIELDS];
    Atom *schemes[2];
    Atom *labels[] = {
        atom_symbol(&arena, "RetainedFirst"),
        atom_symbol(&arena, "RetainedSecond"),
    };
    for (unsigned row = 0u; row < 2u; row++) {
        fields[0] = labels[row];
        for (unsigned i = 0u; i < VARIABLES; i++) {
            Atom *variable = atom_var_with_id(&arena, "retained", fresh_var_id());
            fields[1u + 2u * i] = variable;
            fields[2u + 2u * i] = variable;
        }
        schemes[row] = atom_expr(&arena, fields, FIELDS);
    }
    Atom *colon = atom_symbol(&arena, ":");
    /* Publish the entire declaration set before filling the cache. Neither
     * mutation nor request-arena rollback can cause the eviction below. */
    for (unsigned i = 0u; i < SUBJECTS; i++) {
        char name[64];
        snprintf(name, sizeof(name), "type-retention-%u", i);
        subjects[i] = atom_symbol(&arena, name);
        for (unsigned row = 0u; row < 2u; row++) {
            Atom *declaration[] = {colon, subjects[i], schemes[row]};
            space_add(&space, atom_expr(&arena, declaration, 3u));
        }
    }
    petta_type_facts_free_for_current_thread();
#if CETTA_BUILD_WITH_RUNTIME_STATS
    bool stats_enabled = cetta_runtime_stats_is_enabled();
    cetta_runtime_stats_enable();
    CettaRuntimeStats initial, current;
    cetta_runtime_stats_snapshot(&initial);
    uint64_t previous_bytes = 0u;
    bool evicted = false;
#endif
    Atom *retained[2] = {NULL, NULL};
    for (unsigned i = 0u; i < SUBJECTS; i++) {
        Atom **types = NULL;
        uint32_t count = 0u;
        assert(petta_type_intrinsic_answers(&space, &arena, subjects[i], NULL,
                                            &types, &count, NULL));
        assert(count == 2u);
        for (unsigned row = 0u; row < 2u; row++) {
            Atom *type = types[row];
            assert(type->kind == ATOM_EXPR && type->expr.len == FIELDS);
            assert(atom_eq(type->expr.elems[0], labels[row]));
            for (unsigned field = 0u; field < VARIABLES; field++) {
                Atom *left = type->expr.elems[1u + 2u * field];
                Atom *right = type->expr.elems[2u + 2u * field];
                assert(left->kind == ATOM_VAR && atom_eq(left, right));
                if (field > 0u)
                    assert(!atom_eq(left, type->expr.elems[2u * field - 1u]));
            }
            if (i == 0u)
                retained[row] = type;
        }
        assert(!atom_eq(types[0]->expr.elems[1], types[1]->expr.elems[1]));
        free(types);
#if CETTA_BUILD_WITH_RUNTIME_STATS
        cetta_runtime_stats_snapshot(&current);
        uint64_t bytes = current.counters[CETTA_RUNTIME_COUNTER_PETTA_TYPE_FACT_RETAINED_BYTES];
        assert(bytes <= UINT64_C(8) * 1024u * 1024u);
        assert(current.counters[CETTA_RUNTIME_COUNTER_PETTA_TYPE_FACT_PEAK_BYTES] <=
               UINT64_C(8) * 1024u * 1024u);
        evicted |= bytes < previous_bytes;
        previous_bytes = bytes;
#endif
    }
#if CETTA_BUILD_WITH_RUNTIME_STATS
    assert(evicted);
    assert(current.counters[CETTA_RUNTIME_COUNTER_PETTA_TYPE_FACT_STORE] >
           initial.counters[CETTA_RUNTIME_COUNTER_PETTA_TYPE_FACT_STORE]);
#endif
    /* A published answer outlives eviction. Recomputing and then reusing its
     * fact each preserve ordering/sharing and create fresh caller variables. */
    Atom *last_variable[2] = {NULL, NULL};
    for (unsigned repeat = 0u; repeat < 2u; repeat++) {
        Atom **types = NULL;
        uint32_t count = 0u;
        assert(petta_type_intrinsic_answers(&space, &arena, subjects[0], NULL,
                                            &types, &count, NULL));
        assert(count == 2u);
        for (unsigned row = 0u; row < 2u; row++) {
            assert(atom_alpha_eq(retained[row], schemes[row]));
            assert(atom_alpha_eq(retained[row], types[row]));
            assert(!atom_eq(retained[row]->expr.elems[1], types[row]->expr.elems[1]));
            assert(atom_eq(types[row]->expr.elems[1], types[row]->expr.elems[2]));
            if (last_variable[row])
                assert(!atom_eq(last_variable[row], types[row]->expr.elems[1]));
            last_variable[row] = types[row]->expr.elems[1];
        }
        free(types);
    }
    petta_type_facts_free_for_current_thread();
    for (unsigned row = 0u; row < 2u; row++)
        assert(atom_alpha_eq(retained[row], schemes[row]));
    space_free(&space);
    arena_free(&arena);
#if CETTA_BUILD_WITH_RUNTIME_STATS
    if (!stats_enabled)
        cetta_runtime_stats_disable();
#endif
    puts("PASS: bounded type-fact eviction preserves ordered answers and fresh sharing");
}

static void test_type_frame_exhaustion(Arena *arena) {
    /* Exhaust the real identity facility in an isolated child, rather than
     * changing a production limit or pretending an empty lookup succeeded. */
    pid_t child = fork();
    assert(child >= 0);
    if (child == 0) {
        Space space;
        space_init(&space);
        space_add(&space, parse_one(arena, "(: exhaustion-ground Number)"));
        space_add(&space, parse_one(arena, "(: exhaustion-poly (-> $t $t))"));
        Atom *ground = parse_one(arena, "exhaustion-ground");
        Atom *poly = parse_one(arena, "exhaustion-poly");
        Atom *number = parse_one(arena, "Number");
        /* This child bounds the handle table so that holding every handle
         * is cheap; the bound is the facility's, the behavior the same. */
        const size_t limit = (size_t)1u << 16;
        cetta_frame_identity_limit_handles((uint32_t)limit);
        CettaFrameIdentity *held = malloc(sizeof(*held) * limit);
        assert(held);
        size_t count = 0u;
        while (count < limit && cetta_frame_identity_acquire(&held[count]))
            count++;
        Atom **types = NULL;
        uint32_t length = 0u;
        CettaEvalCompletion completion = CETTA_EVAL_INCOMPLETE_HOST_FAILURE;
        uint64_t before = cetta_frame_identity_exhaustions();
        for (unsigned int repeat = 0u; repeat < 2u; repeat++) {
            assert(petta_type_intrinsic_answers(&space, arena, ground, NULL,
                                                &types, &length, &completion));
            assert(completion == CETTA_EVAL_COMPLETE);
            assert(length == 1u && atom_eq(types[0], number));
            assert(cetta_frame_identity_exhaustions() == before);
            free(types);
        }
        assert(!petta_type_intrinsic_answers(&space, arena, poly, NULL,
                                             &types, &length, &completion));
        assert(completion == CETTA_EVAL_INCOMPLETE_CAPACITY);
        assert(types == NULL && length == 0u);
        assert(cetta_frame_identity_exhaustions() > before);
        pid_t terminal = fork();
        assert(terminal >= 0);
        if (terminal == 0) {
            CETTA_FRAME_IDENTITY_SCOPE(scope);
            (void)cetta_frame_identity_scope_fresh(&scope);
            _exit(0);
        }
        int terminal_status = 0;
        assert(waitpid(terminal, &terminal_status, 0) == terminal);
        assert(WIFEXITED(terminal_status) && WEXITSTATUS(terminal_status) == 2);
        for (size_t i = 0u; i < count; i++)
            cetta_frame_identity_release(held[i]);
        free(held);
        assert(petta_type_intrinsic_answers(&space, arena, poly, NULL,
                                            &types, &length, &completion));
        assert(completion == CETTA_EVAL_COMPLETE);
        assert(length == 1u && atom_alpha_eq(
            types[0], parse_one(arena, "(-> $t $t)")));
        assert(atom_eq(types[0]->expr.elems[1], types[0]->expr.elems[2]));
        free(types);
        space_free(&space);
        _exit(0);
    }
    int status = 0;
    assert(waitpid(child, &status, 0) == child);
    assert(WIFEXITED(status) && WEXITSTATUS(status) == 0);
    puts("PASS: closed type lookup needs no fresh identity; polymorphic exhaustion is incomplete and recoverable");
}

static void test_type_stack_exhaustion(void) {
    Arena arena;
    arena_init(&arena);
    Space space;
    space_init(&space);
    space_add(&space, parse_one(&arena, "(: deep-type (-> Number Number))"));
    /* Two rows: the walk of a ground tree declines, so its bound check takes
     * the general path. */
    space_add(&space, parse_one(&arena, "(: deep-alt (-> Number Number))"));
    space_add(&space, parse_one(&arena, "(: deep-alt (-> String Number))"));
    Atom *head = atom_symbol(&arena, "deep-type");
    Atom *alt = atom_symbol(&arena, "deep-alt");
    Atom *number = atom_symbol(&arena, "Number");
    Atom *subject = atom_int(&arena, 1);
    Atom *alt_subject = atom_int(&arena, 1);
    for (size_t i = 0u; i < 50000u; i++) {
        subject = atom_expr2(&arena, head, subject);
        alt_subject = atom_expr2(&arena, alt, alt_subject);
    }
    assert(subject && alt_subject);
    /* This entry has no enclosing evaluator guard. Where the walk declines,
     * fresh inference and bound checking report their own resource failure,
     * then recover. */
    for (unsigned int mode = 0u; mode < 2u; mode++) {
        Atom **types = NULL;
        uint32_t count = 0u;
        CettaEvalCompletion completion = CETTA_EVAL_COMPLETE;
        assert(!petta_type_intrinsic_answers(
            &space, &arena, alt_subject, mode ? number : NULL,
            &types, &count, &completion));
        assert(completion == CETTA_EVAL_INCOMPLETE_STACK);
        assert(types == NULL && count == 0u);
        assert(petta_type_intrinsic_answers(
            &space, &arena, atom_int(&arena, 1), NULL,
            &types, &count, &completion));
        assert(completion == CETTA_EVAL_COMPLETE);
        assert(count == 1u && atom_eq(types[0], number));
        free(types);
    }
    /* A ground tree of one-row heads read at a closed type is walked with
     * its own stack, whatever its depth: the bound check answers once, and
     * so does fresh inference, which checks the outer node's argument so. */
    for (unsigned int mode = 0u; mode < 2u; mode++) {
        Atom **walked = NULL;
        uint32_t walked_count = 0u;
        CettaEvalCompletion walked_completion = CETTA_EVAL_INCOMPLETE_HOST_FAILURE;
        assert(petta_type_intrinsic_answers(&space, &arena, subject,
                                            mode ? number : NULL,
                                            &walked, &walked_count,
                                            &walked_completion));
        assert(walked_completion == CETTA_EVAL_COMPLETE);
        assert(walked_count == 1u && atom_eq(walked[0], number));
        free(walked);
    }
    petta_type_facts_free_for_current_thread();
    space_free(&space);
    arena_free(&arena);
    puts("PASS: deep native type inference and checking report stack exhaustion and recover; a walked tree checks at any depth");
}

static void test_type_call_arity(Arena *arena) {
    PettaProgram *program = petta_program_new();
    assert(program);
    Space space;
    space_init(&space);
    Atom *head = parse_one(arena, "arity-facts");
    Atom *unary = parse_one(arena, "(: arity-facts (-> Number Number))");
    Atom *binary = parse_one(arena, "(: arity-facts (-> Number Number Number))");
    Atom *equation = parse_one(arena, "(= (arity-facts $x) $x)");
    space_add(&space, unary);
    space_add(&space, binary);
    space_add(&space, equation);
    for (unsigned cache = 0u; cache < 2u; cache++) {
        PettaTypeCall *calls = NULL;
        uint32_t count = 0u;
        bool held = false;
        assert(petta_program_type_calls(cache ? program : NULL, &space,
            head, 1u, arena, &calls, &count, &held));
        assert(count == 1u && calls[0].arity == 1u);
        free(calls);
    }
    /* Fill the arity cache in reverse order and revisit it. Selection must
     * agree with an uncached observation beyond its initial capacity. */
    for (unsigned pass = 0u; pass < 2u; pass++) {
        for (CettaExprLen supplied = 130u; supplied > 0u; supplied--) {
            PettaTypeCall *cached = NULL, *fresh = NULL;
            uint32_t cached_count = 0u, fresh_count = 0u;
            bool cached_hold = false, fresh_hold = false;
            assert(petta_program_type_calls(program, &space, head,
                supplied - 1u, arena, &cached, &cached_count, &cached_hold));
            assert(petta_program_type_calls(NULL, &space, head,
                supplied - 1u, arena, &fresh, &fresh_count, &fresh_hold));
            assert(cached_count == fresh_count && cached_hold == fresh_hold);
            for (uint32_t i = 0u; i < cached_count; i++)
                assert(atom_alpha_eq(cached[i].signature, fresh[i].signature));
            free(cached);
            free(fresh);
        }
    }
    assert(space_remove(&space, unary));
    PettaTypeCall *calls = NULL;
    uint32_t count = 0u;
    bool held = false;
    assert(petta_program_type_calls(program, &space, head, 1u, arena,
                                    &calls, &count, &held));
    assert(count == 0u);
    free(calls);
    assert(space_remove(&space, equation));
    space_add(&space, parse_one(arena, "(= (arity-facts $x $y) $x)"));
    assert(petta_program_type_calls(program, &space, head, 1u, arena,
                                    &calls, &count, &held));
    assert(count == 1u && calls[0].arity == 2u);
    free(calls);
    space_add(&space, equation);
    assert(petta_program_type_calls(program, &space, head, 1u, arena,
                                    &calls, &count, &held));
    assert(count == 0u);
    free(calls);
    petta_program_free(program);
    space_free(&space);
    puts("PASS: cached and uncached type families distinguish full calls from partial application");
}

static void test_type_call_facts(Arena *arena) {
    PettaProgram *program = petta_program_new();
    assert(program);
    Space space, other, overlay;
    space_init(&space);
    space_init(&other);
    Atom *head = parse_one(arena, "pcg-facts");
    Atom *one = parse_one(arena, "(: pcg-facts (-> $a $a Atom))");
    Atom *duplicate = parse_one(arena, "(: pcg-facts (-> $b $b Atom))");
    Atom *two = parse_one(arena, "(: pcg-facts (-> $a $b %Undefined%))");
    space_add(&space, one);
    space_add(&space, duplicate);
    space_add(&space, two);
    PettaTypeCall *first = NULL, *next = NULL, *uncached = NULL;
    uint32_t count = 0u, next_count = 0u, uncached_count = 0u;
    bool hold = false, next_hold = false, uncached_hold = false;
    assert(petta_program_type_calls(program, &space, head, 1u, arena,
                                    &first, &count, &hold));
    assert(count == 2u && hold && first[0].compiled_demands);
    assert(atom_eq(first[0].signature->expr.elems[1], first[0].signature->expr.elems[2]));
    assert(!atom_eq(first[1].signature->expr.elems[1], first[1].signature->expr.elems[2]));
    assert(petta_program_type_calls(NULL, &space, head, 1u, arena,
                                    &uncached, &uncached_count, &uncached_hold));
    assert(uncached_count == count && uncached_hold == hold);
    for (uint32_t i = 0u; i < count; i++) {
        assert(atom_alpha_eq(first[i].signature, uncached[i].signature));
        assert(first[i].raw_arguments == uncached[i].raw_arguments);
        assert(first[i].translated_arguments == uncached[i].translated_arguments);
    }
    free(uncached);
    space_add(&space, parse_one(arena, "ordinary-data"));
    assert(petta_program_type_calls(program, &space, head, 2u, arena,
                                    &next, &next_count, &next_hold));
    assert(next_count == count && next_hold);
    assert(!atom_eq(first[0].signature->expr.elems[1], next[0].signature->expr.elems[1]));
    free(next);
    assert(petta_type_call_argument(&first[0], 1u, false).demand == PETTA_TYPE_TRANSLATE_AND_GUARD);

    /* The same name in a different owner cannot reuse these facts. */
    Atom *other_type = parse_one(arena, "(: pcg-facts (-> Atom Number))");
    space_add(&other, other_type);
    assert(petta_program_type_calls(program, &other, head, 1u, arena,
                                    &next, &next_count, &next_hold));
    assert(next_count == 1u && !next_hold && next[0].guard_result);
    assert(petta_type_call_argument(&next[0], 1u, false).demand == PETTA_TYPE_RAW);
    free(next);

    /* Base edits invalidate an overlay even without an overlay-local edit. */
    space_init_overlay(&overlay, &other);
    assert(petta_program_type_calls(program, &overlay, head, 1u, arena,
                                    &next, &next_count, &next_hold));
    assert(next_count == 1u && next[0].guard_result);
    free(next);
    space_add(&other, parse_one(arena, "(: pcg-facts (-> Number Atom))"));
    /* An overlay captures a visible prefix: later base appends are hidden.
     * Rewriting that prefix, however, changes the declaration it presents. */
    assert(petta_program_type_calls(program, &overlay, head, 1u, arena,
                                    &next, &next_count, &next_hold));
    assert(next_count == 1u && !next_hold && next[0].guard_result);
    free(next);
    assert(space_remove(&other, other_type));
    assert(petta_program_type_calls(program, &overlay, head, 1u, arena,
                                    &next, &next_count, &next_hold));
    assert(next_count == 1u && next_hold && !next[0].guard_result);
    free(next);

    space_remove(&space, one);
    space_remove(&space, duplicate);
    space_remove(&space, two);
    assert(petta_program_type_calls(program, &space, head, 1u, arena,
                                    &next, &next_count, &next_hold));
    assert(next_count == 0u && !next_hold);
    free(next);
    petta_program_free(program);
    /* Retiring every cached generation leaves the earlier activation valid. */
    assert(atom_alpha_eq(first[0].signature, one->expr.elems[2]));
    assert(petta_type_call_argument(&first[0], 1u, false).demand == PETTA_TYPE_TRANSLATE_AND_GUARD);
    free(first);
    space_free(&overlay);
    space_free(&other);
    space_free(&space);

    /* The word-sized optimization does not impose an arity limit. */
    Atom *parts[68];
    parts[0] = parse_one(arena, "->");
    for (size_t i = 1u; i < 67u; i++)
        parts[i] = parse_one(arena, i == 64u ? "_" : "Atom");
    parts[67] = parse_one(arena, "Number");
    PettaTypeCall wide;
    assert(petta_type_call_compile(atom_expr(arena, parts, 68u), &wide));
    assert(wide.arity == 66u);
    assert(petta_type_call_argument(&wide, 64u, false).demand == PETTA_TYPE_TRANSLATE);
    assert(petta_type_call_argument(&wide, 65u, false).demand == PETTA_TYPE_RAW);
    puts("PASS: compiled PeTTa signature facts preserve fresh sharing, owners, overlays and retired activations");
}

static void test_library_context_initialization(void) {
    CettaLibraryContext *context = malloc(sizeof(*context));
    assert(context);
    const CettaLanguageId languages[] = {CETTA_LANGUAGE_HE, CETTA_LANGUAGE_PETTA};
    for (size_t i = 0u; i < sizeof(languages) / sizeof(*languages); i++) {
        /* Fresh storage need not be zero. No cache or cleanup callback may
         * be read before the component owning it installs one. */
        memset(context, 0xa5, sizeof(*context));
        cetta_library_context_init_for_language_profile(context, languages[i], NULL);
        assert(context->petta_open_programs == NULL);
        assert(context->petta_open_programs_free == NULL);
        assert(context->petta_match_decisions == NULL);
        assert(context->petta_match_decisions_free == NULL);
        assert(context->petta_trusted_library_import_depth == 0u);
        cetta_library_context_free(context);
    }
    free(context);
    puts("PASS: library contexts initialize cache ownership on nonzero storage");
}

typedef struct {
    CettaLibraryContext *library;
    Space *space;
    Atom *query;
    pthread_mutex_t *setup;
    pthread_barrier_t *ready;
} SessionDecisionProbe;

static void run_session_decision_probe(SessionDecisionProbe *probe) {
    Arena answers;
    arena_init(&answers);
    ResultSet results;
    result_set_init(&results);
    CettaLibraryContext *previous = eval_current_library_context();
    if (probe->setup) pthread_mutex_lock(probe->setup);
    eval_set_library_context(probe->library);
    if (probe->setup) pthread_mutex_unlock(probe->setup);
    if (probe->ready) {
        int status = pthread_barrier_wait(probe->ready);
        assert(status == 0 || status == PTHREAD_BARRIER_SERIAL_THREAD);
    }
    bool worker = cetta_parallel_worker_active();
    if (worker) cetta_shared_transition_scope_enter();
    for (unsigned repeat = 0u; repeat < (worker ? 200u : 1u); repeat++) {
        eval_top(probe->space, &answers, probe->query, &results);
        assert(results.len == 2u);
        for (CettaCount i = 0u; i < results.len; i++)
            assert(atom_eq(results.items[i], atom_int(&answers, 7)));
        results.len = 0u;
    }
    result_set_free(&results);
    eval_release_temporary_spaces();
    eval_set_library_context(previous);
    eval_match_decision_cache_free_for_current_thread();
    eval_profiled_type_cache_free_for_current_thread();
    space_execution_analysis_cache_free_for_current_thread();
    bindings_thread_cache_free();
    if (worker) cetta_shared_transition_scope_leave();
    arena_free(&answers);
}

static bool session_decision_worker(CettaParallelWorker *worker, void *task,
                                     void *user) {
    (void)worker;
    (void)user;
    assert(cetta_parallel_worker_active());
    run_session_decision_probe(task);
    return true;
}

static void test_worker_session_decisions(Arena *arena) {
    CettaLibraryContext *library = malloc(sizeof(*library));
    assert(library);
    cetta_library_context_init_for_language_profile(
        library, CETTA_LANGUAGE_PETTA, cetta_profile_petta_extended());
    Space spaces[2];
    SessionDecisionProbe probes[2];
    pthread_mutex_t setup;
    pthread_barrier_t ready;
    assert(pthread_mutex_init(&setup, NULL) == 0);
    assert(pthread_barrier_init(&ready, NULL, 2u) == 0);
    for (unsigned i = 0u; i < 2u; i++) {
        space_init(&spaces[i]);
        space_add(&spaces[i], parse_one(arena, "(= (session-decision-probe $x) (+ $x 1))"));
        space_add(&spaces[i], parse_one(arena, "(= (session-decision-probe $x) (+ $x 1))"));
        probes[i] = (SessionDecisionProbe){
            .library = library, .space = &spaces[i],
            .query = parse_one(arena, "(session-decision-probe 6)"),
            .setup = &setup, .ready = &ready,
        };
    }
    for (unsigned persistent = 0u; persistent < 2u; persistent++) {
        CettaParallelExecutor executor;
        CettaParallelExecutorConfig config = {
            .thread_count = 2u,
            .prefer_persistent_workers = persistent != 0u,
            .task_fn = session_decision_worker,
        };
        assert(cetta_parallel_executor_init(&executor, &config));
        for (unsigned i = 0u; i < 2u; i++)
            assert(cetta_parallel_executor_push(&executor, &probes[i]));
        assert(cetta_parallel_executor_run(&executor));
        cetta_parallel_executor_free(&executor);
        /* This also discriminates an unused lazy session repository: worker
         * roots must not allocate or touch that shared LRU at all. */
        assert(library->petta_match_decisions == NULL);
        assert(library->petta_match_decisions_free == NULL);
    }
    probes[0].setup = NULL;
    probes[0].ready = NULL;
    run_session_decision_probe(&probes[0]);
    assert(library->petta_match_decisions != NULL);
    assert(library->petta_match_decisions_free != NULL);
    cetta_library_context_free(library);
    free(library);
    for (unsigned i = 0u; i < 2u; i++) space_free(&spaces[i]);
    pthread_barrier_destroy(&ready);
    pthread_mutex_destroy(&setup);
    puts("PASS: worker roots own decision and table caches while serial session caching remains active");
}

static bool collect_flat_fold_int(int64_t value, void *context) {
    int64_t *sum = context;
    *sum += value;
    return true;
}

static void test_flat_fold_overlay_admission(Arena *arena) {
    Space base, overlay;
    space_init(&base);
    space_add(&base, parse_one(arena, "(fold-row 2)"));
    Atom *pattern = parse_one(arena, "(fold-row $value)");
    int64_t sum = 0;
    assert(space_native_flat_pattern_each_int(
        &base, pattern, 1u, collect_flat_fold_int, &sum));
    assert(sum == 2);

    space_init_overlay(&overlay, &base);
    space_add(&overlay, parse_one(arena, "(fold-row 3)"));
    assert(space_length64(&overlay) == 2u);
    sum = 0;
    assert(!space_native_flat_pattern_each_int(
        &overlay, pattern, 1u, collect_flat_fold_int, &sum));
    assert(sum == 0);
    space_free(&overlay);
    space_free(&base);
    puts("PASS: native integer fold declines overlays before visiting rows");
}

static void test_search_context_checkpoint_capabilities(void) {
    Bindings empty;
    bindings_init(&empty);

    SearchContext generic;
    assert(search_context_init(&generic, &empty, NULL));
    assert(search_context_scratch(&generic));
    ChoicePoint generic_point = search_context_save(&generic);
    assert(generic_point.has_scratch_mark);
    search_context_free(&generic);

    SearchContext binding_only;
    assert(search_context_init_bindings_only(&binding_only, &empty));
    assert(!search_context_scratch(&binding_only));
    ChoicePoint binding_point = search_context_save(&binding_only);
    assert(!binding_point.has_scratch_mark);
    search_context_rollback(&binding_only, binding_point);
    search_context_free(&binding_only);

    bindings_free(&empty);
    puts("PASS: search contexts advertise exact checkpoint capabilities");
}

static void test_typing_operator_identity(void) {
    static const char *const names[] = {
        "normalize-type", "check-type-refinements", "is-consistent", "check-type",
        "search-inhabitants", "search-first-inhabitant", "type-forward-step",
        "type-forward-closure",
    };
    SymbolTable *saved = g_symbols;
    assert(he_typing_is_op_id && he_typing_is_op);
    for (unsigned shift = 0u; shift < 32u; shift++) {
        SymbolTable table;
        symbol_table_init(&table);
        g_symbols = &table;
        char padding[64];
        SymbolId last = SYMBOL_ID_NONE;
        for (unsigned i = 0u; i <= shift; i++) {
            snprintf(padding, sizeof padding, "typing-padding-%u", i);
            last = symbol_intern_cstr(&table, padding);
        }
        for (unsigned i = 0u; i < 8u; i++) {
            (void)symbol_intern_cstr(&table, names[(i + shift) % 8u]);
            snprintf(padding, sizeof padding, "typing-hole-%u", i);
            last = symbol_intern_cstr(&table, padding);
        }
        for (SymbolId id = 0u; id <= last; id++)
            assert(he_typing_is_op_id(id) ==
                   he_typing_is_op(symbol_bytes(&table, id)));
        assert(!he_typing_is_op_id(UINT32_MAX));
        symbol_table_free(&table);
    }
    g_symbols = saved;
    for (unsigned i = 0u; i < 8u; i++)
        assert(he_typing_is_op_id(symbol_intern_cstr(saved, names[i])));
    puts("PASS: typing operator identities preserve sparse ranges and table replacement");
}

static void test_compact_exact_integer_adapter(Arena *arena) {
    Atom *operators[] = {atom_symbol_id(arena, g_builtin_syms.op_plus),
                         atom_symbol_id(arena, g_builtin_syms.op_minus),
                         atom_symbol_id(arena, g_builtin_syms.op_mul)};
    const int64_t edges[] = {INT64_MIN, INT64_MIN + 1, -1, 0, 1, INT64_MAX};
    uint64_t state = UINT64_C(0x72a1398e507fc4bd);
    unsigned checks = 0u;
    for (unsigned operation = 0u; operation < 3u; operation++) {
        for (unsigned trial = 0u; trial < 4132u; trial++) {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            int64_t left = trial < 36u ? edges[trial / 6u] : (int64_t)state;
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            int64_t right = trial < 36u ? edges[trial % 6u] : (int64_t)state;
            __int128 expected = operation == 0u ? (__int128)left + right
                : operation == 1u ? (__int128)left - right : (__int128)left * right;
            bool fits = expected >= INT64_MIN && expected <= INT64_MAX;
            CettaPlainScalar arguments[2] = {
                {.kind = CETTA_PLAIN_SCALAR_INT, .as.integer = left},
                {.kind = CETTA_PLAIN_SCALAR_INT, .as.integer = right}};
            CettaPlainScalar out = {.kind = CETTA_PLAIN_SCALAR_FLOAT, .as.floating = 123.25};
            bool accepted = grounded_try_plain_scalar_operation(
                operators[operation], arguments, 2u, &out);
            assert(accepted == fits);
            assert(fits ? out.kind == CETTA_PLAIN_SCALAR_INT && out.as.integer == expected
                        : out.kind == CETTA_PLAIN_SCALAR_FLOAT && out.as.floating == 123.25);
            /* Publication may alias either operand; refusal publishes nothing. */
            for (unsigned alias = 0u; alias < 2u; alias++) {
                CettaPlainScalar aliased[2] = {arguments[0], arguments[1]};
                assert(grounded_try_plain_scalar_operation(
                    operators[operation], aliased, 2u, &aliased[alias]) == fits);
                assert(aliased[alias].kind == CETTA_PLAIN_SCALAR_INT);
                assert(aliased[alias].as.integer ==
                    (fits ? (int64_t)expected : arguments[alias].as.integer));
                checks++;
            }
            checks++;
        }
    }
    printf("PASS: %u compact exact-integer boundary, refusal and alias controls\n", checks);
}

static void test_plain_scalar_truth_dispatch(Arena *arena) {
    Atom *one = atom_int(arena, 1);
    Atom *two = atom_int(arena, 2);
    Atom *two_float = atom_float(arena, 2.0);
    Atom *true_value = atom_bool(arena, true);
    Atom *false_value = atom_bool(arena, false);
    Atom *structural_equal = atom_symbol_id(arena, g_builtin_syms.op_eq);
    Atom *boolean_not = atom_symbol_id(arena, g_builtin_syms.op_not);
    Atom *boolean_and = atom_symbol_id(arena, g_builtin_syms.op_and);
    Atom *boolean_or = atom_symbol_id(arena, g_builtin_syms.op_or);
    Atom *boolean_xor = atom_symbol_id(arena, g_builtin_syms.op_xor);
    Atom *less_than = atom_symbol_id(arena, g_builtin_syms.op_lt);
    Atom *greater_than = atom_symbol_id(arena, g_builtin_syms.op_gt);
    Atom *less_equal = atom_symbol_id(arena, g_builtin_syms.op_le);
    Atom *greater_equal = atom_symbol_id(arena, g_builtin_syms.op_ge);
    Atom *numeric_equal = atom_symbol_id(arena, g_builtin_syms.numeric_eq);
    Atom *addition = atom_symbol_id(arena, g_builtin_syms.op_plus);
    Atom *subtraction = atom_symbol_id(arena, g_builtin_syms.op_minus);
    Atom *multiplication = atom_symbol_id(arena, g_builtin_syms.op_mul);
    Atom *division = atom_symbol_id(arena, g_builtin_syms.op_div);
    Atom *lookalike = atom_symbol(arena, "plain-scalar-lookalike");
    Atom *abt_alpha_equal =
        atom_symbol_id(arena, g_builtin_syms.abt_alpha_eq);
    Atom *unary[1] = {true_value};
    struct ScalarTruthCase {
        Atom *head;
        Atom *left;
        Atom *right;
        bool expected;
    } cases[] = {
        {structural_equal, one, one, true},
        {structural_equal, one, two_float, false},
        {boolean_and, true_value, false_value, false},
        {boolean_or, true_value, false_value, true},
        {boolean_xor, true_value, true_value, false},
        {less_than, one, two, true},
        {greater_than, one, two, false},
        {less_equal, two, two_float, true},
        {greater_equal, two, one, true},
        {numeric_equal, two, two_float, true},
    };
    size_t live_before = arena_accounted_live_bytes(arena);
    uint64_t epoch_before = arena->reset_epoch;

    bool truth = false;
    assert(grounded_try_plain_scalar_truth(
        boolean_not, unary, 1u, &truth));
    assert(!truth);
    for (size_t index = 0u;
         index < sizeof(cases) / sizeof(cases[0]); index++) {
        Atom *binary[2] = {cases[index].left, cases[index].right};
        assert(grounded_try_plain_scalar_truth(
            cases[index].head, binary, 2u, &truth));
        assert(truth == cases[index].expected);
    }
    assert(arena_accounted_live_bytes(arena) == live_before);
    assert(arena->reset_epoch == epoch_before);

    Atom *binary[2] = {one, two};
    assert(!grounded_try_plain_scalar_truth(
        addition, binary, 2u, &truth));
    assert(!grounded_try_plain_scalar_truth(
        lookalike, binary, 2u, &truth));
    assert(!grounded_try_plain_scalar_truth(
        abt_alpha_equal, binary, 2u, &truth));
    assert(!grounded_try_plain_scalar_truth(
        less_than, unary, 1u, &truth));
    binary[0] = true_value;
    assert(!grounded_try_plain_scalar_truth(
        numeric_equal, binary, 2u, &truth));

    Atom *value = NULL;
    binary[0] = two;
    binary[1] = one;
    assert(grounded_try_plain_scalar_arithmetic(
        arena, addition, binary, 2u, &value));
    assert(atom_eq(value, atom_int(arena, 3)));
    assert(grounded_try_plain_scalar_arithmetic(
        arena, subtraction, binary, 2u, &value));
    assert(atom_eq(value, one));
    assert(grounded_try_plain_scalar_arithmetic(
        arena, multiplication, binary, 2u, &value));
    assert(atom_eq(value, atom_int(arena, 2)));
    assert(!grounded_try_plain_scalar_arithmetic(
        arena, division, binary, 2u, &value));
    assert(!value);
    assert(!grounded_try_plain_scalar_arithmetic(
        arena, lookalike, binary, 2u, &value));
    assert(!value);
    binary[0] = true_value;
    assert(!grounded_try_plain_scalar_arithmetic(
        arena, addition, binary, 2u, &value));
    assert(!value);

    CettaPlainScalar compact[2] = {{0}, {0}};
    CettaPlainScalar compact_result = {0};
    assert(grounded_plain_scalar_from_atom(two, &compact[0]));
    assert(grounded_plain_scalar_from_atom(one, &compact[1]));
    size_t compact_live_before = arena_accounted_live_bytes(arena);
    assert(grounded_try_plain_scalar_operation(
        addition, compact, 2u, &compact_result));
    assert(compact_result.kind == CETTA_PLAIN_SCALAR_INT);
    assert(compact_result.as.integer == 3);
    assert(grounded_try_plain_scalar_operation(
        subtraction, compact, 2u, &compact_result));
    assert(compact_result.kind == CETTA_PLAIN_SCALAR_INT);
    assert(compact_result.as.integer == 1);
    assert(grounded_try_plain_scalar_operation(
        multiplication, compact, 2u, &compact_result));
    assert(compact_result.kind == CETTA_PLAIN_SCALAR_INT);
    assert(compact_result.as.integer == 2);

    assert(grounded_plain_scalar_from_atom(
        true_value, &compact[0]));
    assert(grounded_plain_scalar_from_atom(
        false_value, &compact[1]));
    assert(grounded_try_plain_scalar_operation(
        boolean_xor, compact, 2u, &compact_result));
    assert(compact_result.kind == CETTA_PLAIN_SCALAR_BOOL);
    assert(compact_result.as.boolean);
    assert(grounded_try_plain_scalar_operation(
        boolean_not, compact, 1u, &compact_result));
    assert(!compact_result.as.boolean);

    assert(grounded_plain_scalar_from_atom(two, &compact[0]));
    assert(grounded_plain_scalar_from_atom(
        two_float, &compact[1]));
    /* The he profile compares numbers by exact value: 2 equals 2.0 under
     * == as under numeric-eq. */
    assert(grounded_try_plain_scalar_operation(
        structural_equal, compact, 2u, &compact_result));
    assert(compact_result.as.boolean);
    assert(grounded_try_plain_scalar_operation(
        numeric_equal, compact, 2u, &compact_result));
    assert(compact_result.as.boolean);
    assert(grounded_try_plain_scalar_operation(
        less_equal, compact, 2u, &compact_result));
    assert(compact_result.as.boolean);
    assert(arena_accounted_live_bytes(arena) == compact_live_before);

    Atom *published = grounded_plain_scalar_materialize(
        arena, &compact_result);
    assert(published && published->kind == ATOM_GROUNDED &&
           published->ground.gkind == GV_BOOL &&
           published->ground.bval);

    compact[0] = (CettaPlainScalar){
        .kind = CETTA_PLAIN_SCALAR_INT,
        .as.integer = INT64_MAX,
    };
    compact[1] = (CettaPlainScalar){
        .kind = CETTA_PLAIN_SCALAR_INT,
        .as.integer = 1,
    };
    assert(!grounded_try_plain_scalar_operation(
        addition, compact, 2u, &compact_result));
    assert(!grounded_try_plain_scalar_operation(
        division, compact, 2u, &compact_result));

    puts("PASS: boxed and compact plain-scalar algebras agree with exact refusal");
    test_compact_exact_integer_adapter(arena);
}

static void assert_type_pure_symbol_facts(void) {
#define ASSERT_TYPE_PURE_SYMBOL(field) do { \
    SymbolId id = g_builtin_syms.field; \
    assert(id != SYMBOL_ID_NONE); \
    assert((symbol_flags(g_symbols, id) & \
            CETTA_SYMBOL_FLAG_TYPE_PURE_GROUNDED_OP) != 0u); \
    assert(grounded_op_is_type_pure(id)); \
} while (0);
    CETTA_TYPE_PURE_GROUNDED_SYMBOL_FIELDS(
        ASSERT_TYPE_PURE_SYMBOL)
#undef ASSERT_TYPE_PURE_SYMBOL

    assert(!grounded_op_is_type_pure(g_builtin_syms.add_atom));
    assert(!grounded_op_is_type_pure(g_builtin_syms.println_bang));
    assert(!grounded_op_is_type_pure(g_builtin_syms.size));
    assert(!grounded_op_is_type_pure(g_builtin_syms.parse));
    SymbolId lookalike = symbol_intern_cstr(
        g_symbols, "type-pure-grounded-lookalike");
    assert(lookalike != SYMBOL_ID_NONE);
    assert(!grounded_op_is_type_pure(lookalike));
    SymbolId dynamic_library = symbol_intern_cstr(
        g_symbols, "__cetta_lib_type_pure_negative");
    assert(dynamic_library != SYMBOL_ID_NONE);
    assert(is_grounded_op(dynamic_library));
    assert(!grounded_op_is_type_pure(dynamic_library));
}

static void test_native_runtime_named_arity(void) {
    typedef struct {
        const char *name;
        CettaExprLen minimum;
        CettaExprLen maximum;
    } ArityCase;
    static const ArityCase cases[] = {
        {"argv", 1u, 1u},
        {"current-time", 0u, 0u},
        {"format-time", 1u, 1u},
        {"random-int", 2u, 3u},
        {"random-float", 2u, 3u},
    };

    SymbolTable *original_symbols = g_symbols;
    BuiltinSyms original_builtins = g_builtin_syms;
    CettaLibraryContext context = {0};
    context.petta_runtime = cetta_petta_runtime_state_new();
    assert(context.petta_runtime);
    for (size_t index = 0u;
         index < sizeof(cases) / sizeof(cases[0]); index++) {
        SymbolId head = symbol_intern_cstr(g_symbols, cases[index].name);
        assert(head != SYMBOL_ID_NONE);
        for (CettaExprLen supplied = 0u;
             supplied <= cases[index].maximum + 1u; supplied++) {
            PeTTaNamedArity arity = cetta_petta_runtime_named_arity(
                &context, head, supplied);
            assert(arity.known);
            assert(arity.exact ==
                   (supplied >= cases[index].minimum &&
                    supplied <= cases[index].maximum));
            assert(arity.larger == (supplied < cases[index].maximum));
            assert(arity.smaller == (supplied > cases[index].minimum));
        }
    }

    SymbolId lookalike = symbol_intern_cstr(g_symbols, "random-int-almost");
    PeTTaNamedArity unknown = cetta_petta_runtime_named_arity(
        &context, lookalike, 2u);
    assert(!unknown.known && !unknown.exact &&
           !unknown.larger && !unknown.smaller);

    /* Reinitializing a table at the same address may reuse SymbolIds for
     * different spellings.  Cached facts must be rejected by generation,
     * while exact spelling classification remains authoritative. */
    SymbolTable replacement;
    symbol_table_init(&replacement);
    symbol_table_init_builtins(&replacement, &g_builtin_syms);
    g_symbols = &replacement;
    assert_type_pure_symbol_facts();
    CettaLibraryContext reincarnated_context = {0};
    reincarnated_context.petta_runtime =
        cetta_petta_runtime_state_new();
    assert(reincarnated_context.petta_runtime);
    SymbolId first_argv = symbol_intern_cstr(g_symbols, "argv");

    symbol_table_free(&replacement);
    symbol_table_init(&replacement);
    symbol_table_init_builtins(&replacement, &g_builtin_syms);
    assert_type_pure_symbol_facts();
    SymbolId displaced = symbol_intern_cstr(
        g_symbols, "not-argv-in-the-new-table");
    SymbolId replacement_argv = symbol_intern_cstr(g_symbols, "argv");
    assert(displaced == first_argv);
    assert(replacement_argv != displaced);
    unknown = cetta_petta_runtime_named_arity(
        &reincarnated_context, displaced, 1u);
    assert(!unknown.known);
    PeTTaNamedArity replacement_arity =
        cetta_petta_runtime_named_arity(
            &reincarnated_context, replacement_argv, 1u);
    assert(replacement_arity.known && replacement_arity.exact);
    g_symbols = original_symbols;
    g_builtin_syms = original_builtins;
    symbol_table_free(&replacement);
    cetta_petta_runtime_state_free(
        reincarnated_context.petta_runtime);
    reincarnated_context.petta_runtime = NULL;
    cetta_petta_runtime_state_free(context.petta_runtime);
    context.petta_runtime = NULL;
    puts("PASS: native PeTTa runtime named arity facts");
}

typedef struct {
    const char *spelling;
    PeTTaForm form;
} PettaSemanticFormCase;

static const PettaSemanticFormCase petta_semantic_form_cases[] = {
    {"test", PETTA_FORM_TEST},
    {"if", PETTA_FORM_IF},
    {"progn", PETTA_FORM_PROGN},
    {"prog1", PETTA_FORM_PROG1},
    {"trace!", PETTA_FORM_TRACE},
    {"foldall", PETTA_FORM_FOLDALL},
    {"forall", PETTA_FORM_FORALL},
    {"maplist", PETTA_FORM_MAPLIST},
    {"map-atom", PETTA_FORM_MAP_ATOM},
    {"foldl", PETTA_FORM_FOLDL},
    {"id", PETTA_FORM_ID},
    {"append", PETTA_FORM_APPEND},
    {"cons", PETTA_FORM_CONS},
    {"#+", PETTA_FORM_INT_ADD},
    {"unique", PETTA_FORM_STREAM_UNIQUE},
    {"union", PETTA_FORM_STREAM_UNION},
    {"intersection", PETTA_FORM_STREAM_INTERSECTION},
    {"subtraction", PETTA_FORM_STREAM_SUBTRACTION},
    {"length", PETTA_FORM_LENGTH},
    {"msort", PETTA_FORM_MSORT},
    {"sort-atom", PETTA_FORM_MSORT},
    {"first-from-pair", PETTA_FORM_FIRST_FROM_PAIR},
    {"first", PETTA_FORM_FIRST_FROM_PAIR},
    {"second-from-pair", PETTA_FORM_SECOND_FROM_PAIR},
    {"is-var", PETTA_FORM_IS_VAR},
    {"is-ground", PETTA_FORM_IS_GROUND},
    {"is-expr", PETTA_FORM_IS_EXPR},
    {"is-space", PETTA_FORM_IS_SPACE},
    {"is-member", PETTA_FORM_IS_MEMBER},
    {"is-alpha-member", PETTA_FORM_IS_ALPHA_MEMBER},
    {"alpha-unique-atom", PETTA_FORM_ALPHA_UNIQUE},
    {"list_to_set", PETTA_FORM_LIST_TO_SET},
    {"exclude-item", PETTA_FORM_EXCLUDE_ITEM},
    {"repra", PETTA_FORM_REPRA},
    {"sread", PETTA_FORM_SREAD},
    {"bind!", PETTA_FORM_BIND_STATE},
    {"get-state", PETTA_FORM_GET_STATE},
    {"change-state!", PETTA_FORM_CHANGE_STATE},
    {"new-state", PETTA_FORM_NEW_STATE},
    {"call", PETTA_FORM_CALL},
    {"eval", PETTA_FORM_EVAL},
    {"reduce", PETTA_FORM_REDUCE},
    {"Predicate", PETTA_FORM_PREDICATE},
    {"translatePredicate", PETTA_FORM_TRANSLATE_PREDICATE},
    {"import_prolog_function", PETTA_FORM_IMPORT_PROLOG_FUNCTION},
    {"process_metta_string", PETTA_FORM_PROCESS_METTA_STRING},
    {"callPredicate", PETTA_FORM_CALL_PREDICATE},
    {"assertaPredicate", PETTA_FORM_ASSERTA_PREDICATE},
    {"assertzPredicate", PETTA_FORM_ASSERTZ_PREDICATE},
    {"retractPredicate", PETTA_FORM_RETRACT_PREDICATE},
    {"tabled", PETTA_FORM_TABLED},
    {"add-translator-rule!", PETTA_FORM_ADD_TRANSLATOR_RULE},
    {"remove-translator-rule!", PETTA_FORM_REMOVE_TRANSLATOR_RULE},
    {"cut", PETTA_FORM_CUT},
    {"catch", PETTA_FORM_CATCH},
    {"|->", PETTA_FORM_LAMBDA},
    {"let", PETTA_FORM_LET},
    {"chain", PETTA_FORM_CHAIN},
};

static void *test_semantic_form_thread(void *context) {
    CettaNameContext previous = cetta_name_context_current();
    if (context) cetta_name_context_install(context);
    for (size_t index = 0u;
         index < sizeof(petta_semantic_form_cases) /
                     sizeof(petta_semantic_form_cases[0]); index++) {
        SymbolId symbol = symbol_intern_cstr(
            g_symbols, petta_semantic_form_cases[index].spelling);
        assert(petta_semantics_form(symbol) ==
               petta_semantic_form_cases[index].form);
    }
    if (context) cetta_name_context_install(&previous);
    return NULL;
}

static void test_semantic_form_facts(void) {
    test_semantic_form_thread(NULL);
    PeTTaConsShapeFacts original_cons_facts;
    assert(petta_semantics_cons_shape_facts(&original_cons_facts));
    assert(petta_semantics_cons_shape_facts_current(
        &original_cons_facts));
    SymbolId lookalike = symbol_intern_cstr(
        g_symbols, "process_metta_string-almost");
    assert(petta_semantics_form(lookalike) == PETTA_FORM_NONE);

    CettaNameContext names = cetta_name_context_current();
    pthread_t readers[3];
    for (size_t index = 0u; index < 3u; index++)
        assert(pthread_create(
                   &readers[index], NULL,
                   test_semantic_form_thread, &names) == 0);
    for (size_t index = 0u; index < 3u; index++)
        assert(pthread_join(readers[index], NULL) == 0);

    SymbolTable *original_symbols = g_symbols;
    BuiltinSyms original_builtins = g_builtin_syms;
    SymbolTable replacement;
    symbol_table_init(&replacement);
    g_symbols = &replacement;
    assert(!petta_semantics_cons_shape_facts_current(
        &original_cons_facts));
    symbol_table_init_builtins(&replacement, &g_builtin_syms);
    SymbolId replacement_if = g_builtin_syms.if_text;
    SymbolId replacement_map_atom = g_builtin_syms.map_atom;
    g_builtin_syms.map_atom = SYMBOL_ID_NONE;
    PeTTaConsShapeFacts partial_cons_facts;
    assert(petta_semantics_cons_shape_facts(&partial_cons_facts));
    g_builtin_syms.if_text = partial_cons_facts.cons;
    assert(petta_semantics_form(partial_cons_facts.cons) ==
           PETTA_FORM_IF);
    PeTTaConsShapeFacts shadowed_cons_facts;
    assert(!petta_semantics_cons_shape_facts(
        &shadowed_cons_facts));
    g_builtin_syms.if_text = replacement_if;
    g_builtin_syms.map_atom = replacement_map_atom;
    assert(petta_semantics_cons_shape_facts(
        &partial_cons_facts));
    SymbolId first_progn = symbol_intern_cstr(g_symbols, "progn");
    assert(petta_semantics_form(first_progn) == PETTA_FORM_PROGN);
    PeTTaConsShapeFacts replacement_cons_facts;
    assert(petta_semantics_cons_shape_facts(&replacement_cons_facts));
    assert(petta_semantics_cons_shape_facts_current(
        &replacement_cons_facts));

    char name[64];
    SymbolId grown_unknown = SYMBOL_ID_NONE;
    for (uint32_t index = 0u; index < 4096u; index++) {
        int length = snprintf(
            name, sizeof(name), "semantic-form-growth-%u", index);
        assert(length > 0 && (size_t)length < sizeof(name));
        grown_unknown = symbol_intern_cstr(g_symbols, name);
        assert(grown_unknown != SYMBOL_ID_NONE);
    }
    assert(petta_semantics_form(first_progn) == PETTA_FORM_PROGN);
    assert(petta_semantics_form(grown_unknown) == PETTA_FORM_NONE);
    assert(petta_semantics_cons_shape_facts_current(
        &replacement_cons_facts));

    symbol_table_free(&replacement);
    symbol_table_init(&replacement);
    assert(!petta_semantics_cons_shape_facts_current(
        &replacement_cons_facts));
    symbol_table_init_builtins(&replacement, &g_builtin_syms);
    for (uint32_t index = 0u; index < 4096u; index++) {
        int length = snprintf(
            name, sizeof(name), "semantic-form-padding-%u", index);
        assert(length > 0 && (size_t)length < sizeof(name));
        assert(symbol_intern_cstr(g_symbols, name) != SYMBOL_ID_NONE);
    }
    SymbolId replacement_progn = symbol_intern_cstr(g_symbols, "progn");
    assert(replacement_progn != first_progn);
    assert(replacement_progn >= 4096u);
    assert(petta_semantics_form(first_progn) == PETTA_FORM_NONE);
    assert(petta_semantics_form(replacement_progn) == PETTA_FORM_PROGN);
    test_semantic_form_thread(NULL);
    PeTTaConsShapeFacts high_cons_facts;
    assert(petta_semantics_cons_shape_facts(&high_cons_facts));
    assert(high_cons_facts.cons >= 4096u);
    Arena high_fact_arena;
    arena_init(&high_fact_arena);
    Atom *high_item = atom_symbol(&high_fact_arena, "high-item");
    Atom *high_tail = atom_unit(&high_fact_arena);
    Atom *high_cons = atom_expr3(
        &high_fact_arena,
        atom_symbol_id(&high_fact_arena, high_cons_facts.cons),
        high_item, high_tail);
    Atom *high_open_cons = petta_semantics_open_cons_value(
        &high_fact_arena, high_item, high_tail);
    assert(high_item && high_tail && high_cons && high_open_cons);
    assert(petta_semantics_facts_is_cons_constraint(
        &high_cons_facts, high_cons));
    assert(petta_semantics_facts_is_open_cons_value(
        &high_cons_facts, high_open_cons));
    arena_free(&high_fact_arena);

    symbol_table_free(&replacement);
    g_symbols = original_symbols;
    g_builtin_syms = original_builtins;
    SymbolId restored_progn = symbol_intern_cstr(g_symbols, "progn");
    assert(petta_semantics_form(restored_progn) == PETTA_FORM_PROGN);
    assert(petta_semantics_cons_shape_facts_current(
        &original_cons_facts));
    puts("PASS: PeTTa semantic-form facts, growth, and reincarnation");
}

static void add_equation(
    Space *space, Arena *arena, const char *source);

static Atom *test_nest_unary(
    Arena *arena, Atom *head, Atom *leaf, size_t depth) {
    Atom *nested = leaf;
    for (size_t index = 0u; index < depth; index++) {
        nested = atom_expr2(arena, head, nested);
        assert(nested);
    }
    return nested;
}

static AtomId test_nest_unary_id(
    TermUniverse *universe, AtomId head,
    AtomId leaf, size_t depth) {
    AtomId nested = leaf;
    for (size_t index = 0u; index < depth; index++) {
        AtomId elems[2] = {head, nested};
        nested = tu_expr_from_ids(universe, elems, 2u);
        assert(nested != CETTA_ATOM_ID_NONE);
    }
    return nested;
}

static AtomId test_descend_unary_id(
    const TermUniverse *universe, AtomId root,
    AtomId head, size_t depth) {
    AtomId cursor = root;
    for (size_t index = 0u; index < depth; index++) {
        assert(tu_kind(universe, cursor) == ATOM_EXPR);
        assert(tu_arity(universe, cursor) == 2u);
        assert(tu_child(universe, cursor, 0u) == head);
        cursor = tu_child(universe, cursor, 1u);
    }
    return cursor;
}

static void test_deep_typecheck_source_rewrites(
    TermUniverse *universe) {
    enum { DEEP_FINITE_DEPTH = 4096 };
    SymbolId box_symbol = symbol_intern_cstr(
        g_symbols, "deep-source-box");
    SymbolId type_symbol = symbol_intern_cstr(
        g_symbols, "DeepSourceType");
    SymbolId leaf_symbol = symbol_intern_cstr(
        g_symbols, "deep-source-leaf");
    SymbolId body_symbol = symbol_intern_cstr(
        g_symbols, "deep-source-body");
    SymbolId space_symbol = symbol_intern_cstr(
        g_symbols, "deep-source-space");
    SymbolId variable_symbol = symbol_intern_cstr(
        g_symbols, "$deep-source-whole");
    SymbolId at_symbol = symbol_intern_cstr(g_symbols, "@");
    assert(box_symbol != SYMBOL_ID_NONE);
    assert(type_symbol != SYMBOL_ID_NONE);
    assert(leaf_symbol != SYMBOL_ID_NONE);
    assert(body_symbol != SYMBOL_ID_NONE);
    assert(space_symbol != SYMBOL_ID_NONE);
    assert(variable_symbol != SYMBOL_ID_NONE);
    assert(at_symbol != SYMBOL_ID_NONE);

    AtomId box = tu_intern_symbol(universe, box_symbol);
    AtomId type = tu_intern_symbol(universe, type_symbol);
    AtomId leaf = tu_intern_symbol(universe, leaf_symbol);
    AtomId body = tu_intern_symbol(universe, body_symbol);
    AtomId space = tu_intern_symbol(universe, space_symbol);
    AtomId brand = tu_intern_symbol(
        universe, symbol_intern_cstr(g_symbols, "brand"));
    AtomId quote = tu_intern_symbol(
        universe, g_builtin_syms.quote);
    AtomId match = tu_intern_symbol(
        universe, g_builtin_syms.match);
    AtomId case_head = tu_intern_symbol(
        universe, g_builtin_syms.case_text);
    AtomId at = tu_intern_symbol(universe, at_symbol);
    AtomId variable = tu_intern_var(
        universe, variable_symbol, fresh_var_id());
    assert(box != CETTA_ATOM_ID_NONE);
    assert(type != CETTA_ATOM_ID_NONE);
    assert(leaf != CETTA_ATOM_ID_NONE);
    assert(body != CETTA_ATOM_ID_NONE);
    assert(space != CETTA_ATOM_ID_NONE);
    assert(brand != CETTA_ATOM_ID_NONE);
    assert(quote != CETTA_ATOM_ID_NONE);
    assert(match != CETTA_ATOM_ID_NONE);
    assert(case_head != CETTA_ATOM_ID_NONE);
    assert(at != CETTA_ATOM_ID_NONE);
    assert(variable != CETTA_ATOM_ID_NONE);

    CettaLibraryContext context = {0};
    cetta_eval_session_init(
        &context.session, CETTA_LANGUAGE_PETTA,
        cetta_profile_petta_extended());
    CettaLibraryContext *previous =
        eval_current_library_context();
    eval_set_library_context(&context);

    AtomId marker_elems[3] = {brand, type, leaf};
    AtomId marker = tu_expr_from_ids(
        universe, marker_elems, 3u);
    AtomId deep_marker = test_nest_unary_id(
        universe, box, marker, DEEP_FINITE_DEPTH);
    AtomId document[1] = {deep_marker};
    cetta_petta_prepare_document_forms(
        universe, document, 1);
    assert(test_descend_unary_id(
               universe, document[0], box,
               DEEP_FINITE_DEPTH) == leaf);

    /* Quotation is an explicit semantic boundary: even at the same depth,
     * its marker payload remains literal. */
    AtomId quote_elems[2] = {quote, marker};
    AtomId quoted_marker = tu_expr_from_ids(
        universe, quote_elems, 2u);
    AtomId deep_quoted_marker = test_nest_unary_id(
        universe, box, quoted_marker, DEEP_FINITE_DEPTH);
    document[0] = deep_quoted_marker;
    cetta_petta_prepare_document_forms(
        universe, document, 1);
    assert(document[0] == deep_quoted_marker);

    AtomId target_elems[2] = {box, leaf};
    AtomId target = tu_expr_from_ids(
        universe, target_elems, 2u);
    AtomId as_elems[3] = {at, variable, target};
    AtomId as_pattern = tu_expr_from_ids(
        universe, as_elems, 3u);
    /* An alias head can itself survive marker erasure. Its summary must
     * describe the rewritten source rather than only the written head. */
    AtomId marked_at_elems[3] = {brand, type, at};
    AtomId marked_at = tu_expr_from_ids(universe, marked_at_elems, 3u);
    AtomId marked_as_elems[3] = {marked_at, variable, target};
    AtomId marked_as = tu_expr_from_ids(universe, marked_as_elems, 3u);
    AtomId marked_match_elems[4] = {match, space, marked_as, body};
    document[0] = tu_expr_from_ids(universe, marked_match_elems, 4u);
    cetta_petta_prepare_document_forms(universe, document, 1);
    assert(tu_child(universe, document[0], 2u) == target);
    assert(tu_head_sym(universe, tu_child(universe, document[0], 3u)) ==
           g_builtin_syms.let);

    /* Quoted code stays literal, but a match pattern headed by quote
     * still follows the alias-pattern grammar. */
    AtomId quote_as_elems[2] = {quote, as_pattern};
    AtomId quote_as = tu_expr_from_ids(universe, quote_as_elems, 2u);
    AtomId quoted_match_elems[4] = {match, space, quote_as, body};
    AtomId quoted_match = tu_expr_from_ids(universe, quoted_match_elems, 4u);
    AtomId quote_code_elems[2] = {quote, quoted_match};
    AtomId quote_code = tu_expr_from_ids(universe, quote_code_elems, 2u);
    document[0] = quote_code;
    cetta_petta_prepare_document_forms(universe, document, 1);
    assert(document[0] == quote_code);

    AtomId quote_target_elems[2] = {quote, target};
    AtomId quote_target = tu_expr_from_ids(universe, quote_target_elems, 2u);
    for (unsigned marked = 0u; marked < 2u; marked++) {
        AtomId outer_marker_elems[3] = {brand, type, quoted_match};
        document[0] = marked
            ? tu_expr_from_ids(universe, outer_marker_elems, 3u) : quoted_match;
        cetta_petta_prepare_document_forms(universe, document, 1);
        assert(tu_child(universe, document[0], 2u) == quote_target);
        assert(tu_head_sym(universe, tu_child(universe, document[0], 3u)) ==
               g_builtin_syms.let);
    }

    AtomId deep_as_pattern = test_nest_unary_id(
        universe, box, as_pattern, DEEP_FINITE_DEPTH);
    AtomId match_elems[4] = {
        match, space, deep_as_pattern, body,
    };
    AtomId match_form = tu_expr_from_ids(
        universe, match_elems, 4u);
    document[0] = match_form;
    cetta_petta_prepare_document_forms(
        universe, document, 1);
    AtomId normalized_match = document[0];
    assert(tu_kind(universe, normalized_match) == ATOM_EXPR);
    assert(tu_arity(universe, normalized_match) == 4u);
    assert(test_descend_unary_id(
               universe,
               tu_child(universe, normalized_match, 2u),
               box, DEEP_FINITE_DEPTH) == target);
    AtomId match_body = tu_child(
        universe, normalized_match, 3u);
    assert(tu_kind(universe, match_body) == ATOM_EXPR);
    assert(tu_arity(universe, match_body) == 4u);
    assert(tu_head_sym(universe, match_body) ==
           g_builtin_syms.let);
    assert(tu_child(universe, match_body, 1u) == variable);
    assert(tu_child(universe, match_body, 2u) == target);
    assert(tu_child(universe, match_body, 3u) == body);

    /* A quote-looking branch list is still governed by the case grammar.
     * Its executable branch body needs lambda scope preparation, while a
     * real quoted value must stay literal. */
    AtomId lambda_head = tu_intern_symbol(
        universe, symbol_intern_cstr(g_symbols, "|->"));
    AtomId parameters = tu_expr_from_ids(universe, &variable, 1u);
    AtomId lambda_elems[3] = {lambda_head, parameters, variable};
    AtomId lambda_form = tu_expr_from_ids(universe, lambda_elems, 3u);
    AtomId lambda_branch_elems[2] = {leaf, lambda_form};
    AtomId lambda_branch = tu_expr_from_ids(
        universe, lambda_branch_elems, 2u);
    AtomId quote_branches_elems[2] = {quote, lambda_branch};
    AtomId quote_branches = tu_expr_from_ids(
        universe, quote_branches_elems, 2u);
    AtomId quote_case_elems[3] = {case_head, leaf, quote_branches};
    AtomId bang = tu_intern_symbol(universe, g_builtin_syms.bang);
    AtomId query_document[2] = {
        bang, tu_expr_from_ids(universe, quote_case_elems, 3u),
    };
    cetta_petta_prepare_document_forms(universe, query_document, 2);
    AtomId prepared_branches = tu_child(universe, query_document[1], 2u);
    AtomId prepared_lambda = tu_child(
        universe, tu_child(universe, prepared_branches, 1u), 1u);
    assert(prepared_lambda != lambda_form);
    AtomId quote_lambda_elems[2] = {quote, lambda_form};
    AtomId quote_lambda = tu_expr_from_ids(universe, quote_lambda_elems, 2u);
    query_document[1] = quote_lambda;
    cetta_petta_prepare_document_forms(universe, query_document, 2);
    assert(query_document[1] == quote_lambda);

    /* The case branch grammar is a distinct traversal mode.  Exercise the
     * same deep alias through it, plus an ordinary branch that must remain
     * free of synthetic lets. */
    AtomId branch_elems[2] = {deep_as_pattern, body};
    AtomId branch = tu_expr_from_ids(
        universe, branch_elems, 2u);
    AtomId plain_branch_elems[2] = {leaf, body};
    AtomId plain_branch = tu_expr_from_ids(
        universe, plain_branch_elems, 2u);
    AtomId branches_elems[2] = {branch, plain_branch};
    AtomId branches = tu_expr_from_ids(
        universe, branches_elems, 2u);
    AtomId case_elems[3] = {case_head, leaf, branches};
    AtomId case_form = tu_expr_from_ids(
        universe, case_elems, 3u);
    document[0] = case_form;
    cetta_petta_prepare_document_forms(
        universe, document, 1);
    AtomId normalized_branches = tu_child(
        universe, document[0], 2u);
    AtomId normalized_branch = tu_child(
        universe, normalized_branches, 0u);
    assert(test_descend_unary_id(
               universe,
               tu_child(universe, normalized_branch, 0u),
               box, DEEP_FINITE_DEPTH) == target);
    AtomId branch_body = tu_child(
        universe, normalized_branch, 1u);
    assert(tu_head_sym(universe, branch_body) ==
           g_builtin_syms.let);
    assert(tu_child(
               universe, normalized_branches, 1u) ==
           plain_branch);

    eval_set_library_context(previous);
}

static void test_native_argument_observation(void) {
    Arena source, destination;
    arena_init(&source);
    arena_init(&destination);
    Atom *item = atom_string(&source, "native-observation");
    Atom *carrier = petta_semantics_open_cons_value(
        &source, item, atom_unit(&source));
    Atom *quoted = atom_expr2(&source,
        atom_symbol_id(&source, g_builtin_syms.quote), carrier);
    Atom *borrowed[] = {carrier, quoted};
    Atom *const *observed = petta_semantics_materialize_arguments(
        &destination, borrowed, 2u);
    assert(observed && observed != borrowed);
    assert(borrowed[0] == carrier && borrowed[1] == quoted);
    assert(petta_semantics_is_open_cons_value(borrowed[0]));
    assert(observed[0]->kind == ATOM_EXPR && observed[0]->expr.len == 1u);
    assert(atom_value_eq(observed[0]->expr.elems[0], item));
    assert(observed[1] == quoted);
    assert(petta_semantics_is_open_cons_value(quoted->expr.elems[1]));
    Atom *ordinary[] = {item, quoted};
    assert(petta_semantics_materialize_arguments(
               &destination, ordinary, 2u) == ordinary);
    assert(petta_semantics_materialize_arguments(
               &destination, NULL, 0u) != NULL);
    assert(petta_semantics_materialize_arguments(
               &destination, NULL, 1u) == NULL);
    arena_free(&destination);
    arena_free(&source);
    puts("PASS: native observation preserves borrowed vectors, quotes and empty calls");
}

static void test_shared_value_observation(void) {
    Arena source, destination;
    arena_init(&source);
    arena_init(&destination);
    Atom *item = atom_symbol(&source, "shared-observation-item");
    Atom *cons = petta_semantics_open_cons_value(&source, item, atom_unit(&source));
    Atom *pair = atom_symbol(&source, "Pair");
    Atom *dag = cons;
    for (unsigned depth = 0u; depth < 60u; depth++)
        dag = atom_expr3(&source, pair, dag, dag);
    Atom *quote = atom_symbol_id(&source, g_builtin_syms.quote);
    Atom *quoted = atom_expr2(&source, quote, cons);
    Atom *revealed = petta_semantics_open_cons_value(&source, quote,
        atom_expr(&source, &cons, 1u));
    Atom *roots[] = {pair, dag, quoted, revealed};
    Atom *root = atom_expr(&source, roots, 4u);
    Atom *out = petta_semantics_materialize_value(&destination, root);
    assert(out && out->expr.len == 4u);
    arena_free(&source);
    Atom *cursor = out->expr.elems[1];
    for (unsigned depth = 0u; depth < 60u; depth++) {
        assert(cursor->kind == ATOM_EXPR && cursor->expr.len == 3u);
        assert(cursor->expr.elems[1] == cursor->expr.elems[2]);
        cursor = cursor->expr.elems[1];
    }
    assert(cursor->kind == ATOM_EXPR && cursor->expr.len == 1u);
    assert(atom_is_symbol(cursor->expr.elems[0], "shared-observation-item"));
    Atom *kept = out->expr.elems[2]->expr.elems[1];
    assert(petta_semantics_is_open_cons_value(kept));
    assert(kept == out->expr.elems[3]->expr.elems[1]);
    assert(!petta_semantics_is_open_cons_value(out->expr.elems[3]));
    assert(atom_is_symbol_id(out->expr.elems[3]->expr.elems[0], g_builtin_syms.quote));
    assert(arena_accounted_live_bytes(&destination) < 64u * 1024u);
    arena_free(&destination);
    puts("PASS: shared publication preserves graph size and distinct opaque observations");
}

static void test_improper_value_observation(void) {
    enum { CELLS = 1024 };
    Arena source, destination;
    arena_init(&source);
    arena_init(&destination);
    Atom *item = atom_symbol(&source, "improper-observation-item");
    Atom *end = atom_symbol(&source, "improper-observation-end");
    Atom *head = petta_semantics_open_cons_value(&source, item, atom_unit(&source));
    Atom *chain = end;
    for (unsigned index = 0u; index < CELLS; index++)
        chain = petta_semantics_open_cons_value(&source, head, chain);
    Atom *quote = atom_expr2(&source,
        atom_symbol_id(&source, g_builtin_syms.quote), chain);
    Atom *prefix[] = {item, head};
    Atom *rest = atom_list_with_rest(&source, prefix, 2u, end);
    Atom *mixed = petta_semantics_open_cons_value(&source, item, rest);
    Atom *variable = atom_var_with_id(&source, "improper-tail", fresh_var_id());
    VarId tail_id = variable->var_id;
    Atom *open = petta_semantics_open_cons_value(&source, item, variable);
    Atom *roots[] = {atom_symbol(&source, "Observations"), chain, chain, quote, mixed, open};
    Atom *out = petta_semantics_materialize_value(&destination,
        atom_expr(&source, roots, 6u));
    assert(out && out->expr.len == 6u);
    assert(arena_accounted_live_bytes(&destination) < 1024u * 1024u);
    arena_free(&source);
    assert(out->expr.elems[1] == out->expr.elems[2]);
    Atom *cursor = out->expr.elems[1];
    Atom *observed_head = cursor->expr.elems[1];
    for (unsigned index = 0u; index < CELLS; index++) {
        assert(petta_semantics_is_open_cons_value(cursor));
        assert(cursor->expr.elems[1] == observed_head);
        assert(observed_head->kind == ATOM_EXPR && observed_head->expr.len == 1u);
        assert(atom_is_symbol(observed_head->expr.elems[0], "improper-observation-item"));
        cursor = cursor->expr.elems[2];
    }
    assert(atom_is_symbol(cursor, "improper-observation-end"));
    Atom *quoted_head = out->expr.elems[3]->expr.elems[1]->expr.elems[1];
    assert(petta_semantics_is_open_cons_value(quoted_head));
    cursor = out->expr.elems[4];
    for (unsigned index = 0u; index < 3u; index++) {
        assert(petta_semantics_is_open_cons_value(cursor));
        cursor = cursor->expr.elems[2];
    }
    assert(atom_is_symbol(cursor, "improper-observation-end"));
    assert(petta_semantics_is_open_cons_value(out->expr.elems[5]));
    Atom *tail = out->expr.elems[5]->expr.elems[2];
    assert(tail->kind == ATOM_VAR && var_id_eq(tail->var_id, tail_id));
    arena_free(&destination);
    puts("PASS: improper list observation stays linear and preserves sharing, nested lists, opaque syntax and open tails");
}

static void test_deep_cons_semantics(Arena *arena) {
    enum { DEEP_FINITE_DEPTH = 4096 };
    Atom *box = atom_symbol(arena, "deep-cons-box");
    Atom *item = atom_symbol(arena, "deep-cons-item");
    Atom *tail = atom_unit(arena);
    Atom *cons = petta_semantics_open_cons_value(
        arena, item, tail);
    Atom *scalar = atom_symbol(arena, "deep-cons-scalar");
    assert(box && item && tail && cons && scalar);

    Atom *deep_cons = test_nest_unary(
        arena, box, cons, DEEP_FINITE_DEPTH);
    Atom *deep_cons_peer = test_nest_unary(
        arena, box, cons, DEEP_FINITE_DEPTH);
    Atom *deep_scalar = test_nest_unary(
        arena, box, scalar, DEEP_FINITE_DEPTH);

    assert(petta_semantics_value_contains_observable_open_cons(
        deep_cons));
    assert(!petta_semantics_value_contains_observable_open_cons(
        deep_scalar));

    Atom *materialized = petta_semantics_materialize_value(
        arena, deep_cons);
    assert(materialized);
    assert(!petta_semantics_value_contains_observable_open_cons(
        materialized));
    Atom *cursor = materialized;
    for (size_t depth = 0u;
         depth < DEEP_FINITE_DEPTH; depth++) {
        assert(cursor->kind == ATOM_EXPR);
        assert(cursor->expr.len == 2u);
        assert(atom_alpha_eq(cursor->expr.elems[0], box));
        cursor = cursor->expr.elems[1];
    }
    assert(cursor->kind == ATOM_EXPR);
    assert(cursor->expr.len == 1u);
    assert(atom_alpha_eq(cursor->expr.elems[0], item));

    Atom *open_tail = atom_var_with_id(
        arena, "deep-open-tail", fresh_var_id());
    Atom *open_cons = petta_semantics_open_cons_value(
        arena, item, open_tail);
    Atom *observable_open = petta_semantics_materialize_value(
        arena, open_cons);
    Atom *cons_lookalike = atom_expr3(
        arena, atom_symbol(arena, "cons-almost"), item, tail);
    assert(open_tail && open_cons && observable_open);
    assert(cons_lookalike);
    /* An open cell stays a cell when observed: a value, never the spelling
     * (cons H T), which is data (SWI-PeTTa's [H|T] against [cons, H, T]). */
    assert(petta_semantics_is_open_cons_value(observable_open));
    assert(atom_alpha_eq(observable_open->expr.elems[1], item));
    assert(observable_open->expr.elems[2]->kind == ATOM_VAR);
    assert(var_id_eq(observable_open->expr.elems[2]->var_id, open_tail->var_id));

    PeTTaConsShapeFacts cons_facts;
    assert(petta_semantics_cons_shape_facts(&cons_facts));
    assert(petta_semantics_cons_shape_facts_current(&cons_facts));
    /* A written (cons H T) is a list pattern, never a cell. */
    Atom *spelled_cons = atom_expr3(
        arena, atom_symbol_id(arena, cons_facts.cons), item, open_tail);
    assert(spelled_cons);
    assert(petta_semantics_facts_is_open_cons_value(
        &cons_facts, open_cons));
    assert(petta_semantics_facts_is_open_cons_value(
        &cons_facts, observable_open));
    assert(!petta_semantics_facts_is_open_cons_value(
        &cons_facts, spelled_cons));
    assert(petta_semantics_facts_is_cons_constraint(
        &cons_facts, open_cons));
    assert(petta_semantics_facts_is_cons_constraint(
        &cons_facts, observable_open));
    assert(petta_semantics_facts_is_cons_constraint(
        &cons_facts, spelled_cons));
    assert(!petta_semantics_facts_is_cons_constraint(
        &cons_facts, cons_lookalike));
    Atom *cons_head = atom_symbol_id(arena, cons_facts.cons);
    Atom *open_cons_head = atom_internal_tag(
        arena, CETTA_INTERNAL_TAG_PETTA_OPEN_CONS);
    Atom *short_cons = atom_expr2(arena, cons_head, item);
    Atom *short_open_cons = atom_expr2(arena, open_cons_head, item);
    Atom *long_cons_elements[] = {cons_head, item, tail, item};
    Atom *long_open_cons_elements[] = {open_cons_head, item, tail, item};
    Atom *long_cons = atom_expr(arena, long_cons_elements, 4u);
    Atom *long_open_cons = atom_expr(
        arena, long_open_cons_elements, 4u);
    Atom *nonsymbol_head = atom_expr3(
        arena, atom_unit(arena), item, tail);
    assert(short_cons && short_open_cons && long_cons &&
           long_open_cons && nonsymbol_head);
    assert(!petta_semantics_facts_is_cons_constraint(
        &cons_facts, short_cons));
    assert(!petta_semantics_facts_is_open_cons_value(
        &cons_facts, short_open_cons));
    assert(!petta_semantics_facts_is_cons_constraint(
        &cons_facts, long_cons));
    assert(!petta_semantics_facts_is_open_cons_value(
        &cons_facts, long_open_cons));
    assert(!petta_semantics_facts_is_cons_constraint(
        &cons_facts, nonsymbol_head));

    assert(petta_semantics_contains_cons_constraint(deep_cons));
    assert(!petta_semantics_contains_cons_constraint(deep_scalar));
    assert(petta_semantics_cons_pattern_may_match(
        deep_cons, deep_cons_peer));
    assert(!petta_semantics_cons_pattern_may_match(
        deep_cons, deep_scalar));

    BindingsBuilder builder;
    assert(bindings_builder_init(&builder, NULL));
    assert(petta_semantics_match_cons_constraint(
        arena, deep_cons, deep_cons_peer, &builder));
    assert(bindings_builder_bindings(&builder)->len == 0u);
    assert(!petta_semantics_match_cons_constraint(
        arena, deep_cons, deep_scalar, &builder));
    assert(bindings_builder_bindings(&builder)->len == 0u);
    bindings_builder_free(&builder);
}

static void test_logical_cons_binding_views(Arena *arena) {
    Atom *nil = atom_unit(arena);
    Atom *a = atom_symbol(arena, "view-a");
    Atom *b = atom_symbol(arena, "view-b");
    Atom *f = atom_symbol(arena, "view-f");
    Atom *x = atom_var_with_id(arena, "view-x", fresh_var_id());
    Atom *y = atom_var_with_id(arena, "view-y", fresh_var_id());
    Atom *v = atom_var_with_id(arena, "view-v", fresh_var_id());
    Atom *head = atom_var_with_id(arena, "view-head", fresh_var_id());
    Atom *tail = atom_var_with_id(arena, "view-tail", fresh_var_id());
    Atom *cell = petta_semantics_open_cons_value(arena, a, nil);
    Atom *flat = atom_expr(arena, &a, 1u);
    Atom *lookalike = atom_expr3(arena, x, a, nil);
    BindingsBuilder builder;
    assert(bindings_builder_init(&builder, NULL));
    uint32_t empty_mark = bindings_builder_save(&builder);

    assert(petta_semantics_match_lowered_head(arena, cell, flat, &builder));
    assert(!petta_semantics_match_lowered_head(
        arena, cell, lookalike, &builder));
    assert(!bindings_lookup_value_id(&builder.current, (x)->var_id).skeleton);
    assert(builder.current.len == 0u);

    /* A private carrier must retain its logical shape through aliases and
     * nested raw containers. A structural three-field match leaks its tag. */
    assert(bindings_builder_add_var_fresh(&builder, v, cell));
    assert(!petta_semantics_match_lowered_head(
        arena, v, lookalike, &builder));
    assert(builder.current.len == 1u);
    Atom *quote = atom_symbol_id(arena, g_builtin_syms.quote);
    assert(!petta_semantics_match_lowered_head(
        arena, atom_expr2(arena, quote, v),
        atom_expr2(arena, quote, lookalike), &builder));
    assert(builder.current.len == 1u);
    assert(!bindings_lookup_value_id(&builder.current, (x)->var_id).skeleton);
    bindings_builder_rollback(&builder, empty_mark);

    /* A variable bound to the symbol cons is data: ($head view-a ()) is
     * then the three-element list [cons, view-a, []], as in SWI-PeTTa, and
     * meets (view-a) neither as a pattern nor as a value.  Only the written
     * symbol makes a cell pattern, and a variable bound to the cell's own
     * tag (below) stands for that tag. */
    Atom *aliased_head = atom_expr3(arena, head, a, nil);
    assert(bindings_builder_add_var_fresh(
        &builder, head, atom_symbol(arena, "cons")));
    assert(!petta_semantics_match_cons_constraint(
        arena, aliased_head, flat, &builder));
    assert(builder.current.len == 1u);
    assert(!petta_semantics_match_lowered_head(
        arena, aliased_head, flat, &builder));
    assert(builder.current.len == 1u);
    bindings_builder_rollback(&builder, empty_mark);
    assert(bindings_builder_add_var_fresh(
        &builder, head, cell->expr.elems[0]));
    assert(petta_semantics_match_lowered_head(
        arena, aliased_head, flat, &builder));
    bindings_builder_rollback(&builder, empty_mark);

    Atom *u1 = atom_var_with_id(arena, "view-u", fresh_var_id());
    Atom *u2 = atom_var_with_id(arena, "view-u", fresh_var_id());
    assert(bindings_builder_add_var_fresh(&builder, u1, u2));
    assert(bindings_builder_add_var_fresh(&builder, u2, cell));
    assert(petta_semantics_match_lowered_head(arena, u1, flat, &builder));
    bindings_builder_rollback(&builder, empty_mark);

    /* Captures keep one correlated environment. Failure restores the entry
     * checkpoint, including bindings made by earlier coordinates. */
    assert(bindings_builder_add_var_fresh(&builder, y, a));
    uint32_t bound_y = bindings_builder_save(&builder);
    assert(petta_semantics_match_lowered_head(
        arena, atom_expr3(arena, f, x, x),
        atom_expr3(arena, f, y, a), &builder));
    assert(atom_eq(bindings_apply_if_vars(&builder.current, arena, x), a));
    bindings_builder_rollback(&builder, bound_y);
    assert(!petta_semantics_match_lowered_head(
        arena, atom_expr3(arena, f, x, x),
        atom_expr3(arena, f, y, b), &builder));
    assert(builder.current.len == 1u);
    assert(!bindings_lookup_value_id(&builder.current, (x)->var_id).skeleton);
    assert(atom_eq(bindings_lookup_value_id(&builder.current, (y)->var_id).skeleton, a));
    bindings_builder_rollback(&builder, empty_mark);

    assert(petta_semantics_match_lowered_head(
        arena, petta_semantics_open_cons_value(arena, x, tail),
        atom_expr2(arena, a, b), &builder));
    assert(atom_eq(bindings_apply_if_vars(&builder.current, arena, x), a));
    Atom *observed_tail = bindings_apply_if_vars(&builder.current, arena, tail);
    Atom *flat_tail = petta_semantics_materialize_closed_logical_list(
        arena, observed_tail);
    assert(flat_tail && atom_eq(flat_tail, atom_expr(arena, &b, 1u)));
    bindings_builder_rollback(&builder, empty_mark);
    assert(!petta_semantics_match_lowered_head(
        arena, x, atom_expr2(arena, f, x), &builder));
    assert(builder.current.len == 0u);
    bindings_builder_free(&builder);
    puts("PASS: logical cons views preserve tag boundaries, aliases,"
         " correlation, occurs checks and rollback");
}


static void test_contextual_cons_values(Arena *arena) {
    CETTA_FRAME_IDENTITY_SCOPE(frame_identity_scope);
    Atom *p = atom_var_with_id(arena, "cons-context-p", fresh_var_id());
    Atom *q = atom_var_with_id(arena, "cons-context-q", fresh_var_id());
    Atom *x = atom_var_with_id(arena, "cons-context-x", fresh_var_id());
    Atom *head = atom_var_with_id(arena, "cons-context-head", fresh_var_id());
    Atom *a = atom_symbol(arena, "cons-context-a");
    Atom *b = atom_symbol(arena, "cons-context-b");
    Atom *nil = atom_unit(arena);
    Atom *source = atom_expr3(arena, head, x, nil);
    Atom *tag = petta_semantics_open_cons_value(arena, a, nil)->expr.elems[0];
    CettaFrameIdentity left_epoch = cetta_frame_identity_scope_fresh(&frame_identity_scope), right_epoch = cetta_frame_identity_scope_fresh(&frame_identity_scope);
    for (unsigned agree = 0u; agree < 2u; agree++) {
        Bindings seed;
        bindings_init(&seed);
        assert(bindings_add_var(&seed, p, a));
        assert(bindings_add_var(&seed, q, a));
        assert(bindings_add_id(&seed, var_epoch_id(x->var_id, left_epoch), atom_symbol_current_id(x), a));
        assert(bindings_add_id(&seed, var_epoch_id(x->var_id, right_epoch), atom_symbol_current_id(x), agree ? a : b));
        assert(bindings_add_id(&seed, var_epoch_id(head->var_id, left_epoch), atom_symbol_current_id(head), tag));
        assert(bindings_add_id(&seed, var_epoch_id(head->var_id, right_epoch), atom_symbol_current_id(head), tag));
        assert(bindings_prepare_logical_write(&seed));
        seed.entries[0].value = binding_value_from_context(source, left_epoch);
        seed.entries[1].value = binding_value_from_context(source, right_epoch);
        bindings_invalidate_after_key_rewrite(&seed);
        BindingsBuilder builder;
        assert(bindings_builder_init(&builder, &seed));
        assert(petta_semantics_match_lowered_head(arena, p, q, &builder) == (agree != 0u));
        assert(bindings_eq(&seed, &builder.current));
        Atom *flat = atom_expr(arena, &a, 1u);
        assert(petta_semantics_match_lowered_head(arena, p, flat, &builder));
        assert(bindings_eq(&seed, &builder.current));
        bindings_builder_free(&builder);
        bindings_free(&seed);
    }
    puts("PASS: contextual list heads and elements retain independent environments");
}

static void test_lowered_head_epoch_views(Arena *arena) {
    CETTA_FRAME_IDENTITY_SCOPE(frame_identity_scope);
    CettaFrameIdentity epoch = cetta_frame_identity_scope_fresh(&frame_identity_scope);
    Atom *a = atom_symbol(arena, "epoch-a");
    Atom *b = atom_symbol(arena, "epoch-b");
    Atom *f = atom_symbol(arena, "epoch-f");
    Atom *x = atom_var_with_id(arena, "epoch-x", fresh_var_id());
    Atom *y = atom_var_with_id(arena, "epoch-y", fresh_var_id());
    Atom *v = atom_var_with_id(arena, "epoch-v", fresh_var_id());
    Atom *head = atom_var_with_id(arena, "epoch-head", fresh_var_id());
    Atom *tail = atom_var_with_id(arena, "epoch-tail", fresh_var_id());
    Atom *destination = atom_var_with_id(arena, "epoch-dest", fresh_var_id());
    Atom *nil = atom_unit(arena);
    Atom *flat = atom_expr(arena, &a, 1u);
    Atom *cell = petta_semantics_open_cons_value(arena, a, nil);
    Atom *fresh_x = atom_freshen_epoch(arena, x, epoch);
    Atom *shared_child = atom_expr3(arena, f, x, x);
    Atom *shared_root = atom_expr3(arena, f, shared_child, shared_child);
    Atom *destination2 = atom_var_with_id(arena, "epoch-dest2", fresh_var_id());
    struct {
        Atom *source;
        Atom *value;
        bool matches;
    } cases[] = {
        {atom_expr3(arena, f, x, x), atom_expr3(arena, f, a, a), true},
        {atom_expr3(arena, f, x, x), atom_expr3(arena, f, a, b), false},
        {atom_expr3(arena, f, x, x), destination, true},
        {atom_expr3(arena, f, x, x), atom_expr3(arena, f, y, a), true},
        {atom_expr3(arena, f, x, v), atom_expr3(arena, f, a, flat), true},
        {atom_expr3(arena, f, x, v),
         atom_expr3(arena, f, a, atom_expr3(arena, destination, a, nil)), false},
        {atom_expr3(arena, head, a, nil), flat, true},
        {atom_expr3(arena, atom_symbol(arena, "cons"), a, nil), flat, false},
        {petta_semantics_open_cons_value(arena, x, tail), atom_expr2(arena, a, b), true},
        {atom_expr2(arena, x, tail),
         petta_semantics_open_cons_value(arena, a,
             petta_semantics_open_cons_value(arena, b, nil)), true},
        {x, atom_expr2(arena, f, fresh_x), false},
        {v, flat, true},
        {shared_root, atom_expr3(arena, f, destination, destination2), true},
        {atom_expr3(arena, f, x, x),
         atom_expr3(arena, f, destination, destination), true},
        {x, destination, true},
        {x, fresh_x, true},
    };
    for (size_t i = 0u; i < sizeof(cases) / sizeof(*cases); i++) {
        BindingsBuilder reference, viewed;
        assert(bindings_builder_init(&reference, NULL));
        assert(bindings_builder_add_var_fresh(&reference, y, a));
        assert(bindings_builder_add_var_fresh(&reference,
            atom_freshen_epoch(arena, v, epoch), cell));
        assert(bindings_builder_add_var_fresh(&reference,
            atom_freshen_epoch(arena, head, epoch), cell->expr.elems[0]));
        assert(bindings_builder_init(&viewed, &reference.current));
        uint32_t mark = reference.current.len;
        bool expected = petta_semantics_match_lowered_head(arena,
            atom_freshen_epoch(arena, cases[i].source, epoch),
            cases[i].value, &reference);
        bool actual = petta_semantics_match_lowered_head_epoch(arena,
            cases[i].source, cases[i].value, &viewed, epoch);
        assert(expected == cases[i].matches && actual == expected);
        assert(atom_eq(bindings_to_atom(arena, &reference.current),
                       bindings_to_atom(arena, &viewed.current)));
        if (!actual)
            assert(viewed.current.len == mark);
        if (cases[i].source == shared_root) {
            BindingValue first = bindings_lookup_value_id(&viewed.current, destination->var_id);
            BindingValue second = bindings_lookup_value_id(&viewed.current, destination2->var_id);
            assert(binding_value_equal(first, second));
            assert(first.skeleton == shared_child && second.skeleton == shared_child &&
                   binding_value_kind(first) == BINDING_VALUE_CONTEXTUAL && cetta_frame_identity_eq(binding_value_epoch(first), epoch));
        }
        if (cases[i].value == destination && cases[i].source->kind == ATOM_EXPR) {
            BindingValue retained = bindings_lookup_value_id(&viewed.current, destination->var_id);
            assert(retained.skeleton == cases[i].source &&
                   binding_value_kind(retained) == BINDING_VALUE_CONTEXTUAL && cetta_frame_identity_eq(binding_value_epoch(retained), epoch));
        }
        bindings_builder_free(&viewed);
        bindings_builder_free(&reference);
    }
    puts("PASS: lowered epoch views equal freshened matching across aliases,"
         " list carriers, escaping terms, occurs checks and rollback");
}

typedef struct {
    SymbolId head;
    Atom *value;
    size_t calls;
} SharedDagAnswerHost;

static PettaMachineHostMode shared_dag_answer_classify(
    void *context, Space *space, Atom *expression) {
    (void)space;
    SharedDagAnswerHost *host = context;
    return host && expression && expression->kind == ATOM_EXPR &&
                   expression->expr.len == 1u &&
                   atom_is_symbol_id(expression->expr.elems[0], host->head)
        ? PETTA_MACHINE_HOST_READY_APPLICATION
        : PETTA_MACHINE_HOST_NONE;
}

static bool shared_dag_answer_evaluate(
    void *context, Space *space, Arena *arena, Atom *expression,
    const Bindings *environment, OutcomeSet *outcomes,
    CettaCallOutcome *end, const CettaDelayView *delay) {
    (void)delay;
    (void)space;
    *end = cetta_call_failure();
    (void)arena;
    (void)expression;
    (void)environment;
    SharedDagAnswerHost *host = context;
    if (!host || !host->value || !outcomes)
        return false;
    Bindings empty;
    bindings_init(&empty);
    outcome_set_add(outcomes, host->value, &empty);
    host->calls++;
    return true;
}

static void test_answer_materialization_boundaries(
    Space *space, Arena *persistent, Arena *answers) {
    enum {
        DEEP_FINITE_DEPTH = 4096,
        SHARED_DAG_DEPTH = 128,
    };
    add_equation(
        space, persistent,
        "(= (answer-materialization-open) (cons a $tail))");

    Atom *query = parse_one(
        answers, "(answer-materialization-open)");
    assert(query);
    PettaMachine machine;
    assert(petta_machine_init(
        &machine, space, answers, query, NULL, NULL));
    Atom *answer = NULL;
    Bindings environment;
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_ANSWER);
    /* An open list answers as the cell it is (SWI-PeTTa's [a|Tail]), which
     * prints (cons a $tail); it is never respelled as that data. */
    assert(answer && petta_semantics_is_open_cons_value(answer));
    assert(atom_is_symbol_id(
        answer->expr.elems[1],
        symbol_intern_cstr(g_symbols, "a")));
    assert(answer->expr.elems[2]->kind == ATOM_VAR);
    bindings_free(&environment);
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_EXHAUSTED);
    bindings_free(&environment);
    petta_machine_destroy(&machine);

    /*
     * Answer normalization is a graph transformation, not a tree
     * expansion.  Each level below shares its child in both positions, and
     * the private open-cons leaf forces an observable rewrite at the answer
     * boundary.  A materializer without source-identity memoization builds
     * two independent images at the first parent and fails the pointer-
     * sharing assertion; recursively expanding all occurrences is
     * exponential in SHARED_DAG_DEPTH.
     */
    Atom *dag_item = atom_symbol(
        persistent, "answer-materialization-dag-item");
    Atom *dag_leaf = petta_semantics_open_cons_value(
        persistent, dag_item, atom_unit(persistent));
    Atom *dag_head = atom_symbol(
        persistent, "answer-materialization-dag-node");
    Atom *dag = dag_leaf;
    for (size_t depth = 0u; depth < SHARED_DAG_DEPTH; depth++) {
        dag = atom_expr3(persistent, dag_head, dag, dag);
        assert(dag);
    }
    SharedDagAnswerHost shared_dag = {
        .head = symbol_intern_cstr(
            g_symbols, "answer-materialization-shared-dag-host"),
        .value = dag,
    };
    PettaMachineHost shared_dag_host = {
        .context = &shared_dag,
        .classify = shared_dag_answer_classify,
        .evaluate = shared_dag_answer_evaluate,
    };
    assert(dag_item && dag_leaf && dag_head);
    assert(shared_dag.head != SYMBOL_ID_NONE);

    query = parse_one(
        answers, "(answer-materialization-shared-dag-host)");
    assert(query);
    size_t answer_bytes_before =
        arena_accounted_live_bytes(answers);
    assert(petta_machine_init(
        &machine, space, answers, query, NULL, &shared_dag_host));
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_ANSWER);
    assert(shared_dag.calls == 1u);
    Atom *dag_cursor = answer;
    for (size_t depth = 0u; depth < SHARED_DAG_DEPTH; depth++) {
        assert(dag_cursor && dag_cursor->kind == ATOM_EXPR);
        assert(dag_cursor->expr.len == 3u);
        assert(atom_alpha_eq(dag_cursor->expr.elems[0], dag_head));
        assert(dag_cursor->expr.elems[1] == dag_cursor->expr.elems[2]);
        dag_cursor = dag_cursor->expr.elems[1];
    }
    assert(dag_cursor && dag_cursor->kind == ATOM_EXPR);
    assert(dag_cursor->expr.len == 1u);
    assert(atom_alpha_eq(dag_cursor->expr.elems[0], dag_item));
    assert(arena_accounted_live_bytes(answers) - answer_bytes_before <
           1024u * 1024u);
    bindings_free(&environment);
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_EXHAUSTED);
    bindings_free(&environment);
    petta_machine_destroy(&machine);

    /* Publication shares one normalized image across the returned value
     * and separately exported aliases. The next answer owns a fresh session. */
    add_equation(space, persistent,
        "(= (answer-materialization-alias $x $x) $x)");
    query = parse_one(answers,
        "(let $value (answer-materialization-shared-dag-host)"
        " (let $value (answer-materialization-alias $shared $alias)"
        " (pair $shared $alias)))");
    assert(query);
    Atom *alias_call = query->expr.elems[3]->expr.elems[2];
    Atom *shared_var = alias_call->expr.elems[1];
    Atom *alias_var = alias_call->expr.elems[2];
    assert(petta_machine_init(
        &machine, space, answers, query, NULL, &shared_dag_host));
    assert(petta_machine_next(&machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_ANSWER);
    assert(answer && answer->kind == ATOM_EXPR && answer->expr.len == 3u);
    Atom *shared_image = answer->expr.elems[1];
    assert(shared_image == answer->expr.elems[2]);
    Atom *exported_shared = bindings_lookup_value_id(&environment, shared_var->var_id).skeleton;
    Atom *exported_alias = bindings_lookup_value_id(&environment, alias_var->var_id).skeleton;
    if (exported_shared != shared_image || exported_alias != shared_image)
        fprintf(stderr, "publication-sharing: shared=%p alias=%p answer=%p ids=%llu,%llu bindings=%u\n",
                (void *)exported_shared, (void *)exported_alias, (void *)shared_image,
                (unsigned long long)shared_var->var_id.base,
                (unsigned long long)alias_var->var_id.base, environment.len);
    assert(exported_shared == shared_image && exported_alias == shared_image);
    petta_machine_destroy(&machine);
    assert(shared_image->kind == ATOM_EXPR && shared_image->expr.len == 3u);
    bindings_free(&environment);

    /* The collection owns its answer values, including a captured caller
     * binding. The public caller still receives that binding separately. */
    query = parse_one(answers,
        "(collapse (let $local (superpose (1 1 2))"
        " (pair $outer $local)))");
    assert(query && query->expr.len == 2u);
    Atom *outer_variable = query->expr.elems[1]->expr.elems[3]->expr.elems[1];
    Atom *captured_variable = atom_var(answers, "captured-value");
    Bindings captured;
    bindings_init(&captured);
    assert(bindings_add_var(&captured, outer_variable, captured_variable));
    assert(bindings_add_var(&captured, captured_variable, atom_int(answers, 7)));
    assert(petta_machine_init(
        &machine, space, answers, query, &captured, NULL));
    bindings_free(&captured);
    assert(petta_machine_next(&machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_ANSWER);
    assert(atom_alpha_eq(answer, parse_one(answers,
        "((pair 7 1) (pair 7 1) (pair 7 2))")));
    Atom *exported_outer = bindings_lookup_value_id(
        &environment, outer_variable->var_id).skeleton;
    assert(exported_outer && exported_outer->kind == ATOM_GROUNDED &&
           exported_outer->ground.ival == 7);
    petta_machine_destroy(&machine);
    assert(atom_alpha_eq(answer, parse_one(answers,
        "((pair 7 1) (pair 7 1) (pair 7 2))")));
    assert(exported_outer->ground.ival == 7);
    bindings_free(&environment);

    Atom *box = atom_symbol(answers, "deep-answer-box");
    Atom *leaf = atom_symbol(answers, "deep-answer-leaf");
    Atom *deep = test_nest_unary(
        answers, box, leaf, DEEP_FINITE_DEPTH);
    Atom *quote = atom_symbol_id(
        answers, g_builtin_syms.quote);
    Atom *quoted = atom_expr2(answers, quote, deep);
    assert(box && leaf && deep && quote && quoted);
    assert(petta_machine_init(
        &machine, space, answers, quoted, NULL, NULL));
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_ANSWER);
    Atom *cursor = answer;
    for (size_t depth = 0u;
         depth < DEEP_FINITE_DEPTH; depth++) {
        assert(cursor && cursor->kind == ATOM_EXPR);
        assert(cursor->expr.len == 2u);
        assert(atom_alpha_eq(cursor->expr.elems[0], box));
        cursor = cursor->expr.elems[1];
    }
    assert(atom_alpha_eq(cursor, leaf));
    bindings_free(&environment);
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_EXHAUSTED);
    bindings_free(&environment);
    petta_machine_destroy(&machine);
}

static void test_logical_list_cursor_boundaries(Arena *arena) {
    enum { ITEM_COUNT = 129 };
    Atom *items[ITEM_COUNT];
    Atom *tail = atom_unit(arena);
    assert(tail);
    for (size_t index = ITEM_COUNT; index > 0u; index--) {
        items[index - 1u] = atom_int(arena, (int64_t)(index - 1u));
        assert(items[index - 1u]);
        tail = petta_semantics_open_cons_value(
            arena, items[index - 1u], tail);
        assert(tail);
    }

    CettaExprLen length = 0u;
    assert(petta_semantics_logical_list_length(tail, &length));
    assert(length == ITEM_COUNT);

    PeTTaLogicalListCursor cursor;
    petta_semantics_logical_list_cursor_init(&cursor, tail);
    for (size_t index = 0u; index < ITEM_COUNT; index++) {
        Atom *item = NULL;
        assert(petta_semantics_logical_list_cursor_next(
                   &cursor, &item) == PETTA_LOGICAL_LIST_ITEM);
        assert(item == items[index]);
    }
    Atom *extra = NULL;
    assert(petta_semantics_logical_list_cursor_next(
               &cursor, &extra) == PETTA_LOGICAL_LIST_END);

    Atom *flat = petta_semantics_materialize_closed_logical_list(
        arena, tail);
    assert(flat && flat->kind == ATOM_EXPR);
    assert(flat->expr.len == ITEM_COUNT);
    for (size_t index = 0u; index < ITEM_COUNT; index++)
        assert(flat->expr.elems[index] == items[index]);

    Atom *open_tail = atom_var_with_id(
        arena, "open-tail", fresh_var_id());
    Atom *partial = petta_semantics_open_cons_value(
        arena, items[0], open_tail);
    assert(open_tail && partial);
    petta_semantics_logical_list_cursor_init(&cursor, partial);
    Atom *head = NULL;
    assert(petta_semantics_logical_list_cursor_next(
               &cursor, &head) == PETTA_LOGICAL_LIST_ITEM);
    assert(head == items[0]);
    assert(petta_semantics_logical_list_cursor_next(
               &cursor, &extra) == PETTA_LOGICAL_LIST_INVALID);
    length = ITEM_COUNT;
    assert(!petta_semantics_logical_list_length(partial, &length));
    assert(length == 0u);
    assert(!petta_semantics_materialize_closed_logical_list(
        arena, partial));

    Arena carrier_arena;
    arena_init(&carrier_arena);
    arena_set_hashcons(&carrier_arena, NULL);
    ArenaMark carrier_origin = arena_mark(&carrier_arena);
    Atom *carrier_tail = atom_unit(&carrier_arena);
    Atom *carrier_head = atom_int(&carrier_arena, 1);
    Atom *first = petta_semantics_open_cons_value(
        &carrier_arena, carrier_head, carrier_tail);
    Atom *second = petta_semantics_open_cons_value(
        &carrier_arena, carrier_head, first);
    assert(first && second);
    assert(first->expr.elems[0] == second->expr.elems[0]);

    /* Reset invalidates the shared carrier tag along with every other arena
     * allocation.  Allocate unrelated atoms before rebuilding so a stale
     * cached pointer cannot accidentally retain the old tag contents. */
    arena_reset(&carrier_arena, carrier_origin);
    carrier_head = atom_int(&carrier_arena, 2);
    carrier_tail = atom_unit(&carrier_arena);
    Atom *after_reset = petta_semantics_open_cons_value(
        &carrier_arena, carrier_head, carrier_tail);
    assert(after_reset);
    assert(petta_semantics_is_open_cons_value(after_reset));
    assert(after_reset->expr.elems[1] == carrier_head);
    assert(after_reset->expr.elems[2] == carrier_tail);
    arena_free(&carrier_arena);
}

static void test_private_variant_summary(Arena *arena) {
    Atom *ordinary = atom_var_with_id(
        arena, "ordinary", fresh_var_id());
    Atom *private_slot = atom_var_with_id(
        arena, "$_slot", variant_shape_slot_id(7u));
    Atom *plain_items[] = {
        atom_symbol(arena, "plain"),
        ordinary,
    };
    Atom *private_items[] = {
        atom_symbol(arena, "nested"),
        private_slot,
    };
    Atom *plain = atom_expr(arena, plain_items, 2u);
    Atom *nested_private =
        atom_expr(arena, private_items, 2u);
    assert(ordinary && private_slot && plain && nested_private);
    assert(!atom_has_private_variant_vars(ordinary));
    assert(!atom_has_private_variant_vars(plain));
    assert(atom_has_private_variant_vars(private_slot));
    assert(atom_has_private_variant_vars(nested_private));

    Bindings clean;
    Bindings private_value;
    bindings_init(&clean);
    bindings_init(&private_value);
    assert(bindings_add_id(
        &clean, fresh_var_id(), SYMBOL_ID_NONE, plain));
    assert(bindings_add_id(
        &private_value, fresh_var_id(), SYMBOL_ID_NONE,
        nested_private));
    assert(!bindings_contains_private_variant_slots(&clean));
    assert(bindings_contains_private_variant_slots(&private_value));
    bindings_free(&clean);
    bindings_free(&private_value);
}

static void test_binding_prefix_factoring(Arena *arena) {
    Atom *x = atom_var_with_id(arena, "prefix-x", fresh_var_id());
    Atom *y = atom_var_with_id(arena, "prefix-y", fresh_var_id());
    Atom *z = atom_var_with_id(arena, "prefix-z", fresh_var_id());
    Atom *one = atom_symbol(arena, "prefix-one");
    Atom *two = atom_symbol(arena, "prefix-two");
    Atom *three = atom_symbol(arena, "prefix-three");
    assert(x && y && z && one && two && three);

    Bindings base;
    Bindings extended;
    bindings_init(&base);
    bindings_init(&extended);
    assert(bindings_add_var(&base, x, one));
    assert(bindings_add_var(&base, y, two));
    assert(bindings_clone(&extended, &base));
    assert(bindings_add_var(&extended, z, three));

    bool factored = false;
    uint64_t elided = 0u;
    assert(bindings_factor_prefix(
        &extended, &base, &factored, &elided));
    assert(factored);
    assert(elided == 2u);
    assert(extended.len == 1u);
    assert(!bindings_lookup_value_id(&extended, x->var_id).skeleton);
    assert(bindings_lookup_value_id(&extended, z->var_id).skeleton == three);
    bindings_free(&extended);

    /* A reordered environment is not certified as an inherited prefix.
     * The operation must leave it intact for the canonical merge path. */
    bindings_init(&extended);
    assert(bindings_add_var(&extended, y, two));
    assert(bindings_add_var(&extended, x, one));
    assert(bindings_add_var(&extended, z, three));
    factored = true;
    elided = UINT64_MAX;
    assert(bindings_factor_prefix(
        &extended, &base, &factored, &elided));
    assert(!factored);
    assert(elided == 0u);
    assert(extended.len == 3u);
    assert(bindings_lookup_value_id(&extended, x->var_id).skeleton == one);
    assert(bindings_lookup_value_id(&extended, z->var_id).skeleton == three);

    bindings_free(&extended);
    bindings_free(&base);
}

static void test_activation_epoch_suffix_application(Arena *arena) {
    CETTA_FRAME_IDENTITY_SCOPE(frame_identity_scope);
    Atom *outer = atom_var_with_id(
        arena, "outer-slot", fresh_var_id());
    Atom *outer_link = atom_var_with_id(
        arena, "outer-link", fresh_var_id());
    Atom *rule = atom_var_with_id(
        arena, "rule-slot", fresh_var_id());
    Atom *outer_value = atom_symbol(
        arena, "outer-value");
    assert(outer && outer_link && rule && outer_value);

    BindingsBuilder builder;
    assert(bindings_builder_init(&builder, NULL));
    assert(bindings_builder_add_var_fresh(&builder, outer_link, outer_value));
    assert(bindings_builder_add_var_fresh(&builder, outer, outer_link));
    uint32_t activation_first = builder.current.len;
    CettaFrameIdentity epoch = cetta_frame_identity_scope_fresh(&frame_identity_scope);
    Atom *rule_slot = atom_var_like(
        arena, rule, var_epoch_id(rule->var_id, epoch));
    assert(rule_slot);
    BindingsActivationView frame;
    bindings_activation_view_init(&frame);
    VarId ids[] = {rule->var_id};
    Atom *variables[] = {rule};
    assert(bindings_activation_view_prepare(&frame, &builder, ids, variables,
        1u, epoch, activation_first));
    assert(bindings_builder_add_var_fresh(&builder, rule_slot, outer));

    /* The activation view substitutes its own slot but deliberately leaves
     * an outer reference for the live machine trail. */
    Atom *local = bindings_apply_epoch_since(
        &builder.current, arena, rule, epoch, activation_first);
    assert(local && local->kind == ATOM_VAR);
    assert(var_id_eq(local->var_id, outer->var_id));

    /* The ordinary full-environment operation remains the materialization
     * boundary and therefore resolves the outer slot as well. */
    Atom *materialized = bindings_apply_epoch(
        &builder.current, arena, rule, epoch);
    assert(materialized == outer_value);
    Atom *sequential = bindings_apply(
        &builder.current, arena, local);
    assert(sequential == materialized);
    Atom *fused = bindings_apply_epoch_then_all(
        &builder.current, arena, rule, epoch, activation_first);
    assert(fused == sequential);

    /* An unbound activation slot remains fresh rather than aliasing either the
     * source variable or an outer variable with the same spelling. */
    Atom *unbound = atom_var_with_id(
        arena, "rule-unbound", fresh_var_id());
    Atom *fresh_unbound = bindings_apply_epoch(
        &builder.current, arena, unbound, epoch);
    assert(fresh_unbound && fresh_unbound->kind == ATOM_VAR);
    assert(var_id_eq(fresh_unbound->var_id, var_epoch_id(unbound->var_id, epoch)));
    assert(!var_id_eq(fresh_unbound->var_id, unbound->var_id));

    Atom *pair = atom_symbol(arena, "activation-pair");
    Atom *source_children[] = {pair, rule, unbound};
    Atom *source = atom_expr(arena, source_children, 3u);
    Atom *local_pair = bindings_apply_epoch_since(
        &builder.current, arena, source, epoch, activation_first);
    Atom *sequential_pair = bindings_apply(
        &builder.current, arena, local_pair);
    Atom *fused_pair = bindings_apply_epoch_then_all(
        &builder.current, arena, source, epoch, activation_first);
    assert(source && local_pair && sequential_pair && fused_pair);
    assert(atom_eq(fused_pair, sequential_pair));
    assert(fused_pair->kind == ATOM_EXPR &&
           fused_pair->expr.len == 3u);
    assert(fused_pair->expr.elems[1] == outer_value);
    assert(fused_pair->expr.elems[2]->kind == ATOM_VAR);
    assert(var_id_eq(fused_pair->expr.elems[2]->var_id, var_epoch_id(unbound->var_id, epoch)));

    /* A malformed suffix boundary must fail closed. */
    assert(!bindings_apply_epoch_since(
        &builder.current, arena, rule, epoch, builder.current.len + 1u));
    bindings_activation_view_free(&frame);
    bindings_builder_free(&builder);
}

static void add_equation(Space *space, Arena *arena, const char *source) {
    Atom *equation = parse_one(arena, source);
    assert(equation);
    space_add(space, equation);
}

typedef struct {
    size_t calls;
} CapacitySpecializerProbe;

static PettaSpecializeResult decline_specialization_for_capacity(
    void *context, Space *space, Arena *arena,
    Atom *call, Atom **prepared_call) {
    (void)space;
    (void)call;
    CapacitySpecializerProbe *probe = context;
    assert(probe && arena && prepared_call);
    probe->calls++;
    /* A declining accelerator has no authority to substitute even a
     * well-formed non-NULL result.  The machine must retain the source call. */
    *prepared_call = atom_symbol(
        arena, "capacity-specializer-poison");
    assert(*prepared_call);
    return PETTA_SPECIALIZE_CAPACITY;
}

static void test_root_context_identity_import(
        Space *space, Arena *persistent, Arena *answers) {
    CETTA_FRAME_IDENTITY_SCOPE(identities);
    CettaFrameIdentity identity = cetta_frame_identity_scope_fresh(&identities);
    add_equation(space, persistent, "(= (root-context-identity $value) $value)");
    Atom *foreign = atom_var_with_id(answers, "owned-root", var_epoch_id(var_id_from_base(1u), identity));
    Atom *authored = atom_var(answers, "authored-root");
    Atom *pair = atom_expr3(answers, atom_symbol(answers, "ImportedPair"), foreign, authored);
    Atom *query = atom_expr2(answers, atom_symbol(answers, "root-context-identity"), pair);
    Bindings base;
    bindings_init(&base);
    VarId slot = var_id_from_base(1u);
    assert(bindings_register_complete_contextual_frame(&base, &slot, 1u, identity));
    assert(bindings_add_var(&base, foreign, atom_int(answers, 71)));
    assert(bindings_add_var(&base, authored, atom_int(answers, 83)));
    PettaMachine machine;
    assert(petta_machine_init(&machine, space, answers, query, &base, NULL));
    Atom *answer = NULL;
    Bindings environment;
    assert(petta_machine_next(&machine, &answer, &environment) == PETTA_MACHINE_STEP_ANSWER);
    assert(atom_eq(answer, parse_one(answers, "(ImportedPair 71 83)")));
    assert(atom_eq(bindings_apply(&environment, answers, foreign), atom_int(answers, 71)));
    assert(atom_eq(bindings_apply(&environment, answers, authored), atom_int(answers, 83)));
    bindings_free(&environment);
    assert(petta_machine_next(&machine, &answer, &environment) == PETTA_MACHINE_STEP_EXHAUSTED);
    bindings_free(&environment);
    petta_machine_destroy(&machine);
    assert(atom_eq(bindings_apply(&base, answers, foreign), atom_int(answers, 71)));
    bindings_free(&base);
    puts("PASS: root query import preserves owned identities and authored aliases independently");
}

static void test_specializer_capacity_fallback(
    Space *space, Arena *persistent, Arena *answers) {
    add_equation(
        space, persistent,
        "(= (capacity-specializer-fallback $value) $value)");
    Atom *query = parse_one(
        answers,
        "(capacity-specializer-fallback capacity-source-value)");
    Atom *expected = atom_symbol(
        answers, "capacity-source-value");
    assert(query && expected);

    CapacitySpecializerProbe probe = {0};
    PettaMachineHost host = {
        .context = &probe,
        .prepare_call = decline_specialization_for_capacity,
    };
    PettaMachine machine;
    assert(petta_machine_init(
        &machine, space, answers, query, NULL, &host));
    Atom *answer = NULL;
    Bindings environment;
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_ANSWER);
    assert(atom_alpha_eq(answer, expected));
    bindings_free(&environment);
    assert(probe.calls == 1u);
    PettaMachineStats stats;
    assert(petta_machine_stats(&machine, &stats));
    assert(stats.specializer_prepare_calls == 1u);
    assert(stats.specializer_prepare_capacity_declines == 1u);
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_EXHAUSTED);
    bindings_free(&environment);
    petta_machine_destroy(&machine);
}

static void test_deep_callable_detection(
    Space *space, Arena *persistent, Arena *answers) {
    enum { DEEP_FINITE_DEPTH = 4096 };
    Atom *box = atom_symbol(persistent, "deep-callable-box");
    Atom *empty_head = atom_symbol(persistent, "empty");
    Atom *empty_items[] = {empty_head};
    Atom *empty_call = atom_expr(persistent, empty_items, 1u);
    Atom *body = test_nest_unary(
        persistent, box, empty_call, DEEP_FINITE_DEPTH);
    Atom *relation_head = atom_symbol(
        persistent, "deep-callable-regression");
    Atom *lhs_items[] = {relation_head};
    Atom *lhs = atom_expr(persistent, lhs_items, 1u);
    Atom *equation = atom_expr3(
        persistent,
        atom_symbol_id(persistent, g_builtin_syms.equals),
        lhs, body);
    assert(box && empty_head && empty_call && body &&
           relation_head && lhs && equation);
    space_add(space, equation);

    Atom *query_head = atom_symbol(
        answers, "deep-callable-regression");
    Atom *query_items[] = {query_head};
    Atom *query = atom_expr(answers, query_items, 1u);
    assert(query_head && query);
    PettaMachine machine;
    assert(petta_machine_init(
        &machine, space, answers, query, NULL, NULL));
    Atom *answer = NULL;
    Bindings environment;
    PettaMachineStep step = petta_machine_next(
        &machine, &answer, &environment);
    assert(step == PETTA_MACHINE_STEP_EXHAUSTED);
    bindings_free(&environment);
    petta_machine_destroy(&machine);
}

static void test_deep_functional_match_pattern(
    Space *space, Arena *persistent, Arena *answers) {
    enum { DEEP_FINITE_DEPTH = 4096 };
    add_equation(
        space, persistent,
        "(: &self (SpaceOf Atom))");
    add_equation(
        space, persistent,
        "(: deep-pattern-id (-[det]-> Atom Atom))");
    add_equation(
        space, persistent,
        "(= (deep-pattern-id $value) $value)");

    Atom *stored_box = atom_symbol(
        persistent, "deep-functional-pattern-box");
    Atom *stored_leaf = atom_symbol(
        persistent, "deep-functional-pattern-leaf");
    Atom *stored = test_nest_unary(
        persistent, stored_box, stored_leaf,
        DEEP_FINITE_DEPTH);
    assert(stored_box && stored_leaf && stored);
    space_add(space, stored);

    Atom *box = atom_symbol(
        answers, "deep-functional-pattern-box");
    Atom *leaf = atom_symbol(
        answers, "deep-functional-pattern-leaf");
    Atom *det_head = atom_symbol(
        answers, "deep-pattern-id");
    Atom *det_call = atom_expr2(answers, det_head, leaf);
    Atom *pattern = test_nest_unary(
        answers, box, det_call, DEEP_FINITE_DEPTH);
    Atom *match_head = atom_symbol_id(
        answers, g_builtin_syms.match);
    Atom *self = atom_symbol(answers, "&self");
    Atom *truth = atom_symbol(answers, "true");
    Atom *match_items[] = {
        match_head, self, pattern, truth,
    };
    Atom *query = atom_expr(answers, match_items, 4u);
    assert(box && leaf && det_head && det_call && pattern);
    assert(match_head && self && truth && query);

    PettaMachine machine;
    assert(petta_machine_init(
        &machine, space, answers, query, NULL, NULL));
    Atom *answer = NULL;
    Bindings environment;
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_ANSWER);
    assert(atom_alpha_eq(answer, truth));
    bindings_free(&environment);
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_EXHAUSTED);
    bindings_free(&environment);
    petta_machine_destroy(&machine);
}

static void format_nary_application(
    char *buffer, size_t capacity, const char *head,
    const char *argument_prefix, size_t argument_count) {
    assert(buffer && capacity > 0u && head && argument_prefix);
    size_t used = 0u;
    int written = snprintf(buffer, capacity, "(%s", head);
    assert(written >= 0 && (size_t)written < capacity);
    used = (size_t)written;
    for (size_t index = 0u; index < argument_count; index++) {
        written = snprintf(
            buffer + used, capacity - used,
            " %s%zu", argument_prefix, index);
        assert(written >= 0 && (size_t)written < capacity - used);
        used += (size_t)written;
    }
    written = snprintf(buffer + used, capacity - used, ")");
    assert(written == 1);
}

static void expect_value_type(
    Space *space, Arena *arena, const char *value_source,
    const char *type_source, PettaTypecheckVerdict verdict) {
    Atom *value = parse_one(arena, value_source);
    Atom *required = parse_one(arena, type_source);
    PettaTypecheckResult result;
    assert(value && required);
    assert(petta_typecheck_value(
        space, arena, value, required, NULL, &result));
    assert(result.fault == PETTA_TYPECHECK_FAULT_NONE);
    if (result.verdict != verdict) {
        fprintf(stderr,
                "value-type mismatch in test: %s : %s expected=%s actual=%s reason=%s\n",
                value_source, type_source,
                petta_typecheck_verdict_name(verdict),
                petta_typecheck_verdict_name(result.verdict),
                petta_typecheck_reason_name(result.reason));
    }
    assert(result.verdict == verdict);
}

static void expect_type_compatibility(
    Space *space, Arena *arena, const char *actual_source,
    const char *required_source, PettaTypecheckVerdict verdict) {
    Atom *actual = parse_one(arena, actual_source);
    Atom *required = parse_one(arena, required_source);
    PettaTypecheckResult result;
    assert(actual && required);
    assert(petta_typecheck_types(
        space, arena, actual, required, &result));
    assert(result.fault == PETTA_TYPECHECK_FAULT_NONE);
    if (result.verdict != verdict) {
        fprintf(stderr,
                "type-compat mismatch in test: %s <= %s expected=%s actual=%s reason=%s\n",
                actual_source, required_source,
                petta_typecheck_verdict_name(verdict),
                petta_typecheck_verdict_name(result.verdict),
                petta_typecheck_reason_name(result.reason));
    }
    assert(result.verdict == verdict);
}

static PettaTypecheckCallable test_typecheck_callable(
    void *context, Atom *value, CettaExprLen arity) {
    (void)value;
    bool callable = context && *(const bool *)context;
    return callable && arity == 1u
        ? PETTA_TYPECHECK_CALLABLE_YES
        : PETTA_TYPECHECK_CALLABLE_NO;
}

static void test_native_residual_typecheck(
    Space *space, Arena *persistent, Arena *scratch) {
    add_equation(space, persistent, "(: ScoreAlias (Alias Number))");
    add_equation(space, persistent,
               "(: NominalA (Newtype %Undefined%))");
    add_equation(space, persistent,
               "(: NominalB (Newtype %Undefined%))");
    add_equation(space, persistent,
               "(: ScoreBrand (Newtype Number))");
    add_equation(space, persistent,
               "(: NominalCycle (Newtype NominalCycle))");
    add_equation(space, persistent, "(: AliasCycleA (Alias AliasCycleB))");
    add_equation(space, persistent, "(: AliasCycleB (Alias AliasCycleA))");
    add_equation(space, persistent, "(: mixed-value (| Number String))");
    add_equation(space, persistent, "(: numeric-value (| Number Number))");
    add_equation(space, persistent,
               "(: callable-value (-> Number Number))");
    add_equation(space, persistent,
               "(: det-callable-value (-[det]-> Number Number))");

    expect_value_type(space, scratch, "1", "Number",
                      PETTA_TYPECHECK_ESTABLISHED);
    expect_value_type(space, scratch, "1", "String",
                      PETTA_TYPECHECK_REFUTED);
    expect_value_type(space, scratch, "$open", "Number",
                      PETTA_TYPECHECK_UNDETERMINED);
    expect_value_type(space, scratch, "(1 2 3)", "(List Number)",
                      PETTA_TYPECHECK_ESTABLISHED);
    expect_value_type(space, scratch, "(1 \"bad\" 3)", "(List Number)",
                      PETTA_TYPECHECK_REFUTED);
    expect_value_type(space, scratch, "(Pair 1 \"ok\")",
                      "(Pair Number String)",
                      PETTA_TYPECHECK_ESTABLISHED);
    expect_value_type(space, scratch, "(Pair 1 False)",
                      "(Pair Number String)",
                      PETTA_TYPECHECK_REFUTED);
    expect_value_type(space, scratch, "(2 \"first\")",
                      "(Number String)",
                      PETTA_TYPECHECK_ESTABLISHED);
    expect_value_type(space, scratch, "((8 9) \"nested\")",
                      "((Number Number) String)",
                      PETTA_TYPECHECK_ESTABLISHED);
    expect_value_type(space, scratch, "1", "(| String Number)",
                      PETTA_TYPECHECK_ESTABLISHED);
    expect_value_type(space, scratch, "1", "(| String Bool)",
                      PETTA_TYPECHECK_REFUTED);
    expect_value_type(space, scratch, "mixed-value", "Number",
                      PETTA_TYPECHECK_REFUTED);
    expect_value_type(space, scratch, "numeric-value", "Number",
                      PETTA_TYPECHECK_ESTABLISHED);
    expect_value_type(space, scratch, "1", "ScoreAlias",
                      PETTA_TYPECHECK_ESTABLISHED);
    expect_value_type(space, scratch, "\"bad\"", "ScoreAlias",
                      PETTA_TYPECHECK_REFUTED);
    expect_value_type(space, scratch, "1", "ScoreBrand",
                      PETTA_TYPECHECK_ESTABLISHED);
    expect_value_type(space, scratch, "\"bad\"", "ScoreBrand",
                      PETTA_TYPECHECK_REFUTED);
    expect_value_type(space, scratch, "1", "NominalCycle",
                      PETTA_TYPECHECK_UNDETERMINED);

    bool callable = true;
    PettaTypecheckHooks callable_hooks = {
        .context = &callable,
        .callable = test_typecheck_callable,
    };
    PettaTypecheckResult arrow_result;
    assert(petta_typecheck_value(
        space, scratch, parse_one(scratch, "callable-value"),
        parse_one(scratch, "(-> Number Number)"),
        &callable_hooks, &arrow_result));
    assert(arrow_result.verdict == PETTA_TYPECHECK_ESTABLISHED);
    assert(petta_typecheck_value(
        space, scratch, parse_one(scratch, "det-callable-value"),
        parse_one(scratch, "(-> Number Number)"),
        &callable_hooks, &arrow_result));
    assert(arrow_result.verdict == PETTA_TYPECHECK_ESTABLISHED);
    callable = false;
    assert(petta_typecheck_value(
        space, scratch, parse_one(scratch, "callable-value"),
        parse_one(scratch, "(-> Number Number)"),
        &callable_hooks, &arrow_result));
    assert(arrow_result.verdict == PETTA_TYPECHECK_REFUTED);
    assert(arrow_result.reason == PETTA_TYPECHECK_REASON_NONCALLABLE);

    Atom *indexed_value = parse_one(scratch, "1");
    Atom *indexed_type = parse_one(scratch, "ScoreAlias");
    PettaTypecheckResult indexed_result;
    assert(petta_typecheck_value(
        space, scratch, indexed_value, indexed_type,
        NULL, &indexed_result));
    assert(indexed_result.verdict == PETTA_TYPECHECK_ESTABLISHED);
    assert(indexed_result.declaration_lookup_cost.indexed_lookups > 0u);
    assert(indexed_result.declaration_lookup_cost.full_space_rows_examined ==
           0u);
    assert(indexed_result.declaration_lookup_cost.indexed_rows_examined <
           space_length64(space));

    expect_type_compatibility(space, scratch, "NominalA", "NominalA",
                              PETTA_TYPECHECK_ESTABLISHED);
    expect_type_compatibility(space, scratch, "NominalA", "NominalB",
                              PETTA_TYPECHECK_REFUTED);
    expect_type_compatibility(space, scratch, "%Undefined%", "NominalA",
                              PETTA_TYPECHECK_REFUTED);
    expect_type_compatibility(space, scratch, "NominalA", "%Undefined%",
                              PETTA_TYPECHECK_ESTABLISHED);
    expect_type_compatibility(space, scratch, "NominalA", "Number",
                              PETTA_TYPECHECK_REFUTED);
    expect_type_compatibility(space, scratch, "ScoreBrand", "Number",
                              PETTA_TYPECHECK_ESTABLISHED);
    expect_type_compatibility(space, scratch, "ScoreBrand", "String",
                              PETTA_TYPECHECK_REFUTED);
    expect_type_compatibility(space, scratch, "Number", "ScoreBrand",
                              PETTA_TYPECHECK_REFUTED);
    expect_type_compatibility(
        space, scratch, "ScoreBrand", "(| String ScoreBrand)",
        PETTA_TYPECHECK_ESTABLISHED);
    expect_type_compatibility(space, scratch, "AliasCycleA", "Number",
                              PETTA_TYPECHECK_UNDETERMINED);
    expect_type_compatibility(
        space, scratch,
        "(-[det]-> Number Number)",
        "(-[semidet]-> Number Number)",
        PETTA_TYPECHECK_ESTABLISHED);
    expect_type_compatibility(
        space, scratch,
        "(-[semidet]-> Number Number)",
        "(-[det]-> Number Number)",
        PETTA_TYPECHECK_REFUTED);
    expect_type_compatibility(
        space, scratch,
        "(-[nondet]-> Number Number)",
        "(-> Number Number)",
        PETTA_TYPECHECK_ESTABLISHED);
    expect_type_compatibility(
        space, scratch,
        "(-[det]-> Number Number)",
        "(-[nondet]-> Number Number)",
        PETTA_TYPECHECK_ESTABLISHED);
    expect_type_compatibility(
        space, scratch,
        "(-[det]-> Number Number)",
        "(-[$effect]-> Number Number)",
        PETTA_TYPECHECK_ESTABLISHED);
    expect_type_compatibility(
        space, scratch,
        "(-[det]-> Number String)",
        "(-[det]-> Number Number)",
        PETTA_TYPECHECK_REFUTED);

    PettaTypecheckResult malformed;
    assert(!petta_typecheck_value(
        space, scratch, parse_one(scratch, "1"),
        parse_one(scratch, "()"), NULL, &malformed));
    assert(malformed.fault == PETTA_TYPECHECK_FAULT_MALFORMED_TYPE);
    assert(malformed.verdict == PETTA_TYPECHECK_UNDETERMINED);
}

static Atom *add_indexed_program_equation(
    PettaProgram *program, Space *space,
    Arena *arena, const char *source) {
    Atom *equation = parse_one(arena, source);
    assert(equation);
    CettaCount before = space_length64(space);
    space_add(space, equation);
    assert(space_length64(space) == before + 1u);
    Atom *stored = space_get_at64(space, before);
    assert(stored);
    assert(petta_program_note_add(
        program, space, stored, NULL));
    return stored;
}

static void test_program_metadata_projection(Arena *arena, TermUniverse *universe) {
    assert(!petta_program_atom_affects_metadata(
        parse_one(arena, "(num (M Z))")));
    assert(petta_program_atom_affects_metadata(
        parse_one(arena, "(= (step $x) (next $x))")));
    assert(petta_program_atom_affects_metadata(
        parse_one(arena, "(: step (-> Atom Atom))")));

    /* Equation and declaration spellings alone are insufficient: these
     * malformed/data forms do not enter either program-owned catalog. */
    assert(!petta_program_atom_affects_metadata(
        parse_one(arena, "(= step value)")));
    assert(!petta_program_atom_affects_metadata(
        parse_one(arena, "(: (step value) Atom)")));
    assert(!petta_program_atom_affects_metadata(
        parse_one(arena, "(: step)")));

    /* The compact-row filter must retain graded heads before a block's
     * caller plans are compiled. Malformed grades do not declare a head. */
    const struct { const char *source; bool metadata; } rows[] = {
        {"(=w (step $x) (next $x) 1)", true},
        {"(=w (step $x) (next $x) 1 (admit good))", true},
        {"(= (step $x) (next $x) (where 1))", true},
        {"(= (step $x) (next $x) (where 1 (admit good)))", true},
        {"(sample a b c)", false},
        {"(sample a b c d)", false},
        {"(=w (step $x) (next $x) 1 (admit bad extra))", false},
        {"(= (step $x) (next $x) (where 1 (admit bad extra)))", false},
    };
    for (size_t index = 0u; index < sizeof(rows) / sizeof(rows[0]); index++) {
        AtomId id = term_universe_store_atom_id(universe, arena,
                                                parse_one(arena, rows[index].source));
        assert(id != CETTA_ATOM_ID_NONE);
        assert(petta_program_form_id_may_affect_metadata(universe, id) ==
               rows[index].metadata);
    }
}

static void test_program_callability_head_kinds(Arena *arena) {
    Atom *probe = parse_one(arena, "(unrelated-call payload)");
    assert(probe);

    Space space;
    space_init(&space);
    PettaProgram *structured_program = petta_program_new();
    assert(structured_program);
    Atom *structured_equation = parse_one(
        arena,
        "(= ((higher-order-relation $program) $input) "
        "    (structured-result $program $input))");
    assert(structured_equation);
    assert(petta_program_predeclare_equation(
        structured_program, &space, structured_equation));
    const PettaPlanNode *structured_probe_plan =
        petta_program_plan_current(structured_program, probe);
    assert(structured_probe_plan);
    assert(structured_probe_plan->role == PETTA_PLAN_DATA);
    assert(!structured_probe_plan->relation_head_admitted);
    petta_program_free(structured_program);

    PettaProgram *variable_program = petta_program_new();
    assert(variable_program);
    Atom *variable_equation = parse_one(
        arena,
        "(= ($relation payload) (variable-result $relation))");
    assert(variable_equation);
    assert(petta_program_predeclare_equation(
        variable_program, &space, variable_equation));
    const PettaPlanNode *variable_probe_plan =
        petta_program_plan_current(variable_program, probe);
    assert(variable_probe_plan);
    assert(variable_probe_plan->role == PETTA_PLAN_STATIC_CALL);
    assert(variable_probe_plan->relation_head_admitted);
    petta_program_free(variable_program);
    space_free(&space);

    puts("PASS: callability distinguishes variable and structured heads");
}

static Atom *add_compiled_program_equation(
    PettaProgram *program, Space *space,
    Arena *arena, const char *source) {
    Atom *equation = parse_one(arena, source);
    assert(equation);
    const PettaPlanNode *plan =
        petta_program_plan_dynamic_add(program, equation);
    assert(plan);
    CettaCount before = space_length64(space);
    space_add(space, equation);
    assert(space_length64(space) == before + 1u);
    Atom *stored = space_get_at64(space, before);
    assert(stored);
    assert(petta_program_note_add(
        program, space, stored, plan));
    return stored;
}

/* Sharing and arena ownership are observable here through native pointers;
 * printing the represented tree would itself require exponential output. */
static void inspect_open_cursor_storage(CettaOpenEquationCursor *cursor,
        const CettaOpenEquationProgram *program) {
    CettaOpenEquationStats before,after;
    cetta_open_equation_cursor_stats(cursor,&before);
    CettaStorageCensus census={0};
    cetta_open_equation_cursor_storage_census(cursor,&census);cetta_storage_finish(&census);
    assert(!census.incomplete && !census.invalidated && !census.overflow && census.retained>0u);
    bool cursor_found=false,program_found=false;
    for(size_t i=0u;i<census.capacity;i++) if(census.slots[i].domain==CETTA_STORAGE_BLOCK) {
        cursor_found|=census.slots[i].identity==cursor;
        program_found|=census.slots[i].identity==program;
    }
    assert(cursor_found && program_found);
    size_t retained=census.retained,objects=census.length;
    cetta_open_equation_cursor_storage_census(cursor,&census);
    cetta_open_equation_program_storage_census(program,&census);cetta_storage_finish(&census);
    cetta_open_equation_cursor_stats(cursor,&after);
    assert(!census.incomplete && census.retained==retained && census.length==objects &&
        census.repeated>0u && !memcmp(&before,&after,sizeof(before)));
    cetta_storage_census_free(&census);
}

static void test_compiled_graph_transport(TermUniverse *universe, Arena *arena) {
    PettaProgram *program = petta_program_new();
    assert(program);
    Space space;
    space_init_with_universe(&space, universe);
    add_compiled_program_equation(program, &space, arena,
                                  "(= (transport-value $x) $x)");
    const char *reason = NULL;
    CettaOpenEquationProgram *compiled = cetta_open_equation_program_compile(
        program, &space, symbol_intern_cstr(g_symbols, "transport-value"),
        1u, NULL, &reason);
    if (!compiled) fprintf(stderr, "transport compile: %s\n", reason);
    assert(compiled);
    Arena answers;
    arena_init(&answers);
    Atom *variable = atom_var_with_id(arena, "graph-leaf", fresh_var_id());
    /* Moving shared storage can rename its cells. Any retained support
     * summary must describe the new children, never their old identities. */
    Atom *renamed = atom_var_with_id(arena, "graph-renamed", fresh_var_id());
    Atom *old_children[] = {variable, variable};
    Atom *new_children[] = {renamed, renamed};
    Atom *old_view = atom_expr(arena, old_children, 2u);
    Atom *moved_view = atom_expr_view_rehome(arena, old_view, new_children);
    assert(moved_view);
    VarId moved_support = atom_single_variable_id(moved_view);
    assert(var_id_is_none(moved_support) || var_id_eq(moved_support, renamed->var_id));
    assert(atom_eq(moved_view, atom_expr(arena, new_children, 2u)));
    assert(!atom_eq(moved_view, old_view));
    Atom *query_vars[] = {variable};
    Atom *input = variable;
    for (unsigned depth = 0u; depth < 32u; depth++) {
        Atom *children[] = {input, input};
        input = atom_expr(arena, children, 2u);
        assert(input);
    }
    assert(cetta_open_equation_term_supported(input));
    Atom *args[] = {input};
    CettaOpenEquationCursor *cursor = cetta_open_equation_cursor_open(
        compiled, &answers, args, 1u, NULL, query_vars, 1u, NULL);
    assert(cursor);
    inspect_open_cursor_storage(cursor,compiled);
    Atom *result = NULL;
    Atom **values = NULL;
    assert(test_open_cursor_value_next(cursor, query_vars, &result, &values)
           == CETTA_OPEN_EQUATION_ANSWER);
    assert(result && values && values[0] == variable);
    inspect_open_cursor_storage(cursor,compiled);
    cetta_open_equation_cursor_close(cursor);
    Atom *node = result;
    for (unsigned depth = 0u; depth < 32u; depth++) {
        assert(node->kind == ATOM_EXPR && node->expr.len == 2u);
        assert(node->expr.elems[0] == node->expr.elems[1]);
        node = node->expr.elems[0];
    }
    assert(node == variable);

    /* Unifying a graph with its own leaf must still reject the cycle;
     * a visited set from an earlier, different check cannot hide it. */
    cursor = cetta_open_equation_cursor_open(
        compiled, &answers, args, 1u, variable, query_vars, 1u, NULL);
    assert(cursor);
    assert(test_open_cursor_value_next(cursor, query_vars, &result, &values)
           == CETTA_OPEN_EQUATION_EXHAUSTED);
    cetta_open_equation_cursor_close(cursor);
    cursor = cetta_open_equation_cursor_open(
        compiled, &answers, args, 1u, NULL, query_vars, 1u, NULL);
    assert(cursor);
    assert(test_open_cursor_value_next(cursor, query_vars, &result, &values)
           == CETTA_OPEN_EQUATION_ANSWER);
    cetta_open_equation_cursor_close(cursor);

    /* Collection duplicates occurrences, but gives each answer its own
     * fresh variable. Reusing a cache across answers would conflate them. */
    add_compiled_program_equation(program, &space, arena,
        "(= (collect-transport $x) (collapse (superpose ($x $x))))");
    CettaOpenEquationProgram *collector = cetta_open_equation_program_compile(
        program, &space, symbol_intern_cstr(g_symbols, "collect-transport"),
        1u, NULL, &reason);
    if (!collector) fprintf(stderr, "collector compile: %s\n", reason);
    assert(collector);
    cursor = cetta_open_equation_cursor_open(
        collector, &answers, args, 1u, NULL, query_vars, 1u, NULL);
    assert(cursor);
    assert(test_open_cursor_value_next(cursor, query_vars, &result, &values)
           == CETTA_OPEN_EQUATION_ANSWER);
    assert(result->kind == ATOM_EXPR && result->expr.len == 2u);
    cetta_open_equation_cursor_close(cursor);
    Atom *leaves[2] = {NULL, NULL};
    for (unsigned item = 0u; item < 2u; item++) {
        node = result->expr.elems[item];
        for (unsigned depth = 0u; depth < 32u; depth++) {
            assert(node->kind == ATOM_EXPR && node->expr.len == 2u);
            assert(node->expr.elems[0] == node->expr.elems[1]);
            node = node->expr.elems[0];
        }
        assert(node->kind == ATOM_VAR);
        assert(!var_id_eq(node->var_id, variable->var_id));
        leaves[item] = node;
    }
    assert(!var_id_eq(leaves[0]->var_id, leaves[1]->var_id));
    cetta_open_equation_program_release(collector);

    /* Deep open cells must enter without a recursive depth cutoff. */
    input = variable;
    for (unsigned depth = 0u; depth < 5000u; depth++) {
        input = petta_semantics_open_cons_value(
            arena, atom_int(arena, (int64_t)depth), input);
        assert(input);
    }
    assert(cetta_open_equation_term_supported(input));
    assert(!cetta_open_equation_term_supported(input->expr.elems[0]));
    args[0] = input;
    cursor = cetta_open_equation_cursor_open(
        compiled, &answers, args, 1u, NULL, query_vars, 1u, NULL);
    assert(cursor);
    assert(test_open_cursor_value_next(cursor, query_vars, &result, &values)
           == CETTA_OPEN_EQUATION_ANSWER);
    cetta_open_equation_cursor_close(cursor);
    node = result;
    for (unsigned depth = 5000u; depth > 0u; depth--) {
        assert(petta_semantics_is_open_cons_value(node));
        assert(node->expr.elems[1]->kind == ATOM_GROUNDED);
        assert(node->expr.elems[1]->ground.ival == (int64_t)(depth - 1u));
        node = node->expr.elems[2];
    }
    assert(node == variable);

    /* A complete typed list is a value, but its tag alone and an open
     * rest pattern are not admitted as equation-engine values. Transport
     * preserves the list kind and the shared open graph in both fields. */
    Atom *list_elements[] = {input, input};
    Atom *typed_list = atom_list(arena, list_elements, 2u);
    assert(typed_list && cetta_open_equation_term_supported(typed_list));
    assert(!cetta_open_equation_term_supported(typed_list->expr.elems[0]));
    Atom *tag_elements[] = {typed_list->expr.elems[0]};
    assert(!cetta_open_equation_term_supported(
        atom_list(arena, tag_elements, 1u)));
    assert(!cetta_open_equation_term_supported(
        atom_list_with_rest(arena, list_elements, 1u, variable)));
    args[0] = typed_list;
    cursor = cetta_open_equation_cursor_open(
        compiled, &answers, args, 1u, NULL, query_vars, 1u, NULL);
    assert(cursor);
    assert(test_open_cursor_value_next(cursor, query_vars, &result, &values)
           == CETTA_OPEN_EQUATION_ANSWER);
    assert(values && values[0] == variable);
    cetta_open_equation_cursor_close(cursor);
    assert(atom_is_list(result) && result->expr.len == 3u);
    assert(result->expr.elems[1] == result->expr.elems[2]);
    node = result->expr.elems[1];
    for (unsigned depth = 5000u; depth > 0u; depth--) {
        assert(petta_semantics_is_open_cons_value(node));
        node = node->expr.elems[2];
    }
    assert(node == variable);
    cetta_open_equation_program_release(compiled);
    petta_program_free(program);
    arena_free(&answers);
    space_free(&space);
    puts("PASS: compiled graph transport preserves sharing, open cells and answer lifetime");
}

static void test_compiled_return_provenance(
        TermUniverse *universe, Arena *arena) {
    PettaProgram *program = petta_program_new();
    assert(program);
    Space space;
    space_init_with_universe(&space, universe);
    const char *equations[] = {
        "(= (completed $x) (min $x $x))",
        "(= (completed $x) (empty))",
        "(= (completed $x) (Error payload Data))",
    };
    for (size_t index = 0u; index < 3u; index++)
        add_compiled_program_equation(program, &space, arena, equations[index]);
    CettaOpenEquationHost host = {.entry_body_is_data = true};
    CettaOpenEquationProgram *compiled = cetta_open_equation_program_compile(
        program, &space, symbol_intern_cstr(g_symbols, "completed"), 1u,
        &host, NULL);
    assert(compiled);
    Arena answers;
    arena_init(&answers);
    Atom *variable = parse_one(arena, "$open");
    Atom *arguments[] = {variable};
    Atom *query_vars[] = {variable};
    CettaOpenEquationCursor *cursor = cetta_open_equation_cursor_open(
        compiled, &answers, arguments, 1u, NULL, query_vars, 1u, NULL);
    assert(cursor);
    Atom *retained[3];
    for (size_t index = 0u; index < 3u; index++) {
        CettaCallOutcome returned = cetta_call_failure();
        Atom **values = NULL;
        assert(cetta_open_equation_cursor_next(cursor, query_vars,
            &returned, &values) == CETTA_OPEN_EQUATION_ANSWER);
        assert(returned.kind == CETTA_CALL_VALUE &&
               returned.result_form == CETTA_CALL_RESULT_COMPLETED_VALUE &&
               cetta_call_outcome_shape_valid(returned));
        retained[index] = returned.term;
        if (index == 0u) {
            assert(retained[index]->expr.len == 3u);
            assert(retained[index]->expr.elems[1] == values[0]);
            assert(retained[index]->expr.elems[2] == values[0]);
        }
        cetta_open_equation_cursor_suspend(cursor);
    }
    CettaCallOutcome end = cetta_call_failure();
    assert(cetta_open_equation_cursor_next(cursor, query_vars,
        &end, NULL) == CETTA_OPEN_EQUATION_EXHAUSTED);
    cetta_open_equation_cursor_close(cursor);
    assert(atom_alpha_eq(retained[0], parse_one(&answers, "(min $x $x)")));
    assert(atom_eq(retained[1], parse_one(&answers, "(empty)")));
    assert(atom_eq(retained[2], parse_one(&answers, "(Error payload Data)")));
    cetta_open_equation_program_release(compiled);
    petta_program_free(program);
    arena_free(&answers);
    space_free(&space);
    puts("PASS: compiled answers retain completion, aliases and ownership across resumption");
}

static void test_compiled_stable_host_answer(
        TermUniverse *universe, Arena *arena) {
    PettaProgram *program = petta_program_new();
    assert(program);
    Space space;
    space_init_with_universe(&space, universe);
    add_compiled_program_equation(
        program, &space, arena,
        "(= (stable-host-answer) (eval checkpoint))");
    CettaOpenEquationProgram *compiled = cetta_open_equation_program_compile(
        program, &space,
        symbol_intern_cstr(g_symbols, "stable-host-answer"),
        0u, NULL, NULL);
    assert(compiled);
    Arena answers, stable;
    arena_init(&answers);
    arena_set_hashcons(&answers, NULL);
    arena_init(&stable);
    arena_set_hashcons(&stable, NULL);
    CettaOpenEquationRuntime runtime = {.stable = &stable};
    for (unsigned borrowed = 0u; borrowed < 2u; borrowed++) {
        CettaOpenEquationCursor *cursor = cetta_open_equation_cursor_open(
            compiled, &answers, NULL, 0u, NULL, NULL, 0u, &runtime);
        assert(cursor);
        Atom *value = NULL;
        assert(test_open_cursor_value_next(cursor, NULL, &value, NULL) ==
               CETTA_OPEN_EQUATION_HOST);
        Atom *goal = NULL, *destination = NULL;
        Atom *const *variables = NULL;
        uint32_t count = 0u;
        const PettaPlanNode *plan = NULL;
        CettaOpenEquationHostMode mode;
        bool recovers = false;
        assert(cetta_open_equation_cursor_host_goal(
            cursor, &goal, &destination, &variables, &count,
            &plan, &mode, &recovers));
        Atom *source = parse_one(
            borrowed ? &stable : &answers, "(payload (shared value))");
        Atom **host_values = malloc(
            sizeof(*host_values) * (count ? count : 1u));
        assert(host_values);
        bool found = false;
        for (uint32_t index = 0u; index < count; index++) {
            host_values[index] = variables[index];
            if (var_id_eq(variables[index]->var_id,
                          destination->var_id)) {
                host_values[index] = source;
                found = true;
            }
        }
        assert(found);
        uint32_t base = 0u;
        assert(cetta_open_equation_cursor_accept(
            cursor, NULL, variables, host_values, count, true, 0u, &base));
        free(host_values);
        assert(test_open_cursor_value_continue(
            cursor, NULL, base, &value, NULL) ==
            CETTA_OPEN_EQUATION_ANSWER);
        assert(atom_eq(value, source));
        assert((value == source) == (borrowed != 0u));
        if (borrowed)
            assert(cetta_open_equation_cursor_detach(cursor, &stable));
        cetta_open_equation_cursor_close(cursor);
    }
    arena_free(&stable);
    arena_free(&answers);
    cetta_open_equation_program_release(compiled);
    petta_program_free(program);
    space_free(&space);
    puts("PASS: stable ground host answers are borrowed; movable answers retain copying");
}

static bool test_compiled_builtin_allowed(void *context, SymbolId head) {
    (void)context;
    (void)head;
    return true;
}

static bool test_compiled_builtin_equations(
    void *context, Space *space, SymbolId head, uint32_t arity) {
    (void)space;
    return *(bool *)context && head == g_builtin_syms.petta_max && arity == 2u;
}

/* A list-cell comparison borrows a flat suffix only during unification.
 * The suffix escapes through a query binding, survives a paused host call and
 * source-arena retirement, then outlives cancellation of the cursor. */
static void test_compiled_borrowed_suffix(TermUniverse *universe, Arena *arena) {
    PettaProgram *program = petta_program_new();
    assert(program);
    Space space;
    space_init_with_universe(&space, universe);
    add_compiled_program_equation(program, &space, arena,
        "(= (suffix-boundary $x $x) (progn (eval checkpoint) (Pair $x $x)))");
    const char *reason = NULL;
    CettaOpenEquationProgram *compiled = cetta_open_equation_program_compile(
        program, &space, symbol_intern_cstr(g_symbols, "suffix-boundary"),
        2u, NULL, &reason);
    if (!compiled) fprintf(stderr, "suffix compile: %s\n", reason);
    assert(compiled);
    for (unsigned cancel = 0u; cancel < 2u; cancel++) {
        Arena source, answers;
        arena_init(&source);
        arena_init(&answers);
        Atom *tail = atom_var_with_id(&answers, "retained-tail", fresh_var_id());
        Atom *query_vars[] = {tail};
        Atom *flat = parse_one(&source, "(1 2 (payload kept) 4 5)");
        Atom *cell = petta_semantics_open_cons_value(&source,
            atom_int(&source, 2), tail);
        cell = petta_semantics_open_cons_value(&source,
            atom_int(&source, 1), cell);
        Atom *args[] = {cell, flat};
        CettaOpenEquationCursor *cursor = cetta_open_equation_cursor_open(
            compiled, &answers, args, 2u, NULL, query_vars, 1u, NULL);
        assert(cursor);
        Atom *value = NULL;
        Atom **query_values = NULL;
        assert(test_open_cursor_value_next(cursor, query_vars, &value,
            &query_values) == CETTA_OPEN_EQUATION_HOST);
        CettaOpenEquationStats before, after;
        cetta_open_equation_cursor_stats(cursor, &before);
        assert(cetta_open_equation_cursor_detach(cursor, &source));
        cetta_open_equation_cursor_stats(cursor, &after);
        assert(after.collections > before.collections);
        arena_free(&source);
        if (!cancel) {
            Atom *goal = NULL, *destination = NULL;
            Atom *const *variables = NULL;
            uint32_t count = 0u, base = 0u;
            const PettaPlanNode *plan = NULL;
            CettaOpenEquationHostMode mode;
            bool recovers = false;
            assert(cetta_open_equation_cursor_host_goal(cursor, &goal,
                &destination, &variables, &count, &plan, &mode, &recovers));
            assert(atom_alpha_eq(goal, parse_one(&answers, "(eval checkpoint)")));
            assert(mode == CETTA_OPEN_EQUATION_HOST_SOLVE);
            assert(destination && destination->kind == ATOM_VAR);
            Atom **values = malloc(sizeof(*values) * count);
            assert(values && count);
            bool found = false;
            for (uint32_t i = 0u; i < count; i++) {
                values[i] = variables[i];
                if (var_id_eq(variables[i]->var_id, destination->var_id)) {
                    values[i] = atom_symbol(&answers, "resumed");
                    found = true;
                }
            }
            assert(found);
            assert(cetta_open_equation_cursor_accept(cursor, query_vars,
                variables, values, count, true, 0u, &base));
            free(values);
            assert(test_open_cursor_value_continue(cursor, query_vars, base,
                &value, &query_values) == CETTA_OPEN_EQUATION_ANSWER);
            assert(query_values && atom_eq(query_values[0],
                parse_one(&answers, "((payload kept) 4 5)")));
            assert(value && value->kind == ATOM_EXPR && value->expr.len == 3u);
            assert(value->expr.elems[1] == value->expr.elems[2]);
            Atom *retained = query_values[0];
            cetta_open_equation_cursor_close(cursor);
            assert(atom_eq(retained, parse_one(&answers, "((payload kept) 4 5)")));
            /* The compiled answer still uses the native list carrier. Its
             * ordinary publication adapter supplies the observable value. */
            Atom *observable = petta_semantics_materialize_value(&answers, value);
            assert(atom_eq(observable, parse_one(&answers,
                "(Pair (1 2 (payload kept) 4 5) (1 2 (payload kept) 4 5))")));
            assert(observable->expr.elems[1] == observable->expr.elems[2]);
        } else {
            cetta_open_equation_cursor_close(cursor);
        }
        arena_free(&answers);
    }
    cetta_open_equation_program_release(compiled);
    petta_program_free(program);
    space_free(&space);
    puts("PASS: borrowed unification suffix survives host suspension, relocation and cancellation");
}

static uint32_t test_compiled_accept_host_value(
    CettaOpenEquationCursor *cursor, Arena *arena, const char *source,
    const char *answer) {
    Atom *goal = NULL;
    Atom *destination = NULL;
    Atom *const *variables = NULL;
    uint32_t count = 0u;
    CettaOpenEquationHostMode mode;
    const PettaPlanNode *plan = NULL;
    bool recovers = false;
    assert(cetta_open_equation_cursor_host_goal(cursor, &goal, &destination,
        &variables, &count, &plan, &mode, &recovers));
    assert(mode == CETTA_OPEN_EQUATION_HOST_SOLVE);
    Atom *expected = parse_one(arena, source);
    if (!atom_alpha_eq(goal, expected)) {
        fputs("host goal: ", stderr);
        atom_print(goal, stderr);
        fprintf(stderr, "; expected %s\n", source);
    }
    assert(atom_alpha_eq(goal, expected));
    assert(destination && destination->kind == ATOM_VAR);
    Atom **values = malloc(sizeof(*values) * (count ? count : 1u));
    assert(values);
    bool found = false;
    for (uint32_t i = 0u; i < count; i++) {
        values[i] = variables[i];
        if (var_id_eq(variables[i]->var_id, destination->var_id)) {
            values[i] = parse_one(arena, answer);
            found = true;
        }
    }
    assert(found);
    uint32_t base = 0u;
    assert(cetta_open_equation_cursor_accept(cursor, NULL, variables, values,
        count, true, 0u, &base));
    free(values);
    return base;
}


typedef struct {
    unsigned calls[8];
    int changed;
} TestHostReadContext;

static bool test_host_read_answer(void *opaque, unsigned kind, bool ordinary) {
    TestHostReadContext *context = opaque;
    context->calls[kind]++;
    return context->changed == (int)kind ? !ordinary : ordinary;
}

#define TEST_HOST_NAMED(NAME, KIND, ANSWER)                               \
static bool NAME(void *context, Space *space, SymbolId head, uint32_t arity) { \
    (void)space; (void)head; (void)arity;                                  \
    return test_host_read_answer(context, KIND, ANSWER);                   \
}
TEST_HOST_NAMED(test_host_read_relation, 0, true)
TEST_HOST_NAMED(test_host_read_protocol, 1, true)
TEST_HOST_NAMED(test_host_read_body, 2, true)
TEST_HOST_NAMED(test_host_read_builtin_equations, 5, false)
#undef TEST_HOST_NAMED

static bool test_host_read_head(void *context, Space *space, Atom *expression) {
    (void)space;
    (void)expression;
    return test_host_read_answer(context, 3, false);
}
static bool test_host_read_builtin(void *context, SymbolId head) {
    (void)head;
    return test_host_read_answer(context, 4, true);
}
static bool test_host_read_delay(void *context, SymbolId head, uint32_t arity) {
    (void)head;
    (void)arity;
    return test_host_read_answer(context, 6, false);
}
static bool test_host_read_identity(void *context, SymbolId head) {
    (void)head;
    return test_host_read_answer(context, 7, false);
}

static void test_compiled_host_read_observations(
    TermUniverse *universe, Arena *arena) {
    Space space;
    space_init_with_universe(&space, universe);
    PettaProgram *program = petta_program_new();
    assert(program);
    add_compiled_program_equation(program, &space, arena,
        "(= (host-read-root (Shape $x)) "
        "(let $u (+ $x 1) (host-read-child $u)))");
    add_compiled_program_equation(program, &space, arena,
        "(= (host-read-child $x) (Value $x))");
    TestHostReadContext context = {.changed = -1};
    CettaOpenEquationHost host = {
        .context = &context, .capture_reads = true,
        .relation_admitted = test_host_read_relation,
        .call_protocol_admitted = test_host_read_protocol,
        .body_admitted = test_host_read_body,
        .head_callable = test_host_read_head,
        .builtin_allowed = test_host_read_builtin,
        .builtin_equations = test_host_read_builtin_equations,
        .may_delay = test_host_read_delay,
        .retains_variable_identity = test_host_read_identity,
    };
    const char *reason = NULL;
    CettaOpenEquationProgram *compiled = cetta_open_equation_program_compile(
        program, &space, symbol_intern_cstr(g_symbols, "host-read-root"),
        1u, &host, &reason);
    if (!compiled)
        fprintf(stderr, "host read compile: %s\n", reason);
    assert(compiled);
    unsigned observed[8];
    memcpy(observed, context.calls, sizeof(observed));
    assert(cetta_open_equation_program_host_reads_current(compiled, &host));
    unsigned positive = 0u, negative = 0u;
    for (unsigned kind = 0u; kind < 8u; kind++) {
        context.changed = (int)kind;
        bool valid = cetta_open_equation_program_host_reads_current(compiled, &host);
        assert(valid == (observed[kind] == 0u));
        if (observed[kind]) {
            if (kind <= 2u || kind == 4u)
                positive++;
            else
                negative++;
        }
    }
    assert(positive > 0u && negative > 0u);
    context.changed = -1;
    assert(cetta_open_equation_program_host_reads_current(compiled, &host));
    host.head_callable = NULL;
    assert(!cetta_open_equation_program_host_reads_current(compiled, &host));
    host.head_callable = test_host_read_head;
    host.capture_reads = false;
    CettaOpenEquationProgram *uncaptured = cetta_open_equation_program_compile(
        program, &space, symbol_intern_cstr(g_symbols, "host-read-root"),
        1u, &host, NULL);
    assert(uncaptured);
    assert(!cetta_open_equation_program_host_reads_current(uncaptured, &host));
    cetta_open_equation_program_release(uncaptured);
    cetta_open_equation_program_release(compiled);
    petta_program_free(program);
    space_free(&space);
    puts("PASS: compiled host reads retain negative observations and reject changed authority answers");
}

/* Entry's native and stale paths share a suffix. Thirty-two calls have
 * billions of paths but only a linear number of steps. Exercise both
 * incoming paths and keep the first result live across the later joins. */
static void test_compiled_entry_joins(TermUniverse *universe, Arena *arena) {
    PettaProgram *program = petta_program_new();
    assert(program);
    Space space;
    space_init_with_universe(&space, universe);
    char equation[4096], result[1024];
    size_t used = (size_t)snprintf(equation, sizeof(equation),
        "(= (entry-joins) (bounds");
    size_t result_used = (size_t)snprintf(result, sizeof(result), "(bounds");
    for (unsigned index = 0u; index < 32u; index++) {
        int wrote = snprintf(equation + used, sizeof(equation) - used,
            " (max %u %u)", index, index + 1u);
        assert(wrote > 0 && (size_t)wrote < sizeof(equation) - used);
        used += (size_t)wrote;
        wrote = snprintf(result + result_used, sizeof(result) - result_used,
            " %u", index + 1u);
        assert(wrote > 0 && (size_t)wrote < sizeof(result) - result_used);
        result_used += (size_t)wrote;
    }
    equation[used++] = ')';
    equation[used++] = ')';
    equation[used] = '\0';
    result[result_used++] = ')';
    result[result_used] = '\0';
    add_compiled_program_equation(program, &space, arena, equation);
    bool extended = false;
    CettaOpenEquationHost host = {
        .context = &extended,
        .builtin_allowed = test_compiled_builtin_allowed,
        .builtin_equations = test_compiled_builtin_equations,
    };
    const char *reason = NULL;
    CettaOpenEquationProgram *compiled = cetta_open_equation_program_compile(
        program, &space, symbol_intern_cstr(g_symbols, "entry-joins"),
        0u, &host, &reason);
    if (!compiled)
        fprintf(stderr, "entry joins compile: %s\n", reason);
    assert(compiled);
    Arena answers;
    arena_init(&answers);
    CettaOpenEquationRuntime runtime = {
        .builtin_allowed = test_compiled_builtin_allowed,
    };
    for (unsigned stale = 0u; stale < 2u; stale++) {
        CettaOpenEquationCursor *cursor = cetta_open_equation_cursor_open(
            compiled, &answers, NULL, 0u, NULL, NULL, 0u, &runtime);
        assert(cursor);
        if (stale) {
            add_compiled_program_equation(program, &space, arena,
                "(= (max $a $b) $b)");
            extended = true;
        }
        Atom *value = NULL;
        CettaOpenEquationStep step = test_open_cursor_value_next(
            cursor, NULL, &value, NULL);
        if (stale) {
            for (unsigned index = 0u; index < 32u; index++) {
                assert(step == CETTA_OPEN_EQUATION_HOST);
                char source[64], answer[32];
                snprintf(source, sizeof(source), "(max %u %u)",
                    index, index + 1u);
                snprintf(answer, sizeof(answer), "%u", index + 1u);
                uint32_t base = test_compiled_accept_host_value(
                    cursor, &answers, source, answer);
                step = test_open_cursor_value_continue(
                    cursor, NULL, base, &value, NULL);
            }
        }
        assert(step == CETTA_OPEN_EQUATION_ANSWER);
        assert(atom_alpha_eq(value, parse_one(&answers, result)));
        assert(test_open_cursor_value_next(cursor, NULL, &value, NULL) ==
               CETTA_OPEN_EQUATION_EXHAUSTED);
        cetta_open_equation_cursor_close(cursor);
    }
    cetta_open_equation_program_release(compiled);
    arena_free(&answers);
    petta_program_free(program);
    space_free(&space);
    puts("PASS: compiled entry joins preserve early results on native and stale paths");
}

static void test_compiled_builtin_entry(TermUniverse *universe, Arena *arena) {
    const char *bodies[] = {
        "(max 1 2)", "(Row (max 1 2))",
        "(progn (println! before-max) (max (+ 1 2) 2))",
        "(progn (println! before-max) (Row (max (+ 1 2) 2)))",
    };
    const char *results[] = {"2", "(Row 2)", "authored", "(Row authored)"};
    for (unsigned test = 0u; test < 4u; test++) {
        PettaProgram *program = petta_program_new();
        assert(program);
        Space space;
        space_init_with_universe(&space, universe);
        char equation[256];
        snprintf(equation, sizeof(equation), "(= (builtin-entry-root) %s)",
                 bodies[test]);
        add_compiled_program_equation(program, &space, arena, equation);
        bool extended = false;
        CettaOpenEquationHost host = {
            .context = &extended,
            .builtin_allowed = test_compiled_builtin_allowed,
            .builtin_equations = test_compiled_builtin_equations,
        };
        const char *reason = NULL;
        CettaOpenEquationProgram *compiled = cetta_open_equation_program_compile(
            program, &space, symbol_intern_cstr(g_symbols, "builtin-entry-root"),
            0u, &host, &reason);
        if (!compiled) fprintf(stderr, "builtin entry compile: %s\n", reason);
        assert(compiled);
        Arena answers;
        arena_init(&answers);
        CettaOpenEquationRuntime runtime = {
            .builtin_allowed = test_compiled_builtin_allowed,
        };
        CettaOpenEquationCursor *cursor = cetta_open_equation_cursor_open(
            compiled, &answers, NULL, 0u, NULL, NULL, 0u, &runtime);
        assert(cursor);
        Atom *value = NULL;
        CettaOpenEquationStep step = test_open_cursor_value_next(
            cursor, NULL, &value, NULL);
        if (test >= 2u) {
            assert(step == CETTA_OPEN_EQUATION_HOST);
            /* A definition arrives while the caller is suspended at an earlier
             * effect. The later call must still expose its unevaluated source. */
            add_compiled_program_equation(program, &space, arena,
                "(= (max $a $b) authored)");
            extended = true;
            uint32_t base = test_compiled_accept_host_value(cursor, &answers,
                "(println! before-max)", "()");
            step = test_open_cursor_value_continue(cursor, NULL, base,
                &value, NULL);
            assert(step == CETTA_OPEN_EQUATION_HOST);
            base = test_compiled_accept_host_value(cursor, &answers,
                "(max (+ 1 2) 2)", "authored");
            step = test_open_cursor_value_continue(cursor, NULL, base,
                &value, NULL);
        }
        assert(step == CETTA_OPEN_EQUATION_ANSWER);
        assert(atom_alpha_eq(value, parse_one(&answers, results[test])));
        assert(test_open_cursor_value_next(cursor, NULL, &value, NULL) ==
               CETTA_OPEN_EQUATION_EXHAUSTED);
        cetta_open_equation_cursor_close(cursor);
        cetta_open_equation_program_release(compiled);
        if (test < 2u) {
            extended = true;
            compiled = cetta_open_equation_program_compile(
                program, &space, symbol_intern_cstr(g_symbols, "builtin-entry-root"),
                0u, &host, NULL);
            assert(compiled);
            cursor = cetta_open_equation_cursor_open(
                compiled, &answers, NULL, 0u, NULL, NULL, 0u, &runtime);
            assert(cursor);
            assert(test_open_cursor_value_next(cursor, NULL, &value, NULL) ==
                   CETTA_OPEN_EQUATION_HOST);
            uint32_t base = test_compiled_accept_host_value(cursor, &answers,
                "(max 1 2)", "authored");
            assert(test_open_cursor_value_continue(cursor, NULL, base,
                &value, NULL) == CETTA_OPEN_EQUATION_ANSWER);
            assert(atom_alpha_eq(value, parse_one(&answers,
                test == 0u ? "authored" : "(Row authored)")));
            assert(test_open_cursor_value_next(cursor, NULL, &value, NULL) ==
                   CETTA_OPEN_EQUATION_EXHAUSTED);
            cetta_open_equation_cursor_close(cursor);
            cetta_open_equation_program_release(compiled);
        }
        arena_free(&answers);
        petta_program_free(program);
        space_free(&space);
    }
    puts("PASS: compiled builtin entry preserves live source and resumes once");
}

static bool test_compiled_comparison_equations(
    void *context, Space *space, SymbolId head, uint32_t arity) {
    (void)space;
    return *(bool *)context && head == g_builtin_syms.op_lt && arity == 2u;
}

/* A fused test keeps the original control before its argument producers.
 * A revision change before the test transfers that control once; a stable
 * test neither creates a Boolean result cell nor crosses into the host. */
static void test_compiled_comparison_entry(TermUniverse *universe,
                                            Arena *arena) {
    const char *conditions[] = {"(< 1 2)", "(< 2 1)", "(< (+ 1 2) 4)"};
    const char *results[] = {"(Row yes)", "(Row no)", "(Row yes)"};
    for (unsigned condition = 0u; condition < 3u; condition++) {
        for (unsigned scenario = 0u; scenario < 3u; scenario++) {
            PettaProgram *program = petta_program_new();
            assert(program);
            Space space;
            space_init_with_universe(&space, universe);
            char source[256], equation[512];
            snprintf(source, sizeof(source), "(if %s (Row yes) (Row no))",
                     conditions[condition]);
            if (scenario == 2u)
                snprintf(equation, sizeof(equation),
                    "(= (comparison-entry) (progn (eval checkpoint) %s))",
                    source);
            else
                snprintf(equation, sizeof(equation),
                    "(= (comparison-entry) %s)", source);
            add_compiled_program_equation(program, &space, arena, equation);
            bool authored = false;
            CettaOpenEquationHost host = {
                .context = &authored,
                .builtin_allowed = test_compiled_builtin_allowed,
                .builtin_equations = test_compiled_comparison_equations,
            };
            const char *reason = NULL;
            CettaOpenEquationProgram *compiled =
                cetta_open_equation_program_compile(program, &space,
                    symbol_intern_cstr(g_symbols, "comparison-entry"),
                    0u, &host, &reason);
            if (!compiled) fprintf(stderr, "comparison entry: %s\n", reason);
            assert(compiled);
            Arena answers;
            arena_init(&answers);
            CettaOpenEquationRuntime runtime = {
                .builtin_allowed = test_compiled_builtin_allowed,
            };
            CettaOpenEquationCursor *cursor = cetta_open_equation_cursor_open(
                compiled, &answers, NULL, 0u, NULL, NULL, 0u, &runtime);
            assert(cursor);
            Atom *value = NULL;
            CettaOpenEquationStep step = CETTA_OPEN_EQUATION_EXHAUSTED;
            if (scenario == 2u) {
                step = test_open_cursor_value_next(
                    cursor, NULL, &value, NULL);
                assert(step == CETTA_OPEN_EQUATION_HOST);
            }
            if (scenario != 0u) {
                add_compiled_program_equation(program, &space, arena,
                    "(= (< $left $right) false)");
                authored = true;
            }
            if (scenario == 2u) {
                uint32_t base = test_compiled_accept_host_value(
                    cursor, &answers, "(eval checkpoint)", "checkpoint");
                step = test_open_cursor_value_continue(
                    cursor, NULL, base, &value, NULL);
            } else {
                step = test_open_cursor_value_next(
                    cursor, NULL, &value, NULL);
            }
            if (scenario != 0u) {
                assert(step == CETTA_OPEN_EQUATION_HOST);
                uint32_t base = test_compiled_accept_host_value(
                    cursor, &answers, source, "(changed shape)");
                step = test_open_cursor_value_continue(
                    cursor, NULL, base, &value, NULL);
            }
            assert(step == CETTA_OPEN_EQUATION_ANSWER);
            assert(atom_alpha_eq(value, parse_one(&answers,
                scenario ? "(changed shape)" : results[condition])));
            assert(test_open_cursor_value_next(
                cursor, NULL, &value, NULL) == CETTA_OPEN_EQUATION_EXHAUSTED);
            cetta_open_equation_cursor_close(cursor);
            cetta_open_equation_program_release(compiled);
            arena_free(&answers);
            petta_program_free(program);
            space_free(&space);
        }
    }
    puts("PASS: fused comparisons retain the live control before argument effects");
}

static void test_compiled_builtin_entry_binders(TermUniverse *universe,
                                                Arena *arena) {
    for (unsigned stale = 0u; stale < 2u; stale++) {
        PettaProgram *program = petta_program_new();
        assert(program);
        Space space;
        space_init_with_universe(&space, universe);
        add_compiled_program_equation(program, &space, arena,
            "(= (binder-entry) (progn (println! checkpoint) "
            "(let* (($first (max 1 2)) ($next (+ $first 1))) "
            "(Pair $first $next $first))))");
        bool extended = false;
        CettaOpenEquationHost host = {
            .context = &extended,
            .builtin_allowed = test_compiled_builtin_allowed,
            .builtin_equations = test_compiled_builtin_equations,
        };
        const char *reason = NULL;
        CettaOpenEquationProgram *compiled = cetta_open_equation_program_compile(
            program, &space, symbol_intern_cstr(g_symbols, "binder-entry"),
            0u, &host, &reason);
        if (!compiled) fprintf(stderr, "binder entry compile: %s\n", reason);
        assert(compiled);
        Arena answers;
        arena_init(&answers);
        CettaOpenEquationRuntime runtime = {
            .builtin_allowed = test_compiled_builtin_allowed,
        };
        CettaOpenEquationCursor *cursor = cetta_open_equation_cursor_open(
            compiled, &answers, NULL, 0u, NULL, NULL, 0u, &runtime);
        assert(cursor);
        Atom *value = NULL;
        assert(test_open_cursor_value_next(cursor, NULL, &value, NULL) ==
               CETTA_OPEN_EQUATION_HOST);
        if (stale) {
            add_compiled_program_equation(program, &space, arena,
                "(= (max $a $b) authored)");
            extended = true;
        }
        uint32_t base = test_compiled_accept_host_value(cursor, &answers,
            "(println! checkpoint)", "()");
        CettaOpenEquationStep step = test_open_cursor_value_continue(
            cursor, NULL, base, &value, NULL);
        if (stale) {
            assert(step == CETTA_OPEN_EQUATION_HOST);
            /* The stale path materializes future binder variables once,
             * retaining the first/last field alias in the saved source. */
            base = test_compiled_accept_host_value(cursor, &answers,
                "(let* (($first (max 1 2)) ($next (+ $first 1))) "
                "(Pair $first $next $first))", "(Pair 7 8 7)");
            step = test_open_cursor_value_continue(cursor, NULL, base,
                &value, NULL);
        }
        assert(step == CETTA_OPEN_EQUATION_ANSWER);
        assert(atom_alpha_eq(value, parse_one(&answers,
            stale ? "(Pair 7 8 7)" : "(Pair 2 3 2)")));
        assert(test_open_cursor_value_next(cursor, NULL, &value, NULL) ==
               CETTA_OPEN_EQUATION_EXHAUSTED);
        cetta_open_equation_cursor_close(cursor);
        cetta_open_equation_program_release(compiled);
        arena_free(&answers);
        petta_program_free(program);
        space_free(&space);
    }
    puts("PASS: guarded producers retain native stores and stale binder aliases");
}

static bool test_compiled_guard_body_admitted(
    void *context, Space *space, SymbolId head, uint32_t arity) {
    (void)context;
    (void)space;
    (void)head;
    (void)arity;
    return true;
}

typedef struct {
    CettaOpenTypeResult result;
    uint32_t answers;
    uint32_t calls;
} TestCompiledTypeGuard;

static CettaOpenTypeResult test_compiled_type_guard(
    void *context, Space *space, Arena *arena, Atom *value, Atom *required,
    bool dead, Atom ***answers, uint32_t *count) {
    (void)space;
    (void)dead;
    TestCompiledTypeGuard *test = context;
    assert(atom_eq(value, atom_int(arena, 6)));
    assert(atom_is_symbol(required, "Number"));
    test->calls++;
    *answers = NULL;
    *count = 0u;
    if (test->result == CETTA_OPEN_TYPE_ANSWERS && test->answers) {
        *answers = malloc(sizeof(**answers) * test->answers);
        assert(*answers);
        for (uint32_t i = 0u; i < test->answers; i++)
            (*answers)[i] = required;
        *count = test->answers;
    }
    return test->result;
}

/* The stored program is unchanged by disjoint named appends, including
 * negative head reads, but its invalidation remains sensitive to order and
 * wildcard declarations. The bookmark advances only after a valid check. */
static void test_compiled_dependency_appends(TermUniverse *universe, Arena *arena) {
    const char *mutations[] = {
        "(= (foot-callee $x) other)",
        "(= (FootBox $x) new-call)",
        "(: foot-callee (-> Atom Atom))",
        "(: $subject (-> Atom Atom))",
        "(= ($head $x) wildcard)",
        "(:< A B)",
        "(= foot-atom value)",
    };
    for (unsigned trial = 0u; trial < sizeof(mutations)/sizeof(*mutations) + 3u; trial++) {
        Space space;
        space_init_with_universe(&space, universe);
        PettaProgram *program = petta_program_new();
        assert(program);
        add_compiled_program_equation(program, &space, arena,
            "(= (foot-callee $x) (FootBox $x))");
        add_compiled_program_equation(program, &space, arena,
            "(= (foot-root $x) (foot-callee $x))");
        CettaOpenEquationHost host = {
            .capture_reads = true,
            .relation_admitted = test_compiled_guard_body_admitted,
            .call_protocol_admitted = test_compiled_guard_body_admitted,
            .body_admitted = test_compiled_guard_body_admitted,
        };
        CettaOpenEquationProgram *compiled = cetta_open_equation_program_compile(
            program, &space, symbol_intern_cstr(g_symbols, "foot-root"),
            1u, &host, NULL);
        assert(compiled);
        CettaOpenEquationRead reads = cetta_open_equation_program_read(compiled);
        assert(cetta_open_equation_program_refresh(compiled, &space, &reads));
        for (unsigned i = 0; i < 32; i++) {
            char declaration[128];
            snprintf(declaration, sizeof(declaration), "(: independent-%u (-> Number Number))", i);
            space_add(&space, parse_one(arena, declaration));
            assert(cetta_open_equation_program_refresh(compiled, &space, &reads));
            assert(reads.row_count == space_length64(&space));
            snprintf(declaration, sizeof(declaration), "(: (seen %u) Evidence)", i);
            space_add(&space, parse_one(arena, declaration));
            assert(cetta_open_equation_program_refresh(compiled, &space, &reads));
        }
        add_compiled_program_equation(program, &space, arena,
            "(= (different-head $x) (foot-root $x))");
        assert(cetta_open_equation_program_refresh(compiled, &space, &reads));
        CettaOpenEquationRead before = reads;
        if (trial < sizeof(mutations)/sizeof(*mutations)) {
            space_add(&space, parse_one(arena, mutations[trial]));
        } else if (trial == sizeof(mutations)/sizeof(*mutations)) {
            assert(space_remove(&space, parse_one(arena,
                "(: independent-0 (-> Number Number))")));
        } else if (trial == sizeof(mutations)/sizeof(*mutations) + 1u) {
            /* A data-only prefix rewrite changes no compiled read. */
            Atom *fact = parse_one(arena, "(foot-data 1)");
            space_add(&space, fact);
            assert(space_remove(&space, fact));
            assert(cetta_open_equation_program_refresh(compiled, &space, &reads));
            space_add(&space, parse_one(arena, "(= (foot-root $x) changed)"));
            before = reads;
        } else {
            /* An address reused for another Space does not revive a stamp. */
            space_free(&space);
            space_init_with_universe(&space, universe);
        }
        assert(!cetta_open_equation_program_refresh(compiled, &space, &reads));
        assert(reads.row_count == before.row_count);
        assert(space_program_token_eq(reads.program_token, before.program_token));
        cetta_open_equation_program_release(compiled);
        petta_program_free(program);
        space_free(&space);
    }
    puts("PASS: compiled dependency bookmarks preserve disjoint appends and reject changed reads");
}

static void test_compiled_type_guard_protocol(TermUniverse *universe, Arena *arena) {
    PettaProgram *program = petta_program_new();
    assert(program);
    Space space;
    space_init_with_universe(&space, universe);
    space_add(&space, parse_one(arena, "(: guard-unit (-> Number %Undefined%))"));
    add_compiled_program_equation(program, &space, arena,
        "(= (guard-unit $x) guard-unit-result)");
    add_compiled_program_equation(program, &space, arena,
        "(= (guard-unit-root) (guard-unit 6))");
    CettaOpenEquationHost host = {
        .relation_admitted = test_compiled_guard_body_admitted,
        .call_protocol_admitted = test_compiled_guard_body_admitted,
        .body_admitted = test_compiled_guard_body_admitted,
    };
    CettaOpenEquationProgram *compiled = cetta_open_equation_program_compile(
        program, &space, symbol_intern_cstr(g_symbols, "guard-unit-root"),
        0u, &host, NULL);
    assert(compiled);
    CettaOpenTypeResult modes[] = {
        CETTA_OPEN_TYPE_ANSWERS, CETTA_OPEN_TYPE_PROVED, CETTA_OPEN_TYPE_DEFER,
        CETTA_OPEN_TYPE_CAPACITY, CETTA_OPEN_TYPE_FAULT, CETTA_OPEN_TYPE_STACK,
    };
    Arena answers;
    arena_init(&answers);
    for (uint32_t i = 0u; i < sizeof(modes) / sizeof(*modes); i++) {
        uint32_t trials = modes[i] == CETTA_OPEN_TYPE_ANSWERS ? 3u : 1u;
        for (uint32_t count = 0u; count < trials; count++) {
            TestCompiledTypeGuard test = {.result = modes[i], .answers = count};
            CettaOpenEquationRuntime runtime = {0};
            CettaOpenEquationCursor *cursor = cetta_open_equation_cursor_open(
                compiled, &answers, NULL, 0u, NULL, NULL, 0u, &runtime);
            assert(cursor);
            cetta_open_equation_cursor_set_type_guard(
                cursor, &test, test_compiled_type_guard);
            Atom *value = NULL;
            CettaOpenEquationStep step = test_open_cursor_value_next(
                cursor, NULL, &value, NULL);
            if (modes[i] == CETTA_OPEN_TYPE_ANSWERS ||
                modes[i] == CETTA_OPEN_TYPE_PROVED) {
                uint32_t emitted = 0u;
                while (step == CETTA_OPEN_EQUATION_ANSWER) {
                    assert(atom_is_symbol(value, "guard-unit-result"));
                    emitted++;
                    step = test_open_cursor_value_next(cursor, NULL, &value, NULL);
                }
                assert(step == CETTA_OPEN_EQUATION_EXHAUSTED);
                if (emitted != (modes[i] == CETTA_OPEN_TYPE_PROVED ? 1u : count))
                    fprintf(stderr, "guard protocol mode=%u expected=%u emitted=%u calls=%u\n",
                        modes[i], count, emitted, test.calls);
                assert(emitted == (modes[i] == CETTA_OPEN_TYPE_PROVED ? 1u : count));
            } else if (modes[i] == CETTA_OPEN_TYPE_DEFER) {
                assert(step == CETTA_OPEN_EQUATION_HOST);
            } else {
                assert(step == CETTA_OPEN_EQUATION_FAULT);
                assert(cetta_open_equation_cursor_handoff(cursor) ==
                    (modes[i] == CETTA_OPEN_TYPE_CAPACITY
                        ? CETTA_OPEN_EQUATION_HANDOFF_CAPACITY
                        : modes[i] == CETTA_OPEN_TYPE_STACK
                            ? CETTA_OPEN_EQUATION_HANDOFF_STACK
                        : CETTA_OPEN_EQUATION_HANDOFF_SERVICE_ERROR));
            }
            assert(test.calls == 1u);
            cetta_open_equation_cursor_close(cursor);
        }
    }
    cetta_open_equation_program_release(compiled);
    petta_program_free(program);
    arena_free(&answers);
    space_free(&space);
    puts("PASS: compiled type guards preserve rejection, singleton and duplicate answers, deferral and terminal provider faults");
}

static void test_compiled_terminal_host(TermUniverse *universe, Arena *arena) {
    PettaProgram *program = petta_program_new();
    assert(program);
    Space space;
    space_init_with_universe(&space, universe);
    add_compiled_program_equation(program, &space, arena,
        "(= (terminal-leaf $x) (eval $x))");
    add_compiled_program_equation(program, &space, arena,
        "(= (terminal-middle $x) (Box (terminal-leaf $x)))");
    add_compiled_program_equation(program, &space, arena,
        "(= (terminal-root $x) (Row (terminal-middle $x)))");
    add_compiled_program_equation(program, &space, arena,
        "(= (terminal-sharing (Pair $x $x)) (eval (Out $x)))");
    add_compiled_program_equation(program, &space, arena,
        "(= (terminal-work) (progn (eval opaque) (println! after)))");
    add_compiled_program_equation(program, &space, arena,
        "(= (terminal-alternatives) (eval opaque))");
    add_compiled_program_equation(program, &space, arena,
        "(= (terminal-alternatives) later)");
    add_compiled_program_equation(program, &space, arena,
        "(= (terminal-once) (once (eval opaque)))");
    space_add(&space, parse_one(arena,
        "(: terminal-guarded (-> Atom Number))"));
    add_compiled_program_equation(program, &space, arena,
        "(= (terminal-guarded $x) (eval $x))");
    add_compiled_program_equation(program, &space, arena,
        "(= (terminal-result-guard) (terminal-guarded opaque))");
    CettaOpenEquationHost host = {
        .relation_admitted = test_compiled_guard_body_admitted,
        .call_protocol_admitted = test_compiled_guard_body_admitted,
        .body_admitted = test_compiled_guard_body_admitted,
    };
    Arena answers;
    arena_init(&answers);

    /* The pending returns build constructors around the host's future value.
     * Exporting the pending answer must retain that same output variable. */
    CettaOpenEquationProgram *compiled = cetta_open_equation_program_compile(
        program, &space, symbol_intern_cstr(g_symbols, "terminal-root"),
        1u, &host, NULL);
    assert(compiled);
    Atom *output = parse_one(&answers, "$output");
    Atom *query_vars[] = {output};
    Atom *args[] = {parse_one(&answers, "opaque")};
    CettaOpenEquationCursor *cursor = cetta_open_equation_cursor_open(
        compiled, &answers, args, 1u, output, query_vars, 1u, NULL);
    assert(cursor);
    Atom *value = NULL;
    Atom **query_values = NULL;
    assert(test_open_cursor_value_next(cursor, query_vars, &value,
        &query_values) == CETTA_OPEN_EQUATION_HOST);
    assert(cetta_open_equation_cursor_host_terminal(cursor, &query_values));
    assert(cetta_open_equation_cursor_program_at(cursor, 0u) == compiled);
    assert(!cetta_open_equation_cursor_program_at(cursor, 1u));
    Atom *goal = NULL;
    Atom *destination = NULL;
    Atom *const *host_vars = NULL;
    uint32_t host_count = 0u;
    const PettaPlanNode *plan = NULL;
    CettaOpenEquationHostMode mode;
    bool recovers = false;
    assert(cetta_open_equation_cursor_host_goal(cursor, &goal, &destination,
        &host_vars, &host_count, &plan, &mode, &recovers));
    assert(mode == CETTA_OPEN_EQUATION_HOST_SOLVE);
    assert(atom_alpha_eq(goal, parse_one(&answers, "(eval opaque)")));
    assert(destination && destination->kind == ATOM_VAR);
    assert(atom_alpha_eq(query_values[0],
        parse_one(&answers, "(Row (Box $result))")));
    Atom *inner = query_values[0]->expr.elems[1]->expr.elems[1];
    assert(inner->kind == ATOM_VAR && var_id_eq(inner->var_id, destination->var_id));

    /* Native clients may ignore the transfer hint. The ordinary accept and
     * resume protocol still fills every return slot and publishes once. */
    Atom **host_values = malloc(sizeof(*host_values) * host_count);
    assert(host_values && host_count > 0u);
    for (uint32_t i = 0u; i < host_count; i++)
        host_values[i] = var_id_eq(host_vars[i]->var_id, destination->var_id)
            ? atom_int(&answers, 17) : host_vars[i];
    uint32_t base = 0u;
    assert(cetta_open_equation_cursor_accept(cursor, query_vars, host_vars,
        host_values, host_count, true, 0u, &base));
    free(host_values);
    assert(test_open_cursor_value_continue(cursor, query_vars, base,
        &value, &query_values) == CETTA_OPEN_EQUATION_ANSWER);
    assert(atom_alpha_eq(value, parse_one(&answers, "(Row (Box 17))")));
    assert(atom_eq(query_values[0], value));
    assert(test_open_cursor_value_next(cursor, query_vars, &value,
        &query_values) == CETTA_OPEN_EQUATION_EXHAUSTED);
    cetta_open_equation_cursor_close(cursor);
    cursor = cetta_open_equation_cursor_open(
        compiled, &answers, args, 1u, NULL, NULL, 0u, NULL);
    assert(cursor);
    assert(test_open_cursor_value_next(cursor, NULL, &value, NULL) ==
        CETTA_OPEN_EQUATION_HOST);
    assert(cetta_open_equation_cursor_host_terminal(cursor, &query_values));
    base = test_compiled_accept_host_value(cursor, &answers,
        "(eval opaque)", "19");
    assert(test_open_cursor_value_continue(cursor, NULL, base,
        &value, NULL) == CETTA_OPEN_EQUATION_ANSWER);
    assert(atom_alpha_eq(value, parse_one(&answers, "(Row (Box 19))")));
    cetta_open_equation_cursor_close(cursor);
    cetta_open_equation_program_release(compiled);

    /* Head matching creates a private cell shared by the query refinement and
     * the host goal. Exporting them separately with fresh names loses it. */
    compiled = cetta_open_equation_program_compile(
        program, &space, symbol_intern_cstr(g_symbols, "terminal-sharing"),
        1u, &host, NULL);
    assert(compiled);
    Atom *input = parse_one(&answers, "$input");
    output = parse_one(&answers, "$output");
    Atom *sharing_vars[] = {input, output};
    Atom *sharing_args[] = {input};
    cursor = cetta_open_equation_cursor_open(compiled, &answers, sharing_args,
        1u, output, sharing_vars, 2u, NULL);
    assert(cursor);
    assert(test_open_cursor_value_next(cursor, sharing_vars, &value,
        &query_values) == CETTA_OPEN_EQUATION_HOST);
    assert(cetta_open_equation_cursor_host_terminal(cursor, &query_values));
    assert(cetta_open_equation_cursor_host_goal(cursor, &goal, &destination,
        &host_vars, &host_count, &plan, &mode, &recovers));
    assert(atom_alpha_eq(query_values[0], parse_one(&answers, "(Pair $x $x)")));
    assert(atom_alpha_eq(goal, parse_one(&answers, "(eval (Out $x))")));
    Atom *shared = query_values[0]->expr.elems[1];
    assert(shared->kind == ATOM_VAR);
    assert(var_id_eq(shared->var_id, query_values[0]->expr.elems[2]->var_id));
    assert(var_id_eq(shared->var_id, goal->expr.elems[1]->expr.elems[1]->var_id));
    assert(query_values[1]->kind == ATOM_VAR &&
        var_id_eq(query_values[1]->var_id, destination->var_id));
    cetta_open_equation_cursor_close(cursor);
    cetta_open_equation_program_release(compiled);

    const char *negative[] = {
        "terminal-work", "terminal-alternatives", "terminal-once",
        "terminal-result-guard",
    };
    for (uint32_t i = 0u; i < sizeof(negative) / sizeof(*negative); i++) {
        compiled = cetta_open_equation_program_compile(program, &space,
            symbol_intern_cstr(g_symbols, negative[i]), 0u, &host, NULL);
        assert(compiled);
        cursor = cetta_open_equation_cursor_open(
            compiled, &answers, NULL, 0u, NULL, NULL, 0u, NULL);
        assert(cursor);
        assert(test_open_cursor_value_next(cursor, NULL, &value,
            &query_values) == CETTA_OPEN_EQUATION_HOST);
        query_values = NULL;
        if (cetta_open_equation_cursor_host_terminal(cursor, &query_values))
            fprintf(stderr, "unexpected terminal host: %s\n", negative[i]);
        assert(!cetta_open_equation_cursor_host_terminal(cursor, &query_values));
        cetta_open_equation_cursor_close(cursor);
        cetta_open_equation_program_release(compiled);
    }
    arena_free(&answers);
    petta_program_free(program);
    space_free(&space);
    puts("PASS: terminal host transfer preserves return stores and query sharing, and retains real continuations");
}

static void test_program_case_safety_projection(
        TermUniverse *universe, Arena *arena) {
    PettaProgram *program = petta_program_new();
    assert(program);
    Space space;
    space_init_with_universe(&space, universe);
    add_compiled_program_equation(
        program, &space, arena,
        "(= (case-pattern-data $value)"
        "   (case $value ((($head $tail) accepted)"
        "                  ($unexpected rejected))))");
    SymbolId pure_head =
        symbol_intern_cstr(g_symbols, "case-pattern-data");
    assert(petta_program_relation_safety(
               program, &space, pure_head, 1u) ==
           PETTA_RELATION_SAFETY_STATIC);

    add_compiled_program_equation(
        program, &space, arena,
        "(= (case-effectful-result $value)"
        "   (case $value ((accepted"
        "                    (progn (println! visible) accepted))"
        "                  ($unexpected rejected))))");
    SymbolId effectful_head =
        symbol_intern_cstr(g_symbols, "case-effectful-result");
    assert(petta_program_relation_safety(
               program, &space, effectful_head, 1u) ==
           PETTA_RELATION_SAFETY_UNSAFE);
    petta_program_free(program);
    space_free(&space);
}

static void test_program_safety_foreign_callability(
        TermUniverse *universe, Arena *arena) {
    PettaProgram *program = petta_program_new();
    assert(program && petta_program_enable_callability_refresh(program));
    Space home, foreign;
    space_init_with_universe(&home, universe);
    space_init_with_universe(&foreign, universe);
    assert(petta_program_synchronize_space(program, &home));
    assert(petta_program_synchronize_space(program, &foreign));
    add_compiled_program_equation(program, &home, arena,
        "(= (cache-foreign-caller) (cache-foreign-future 1))");
    SymbolId caller = symbol_intern_cstr(g_symbols, "cache-foreign-caller");
    assert(petta_program_relation_safety(program, &home, caller, 0u) ==
           PETTA_RELATION_SAFETY_STATIC);
    PettaProgramRevisionView *view = petta_program_revision_view_capture(program, &home);
    assert(view);

    /* The home equations do not change, but their callability can change
     * when a different Space makes a previously inert head callable. */
    Atom *foreign_rule = add_compiled_program_equation(program, &foreign, arena,
        "(= (cache-foreign-future $x) (println! $x))");
    cetta_shared_transition_scope_enter();
    assert(petta_program_relation_safety(program, &home, caller, 0u) ==
           PETTA_RELATION_SAFETY_UNSAFE);
    cetta_shared_transition_scope_leave();
    assert(petta_program_relation_safety(program, &home, caller, 0u) ==
           PETTA_RELATION_SAFETY_UNSAFE);
    cetta_shared_transition_scope_enter();
    assert(petta_program_relation_safety(program, &home, caller, 0u) ==
           PETTA_RELATION_SAFETY_UNSAFE);
    cetta_shared_transition_scope_leave();

    assert(space_remove(&foreign, foreign_rule));
    petta_program_note_remove_one(program, &foreign, foreign_rule);
    assert(petta_program_relation_safety(program, &home, caller, 0u) ==
           PETTA_RELATION_SAFETY_STATIC);

    /* A temporarily unavailable current view must not cache a permanent
     * unsafe answer for a later, fully prepared pure relation. */
    add_compiled_program_equation(program, &home, arena,
        "(= (cache-late-pure) 11)");
    SymbolId late = symbol_intern_cstr(g_symbols, "cache-late-pure");
    cetta_shared_transition_scope_enter();
    assert(petta_program_relation_safety(program, &home, late, 0u) ==
           PETTA_RELATION_SAFETY_UNSAFE);
    cetta_shared_transition_scope_leave();
    PettaProgramRevisionView *fresh = petta_program_revision_view_capture(program, &home);
    assert(fresh);
    cetta_shared_transition_scope_enter();
    assert(petta_program_relation_safety(program, &home, late, 0u) ==
           PETTA_RELATION_SAFETY_STATIC);
    cetta_shared_transition_scope_leave();

    /* An independent data-only Space adds no callable head. Its registration
     * and retirement must not turn the already-certified pure call into a
     * refusal. */
    Space unrelated;
    space_init_with_universe(&unrelated, universe);
    space_add(&unrelated,parse_one(arena,"(cache-unrelated-data 7)"));
    assert(petta_program_synchronize_space(program, &unrelated));
    cetta_shared_transition_scope_enter();
    assert(petta_program_relation_safety(program, &home, late, 0u) ==
           PETTA_RELATION_SAFETY_STATIC);
    cetta_shared_transition_scope_leave();
    petta_program_forget_space(program, &unrelated);
    space_free(&unrelated);
    cetta_shared_transition_scope_enter();
    assert(petta_program_relation_safety(program, &home, late, 0u) ==
           PETTA_RELATION_SAFETY_STATIC);
    cetta_shared_transition_scope_leave();
    petta_program_revision_view_free(fresh);
    petta_program_revision_view_free(view);
    petta_program_free(program);
    space_free(&foreign);
    space_free(&home);
    puts("PASS: safety accounts for callability changes in another Space");
}

typedef struct {
    PettaProgram *program;
    Space *spaces;
    SymbolId *heads;
    const PettaRelationSafety *expected;
    unsigned head_count;
    CettaNameContext names;
    pthread_barrier_t barrier;
    bool reader_ok, writer_ok;
} SafetyCatalogConcurrent;

static void *test_safety_catalog_reader(void *raw) {
    SafetyCatalogConcurrent *test = raw;
    cetta_name_context_install(&test->names);
    cetta_shared_transition_scope_enter();
    pthread_barrier_wait(&test->barrier);
    test->reader_ok = true;
    for (unsigned pass = 0u; pass < 2u; pass++) {
        for (unsigned step = 0u; step < test->head_count; step++) {
            unsigned i = (step * 73u + pass * 17u) % test->head_count;
            for (unsigned s = 0u; s < 2u; s++) {
                for (unsigned arity = 1u; arity <= 2u; arity++) {
                    PettaRelationSafety want = test->expected[(i + s + arity - 1u) % 3u];
                    if (petta_program_relation_safety(test->program, &test->spaces[s],
                                                      test->heads[i], arity) != want)
                        test->reader_ok = false;
                }
            }
            Atom **annotations = NULL;
            size_t annotation_count = 0u;
            if (!petta_program_type_annotation_snapshot(test->program,
                    &annotations, &annotation_count) || annotation_count != 0u)
                test->reader_ok = false;
            free(annotations);
        }
    }
    cetta_shared_transition_scope_leave();
    return NULL;
}

static void *test_safety_catalog_writer(void *raw) {
    SafetyCatalogConcurrent *test = raw;
    cetta_name_context_install(&test->names);
    cetta_shared_transition_scope_enter();
    pthread_barrier_wait(&test->barrier);
    test->writer_ok = true;
    for (unsigned i = 0u; i < 2000u; i++) {
        Space scratch;
        space_init(&scratch);
        if (!petta_program_synchronize_space(test->program, &scratch))
            test->writer_ok = false;
        petta_program_inferred_signatures_reset(test->program, &scratch);
        petta_program_forget_space(test->program, &scratch);
        space_free(&scratch);
    }
    cetta_shared_transition_scope_leave();
    return NULL;
}

static void test_program_safety_cache_scope(
        TermUniverse *universe, Arena *arena) {
    enum { HEADS = 192 };
    const char *bodies[] = {"(id $x)", "(println! $x)", "($x value)"};
    const PettaRelationSafety expected[] = {
        PETTA_RELATION_SAFETY_STATIC,
        PETTA_RELATION_SAFETY_UNSAFE,
        PETTA_RELATION_SAFETY_GUARDED_DYNAMIC,
    };
    PettaProgram *program = petta_program_new();
    assert(program && petta_program_enable_analysis(program));
    Space spaces[2];
    SymbolId heads[HEADS];
    for (unsigned s = 0u; s < 2u; s++) {
        space_init_with_universe(&spaces[s], universe);
        for (unsigned i = 0u; i < HEADS; i++) {
            char name[64], equation[192];
            snprintf(name, sizeof name, "cache-scope-%u", i);
            heads[i] = symbol_intern_cstr(g_symbols, name);
            for (unsigned arity = 1u; arity <= 2u; arity++) {
                snprintf(equation, sizeof equation, "(= (%s $x%s) %s)",
                    name, arity == 2u ? " $y" : "",
                    bodies[(i + s + arity - 1u) % 3u]);
                add_compiled_program_equation(
                    program, &spaces[s], arena, equation);
            }
        }
    }
    /* More inquiries than cache slots, with independent expected answers.
     * Reordering revisits evicted keys and mixes spaces, arities and all
     * three admission outcomes without depending on the cache's hash. */
    for (unsigned pass = 0u; pass < 3u; pass++) {
        for (unsigned step = 0u; step < HEADS; step++) {
            unsigned i = (step * 73u + pass * 17u) % HEADS;
            for (unsigned s = 0u; s < 2u; s++) {
                for (unsigned arity = 1u; arity <= 2u; arity++) {
                    PettaRelationSafety want =
                        expected[(i + s + arity - 1u) % 3u];
                    assert(petta_program_relation_safety(
                        program, &spaces[s], heads[i], arity) == want);
                    assert(petta_program_relation_safety(
                        program, &spaces[s], heads[i], arity) == want);
                }
            }
        }
    }

    /* The same answers must survive cache eviction while other evaluators
     * can observe the program. The views keep the source plans available;
     * a cache miss must not turn a pure relation into an authority refusal. */
    PettaProgramRevisionView *views[2];
    for (unsigned s = 0u; s < 2u; s++) {
        views[s] = petta_program_revision_view_capture(program, &spaces[s]);
        assert(views[s]);
    }
    cetta_shared_transition_scope_enter();
    for (unsigned step = 0u; step < HEADS; step++) {
        unsigned i = (step * 73u + 31u) % HEADS;
        for (unsigned s = 0u; s < 2u; s++) {
            for (unsigned arity = 1u; arity <= 2u; arity++) {
                PettaRelationSafety want = expected[(i + s + arity - 1u) % 3u];
                assert(petta_program_relation_safety(program, &spaces[s],
                                                    heads[i], arity) == want);
            }
        }
    }
    cetta_shared_transition_scope_leave();
    SafetyCatalogConcurrent concurrent = {.program=program, .spaces=spaces,
        .heads=heads, .expected=expected, .head_count=HEADS,
        .names=cetta_name_context_current()};
    assert(pthread_barrier_init(&concurrent.barrier, NULL, 2u) == 0);
    pthread_t reader, writer;
    assert(pthread_create(&reader, NULL, test_safety_catalog_reader, &concurrent) == 0);
    assert(pthread_create(&writer, NULL, test_safety_catalog_writer, &concurrent) == 0);
    assert(pthread_join(reader, NULL) == 0);
    assert(pthread_join(writer, NULL) == 0);
    assert(pthread_barrier_destroy(&concurrent.barrier) == 0);
    assert(concurrent.reader_ok && concurrent.writer_ok);
    for (unsigned s = 0u; s < 2u; s++)
        petta_program_revision_view_free(views[s]);

    Space *space = &spaces[0];
    SymbolId changing = symbol_intern_cstr(g_symbols, "cache-changing");
    Atom *equation = add_compiled_program_equation(program, space, arena,
        "(= (cache-changing $x) (id $x))");
    assert(petta_program_relation_safety(program, space, changing, 1u) ==
           PETTA_RELATION_SAFETY_STATIC);
    SpaceProgramToken before = space_program_token(space);
    space_add(space, parse_one(arena, "(cache-unrelated-data 17)"));
    assert(space_program_token_eq(before, space_program_token(space)));
    assert(petta_program_relation_safety(program, space, changing, 1u) ==
           PETTA_RELATION_SAFETY_STATIC);
    assert(space_remove(space, equation));
    petta_program_note_remove_one(program, space, equation);
    assert(petta_program_relation_safety(program, space, changing, 1u) ==
           PETTA_RELATION_SAFETY_UNSAFE);
    equation = add_compiled_program_equation(program, space, arena,
        "(= (cache-changing $x) (println! $x))");
    assert(petta_program_relation_safety(program, space, changing, 1u) ==
           PETTA_RELATION_SAFETY_UNSAFE);
    assert(space_remove(space, equation));
    petta_program_note_remove_one(program, space, equation);
    add_compiled_program_equation(program, space, arena,
        "(= (cache-changing $x) (id $x))");
    assert(petta_program_relation_safety(program, space, changing, 1u) ==
           PETTA_RELATION_SAFETY_STATIC);

    /* An unavailable source plan is a transient refusal. Installing the
     * plan changes no Space token, but must reopen that classification. */
    Atom *late = parse_one(arena, "(= (cache-late-plan $x) (id $x))");
    CettaCount index = space_length64(space);
    space_add(space, late);
    late = space_get_at64(space, index);
    SymbolId late_head = symbol_intern_cstr(g_symbols, "cache-late-plan");
    before = space_program_token(space);
    assert(petta_program_relation_safety(program, space, late_head, 1u) ==
           PETTA_RELATION_SAFETY_UNSAFE);
    const PettaPlanNode *plan = petta_program_plan_dynamic_add(program, late);
    assert(plan && petta_program_note_add(program, space, late, plan));
    assert(space_program_token_eq(before, space_program_token(space)));
    assert(petta_program_relation_safety(program, space, late_head, 1u) ==
           PETTA_RELATION_SAFETY_STATIC);

    petta_program_free(program);
    space_free(&spaces[1]);
    space_free(&spaces[0]);
    puts("PASS: safety-cache eviction preserves space, arity, revisions and transient refusals");
}

static void frame_prefix_transitions(Arena *arena) {
    enum { SLOTS = 1024 };
    VarId sources[SLOTS];
    for (uint32_t i = 0; i < SLOTS; i++)
        sources[i] = var_id_from_base(i + 1u);
    BindingsFrameSchema *schema = bindings_frame_schema_new(sources, SLOTS);
    assert(schema);
    CETTA_FRAME_IDENTITY_SCOPE(owner);
    CettaFrameIdentity epoch;
    assert(cetta_frame_identity_scope_try(&owner, &epoch));
    Bindings seed;
    bindings_init(&seed);
    assert(bindings_register_complete_frame_schema(&seed, schema, epoch));
    BindingsBuilder builder;
    assert(bindings_builder_init(&builder, &seed));
    uint32_t mark = bindings_builder_save(&builder);
    const unsigned slots[] = {0u, 15u, 16u, 17u, 63u, 64u, 65u, 511u, 1023u};
    Bindings captured;
    bindings_init(&captured);
    for (unsigned i = 0; i < sizeof slots / sizeof slots[0]; i++) {
        unsigned slot = slots[i];
        VarId id = var_epoch_id(sources[slot], epoch);
        Atom *variable = atom_var_with_id(arena, "late-slot", id);
        Atom *number = atom_int(arena, 100u + slot);
        assert(!bindings_lookup_value_id(&builder.current, id).skeleton);
        assert(match_atoms_builder(variable, number, &builder, arena));
        assert(atom_eq(bindings_lookup_value_id(&builder.current, id).skeleton, number));
        assert(!bindings_lookup_value_id(&seed, id).skeleton);
        if (slot == 16u)
            assert(bindings_clone(&captured, &builder.current));
    }
    VarId high = var_epoch_id(sources[SLOTS - 1u], epoch);
    assert(!bindings_lookup_value_id(&captured, high).skeleton);
    assert(bindings_lookup_value_id(&builder.current, high).skeleton);
    Atom *dynamic = bindings_builder_new_variable(&builder, arena, epoch);
    assert(dynamic && !bindings_lookup_value_id(&builder.current, dynamic->var_id).skeleton);
    assert(match_atoms_builder(dynamic, atom_int(arena, 2000), &builder, arena));
    assert(!bindings_lookup_value_id(&captured, dynamic->var_id).skeleton);
    bindings_builder_rollback(&builder, mark);
    for (unsigned i = 0; i < sizeof slots / sizeof slots[0]; i++) {
        VarId id = var_epoch_id(sources[slots[i]], epoch);
        assert(!bindings_lookup_value_id(&builder.current, id).skeleton);
    }
    assert(bindings_lookup_value_id(&captured, var_epoch_id(sources[16], epoch)).skeleton);
    bindings_free(&captured);
    bindings_builder_free(&builder);
    bindings_free(&seed);

    bindings_init(&seed);
    assert(bindings_register_contextual_frame(&seed, sources, SLOTS, epoch));
    assert(bindings_builder_init(&builder, &seed));
    mark = bindings_builder_save(&builder);
    assert(bindings_builder_register_complete_frame_schema(&builder, schema, epoch));
    bindings_builder_rollback(&builder, mark);
    assert(!bindings_lookup_value_id(&builder.current, high).skeleton);
    Atom *variable = atom_var_with_id(arena, "restored-tail", high);
    assert(match_atoms_builder(variable, atom_int(arena, 7), &builder, arena));
    assert(!bindings_lookup_value_id(&seed, high).skeleton);
    bindings_builder_free(&builder);
    bindings_free(&seed);
    bindings_frame_schema_release(schema);
}

static bool test_program_equation_snapshot_lease(
    void *context, Space *space, SymbolId head,
    PettaCandidateSnapshotLease *lease,
    PettaCandidateSnapshotStats *stats) {
    return context && petta_program_candidate_snapshot_lease_profiled(
        context, space, head, lease, stats);
}

static void test_elaborated_functional_pattern_plan(
    TermUniverse *universe, Arena *persistent, Arena *answers) {
    Space space;
    memset(&space, 0xa5, sizeof space);
    space_init_with_universe(&space, universe);
    PettaProgram *program = petta_program_new();
    assert(program);
    const char *equations[] = {
        "(: &self (SpaceOf Atom))",
        "(: plan-alias (-[det]-> $a $b $a))",
        "(= (plan-alias $value $pattern) (let $value $pattern $value))",
        "(function-plan-row 1 one)",
        "(function-plan-row 1 one)",
        "(function-plan-row 2 two)",
    };
    for (size_t index = 0u; index < sizeof equations / sizeof equations[0]; index++)
        add_compiled_program_equation(program, &space, persistent, equations[index]);
    PettaMachineHost host = {
        .context = program,
        .candidate_snapshot_lease = test_program_equation_snapshot_lease,
    };
    const struct {
        const char *query;
        const char *answer;
        size_t count;
    } cases[] = {
        {"(match &self (plan-alias $whole (function-plan-row 1 $label)) $whole)",
         "(function-plan-row 1 one)", 2u},
        {"(match &self (function-plan-row 1 (plan-alias $label one)) $label)",
         "one", 2u},
        {"(match &self (plan-alias $whole (function-plan-row 3 missing)) $whole)",
         NULL, 0u},
    };
    for (size_t index = 0u; index < sizeof cases / sizeof cases[0]; index++) {
        Atom *query = parse_one(answers, cases[index].query);
        const PettaPlanNode *plan = petta_program_plan_current(program, query);
        assert(query && plan);
        Atom *expected = cases[index].answer
            ? parse_one(answers, cases[index].answer) : NULL;
        PettaMachine machine;
        assert(petta_machine_init_with_plan(
            &machine, &space, answers, query, plan, NULL, &host));
        for (size_t result = 0u; result < cases[index].count; result++) {
            Atom *answer = NULL;
            Bindings environment;
            assert(petta_machine_next(&machine, &answer, &environment) ==
                   PETTA_MACHINE_STEP_ANSWER);
            assert(atom_alpha_eq(answer, expected));
            bindings_free(&environment);
        }
        Atom *answer = NULL;
        Bindings environment;
        assert(petta_machine_next(&machine, &answer, &environment) ==
               PETTA_MACHINE_STEP_EXHAUSTED);
        bindings_free(&environment);
        petta_machine_destroy(&machine);
    }
    petta_program_free(program);
    space_free(&space);
    puts("PASS: elaborated functional patterns discard stale template plans and preserve duplicates and refusal");
}

typedef struct {
    PettaProgram *program;
    bool replaced_cons_fact_with_unknown;
} TestUnknownConsFactContext;

static bool test_unknown_cons_fact_snapshot_lease(
    void *context, Space *space, SymbolId head,
    PettaCandidateSnapshotLease *lease,
    PettaCandidateSnapshotStats *stats) {
    TestUnknownConsFactContext *test = context;
    PettaCandidateSnapshotLease source = {0};
    if (!test || !lease ||
        !petta_program_candidate_snapshot_lease_profiled(
            test->program, space, head, &source, stats))
        return false;
    if (source.len > SIZE_MAX / sizeof(*source.items)) {
        petta_program_candidate_snapshot_lease_release(&source);
        return false;
    }
    PettaEquationCandidate *items = source.len
        ? malloc(source.len * sizeof(*items))
        : NULL;
    if (source.len && !items) {
        petta_program_candidate_snapshot_lease_release(&source);
        return false;
    }
    if (source.len)
        memcpy(items, source.items, source.len * sizeof(*items));
    size_t len = source.len;
    petta_program_candidate_snapshot_lease_release(&source);
    for (size_t index = 0u; index < len; index++) {
        if (!items[index].activation_layout.
                lhs_contains_cons_constraint_valid ||
            !items[index].activation_layout.
                lhs_contains_cons_constraint)
            continue;
        assert(items[index].equation &&
               items[index].equation->kind == ATOM_EXPR &&
               items[index].equation->expr.len == 3u);
        Atom *execution = items[index].equation_template
            ? petta_equation_template_syntax(items[index].equation_template)
            : items[index].equation;
        assert(items[index].activation_layout.lhs == execution->expr.elems[1]);
        assert(atom_alpha_eq(execution, items[index].equation));
        items[index].activation_layout.
            lhs_contains_cons_constraint_valid = false;
        items[index].activation_layout.
            lhs_contains_cons_constraint = false;
        test->replaced_cons_fact_with_unknown = true;
    }
    lease->items = items;
    lease->len = len;
    lease->owned_items = items;
    lease->owned_capacity = len;
    return true;
}

static void test_unknown_cons_fact_falls_back(
    TermUniverse *universe, Arena *persistent, Arena *answers) {
    Space space;
    space_init_with_universe(&space, universe);
    PettaProgram *program = petta_program_new();
    assert(program);
    add_compiled_program_equation(
        program, &space, persistent,
        "(= (unknown-cons-fact (cons $head $tail)) shape-nonempty)");
    Atom *query = parse_one(answers, "(unknown-cons-fact (item))");
    const PettaPlanNode *query_plan =
        petta_program_plan_current(program, query);
    assert(query && query_plan);

    TestUnknownConsFactContext context = {
        .program = program,
    };
    PettaMachineHost host = {
        .context = &context,
        .candidate_snapshot_lease = test_unknown_cons_fact_snapshot_lease,
        .measure_stats = true,
    };
    PettaMachine machine;
    assert(petta_machine_init_with_plan(
        &machine, &space, answers, query, query_plan, NULL, &host));
    Atom *answer = NULL;
    Bindings environment;
    bindings_init(&environment);
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_ANSWER);
    assert(context.replaced_cons_fact_with_unknown);
    assert(atom_alpha_eq(
        answer, atom_symbol(answers, "shape-nonempty")));
    bindings_free(&environment);
    PettaMachineStats stats;
    assert(petta_machine_stats(&machine, &stats));
    assert(stats.match_candidate_epoch_views == 0u);
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_EXHAUSTED);
    bindings_free(&environment);
    petta_machine_destroy(&machine);
    petta_program_free(program);
    space_free(&space);
}

static void test_alpha_reconciled_slot_authority(
    TermUniverse *universe, Arena *persistent, Arena *answers) {
    Space space;
    space_init_with_universe(&space, universe);
    PettaProgram *program = petta_program_new();
    assert(program);

    Atom *catalog_equation = add_compiled_program_equation(
        program, &space, persistent,
        "(= (alpha-slot $x $y) (- $x $y))");
    assert(catalog_equation->kind == ATOM_EXPR &&
           catalog_equation->expr.len == 3u);
    Atom *catalog_lhs = catalog_equation->expr.elems[1];
    Atom *catalog_rhs = catalog_equation->expr.elems[2];
    assert(catalog_lhs && catalog_lhs->kind == ATOM_EXPR &&
           catalog_lhs->expr.len == 3u &&
           catalog_rhs && catalog_rhs->kind == ATOM_EXPR &&
           catalog_rhs->expr.len == 3u);
    Atom *x = catalog_lhs->expr.elems[1];
    Atom *y = catalog_lhs->expr.elems[2];
    assert(x && x->kind == ATOM_VAR && y && y->kind == ATOM_VAR);
    assert(space_remove(&space, catalog_equation));
    Atom *live_lhs = atom_expr3(
        persistent, catalog_lhs->expr.elems[0], y, x);
    Atom *live_rhs = atom_expr3(
        persistent, catalog_rhs->expr.elems[0], y, x);
    Atom *live_source = atom_expr3(
        persistent, catalog_equation->expr.elems[0],
        live_lhs, live_rhs);
    assert(live_source);
    space_add(&space, live_source);
    Atom *live_equation = space_get_at64(&space, 0u);
    assert(live_equation);
    assert(!atom_eq(catalog_equation, live_equation));
    assert(atom_alpha_eq(catalog_equation, live_equation));

    SymbolId head = symbol_intern_cstr(g_symbols, "alpha-slot");
    PettaCandidateSnapshotLease lease = {0};
    PettaCandidateSnapshotStats snapshot_stats;
    assert(petta_program_candidate_snapshot_lease_profiled(
        program, &space, head, &lease, &snapshot_stats));
    assert(lease.len == 1u);
    assert(lease.items[0].equation == live_equation);
    assert(lease.items[0].equation_template);
    assert(lease.items[0].rhs_plan);
    Atom *leased_rhs = lease.items[0].equation->expr.elems[2];
    assert(leased_rhs && leased_rhs->kind == ATOM_EXPR &&
           leased_rhs->expr.len == 3u);
    const VarId *template_source_ids = NULL;
    Atom *const *template_source_variables = NULL;
    uint32_t template_variable_count = 0u;
    assert(petta_equation_template_variable_inventory(
        lease.items[0].equation_template,
        &template_source_ids, &template_source_variables,
        &template_variable_count));
    Bindings schema_activation;
    bindings_init(&schema_activation);
    BindingsFrameSchema *equation_schema =
        petta_equation_template_frame_schema(lease.items[0].equation_template);
    assert(equation_schema && template_variable_count == 2u &&
           bindings_frame_schema_source_ids(equation_schema) == template_source_ids);
    assert(bindings_register_complete_frame_schema(
        &schema_activation, equation_schema, (CettaFrameIdentity){719u}));
    VarId retained_source_id = template_source_ids[0];
    const PettaPlanNode *live_rhs_first_plan =
        petta_plan_child(lease.items[0].rhs_plan, 1u);
    const PettaPlanNode *live_rhs_second_plan =
        petta_plan_child(lease.items[0].rhs_plan, 2u);
    assert(live_rhs_first_plan &&
           live_rhs_first_plan->has_equation_variable_slot &&
           live_rhs_first_plan->equation_variable_slot <
               template_variable_count);
    assert(live_rhs_second_plan &&
           live_rhs_second_plan->has_equation_variable_slot &&
           live_rhs_second_plan->equation_variable_slot <
               template_variable_count);
    assert(!var_id_eq(template_source_ids[
               live_rhs_first_plan->equation_variable_slot], leased_rhs->expr.elems[1]->var_id));
    assert(!var_id_eq(template_source_ids[
               live_rhs_second_plan->equation_variable_slot], leased_rhs->expr.elems[2]->var_id));
    (void)template_source_variables;
    assert(snapshot_stats.alpha_equality_checks == 1u);
    petta_program_candidate_snapshot_lease_release(&lease);

    Atom *query = parse_one(persistent, "(alpha-slot 10 3)");
    const PettaPlanNode *query_plan =
        petta_program_plan_current(program, query);
    assert(query && query_plan);
    PettaMachineHost host = {
        .context = program,
        .candidate_snapshot_lease = test_program_equation_snapshot_lease,
        .measure_stats = true,
    };
    PettaMachine machine;
    assert(petta_machine_init_with_plan(
        &machine, &space, answers, query, query_plan, NULL, &host));
    Atom *answer = NULL;
    Bindings environment;
    bindings_init(&environment);
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_ANSWER);
    assert(atom_alpha_eq(answer, parse_one(answers, "7")));
    bindings_free(&environment);
    PettaMachineStats machine_stats;
    assert(petta_machine_stats(&machine, &machine_stats));
    assert(machine_stats.pure_grounded_slot_frame_entries == 1u);
    assert(
        machine_stats.pure_grounded_slot_frame_direct_dispatches == 1u);
    assert(machine_stats.activation_materialization_calls == 0u);
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_EXHAUSTED);
    bindings_free(&environment);
    petta_machine_destroy(&machine);

    petta_program_free(program);
    /* An activation owns the equation inventory even after plan teardown. */
    assert(bindings_frame_schema_len(equation_schema) == 2u &&
           var_id_eq(bindings_frame_schema_source_ids(equation_schema)[0], retained_source_id));
    assert(bindings_add_id(&schema_activation,
        var_epoch_id(retained_source_id, (CettaFrameIdentity){719u}), SYMBOL_ID_NONE, atom_int(answers, 71)));
    BindingValue retained = bindings_lookup_value_id(
        &schema_activation, var_epoch_id(retained_source_id, (CettaFrameIdentity){719u}));
    assert(retained.skeleton && atom_eq(retained.skeleton, atom_int(answers, 71)));
    bindings_free(&schema_activation);
    space_free(&space);
}

static bool admit_test_equation_activation_relation(
        void *context, Space *space,
        SymbolId head, CettaExprLen arity) {
    return context && space && head != SYMBOL_ID_NONE && arity <= 8u;
}

static bool reject_test_equation_activation_relation(
        void *context, Space *space,
        SymbolId head, CettaExprLen arity) {
    return context && space && head != SYMBOL_ID_NONE && arity > 8u;
}

static void test_constructor_slot_frame_plans(
    TermUniverse *universe, Arena *persistent, Arena *answers) {
    PettaProgram *program = petta_program_new();
    assert(program);

    Atom *ascription = parse_one(
        persistent, "(: $value Number)");
    const PettaPlanNode *ascription_plan =
        petta_program_plan_current(program, ascription);
    assert(ascription_plan);
    assert(ascription_plan->role == PETTA_PLAN_DATA);
    assert(ascription_plan->computation.control.operation == CETTA_CONTROL_CONSTRUCT);
    assert(
        ascription_plan->execution ==
        PETTA_PLAN_EXEC_CONSTRUCTOR_SLOTS);
    assert(!ascription_plan->contains_call);

    Atom *if_control = parse_one(
        persistent, "(if True yes no)");
    const PettaPlanNode *if_control_plan =
        petta_program_plan_current(program, if_control);
    assert(if_control_plan);
    assert(if_control_plan->computation.control.operation == CETTA_CONTROL_BRANCH);

    Atom *anonymous_hole = parse_one(
        persistent, "(let $_ (open-producer) kept)");
    const PettaPlanNode *anonymous_hole_plan =
        petta_program_plan_current(program, anonymous_hole);
    assert(anonymous_hole_plan);
    assert(cetta_control_operation_binding_layout(anonymous_hole_plan->computation.control, 1u));
    assert(
        anonymous_hole_plan->continuation ==
        PETTA_PLAN_CONTINUATION_AFTER_ANONYMOUS_HOLE);

    Atom *named_binding = parse_one(
        persistent, "(let $named (open-producer) kept)");
    const PettaPlanNode *named_binding_plan =
        petta_program_plan_current(program, named_binding);
    assert(named_binding_plan);
    assert(
        named_binding_plan->continuation ==
        PETTA_PLAN_CONTINUATION_GENERIC);

    Atom *structured_binding = parse_one(
        persistent, "(let (Box $value) (open-producer) kept)");
    const PettaPlanNode *structured_binding_plan =
        petta_program_plan_current(program, structured_binding);
    assert(structured_binding_plan);
    assert(
        structured_binding_plan->continuation ==
        PETTA_PLAN_CONTINUATION_GENERIC);

    Atom *let_star_control = parse_one(
        persistent, "(let* () ready)");
    const PettaPlanNode *let_star_control_plan =
        petta_program_plan_current(program, let_star_control);
    assert(let_star_control_plan);
    assert(
        let_star_control_plan->computation.control.operation == CETTA_CONTROL_SEQUENCE_MANY);

    Atom *dependent_arrow = parse_one(
        persistent, "(-> (: $value Number) Result)");
    const PettaPlanNode *arrow_plan =
        petta_program_plan_current(program, dependent_arrow);
    assert(arrow_plan);
    assert(arrow_plan->role == PETTA_PLAN_DATA);
    assert(
        arrow_plan->execution ==
        PETTA_PLAN_EXEC_CONSTRUCTOR_SLOTS);
    assert(!arrow_plan->contains_call);

    Atom *active_field = parse_one(
        persistent, "(: $value (+ 1 2))");
    const PettaPlanNode *active_plan =
        petta_program_plan_current(program, active_field);
    assert(active_plan);
    assert(active_plan->role == PETTA_PLAN_DATA);
    assert(
        active_plan->execution ==
        PETTA_PLAN_EXEC_CONSTRUCTOR_SLOTS);
    assert(active_plan->contains_call);
    assert(active_plan->children[2u].role == PETTA_PLAN_STATIC_CALL);

    Atom *ordinary_data = parse_one(
        persistent, "(Pair $value (+ 1 2))");
    const PettaPlanNode *ordinary_plan =
        petta_program_plan_current(program, ordinary_data);
    assert(ordinary_plan);
    assert(ordinary_plan->role == PETTA_PLAN_DATA);
    assert(ordinary_plan->execution == PETTA_PLAN_EXEC_GENERIC);
    assert(ordinary_plan->contains_call);

    Atom *deep_plan_head = parse_one(
        persistent, "deep-plan-box");
    Atom *deep_plan_leaf = parse_one(
        persistent, "deep-plan-leaf");
    Atom *deep_data = test_nest_unary(
        persistent, deep_plan_head, deep_plan_leaf, 4096u);
    const PettaPlanNode *deep_plan =
        petta_program_plan_current(program, deep_data);
    assert(deep_plan);
    assert(!deep_plan->contains_call);
    const PettaPlanNode *deep_cursor = deep_plan;
    for (size_t depth = 0u; depth < 4096u; depth++) {
        assert(deep_cursor->role == PETTA_PLAN_DATA);
        assert(deep_cursor->child_count == 2u);
        assert(deep_cursor->children);
        assert(deep_cursor->children[0u].role == PETTA_PLAN_VALUE);
        deep_cursor = &deep_cursor->children[1u];
    }
    assert(deep_cursor->role == PETTA_PLAN_VALUE);
    assert(deep_cursor->child_count == 0u);

    Atom *pure_grounded = parse_one(
        persistent, "(+ 1 2)");
    const PettaPlanNode *pure_grounded_plan =
        petta_program_plan_current(program, pure_grounded);
    assert(pure_grounded_plan);
    assert(pure_grounded_plan->role == PETTA_PLAN_STATIC_CALL);
    assert(
        pure_grounded_plan->execution ==
        PETTA_PLAN_EXEC_PURE_GROUNDED_SLOTS);
    assert(pure_grounded_plan->plain_scalar_tree);
    assert(pure_grounded_plan->plain_scalar_tree_operations == 1u);
    const PettaDeterministicRegionProgram *pure_grounded_region =
        pure_grounded_plan->deterministic_region;
    assert(pure_grounded_region);
    assert(pure_grounded_region->root_plan == pure_grounded_plan);
    assert(pure_grounded_region->source_node_count == 3u);
    assert(pure_grounded_region->instruction_count == 3u);
    assert(pure_grounded_region->operation_count == 1u);
    assert(pure_grounded_region->maximum_stack == 2u);
    assert(pure_grounded_region->source_nodes[0u].first_child == 1u);
    assert(pure_grounded_region->source_nodes[0u].child_count == 2u);
    assert(
        pure_grounded_region->instructions[0u].kind ==
        PETTA_REGION_SCALAR_LOAD);
    assert(
        pure_grounded_region->instructions[1u].kind ==
        PETTA_REGION_SCALAR_LOAD);
    assert(
        pure_grounded_region->instructions[2u].kind ==
        PETTA_REGION_SCALAR_APPLY);

    Atom *nested_plain_scalar = parse_one(
        persistent, "(< (+ $left 2) (* 3 $right))");
    const PettaPlanNode *nested_plain_scalar_plan =
        petta_program_plan_current(program, nested_plain_scalar);
    assert(nested_plain_scalar_plan);
    assert(nested_plain_scalar_plan->plain_scalar_tree);
    assert(
        nested_plain_scalar_plan->plain_scalar_tree_operations == 3u);
    assert(nested_plain_scalar_plan->role == PETTA_PLAN_STATIC_CALL);
    assert(
        nested_plain_scalar_plan->execution ==
        PETTA_PLAN_EXEC_PURE_GROUNDED_SLOTS);
    assert(nested_plain_scalar_plan->computation.control.operation == CETTA_CONTROL_INVOKE);
    assert(nested_plain_scalar_plan->contains_call);
    const PettaDeterministicRegionProgram *nested_plain_scalar_region =
        nested_plain_scalar_plan->deterministic_region;
    assert(nested_plain_scalar_region);
    assert(nested_plain_scalar_region->source_node_count == 7u);
    assert(nested_plain_scalar_region->instruction_count == 7u);
    assert(nested_plain_scalar_region->operation_count == 3u);
    assert(nested_plain_scalar_region->maximum_stack == 3u);

    /* The Region/Hole compiler is driven by admitted scalar algebra and
     * exact source occurrences, not by any application relation.  Five
     * distinct operator families must share the same physical plan shape. */
    const char *region_hole_sources[] = {
        "(if (> (+ $n 1) 0) yes no)",
        "(if (and (> $n 0) (< $n 10)) yes no)",
        "(if (== (+ $n 1) (* 2 $m)) yes no)",
        "(if (== $left $right) yes no)",
        "(if (or (== $left 1) (>= $right 2)) yes no)",
    };
    for (size_t index = 0u;
         index < sizeof(region_hole_sources) /
                     sizeof(region_hole_sources[0]);
         index++) {
        Atom *region_hole_source = parse_one(
            persistent, region_hole_sources[index]);
        const PettaPlanNode *region_hole_plan =
            petta_program_plan_current(program, region_hole_source);
        assert(region_hole_plan);
        const PettaRegionHoleProgram *region_hole =
            region_hole_plan->region_hole_program;
        assert(region_hole);
        assert(region_hole->root_plan == region_hole_plan);
        assert(
            region_hole->kind ==
            PETTA_REGION_HOLE_BOOLEAN_BRANCH);
        const PettaRegionHoleBooleanProgram *boolean_branch =
            &region_hole->as.boolean_branch;
        assert(boolean_branch->entry_source_child == 1u);
        assert(
            boolean_branch->entry_region ==
            region_hole_plan->children[1u].deterministic_region);
        assert(boolean_branch->branch_count == 2u);
        assert(boolean_branch->branches[0u].source_child == 3u);
        assert(
            boolean_branch->branches[0u].plan ==
            &region_hole_plan->children[3u]);
        assert(boolean_branch->branches[1u].source_child == 2u);
        assert(
            boolean_branch->branches[1u].plan ==
            &region_hole_plan->children[2u]);
    }

    Atom *open_region_hole = parse_one(
        persistent, "(if (open-scalar $left) yes no)");
    const PettaPlanNode *open_region_hole_plan =
        petta_program_plan_current(program, open_region_hole);
    assert(open_region_hole_plan);
    assert(!open_region_hole_plan->region_hole_program);

    Atom *two_argument_if = parse_one(
        persistent, "(if (> $left 0) yes)");
    const PettaPlanNode *two_argument_if_plan =
        petta_program_plan_current(program, two_argument_if);
    assert(two_argument_if_plan);
    assert(!two_argument_if_plan->region_hole_program);

    Atom *open_scalar_relation = parse_one(
        persistent, "(< (open-scalar $left) 2)");
    const PettaPlanNode *open_scalar_relation_plan =
        petta_program_plan_current(program, open_scalar_relation);
    assert(open_scalar_relation_plan);
    assert(!open_scalar_relation_plan->plain_scalar_tree);
    assert(!open_scalar_relation_plan->deterministic_region);

    Atom *unlicensed_scalar_operator = parse_one(
        persistent, "(/ $left 2)");
    const PettaPlanNode *unlicensed_scalar_operator_plan =
        petta_program_plan_current(program, unlicensed_scalar_operator);
    assert(unlicensed_scalar_operator_plan);
    assert(!unlicensed_scalar_operator_plan->plain_scalar_tree);
    assert(!unlicensed_scalar_operator_plan->deterministic_region);

    Atom *plus_head = parse_one(persistent, "+");
    Atom *one_leaf = parse_one(persistent, "1");
    enum { LARGE_SCALAR_REGION_OPERATIONS = 257u };
    Atom *large_scalar = one_leaf;
    for (size_t index = 0u;
         index < LARGE_SCALAR_REGION_OPERATIONS; index++) {
        large_scalar = atom_expr3(
            persistent, plus_head, large_scalar, one_leaf);
        assert(large_scalar);
    }
    const PettaPlanNode *large_scalar_plan =
        petta_program_plan_current(program, large_scalar);
    assert(large_scalar_plan);
    assert(large_scalar_plan->plain_scalar_tree);
    assert(
        large_scalar_plan->plain_scalar_tree_operations ==
        LARGE_SCALAR_REGION_OPERATIONS);
    assert(large_scalar_plan->deterministic_region);
    assert(
        large_scalar_plan->deterministic_region->operation_count ==
        LARGE_SCALAR_REGION_OPERATIONS);
    assert(
        large_scalar_plan->deterministic_region->source_node_count ==
        LARGE_SCALAR_REGION_OPERATIONS * 2u + 1u);
    assert(
        large_scalar_plan->deterministic_region->instruction_count ==
        LARGE_SCALAR_REGION_OPERATIONS * 2u + 1u);

    Atom *partial_grounded = parse_one(
        persistent, "(+ 1)");
    const PettaPlanNode *partial_grounded_plan =
        petta_program_plan_current(program, partial_grounded);
    assert(partial_grounded_plan);
    assert(
        partial_grounded_plan->execution ==
        PETTA_PLAN_EXEC_PURE_GROUNDED_SLOTS);

    Space execution_space;
    space_init_with_universe(&execution_space, universe);
    add_indexed_program_equation(
        program, &execution_space, persistent,
        "(= (slot-relation $value) $value)");
    Atom *relation_call = parse_one(
        persistent, "(slot-relation ready-value)");
    const PettaPlanNode *relation_plan =
        petta_program_plan_current(program, relation_call);
    assert(relation_plan);
    assert(relation_plan->role == PETTA_PLAN_STATIC_CALL);
    assert(relation_plan->computation.control.operation == CETTA_CONTROL_INVOKE);
    assert(
        relation_plan->execution ==
        PETTA_PLAN_EXEC_RELATION_SLOTS);

    Atom *active_relation_call = parse_one(
        persistent, "(slot-relation (+ 1 2))");
    const PettaPlanNode *active_relation_plan =
        petta_program_plan_current(program, active_relation_call);
    assert(active_relation_plan);
    assert(active_relation_plan->role == PETTA_PLAN_STATIC_CALL);
    assert(active_relation_plan->contains_call);
    assert(
        active_relation_plan->execution ==
        PETTA_PLAN_EXEC_RELATION_SLOTS);
    assert(active_relation_plan->relation_head_admitted);

    Atom *nested_active_relation_call = parse_one(
        persistent, "(slot-relation (Box (+ 1 2)))");
    const PettaPlanNode *nested_active_relation_plan =
        petta_program_plan_current(
            program, nested_active_relation_call);
    assert(nested_active_relation_plan);
    assert(nested_active_relation_plan->contains_call);
    assert(
        nested_active_relation_plan->children[1u].role ==
        PETTA_PLAN_DATA);
    assert(
        nested_active_relation_plan->children[1u]
            .children[1u].role == PETTA_PLAN_STATIC_CALL);

    add_compiled_program_equation(
        program, &execution_space, persistent,
        "(= (value-subtree-frame $payload) "
        "   (slot-relation (Box $payload)))");
    Atom *value_subtree_query = parse_one(
        persistent,
        "(value-subtree-frame $value-subtree-input)");
    const PettaPlanNode *value_subtree_query_plan =
        petta_program_plan_current(program, value_subtree_query);
    assert(value_subtree_query && value_subtree_query_plan);

    Atom *active_intrinsic_call = parse_one(
        persistent, "(call (+ 1 2))");
    const PettaPlanNode *active_intrinsic_plan =
        petta_program_plan_current(program, active_intrinsic_call);
    assert(active_intrinsic_plan);
    assert(active_intrinsic_plan->contains_call);
    assert(!active_intrinsic_plan->relation_head_admitted);
    assert(
        active_intrinsic_plan->execution ==
        PETTA_PLAN_EXEC_GENERIC);

    add_compiled_program_equation(
        program, &execution_space, persistent,
        "(= (active-relation-frame $value) "
        "   (slot-relation (+ 1 2)))");
    Atom *activation_relation_query = parse_one(
        persistent,
        "(active-relation-frame $activation-relation-input)");
    const PettaPlanNode *activation_relation_query_plan =
        petta_program_plan_current(
            program, activation_relation_query);
    assert(activation_relation_query_plan);

    add_compiled_program_equation(
        program, &execution_space, persistent,
        "(= (scalar-segment-seed) 2)");
    add_compiled_program_equation(
        program, &execution_space, persistent,
        "(= (nested-scalar-argument-frame $value)"
        "   (let* (($seed (scalar-segment-seed)))"
        "     (slot-relation (+ (- $value 1) (* $seed 1)))))");
    add_compiled_program_equation(
        program, &execution_space, persistent,
        "(= (nested-scalar-argument-frame $value) (empty))");
    Atom *nested_scalar_argument_query = parse_one(
        persistent, "(nested-scalar-argument-frame 4)");
    const PettaPlanNode *nested_scalar_argument_query_plan =
        petta_program_plan_current(
            program, nested_scalar_argument_query);
    assert(nested_scalar_argument_query_plan);

    add_compiled_program_equation(
        program, &execution_space, persistent,
        "(= (division-scalar-argument-frame $value)"
        "   (let* (($denominator (scalar-segment-seed)))"
        "     (slot-relation (/ $value $denominator))))");
    add_compiled_program_equation(
        program, &execution_space, persistent,
        "(= (division-scalar-argument-frame $value) (empty))");
    Atom *division_scalar_argument_query = parse_one(
        persistent, "(division-scalar-argument-frame 4)");
    const PettaPlanNode *division_scalar_argument_query_plan =
        petta_program_plan_current(
            program, division_scalar_argument_query);
    assert(division_scalar_argument_query_plan);

    add_compiled_program_equation(
        program, &execution_space, persistent,
        "(= (two-answer $value) $value)");
    add_compiled_program_equation(
        program, &execution_space, persistent,
        "(= (two-answer $value) $value)");
    add_compiled_program_equation(
        program, &execution_space, persistent,
        "(= (open-scalar-boundary $value)"
        "   (let* (($seed-value (scalar-segment-seed)))"
        "     (slot-relation (two-answer $seed-value))))");
    add_compiled_program_equation(
        program, &execution_space, persistent,
        "(= (open-scalar-boundary $value) (empty))");
    Atom *open_scalar_boundary_query = parse_one(
        persistent, "(open-scalar-boundary seed)");
    const PettaPlanNode *open_scalar_boundary_query_plan =
        petta_program_plan_current(
            program, open_scalar_boundary_query);
    assert(open_scalar_boundary_query_plan);

    add_compiled_program_equation(
        program, &execution_space, persistent,
        "(= (active-pure-frame $value) "
        "   (+ (+ 1 1) 2))");
    Atom *activation_pure_query = parse_one(
        persistent,
        "(active-pure-frame $activation-pure-input)");
    const PettaPlanNode *activation_pure_query_plan =
        petta_program_plan_current(program, activation_pure_query);
    assert(activation_pure_query_plan);

    add_compiled_program_equation(
        program, &execution_space, persistent,
        "(= (active-partial-frame $value) (+ (+ 1 1)))");
    Atom *activation_partial_query = parse_one(
        persistent,
        "(active-partial-frame $activation-partial-input)");
    const PettaPlanNode *activation_partial_query_plan =
        petta_program_plan_current(program, activation_partial_query);
    assert(activation_partial_query_plan);

    Atom *stale_equation = add_compiled_program_equation(
        program, &execution_space, persistent,
        "(= (stale-machine-call $value) should-not-run)");
    Atom *stale_query = parse_one(
        persistent, "(stale-machine-call (+ 1 2))");
    const PettaPlanNode *stale_query_plan =
        petta_program_plan_current(program, stale_query);
    assert(stale_query_plan);
    assert(stale_query_plan->role == PETTA_PLAN_STATIC_CALL);
    assert(space_remove(&execution_space, stale_equation));
    petta_program_note_remove_one(
        program, &execution_space, stale_equation);

    PettaMachineHost activation_host = {
        .context = program,
        .candidate_snapshot_lease =
            test_program_equation_snapshot_lease,
        .equation_activation_relation_admissible =
            admit_test_equation_activation_relation,
        .measure_stats = true,
    };
    PettaMachine machine;
    assert(petta_machine_init_with_plan(
        &machine, &execution_space, answers,
        ascription, ascription_plan, NULL, NULL));
    Atom *answer = NULL;
    Bindings environment;
    bindings_init(&environment);
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_ANSWER);
    assert(atom_alpha_eq(answer, ascription));
    bindings_free(&environment);
    PettaMachineStats stats;
    assert(petta_machine_stats(&machine, &stats));
    assert(stats.constructor_slot_frame_entries == 1u);
    assert(
        stats.constructor_slot_frame_direct_unifications == 1u);
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_EXHAUSTED);
    bindings_free(&environment);
    petta_machine_destroy(&machine);

    Bindings value_subtree_environment;
    bindings_init(&value_subtree_environment);
    assert(bindings_add_var(
        &value_subtree_environment,
        value_subtree_query->expr.elems[1],
        parse_one(persistent, "(+ 1 2)")));
    assert(petta_machine_init_with_plan(
        &machine, &execution_space, answers,
        value_subtree_query, value_subtree_query_plan,
        &value_subtree_environment, &activation_host));
    bindings_init(&environment);
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_ANSWER);
    assert(atom_alpha_eq(
        answer, parse_one(answers, "(Box 3)")));
    bindings_free(&environment);
    assert(petta_machine_stats(&machine, &stats));
    assert(stats.relation_slot_frame_entries == 2u);
    assert(stats.activation_materialization_calls == 0u);
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_EXHAUSTED);
    bindings_free(&environment);
    petta_machine_destroy(&machine);
    bindings_free(&value_subtree_environment);

    assert(petta_machine_init_with_plan(
        &machine, &execution_space, answers,
        activation_relation_query,
        activation_relation_query_plan, NULL,
        &activation_host));
    bindings_init(&environment);
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_ANSWER);
    assert(atom_alpha_eq(answer, parse_one(answers, "3")));
    bindings_free(&environment);
    assert(petta_machine_stats(&machine, &stats));
    /* Ordinary execution materializes the outer RHS, so only the resolved
     * inner relation enters a slot frame.  The certified activation path
     * instead keeps a partial outer frame while its callable operand runs;
     * the resolved inner relation is the second frame. */
    const char *activation_setting = getenv(
        "CETTA_PETTA_EQUATION_BODY_ACTIVATION");
    bool activation_enabled = !activation_setting ||
        (activation_setting[0] != '\0' &&
         strcmp(activation_setting, "0") != 0 &&
         strcmp(activation_setting, "false") != 0 &&
         strcmp(activation_setting, "off") != 0);
    assert(stats.relation_slot_frame_entries ==
           (activation_enabled ? 2u : 1u));
    assert(stats.relation_slot_operands_reused == 1u);
    assert(stats.pure_grounded_slot_frame_entries == 1u);
    assert(stats.activation_materialization_calls == 0u);
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_EXHAUSTED);
    bindings_free(&environment);
    petta_machine_destroy(&machine);

    PettaMachineHost scalar_segment_host = activation_host;
    scalar_segment_host.unlimited_transition_budget = true;
    assert(petta_machine_init_with_plan(
        &machine, &execution_space, answers,
        nested_scalar_argument_query,
        nested_scalar_argument_query_plan, NULL,
        &scalar_segment_host));
    bindings_init(&environment);
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_ANSWER);
    assert(atom_alpha_eq(answer, parse_one(answers, "5")));
    bindings_free(&environment);
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_EXHAUSTED);
    bindings_free(&environment);
    assert(petta_machine_stats(&machine, &stats));
    /* This query is closed, so it uses the isolated matcher and does not
     * keep a contextual activation frame. */
    (void)activation_enabled;
    assert(stats.activation_scalar_argument_segment_attempts == 0u);
    assert(stats.activation_scalar_argument_segment_commits == 0u);
    assert(stats.activation_scalar_argument_segment_declines == 0u);
    assert(stats.activation_scalar_argument_segment_operations == 0u);
    petta_machine_destroy(&machine);

    PettaMachineHost finite_scalar_segment_host = scalar_segment_host;
    finite_scalar_segment_host.unlimited_transition_budget = false;

    /* A scalar result resumed after an open producer uses the same operation
     * program as an argument region. Finite fuel retains intermediate goals. */
    add_compiled_program_equation(
        program, &execution_space, persistent,
        "(= (whole-scalar-result $x)"
        "   (let* (($y (scalar-segment-seed)))"
        "     (+ (- $x 1) (* $y 2))))");
    add_compiled_program_equation(
        program, &execution_space, persistent,
        "(= (whole-scalar-result $x) (empty))");
    Atom *whole_scalar_query = parse_one(answers, "(whole-scalar-result 4)");
    const PettaPlanNode *whole_scalar_plan =
        petta_program_plan_current(program, whole_scalar_query);
    uint64_t scalar_result_transitions[2];
    for (size_t metered = 0u; metered < 2u; metered++) {
        assert(petta_machine_init_with_plan(
            &machine, &execution_space, answers,
            whole_scalar_query, whole_scalar_plan, NULL,
            metered ? &finite_scalar_segment_host : &scalar_segment_host));
        bindings_init(&environment);
        assert(petta_machine_next(&machine, &answer, &environment) ==
               PETTA_MACHINE_STEP_ANSWER);
        assert(atom_alpha_eq(answer, parse_one(answers, "7")));
        bindings_free(&environment);
        assert(petta_machine_next(&machine, &answer, &environment) ==
               PETTA_MACHINE_STEP_EXHAUSTED);
        bindings_free(&environment);
        assert(petta_machine_stats(&machine, &stats));
        scalar_result_transitions[metered] = stats.transitions;
        petta_machine_destroy(&machine);
    }
    /* Closed calls use the isolated matcher in both budgets, so the
     * activation segment no longer removes transitions. */
    assert(scalar_result_transitions[0] == scalar_result_transitions[1]);

    assert(petta_machine_init_with_plan(
        &machine, &execution_space, answers,
        nested_scalar_argument_query,
        nested_scalar_argument_query_plan, NULL,
        &finite_scalar_segment_host));
    bindings_init(&environment);
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_ANSWER);
    assert(atom_alpha_eq(answer, parse_one(answers, "5")));
    bindings_free(&environment);
    assert(petta_machine_stats(&machine, &stats));
    assert(stats.activation_scalar_argument_segment_attempts == 0u);
    assert(stats.activation_scalar_argument_segment_commits == 0u);
    assert(stats.activation_scalar_argument_segment_declines == 0u);
    petta_machine_destroy(&machine);

    assert(petta_machine_init_with_plan(
        &machine, &execution_space, answers,
        division_scalar_argument_query,
        division_scalar_argument_query_plan, NULL,
        &scalar_segment_host));
    bindings_init(&environment);
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_ANSWER);
    assert(atom_alpha_eq(answer, parse_one(answers, "2")));
    bindings_free(&environment);
    assert(petta_machine_stats(&machine, &stats));
    assert(stats.activation_scalar_argument_segment_attempts == 0u);
    assert(stats.activation_scalar_argument_segment_commits == 0u);
    assert(stats.activation_scalar_argument_segment_declines == 0u);
    petta_machine_destroy(&machine);

    assert(petta_machine_init_with_plan(
        &machine, &execution_space, answers,
        open_scalar_boundary_query,
        open_scalar_boundary_query_plan, NULL,
        &scalar_segment_host));
    for (size_t index = 0u; index < 2u; index++) {
        bindings_init(&environment);
        assert(petta_machine_next(
                   &machine, &answer, &environment) ==
               PETTA_MACHINE_STEP_ANSWER);
        assert(atom_alpha_eq(
            answer, atom_int(answers, 2)));
        bindings_free(&environment);
    }
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_EXHAUSTED);
    bindings_free(&environment);
    assert(petta_machine_stats(&machine, &stats));
    /* The call arguments are ground. Branching inside the body does not
     * make the call open, so the contextual segment stays unused. */
    assert(stats.activation_scalar_argument_segment_attempts == 0u);
    assert(stats.activation_scalar_argument_segment_commits == 0u);
    assert(stats.activation_scalar_argument_segment_declines == 0u);
    petta_machine_destroy(&machine);

    PettaMachineHost rejected_activation_host = activation_host;
    rejected_activation_host.equation_activation_relation_admissible =
        reject_test_equation_activation_relation;
    assert(petta_machine_init_with_plan(
        &machine, &execution_space, answers,
        activation_relation_query,
        activation_relation_query_plan, NULL,
        &rejected_activation_host));
    bindings_init(&environment);
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_ANSWER);
    assert(atom_alpha_eq(answer, parse_one(answers, "3")));
    bindings_free(&environment);
    assert(petta_machine_stats(&machine, &stats));
    assert(stats.relation_slot_frame_entries == 1u);
    assert(stats.relation_slot_operands_reused == 1u);
    assert(stats.pure_grounded_slot_frame_entries == 1u);
    assert(stats.activation_materialization_calls == 0u);
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_EXHAUSTED);
    bindings_free(&environment);
    petta_machine_destroy(&machine);

    assert(petta_machine_init_with_plan(
        &machine, &execution_space, answers,
        nested_active_relation_call,
        nested_active_relation_plan, NULL, NULL));
    bindings_init(&environment);
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_ANSWER);
    assert(atom_alpha_eq(
        answer, parse_one(answers, "(Box 3)")));
    bindings_free(&environment);
    assert(petta_machine_stats(&machine, &stats));
    assert(stats.relation_slot_frame_entries == 0u);
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_EXHAUSTED);
    bindings_free(&environment);
    petta_machine_destroy(&machine);

    assert(petta_machine_init_with_plan(
        &machine, &execution_space, answers,
        activation_pure_query,
        activation_pure_query_plan, NULL,
        &activation_host));
    bindings_init(&environment);
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_ANSWER);
    assert(atom_alpha_eq(answer, parse_one(answers, "4")));
    bindings_free(&environment);
    assert(petta_machine_stats(&machine, &stats));
    assert(stats.activation_materialization_calls == 0u);
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_EXHAUSTED);
    bindings_free(&environment);
    petta_machine_destroy(&machine);

    assert(petta_machine_init_with_plan(
        &machine, &execution_space, answers,
        activation_partial_query,
        activation_partial_query_plan, NULL,
        &activation_host));
    bindings_init(&environment);
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_ANSWER);
    {
        Atom *base = NULL;
        Atom *arguments = NULL;
        assert(petta_semantics_partial_view(answer, &base, &arguments));
        assert(atom_eq(base, parse_one(answers, "+")));
        assert(atom_eq(arguments, parse_one(answers, "(2)")));
        assert(!atom_eq(answer, parse_one(answers, "(partial + (2))")));
    }
    bindings_free(&environment);
    assert(petta_machine_stats(&machine, &stats));
    /* Ordinary execution materializes the equation RHS before this metric's
     * boundary.  The optional activation path keeps the source paired with
     * its frame and performs one explicit fallback materialization here. */
    assert(stats.activation_materialization_calls ==
           (activation_enabled ? 1u : 0u));
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_EXHAUSTED);
    bindings_free(&environment);
    petta_machine_destroy(&machine);

    assert(petta_machine_init_with_plan(
        &machine, &execution_space, answers,
        stale_query, stale_query_plan, NULL,
        &activation_host));
    bindings_init(&environment);
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_ANSWER);
    assert(atom_alpha_eq(answer, stale_query));
    bindings_free(&environment);
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_EXHAUSTED);
    bindings_free(&environment);
    petta_machine_destroy(&machine);

    assert(petta_machine_init_with_plan(
        &machine, &execution_space, answers,
        pure_grounded, pure_grounded_plan, NULL, NULL));
    bindings_init(&environment);
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_ANSWER);
    assert(atom_alpha_eq(answer, parse_one(answers, "3")));
    bindings_free(&environment);
    assert(petta_machine_stats(&machine, &stats));
    assert(stats.pure_grounded_slot_frame_entries == 1u);
    assert(
        stats.pure_grounded_slot_frame_direct_dispatches == 1u);
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_EXHAUSTED);
    bindings_free(&environment);
    petta_machine_destroy(&machine);

    assert(petta_machine_init_with_plan(
        &machine, &execution_space, answers,
        partial_grounded, partial_grounded_plan, NULL, NULL));
    bindings_init(&environment);
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_ANSWER);
    {
        Atom *base = NULL;
        Atom *arguments = NULL;
        assert(petta_semantics_partial_view(answer, &base, &arguments));
        assert(atom_eq(base, parse_one(answers, "+")));
        assert(atom_eq(arguments, parse_one(answers, "(1)")));
        assert(!atom_eq(answer, parse_one(answers, "(partial + (1))")));
    }
    bindings_free(&environment);
    assert(petta_machine_stats(&machine, &stats));
    assert(stats.pure_grounded_slot_frame_entries == 0u);
    assert(
        stats.pure_grounded_slot_frame_direct_dispatches == 0u);
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_EXHAUSTED);
    bindings_free(&environment);
    petta_machine_destroy(&machine);

    assert(petta_machine_init_with_plan(
        &machine, &execution_space, answers,
        relation_call, relation_plan, NULL, NULL));
    bindings_init(&environment);
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_ANSWER);
    assert(atom_alpha_eq(
        answer, parse_one(answers, "ready-value")));
    bindings_free(&environment);
    assert(petta_machine_stats(&machine, &stats));
    assert(stats.relation_slot_frame_entries == 1u);
    assert(stats.relation_slot_operands_reused == 1u);
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_EXHAUSTED);
    bindings_free(&environment);
    petta_machine_destroy(&machine);

    assert(petta_machine_init_with_plan(
        &machine, &execution_space, answers,
        active_relation_call, active_relation_plan, NULL, NULL));
    bindings_init(&environment);
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_ANSWER);
    assert(atom_alpha_eq(answer, parse_one(answers, "3")));
    bindings_free(&environment);
    assert(petta_machine_stats(&machine, &stats));
    assert(stats.relation_slot_frame_entries == 0u);
    assert(stats.relation_slot_operands_reused == 0u);
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_EXHAUSTED);
    bindings_free(&environment);
    petta_machine_destroy(&machine);

    assert(petta_machine_init_with_plan(
        &machine, &execution_space, answers,
        active_field, active_plan, NULL, NULL));
    bindings_init(&environment);
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_ANSWER);
    assert(atom_alpha_eq(
        answer, parse_one(answers, "(: $value 3)")));
    bindings_free(&environment);
    assert(petta_machine_stats(&machine, &stats));
    assert(stats.constructor_slot_frame_entries == 1u);
    assert(
        stats.constructor_slot_frame_direct_unifications == 0u);
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_EXHAUSTED);
    bindings_free(&environment);
    petta_machine_destroy(&machine);

    space_free(&execution_space);

    petta_program_free(program);
}

static void test_program_equation_template_c0(
    TermUniverse *universe, Arena *persistent) {
    Space space;
    space_init_with_universe(&space, universe);
    PettaProgram *program = petta_program_new();
    assert(program);
    add_indexed_program_equation(
        program, &space, persistent,
        "(= (equation-template-c0 pair $x $x) (answer $x))");
    add_indexed_program_equation(
        program, &space, persistent,
        "(= (equation-template-c0-local $x) $rhs-local)");

    SymbolId head = symbol_intern_cstr(g_symbols, "equation-template-c0");
    PettaEquationCandidate *candidates = NULL;
    size_t candidate_count = 0u;
    assert(petta_program_candidate_snapshot(
        program, &space, head, &candidates, &candidate_count));
    assert(candidate_count == 1u);
    assert(candidates[0].equation_template_c0);
    assert(candidates[0].activation_layout.lhs);
    assert(candidates[0].activation_layout.rhs);
    assert(candidates[0].activation_layout.static_variable_count == 1u);
    assert(candidates[0].activation_layout.
               lhs_contains_cons_constraint_valid);
    assert(!candidates[0].activation_layout.lhs_contains_cons_constraint);

    CettaGsltGroundDenseWorkspaceV1 workspace;
    cetta_gslt_ground_dense_workspace_init_v1(&workspace);
    Arena result_arena;
    arena_init(&result_arena);
    Atom *result = NULL;
    assert(petta_equation_template_c0_apply(
               candidates[0].equation_template_c0, &workspace,
               parse_one(persistent, "(equation-template-c0 pair 7 7)"),
               &result_arena, &result) == PETTA_EQUATION_TEMPLATE_C0_MATCH);
    assert(atom_alpha_eq(
        result, parse_one(persistent, "(answer 7)")));
    result = NULL;
    assert(petta_equation_template_c0_apply(
               candidates[0].equation_template_c0, &workspace,
               parse_one(persistent, "(equation-template-c0 pair 7 8)"),
               &result_arena, &result) == PETTA_EQUATION_TEMPLATE_C0_MISMATCH);
    assert(!result);
    assert(petta_equation_template_c0_apply(
               candidates[0].equation_template_c0, &workspace,
               parse_one(persistent, "(equation-template-c0 pair $q $q)"),
               &result_arena, &result) ==
           PETTA_EQUATION_TEMPLATE_C0_NOT_APPLICABLE);
    free(candidates);

    SymbolId local_head =
        symbol_intern_cstr(g_symbols, "equation-template-c0-local");
    candidates = NULL;
    candidate_count = 0u;
    assert(petta_program_candidate_snapshot(
        program, &space, local_head, &candidates, &candidate_count));
    assert(candidate_count == 1u);
    assert(!candidates[0].equation_template_c0);
    free(candidates);

    arena_free(&result_arena);
    cetta_gslt_ground_dense_workspace_free_v1(&workspace);
    petta_program_free(program);
    space_free(&space);
}

static uint32_t assert_open_pattern_linear_subtree(
        const CettaOpenPatternPlan *plan,
        const CettaOpenPatternInstruction *program,
        uint32_t program_len, uint32_t *cursor) {
    assert(plan && program && cursor && *cursor < program_len);
    uint32_t root = (*cursor)++;
    assert(program[root].source == plan->source);
    assert(program[root].variable_mask == plan->variable_mask);
    assert(plan->source);
    assert(plan->kind == plan->source->kind);
    if (plan->kind == ATOM_EXPR) {
        assert(plan->child_count == plan->source->expr.len);
        assert(plan->child_count == 0u || plan->children);
        for (CettaExprIndex child = 0u;
             child < plan->child_count; child++) {
            assert(plan->children[child].source ==
                   plan->source->expr.elems[child]);
            (void)assert_open_pattern_linear_subtree(
                &plan->children[child], program,
                program_len, cursor);
        }
    }
    assert(*cursor > root);
    assert(program[root].subtree_span == *cursor - root);
    return program[root].subtree_span;
}

static void assert_open_pattern_linear_program(
        const CettaOpenPatternPlan *plan) {
    assert(plan && plan->linear_program &&
           plan->linear_program_len > 0u);
    uint32_t cursor = 0u;
    uint32_t span = assert_open_pattern_linear_subtree(
        plan, plan->linear_program,
        plan->linear_program_len, &cursor);
    assert(cursor == plan->linear_program_len);
    assert(span == plan->linear_program_len);
}

static void test_open_pattern_support_certificate(
    TermUniverse *universe, Arena *persistent) {
        CETTA_FRAME_IDENTITY_SCOPE(frame_identity_scope);
    Space space;
    space_init_with_universe(&space, universe);
    PettaProgram *program = petta_program_new();
    assert(program);

    add_indexed_program_equation(
        program, &space, persistent,
        "(= (support-plan (SupportWrap $x $y $x)) support-ok)");
    SymbolId support_head =
        symbol_intern_cstr(g_symbols, "support-plan");
    PettaEquationCandidate *candidates = NULL;
    size_t candidate_count = 0u;
    assert(petta_program_candidate_snapshot(
        program, &space, support_head,
        &candidates, &candidate_count));
    assert(candidate_count == 1u);
    assert(candidates[0].equation_template);
    const VarId *source_ids = NULL;
    Atom *const *source_variables = NULL;
    uint32_t variable_count = 0u;
    assert(petta_equation_template_variable_inventory(
        candidates[0].equation_template,
        &source_ids, &source_variables, &variable_count));
    assert(variable_count == 2u);
    const CettaOpenPatternPlan *support_plan =
        petta_equation_template_lhs_match_plan(
            candidates[0].equation_template);
    assert(support_plan);
    assert(support_plan->source ==
           candidates[0].activation_layout.lhs);
    assert(support_plan->variable_ids == source_ids);
    assert(support_plan->variable_mask == UINT64_C(3));
    assert(support_plan->child_count == 2u);
    assert(support_plan->children[0].variable_mask == 0u);
    assert(support_plan->children[1].variable_mask == UINT64_C(3));
    assert_open_pattern_linear_program(support_plan);
    (void)source_variables;

    CettaFrameIdentity support_epoch = CETTA_FRAME_IDENTITY_NONE;
    assert(cetta_frame_identity_scope_try(&frame_identity_scope, &support_epoch));
    Atom *support_query = parse_one(persistent, "(support-plan $q)");
    BindingsBuilder support_bindings;
    assert(bindings_builder_init(&support_bindings, NULL));
    assert(match_atoms_epoch_builder_rule_local_planned(
        support_query, candidates[0].activation_layout.lhs,
        support_plan, &support_bindings, persistent, support_epoch));
    assert(!bindings_has_loop(&support_bindings.current));
    BindingsBuilder support_linear;
    assert(bindings_builder_init(&support_linear, NULL));
    assert(match_atoms_epoch_builder_rule_local_linear(
        support_query, candidates[0].activation_layout.lhs,
        support_plan, &support_linear, persistent, support_epoch));
    assert(!bindings_has_loop(&support_linear.current));
    assert(bindings_eq(
        &support_bindings.current, &support_linear.current));
    bindings_builder_free(&support_linear);
    bindings_builder_free(&support_bindings);
    free(candidates);

    add_indexed_program_equation(
        program, &space, persistent,
        "(= (support-cycle $x (SupportWrap $x)) support-cycle-ok)");
    SymbolId cycle_head =
        symbol_intern_cstr(g_symbols, "support-cycle");
    candidates = NULL;
    candidate_count = 0u;
    assert(petta_program_candidate_snapshot(
        program, &space, cycle_head,
        &candidates, &candidate_count));
    assert(candidate_count == 1u);
    assert(candidates[0].equation_template);
    const CettaOpenPatternPlan *cycle_plan =
        petta_equation_template_lhs_match_plan(
            candidates[0].equation_template);
    assert(cycle_plan);
    assert_open_pattern_linear_program(cycle_plan);
    CettaFrameIdentity cycle_epoch = CETTA_FRAME_IDENTITY_NONE;
    assert(cetta_frame_identity_scope_try(&frame_identity_scope, &cycle_epoch));
    Atom *cycle_query =
        parse_one(persistent, "(support-cycle $q $q)");
    BindingsBuilder cycle_bindings;
    assert(bindings_builder_init(&cycle_bindings, NULL));
    /* The closing edge is refused at the bind by both matchers, and a
     * refused match leaves the branch as it found it. */
    assert(!match_atoms_epoch_builder_rule_local_planned(
        cycle_query, candidates[0].activation_layout.lhs,
        cycle_plan, &cycle_bindings, persistent, cycle_epoch));
    assert(!bindings_has_loop(&cycle_bindings.current));
    BindingsBuilder cycle_linear;
    assert(bindings_builder_init(&cycle_linear, NULL));
    assert(!match_atoms_epoch_builder_rule_local_linear(
        cycle_query, candidates[0].activation_layout.lhs,
        cycle_plan, &cycle_linear, persistent, cycle_epoch));
    assert(!bindings_has_loop(&cycle_linear.current));
    assert(bindings_eq(
        &cycle_bindings.current, &cycle_linear.current));
    bindings_builder_free(&cycle_linear);
    bindings_builder_free(&cycle_bindings);
    free(candidates);

    char wide_source[4096];
    size_t written = 0u;
    int part = snprintf(
        wide_source, sizeof(wide_source),
        "(= (support-wide (Wide");
    assert(part > 0 && (size_t)part < sizeof(wide_source));
    written = (size_t)part;
    for (uint32_t index = 0u; index < 65u; index++) {
        part = snprintf(
            wide_source + written, sizeof(wide_source) - written,
            " $wide%u", index);
        assert(part > 0 &&
               (size_t)part < sizeof(wide_source) - written);
        written += (size_t)part;
    }
    part = snprintf(
        wide_source + written, sizeof(wide_source) - written,
        ")) support-wide-ok)");
    assert(part > 0 &&
           (size_t)part < sizeof(wide_source) - written);
    add_indexed_program_equation(
        program, &space, persistent, wide_source);

    SymbolId wide_head =
        symbol_intern_cstr(g_symbols, "support-wide");
    candidates = NULL;
    candidate_count = 0u;
    assert(petta_program_candidate_snapshot(
        program, &space, wide_head,
        &candidates, &candidate_count));
    assert(candidate_count == 1u);
    assert(candidates[0].equation_template);
    source_ids = NULL;
    source_variables = NULL;
    variable_count = 0u;
    assert(petta_equation_template_variable_inventory(
        candidates[0].equation_template,
        &source_ids, &source_variables, &variable_count));
    assert(variable_count == 65u);
    const CettaOpenPatternPlan *wide_plan =
        petta_equation_template_lhs_match_plan(
            candidates[0].equation_template);
    assert(wide_plan);
    assert_open_pattern_linear_program(wide_plan);
    assert(!wide_plan->variable_ids);
    assert(wide_plan->variable_mask == 0u);
    CettaFrameIdentity wide_epoch = CETTA_FRAME_IDENTITY_NONE;
    assert(cetta_frame_identity_scope_try(&frame_identity_scope, &wide_epoch));
    Atom *wide_query = parse_one(persistent, "(support-wide $q)");
    BindingsBuilder wide_bindings;
    assert(bindings_builder_init(&wide_bindings, NULL));
    assert(match_atoms_epoch_builder_rule_local_planned(
        wide_query, candidates[0].activation_layout.lhs,
        wide_plan, &wide_bindings, persistent, wide_epoch));
    assert(!bindings_has_loop(&wide_bindings.current));
    BindingsBuilder wide_linear;
    assert(bindings_builder_init(&wide_linear, NULL));
    assert(match_atoms_epoch_builder_rule_local_linear(
        wide_query, candidates[0].activation_layout.lhs,
        wide_plan, &wide_linear, persistent, wide_epoch));
    assert(!bindings_has_loop(&wide_linear.current));
    assert(bindings_eq(
        &wide_bindings.current, &wide_linear.current));
    bindings_builder_free(&wide_linear);
    bindings_builder_free(&wide_bindings);
    free(candidates);

    struct OpenPatternTransferCase {
        const char *head;
        const char *equation;
        const char *query;
        bool matches;
    } transfer_cases[] = {
        {
            "linear-parser-shape",
            "(= (linear-parser-shape (Node token (Child $x))) ok)",
            "(linear-parser-shape (Node token (Child value)))",
            true,
        },
        {
            "linear-proof-shape",
            "(= (linear-proof-shape (Step (Claim $x) $x)) ok)",
            "(linear-proof-shape (Step (Claim label) label))",
            true,
        },
        {
            "linear-graph-shape",
            "(= (linear-graph-shape (Edge $x $x)) ok)",
            "(linear-graph-shape (Edge left right))",
            false,
        },
        {
            "linear-evidence-shape",
            "(= (linear-evidence-shape (Evidence (Weight 1 $x))) ok)",
            "(linear-evidence-shape $open)",
            true,
        },
        {
            "linear-arithmetic-shape",
            "(= (linear-arithmetic-shape (Pair 0 41)) ok)",
            "(linear-arithmetic-shape (Pair 0 41))",
            true,
        },
    };
    for (size_t case_index = 0u;
         case_index < sizeof transfer_cases /
             sizeof transfer_cases[0]; case_index++) {
                 CETTA_FRAME_IDENTITY_SCOPE(frame_identity_scope);
        const struct OpenPatternTransferCase *test =
            &transfer_cases[case_index];
        add_indexed_program_equation(
            program, &space, persistent, test->equation);
        SymbolId head = symbol_intern_cstr(g_symbols, test->head);
        candidates = NULL;
        candidate_count = 0u;
        assert(petta_program_candidate_snapshot(
            program, &space, head,
            &candidates, &candidate_count));
        assert(candidate_count == 1u);
        assert(candidates[0].equation_template);
        const CettaOpenPatternPlan *plan =
            petta_equation_template_lhs_match_plan(
                candidates[0].equation_template);
        assert_open_pattern_linear_program(plan);
        Atom *query = parse_one(persistent, test->query);
        CettaFrameIdentity epoch = CETTA_FRAME_IDENTITY_NONE;
        assert(cetta_frame_identity_scope_try(&frame_identity_scope, &epoch));
        BindingsBuilder tree_builder;
        BindingsBuilder linear_builder;
        assert(bindings_builder_init(&tree_builder, NULL));
        assert(bindings_builder_init(&linear_builder, NULL));
        bool tree_matches =
            match_atoms_epoch_builder_rule_local_planned(
                query, candidates[0].activation_layout.lhs,
                plan, &tree_builder, persistent, epoch);
        bool linear_matches =
            match_atoms_epoch_builder_rule_local_linear(
                query, candidates[0].activation_layout.lhs,
                plan, &linear_builder, persistent, epoch);
        assert(tree_matches == test->matches);
        assert(linear_matches == tree_matches);
        if (tree_matches) {
            assert(bindings_eq(
                &tree_builder.current,
                &linear_builder.current));
        }
        bindings_builder_free(&linear_builder);
        bindings_builder_free(&tree_builder);
        free(candidates);
    }

    petta_program_free(program);
    space_free(&space);
    puts("PASS: open-pattern support certificates preserve cycles and decline wide sources");
}

typedef struct {
    PettaProgram *program;
    uint64_t relation_calls;
    uint64_t equation_uses;
    bool override_empty;
    size_t empty_classifications;
    size_t empty_evaluations;
} EquationGuardObserverProbe;

static bool test_equation_guard_snapshot_lease(
    void *context, Space *space, SymbolId head,
    PettaCandidateSnapshotLease *lease,
    PettaCandidateSnapshotStats *stats) {
    EquationGuardObserverProbe *probe = context;
    return probe && probe->program &&
        petta_program_candidate_snapshot_lease_profiled(
            probe->program, space, head, lease, stats);
}

static uint64_t test_equation_guard_begin_relation_call(
    void *context, SpaceReadToken read, Atom *query) {
    EquationGuardObserverProbe *probe = context;
    assert(probe && read.instance_id != 0u && query);
    probe->relation_calls++;
    return probe->relation_calls;
}

static bool test_equation_guard_record_equation_use(
    void *context, Arena *owner, uint64_t call_occurrence,
    const PettaEquationCandidate *candidate, Atom *result,
    const Bindings *environment, Bindings *evidence_delta) {
    EquationGuardObserverProbe *probe = context;
    assert(probe && owner && call_occurrence != 0u && candidate &&
           result && environment && evidence_delta);
    probe->equation_uses++;
    return true;
}

static PettaMachineHostMode terminal_empty_classify(
    void *context, Space *space, Atom *expression) {
    (void)space;
    EquationGuardObserverProbe *probe = context;
    if (expression->kind != ATOM_EXPR || expression->expr.len != 1u ||
        !atom_is_symbol_id(expression->expr.elems[0], g_builtin_syms.empty_form))
        return PETTA_MACHINE_HOST_NONE;
    probe->empty_classifications++;
    return probe->override_empty ? PETTA_MACHINE_HOST_READY_OVERRIDE
                                 : PETTA_MACHINE_HOST_NONE;
}

static bool terminal_empty_evaluate(
    void *context, Space *space, Arena *arena, Atom *expression,
    const Bindings *environment, OutcomeSet *outcomes,
    CettaCallOutcome *end, const CettaDelayView *delay) {
    (void)delay;
    (void)space;
    *end = cetta_call_failure();
    (void)environment;
    EquationGuardObserverProbe *probe = context;
    assert(expression->kind == ATOM_EXPR && expression->expr.len == 1u);
    assert(atom_is_symbol_id(expression->expr.elems[0], g_builtin_syms.empty_form));
    probe->empty_evaluations++;
    Bindings empty;
    bindings_init(&empty);
    outcome_set_add(outcomes, atom_symbol(arena, "host-zero-result"), &empty);
    bindings_free(&empty);
    return true;
}

static void test_activated_empty_authority(
    TermUniverse *universe, Arena *persistent, Arena *answers) {
    Space space;
    space_init_with_universe(&space, universe);
    PettaProgram *program = petta_program_new();
    assert(program);
    for (size_t i = 0u; i < 2u; i++)
        add_compiled_program_equation(program, &space, persistent,
            "(= (terminal-empty-test $x) (empty))");
    add_compiled_program_equation(program, &space, persistent,
        "(= (terminal-empty-test $x) $x)");
    add_compiled_program_equation(program, &space, persistent,
        "(= (quoted-empty-test $x) (quote (empty)))");
    EquationGuardObserverProbe probe = {.program = program};
    PettaMachineHost host = {
        .context = &probe,
        .candidate_snapshot_lease = test_equation_guard_snapshot_lease,
        .classify = terminal_empty_classify,
        .classify_may_override = true,
        .evaluate = terminal_empty_evaluate,
        .measure_stats = true,
        .source_output_constraints = true,
    };
    for (size_t override = 0u; override < 2u; override++) {
        probe.override_empty = override != 0u;
        probe.empty_classifications = probe.empty_evaluations = 0u;
        Atom *query = parse_one(answers, "(terminal-empty-test 7)");
        const PettaPlanNode *plan = petta_program_plan_current(program, query);
        PettaMachine machine;
        assert(petta_machine_init_with_plan(&machine, &space, answers,
            query, plan, NULL, &host));
        for (size_t i = 0u; i < (override ? 3u : 1u); i++) {
            Atom *answer = NULL;
            Bindings environment;
            bindings_init(&environment);
            assert(petta_machine_next(&machine, &answer, &environment) ==
                   PETTA_MACHINE_STEP_ANSWER);
            Atom *expected = override && i < 2u
                ? atom_symbol(answers, "host-zero-result") : atom_int(answers, 7);
            assert(atom_alpha_eq(answer, expected));
            bindings_free(&environment);
        }
        Atom *answer = NULL;
        Bindings environment;
        bindings_init(&environment);
        assert(petta_machine_next(&machine, &answer, &environment) ==
               PETTA_MACHINE_STEP_EXHAUSTED);
        bindings_free(&environment);
        assert(probe.empty_classifications == (override ? 4u : 2u));
        assert(probe.empty_evaluations == (override ? 2u : 0u));
        petta_machine_destroy(&machine);
    }
    probe.empty_classifications = probe.empty_evaluations = 0u;
    Atom *query = parse_one(answers, "(quoted-empty-test 9)");
    const PettaPlanNode *plan = petta_program_plan_current(program, query);
    PettaMachine machine;
    assert(petta_machine_init_with_plan(&machine, &space, answers,
        query, plan, NULL, &host));
    Atom *answer = NULL;
    Bindings environment;
    bindings_init(&environment);
    assert(petta_machine_next(&machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_ANSWER);
    assert(atom_alpha_eq(answer, parse_one(answers, "(empty)")));
    bindings_free(&environment);
    assert(petta_machine_next(&machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_EXHAUSTED);
    bindings_free(&environment);
    assert(probe.empty_classifications == 0u && probe.empty_evaluations == 0u);
    petta_machine_destroy(&machine);
    petta_program_free(program);
    space_free(&space);
    puts("PASS: activated zero preserves host authority, quotation and duplicate alternatives");
}

static void test_compiled_equation_guard_pruning(
    TermUniverse *universe, Arena *persistent, Arena *answers) {
    Space space;
    space_init_with_universe(&space, universe);
    PettaProgram *program = petta_program_new();
    assert(program);
    add_compiled_program_equation(
        program, &space, persistent,
        "(= (guard-prune $x)"
        "   (if (== $x 1) kept (empty)))");
    add_compiled_program_equation(
        program, &space, persistent,
        "(= (guard-prune $x)"
        "   (if (== $x -1) wrong (empty)))");

    EquationGuardObserverProbe probe = {
        .program = program,
    };
    PettaMachineHost host = {
        .context = &probe,
        .candidate_snapshot_lease = test_equation_guard_snapshot_lease,
        .measure_stats = true,
        .unlimited_transition_budget = true,
    };
    Atom *query = parse_one(answers, "(guard-prune 1)");
    const PettaPlanNode *query_plan =
        petta_program_plan_current(program, query);
    assert(query && query_plan);
    PettaMachine machine;
    assert(petta_machine_init_with_plan(
        &machine, &space, answers, query, query_plan, NULL, &host));
    Atom *answer = NULL;
    Bindings environment;
    bindings_init(&environment);
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_ANSWER);
    assert(atom_alpha_eq(answer, atom_symbol(answers, "kept")));
    bindings_free(&environment);
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_EXHAUSTED);
    bindings_free(&environment);
    PettaMachineStats stats;
    assert(petta_machine_stats(&machine, &stats));
    assert(stats.equation_guard_prune_attempts == 2u);
    assert(stats.equation_guard_pruned == 1u);
    assert(stats.equation_guard_retained == 1u);
    assert(stats.equation_match_attempts == 1u);
    assert(stats.equation_branches_scheduled == 1u);
    assert(stats.choice_continuation_snapshots == 0u);
    petta_machine_destroy(&machine);

    /* Equal surviving occurrences remain two answers in authored order;
     * only the independently certified empty occurrence disappears. */
    add_compiled_program_equation(
        program, &space, persistent,
        "(= (guard-duplicates $x)"
        "   (if (== $x 1) duplicate (empty)))");
    add_compiled_program_equation(
        program, &space, persistent,
        "(= (guard-duplicates $x)"
        "   (if (== $x 1) duplicate (empty)))");
    add_compiled_program_equation(
        program, &space, persistent,
        "(= (guard-duplicates $x)"
        "   (if (== $x -1) wrong (empty)))");
    query = parse_one(answers, "(guard-duplicates 1)");
    query_plan = petta_program_plan_current(program, query);
    assert(query && query_plan);
    assert(petta_machine_init_with_plan(
        &machine, &space, answers, query, query_plan, NULL, &host));
    for (size_t index = 0u; index < 2u; index++) {
        assert(petta_machine_next(
                   &machine, &answer, &environment) ==
               PETTA_MACHINE_STEP_ANSWER);
        assert(atom_alpha_eq(
            answer, atom_symbol(answers, "duplicate")));
        bindings_free(&environment);
    }
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_EXHAUSTED);
    bindings_free(&environment);
    assert(petta_machine_stats(&machine, &stats));
    assert(stats.equation_guard_prune_attempts == 3u);
    assert(stats.equation_guard_pruned == 1u);
    assert(stats.equation_guard_retained == 2u);
    assert(stats.equation_match_attempts == 2u);
    assert(stats.equation_branches_scheduled == 2u);
    petta_machine_destroy(&machine);

    /* An `if` with no authored empty branch is outside the erasure law.
     * Both ordinary occurrences remain observable. */
    add_compiled_program_equation(
        program, &space, persistent,
        "(= (guard-no-empty $x)"
        "   (if (== $x 1) first other-first))");
    add_compiled_program_equation(
        program, &space, persistent,
        "(= (guard-no-empty $x)"
        "   (if (== $x 1) second other-second))");
    query = parse_one(answers, "(guard-no-empty 1)");
    query_plan = petta_program_plan_current(program, query);
    assert(query && query_plan);
    assert(petta_machine_init_with_plan(
        &machine, &space, answers, query, query_plan, NULL, &host));
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_ANSWER);
    assert(atom_alpha_eq(answer, atom_symbol(answers, "first")));
    bindings_free(&environment);
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_ANSWER);
    assert(atom_alpha_eq(answer, atom_symbol(answers, "second")));
    bindings_free(&environment);
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_EXHAUSTED);
    bindings_free(&environment);
    assert(petta_machine_stats(&machine, &stats));
    assert(stats.equation_guard_prune_attempts == 0u);
    assert(stats.equation_guard_pruned == 0u);
    assert(stats.equation_guard_retained == 0u);
    assert(stats.equation_branches_scheduled == 2u);
    petta_machine_destroy(&machine);

    /* A nested LHS may acquire relational meaning after snapshot capture.
     * It is therefore deliberately outside the flat C0 discriminator. */
    add_compiled_program_equation(
        program, &space, persistent,
        "(= (guard-nested (box $x))"
        "   (if (< $x 0) wrong (empty)))");
    add_compiled_program_equation(
        program, &space, persistent,
        "(= (guard-nested $x) fallback)");
    query = parse_one(answers, "(guard-nested (box 1))");
    query_plan = petta_program_plan_current(program, query);
    assert(query && query_plan);
    assert(petta_machine_init_with_plan(
        &machine, &space, answers, query, query_plan, NULL, &host));
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_ANSWER);
    assert(atom_alpha_eq(answer, atom_symbol(answers, "fallback")));
    bindings_free(&environment);
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_EXHAUSTED);
    bindings_free(&environment);
    assert(petta_machine_stats(&machine, &stats));
    assert(stats.equation_guard_pruned == 0u);
    petta_machine_destroy(&machine);

    /* Finite transition purses and occurrence observers retain the exact
     * canonical boundary, even when the same logical pruning is possible. */
    host.unlimited_transition_budget = false;
    query = parse_one(answers, "(guard-prune 1)");
    query_plan = petta_program_plan_current(program, query);
    assert(query && query_plan);
    assert(petta_machine_init_with_plan(
        &machine, &space, answers, query, query_plan, NULL, &host));
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_ANSWER);
    bindings_free(&environment);
    assert(petta_machine_stats(&machine, &stats));
    assert(stats.equation_guard_prune_attempts == 0u);
    petta_machine_destroy(&machine);

    host.unlimited_transition_budget = true;
    host.begin_relation_call = test_equation_guard_begin_relation_call;
    host.record_equation_use = test_equation_guard_record_equation_use;
    probe.relation_calls = 0u;
    probe.equation_uses = 0u;
    assert(petta_machine_init_with_plan(
        &machine, &space, answers, query, query_plan, NULL, &host));
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_ANSWER);
    bindings_free(&environment);
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_EXHAUSTED);
    bindings_free(&environment);
    assert(probe.relation_calls == 1u);
    assert(probe.equation_uses == 2u);
    assert(petta_machine_stats(&machine, &stats));
    assert(stats.equation_guard_prune_attempts == 0u);
    petta_machine_destroy(&machine);

    petta_program_free(program);
    space_free(&space);
    puts("PASS: compiled equation guards prune only authored empty branches"
         " while preserving duplicates, dynamic patterns, fuel, and"
         " occurrence receipts");
}

/* A receipt may describe work, but must agree with the observable bag it
 * reports.  It deliberately does not prescribe scanning, indexing, cache, or
 * storage choices. */
static void assert_candidate_snapshot_receipt_conserves_candidates(
        const PettaCandidateSnapshotStats *stats, size_t candidate_count) {
    assert(stats);
    assert(stats->candidates_emitted == candidate_count);
}

typedef struct {
    PettaEquationProjection *projection;
    Atom *equation;
} ProjectionReader;

static void *test_read_retained_projection(void *context) {
    ProjectionReader *reader = context;
    for (size_t i = 0u; i < 20000u; i++) {
        assert(petta_program_equation_projection_retain(reader->projection));
        for (size_t index = 0u; index < 2u; index++) {
            PettaEquationCandidate candidate = petta_program_equation_projection_get(
                reader->projection, index);
            assert(atom_eq(candidate.equation, reader->equation));
        }
        petta_program_equation_projection_release(reader->projection);
    }
    return NULL;
}

static void test_snapshot_spare_storage(const PettaCandidateSnapshotLease *source) {
    assert(source->len>=2u);
    const size_t rows_capacity=17u,entries_capacity=23u;
    PettaEquationCandidate *rows=calloc(rows_capacity,sizeof(*rows));assert(rows);
    rows[0]=source->items[0];rows[1]=source->items[1];
    PettaCandidateSnapshotLease lease={.items=rows,.len=2u,.owned_items=rows,
        .owned_capacity=rows_capacity};
    CettaStorageCensus census={0};
    petta_program_candidate_snapshot_lease_storage_census(&lease,&census);cetta_storage_finish(&census);
    assert(!census.incomplete && census.retained==rows_capacity*sizeof(*rows));
    cetta_storage_census_free(&census);
    assert(petta_program_candidate_snapshot_lease_pin(&lease));
    PettaEquationSelectionEntry *entries=calloc(entries_capacity,sizeof(*entries));assert(entries);
    entries[0]=(PettaEquationSelectionEntry){.index=0u,.rhs_plan=rows[0].rhs_plan};
    entries[1]=(PettaEquationSelectionEntry){.index=1u,.rhs_plan=rows[1].rhs_plan};
    assert(!petta_program_equation_projection_take(&lease,entries,1u,0u,2u));
    assert(lease.items==rows && lease.len==2u);
    PettaEquationProjection *projection=petta_program_equation_projection_take(
        &lease,entries,entries_capacity,0u,2u);assert(projection && !lease.items);
    petta_program_equation_projection_storage_census(projection,&census);cetta_storage_finish(&census);
    bool saw_rows=false,saw_entries=false;
    for(size_t i=0u;i<census.capacity;i++) if(census.slots[i].domain==CETTA_STORAGE_BLOCK) {
        if(census.slots[i].identity==rows) {
            assert(census.slots[i].retained==rows_capacity*sizeof(*rows));saw_rows=true;
        }
        if(census.slots[i].identity==entries) {
            assert(census.slots[i].retained==entries_capacity*sizeof(*entries));saw_entries=true;
        }
    }
    assert(!census.incomplete && saw_rows && saw_entries &&
        census.retained==petta_program_equation_projection_retained_bytes(projection));
    size_t retained=census.retained;
    petta_program_equation_projection_storage_census(projection,&census);cetta_storage_finish(&census);
    assert(!census.incomplete && census.retained==retained && census.repeated>0u);
    cetta_storage_census_free(&census);petta_program_equation_projection_release(projection);
}

static void test_program_head_occurrence_index(
    TermUniverse *universe, Arena *persistent) {
    Space indexed_space;
    space_init_with_universe(&indexed_space, universe);
    PettaProgram *program = petta_program_new();
    assert(program);

    /* Keep data before the equations so the destructive negative case below
     * has to refresh positional occurrence evidence rather than merely
     * reusing an unchanged suffix. */
    Atom *leading_data = parse_one(
        persistent, "indexed-leading-data");
    assert(leading_data);
    space_add(&indexed_space, leading_data);

    Atom *first = add_indexed_program_equation(
        program, &indexed_space, persistent,
        "(= (indexed-hot first) first-result)");
    enum { UNRELATED_HEADS = 128 };
    for (size_t index = 0u; index < UNRELATED_HEADS; index++) {
        char source[160];
        int written = snprintf(
            source, sizeof(source),
            "(= (indexed-cold-%zu value) cold-result-%zu)",
            index, index);
        assert(written > 0 && (size_t)written < sizeof(source));
        add_indexed_program_equation(
            program, &indexed_space, persistent, source);
    }
    Atom *wildcard = add_indexed_program_equation(
        program, &indexed_space, persistent,
        "(= ($indexed-head wildcard) wildcard-result)");
    Atom *duplicate = add_indexed_program_equation(
        program, &indexed_space, persistent,
        "(= (indexed-hot duplicate) duplicate-result)");
    add_indexed_program_equation(
        program, &indexed_space, persistent,
        "(= (indexed-hot duplicate) duplicate-result)");

    SymbolId hot = symbol_intern_cstr(g_symbols, "indexed-hot");
    SymbolId absent = symbol_intern_cstr(g_symbols, "indexed-absent");
    assert(hot != SYMBOL_ID_NONE && absent != SYMBOL_ID_NONE);
    PettaEquationCandidate *candidates = NULL;
    size_t candidate_count = 0u;
    PettaCandidateSnapshotStats stats;
    assert(petta_program_candidate_snapshot_profiled(
        program, &indexed_space, hot,
        &candidates, &candidate_count, &stats));
    assert(candidate_count == 4u);
    assert(candidates[0].equation == first);
    assert(candidates[1].equation == wildcard);
    assert(candidates[2].equation == duplicate);
    assert(atom_eq(candidates[3].equation, duplicate));
    assert_candidate_snapshot_receipt_conserves_candidates(
        &stats, candidate_count);
    candidates[0].equation = wildcard;
    free(candidates);

    /* Retained generations preserve declaration order and occurrence identity
     * through cache replacement. Independent leases release independently. */
    PettaCandidateSnapshotLease first_lease = {0};
    PettaCandidateSnapshotLease second_lease = {0};
    assert(petta_program_candidate_snapshot_lease_profiled(
        program, &indexed_space, hot, &first_lease, &stats));
    assert(first_lease.len == 4u);
    assert(first_lease.items);
    assert(first_lease.items[0].equation == first);
    assert(first_lease.items[1].equation == wildcard);
    assert(first_lease.items[2].equation == duplicate);
    assert_candidate_snapshot_receipt_conserves_candidates(
        &stats, first_lease.len);
    assert(petta_program_candidate_snapshot_lease_profiled(
        program, &indexed_space, hot, &second_lease, &stats));
    assert(second_lease.len == first_lease.len);
    assert(second_lease.items[0].equation == first);
    assert(second_lease.items[1].equation == wildcard);
    assert(second_lease.items[2].equation == duplicate);
    assert_candidate_snapshot_receipt_conserves_candidates(
        &stats, second_lease.len);
    assert(first_lease.items == second_lease.items);
    test_snapshot_spare_storage(&first_lease);
    PettaCandidateSnapshotLease cloned_lease = {0};
    assert(petta_program_candidate_snapshot_lease_clone(&first_lease, &cloned_lease));
    assert(cloned_lease.items == first_lease.items);
    PettaCandidateSnapshotLease projected_lease = {0};
    assert(petta_program_candidate_snapshot_lease_clone(&first_lease, &projected_lease));
    PettaEquationProjection *projection = petta_program_equation_projection_take(
        &projected_lease, NULL, 0u, 2u, 2u);
    assert(projection && projected_lease.items == NULL);
    size_t retained_before = petta_program_equation_projection_retained_bytes(projection);
    /* A borrowed host array has no cache retirement callback. Pinning and
     * projecting it must preserve values without retaining unused records. */
    PettaCandidateSnapshotLease private_lease = {
        .items = first_lease.items, .len = first_lease.len,
    };
    assert(petta_program_candidate_snapshot_lease_pin(&private_lease));
    PettaEquationProjection *private_projection = petta_program_equation_projection_take(
        &private_lease, NULL, 0u, 2u, 2u);
    assert(private_projection);
    assert(petta_program_equation_projection_retained_bytes(private_projection) < retained_before);
    assert(atom_eq(petta_program_equation_projection_get(private_projection, 0u).equation, duplicate));
    assert(atom_eq(petta_program_equation_projection_get(private_projection, 1u).equation, duplicate));
    petta_program_equation_projection_release(private_projection);
    /* A second projection makes sharing initially cheaper than promotion.
     * Releasing it after retirement must re-evaluate that storage decision. */
    assert(petta_program_candidate_snapshot_lease_clone(&first_lease, &projected_lease));
    PettaEquationSelectionEntry *repeated = malloc(2u * sizeof(*repeated));
    assert(repeated);
    repeated[0] = (PettaEquationSelectionEntry){2u, first_lease.items[2].rhs_plan};
    repeated[1] = repeated[0];
    PettaEquationProjection *repeated_projection = petta_program_equation_projection_take(
        &projected_lease, repeated, 2u, 0u, 2u);
    assert(repeated_projection);
    ProjectionReader reader = {projection, duplicate};
    pthread_t readers[2];
    assert(pthread_create(&readers[0], NULL, test_read_retained_projection, &reader) == 0);
    assert(pthread_create(&readers[1], NULL, test_read_retained_projection, &reader) == 0);
    petta_program_candidate_snapshot_lease_release(&second_lease);
    petta_program_candidate_snapshot_lease_release(&first_lease);
    assert(cloned_lease.items[0].equation == first);

    /* An ordinary caller receives the same selected occurrences in authored
     * order, independent of whether an implementation reconstructed or reused
     * a private representation. */
    candidates = NULL;
    candidate_count = 0u;
    assert(petta_program_candidate_snapshot_profiled(
        program, &indexed_space, hot,
        &candidates, &candidate_count, &stats));
    assert(candidate_count == 4u);
    assert(candidates[0].equation == first);
    assert(candidates[1].equation == wildcard);
    assert(candidates[2].equation == duplicate);
    assert(atom_eq(candidates[3].equation, duplicate));
    assert_candidate_snapshot_receipt_conserves_candidates(
        &stats, candidate_count);
    free(candidates);

    /* A data-only append changes the full read revision but not candidate
     * selection.  The returned occurrences must nevertheless be current and
     * resolve to exactly the same authored equations. */
    Atom *trailing_data = parse_one(
        persistent, "indexed-trailing-data");
    assert(trailing_data);
    space_add(&indexed_space, trailing_data);
    candidates = NULL;
    candidate_count = 0u;
    assert(petta_program_candidate_snapshot_profiled(
        program, &indexed_space, hot,
        &candidates, &candidate_count, &stats));
    assert(candidate_count == 4u);
    assert(candidates[0].equation == first);
    assert(candidates[1].equation == wildcard);
    assert(candidates[2].equation == duplicate);
    assert_candidate_snapshot_receipt_conserves_candidates(
        &stats, candidate_count);
    for (size_t index = 0u; index < candidate_count; index++) {
        SpaceEquationOccurrence occurrence = {0};
        assert(space_equation_occurrence_resolve(
            candidates[index].occurrence, &occurrence));
        assert(occurrence.equation == candidates[index].equation);
    }
    free(candidates);

    /* Removing leading data rewrites every remaining logical position.  The
     * public result remains unchanged, but any position-bearing realization
     * must supply fresh provenance rather than exposing stale evidence. */
    assert(space_remove(&indexed_space, leading_data));
    candidates = NULL;
    candidate_count = 0u;
    assert(petta_program_candidate_snapshot_profiled(
        program, &indexed_space, hot,
        &candidates, &candidate_count, &stats));
    assert(candidate_count == 4u);
    assert(candidates[0].equation == first);
    assert(candidates[1].equation == wildcard);
    assert(candidates[2].equation == duplicate);
    assert_candidate_snapshot_receipt_conserves_candidates(
        &stats, candidate_count);
    for (size_t index = 0u; index < candidate_count; index++) {
        SpaceEquationOccurrence occurrence = {0};
        assert(space_equation_occurrence_resolve(
            candidates[index].occurrence, &occurrence));
        assert(occurrence.equation == candidates[index].equation);
    }
    free(candidates);

    /*
     * Space revision remains semantic authority even when a writer bypasses
     * the private plan catalog.  The unplanned occurrence must invalidate the
     * cache, appear once, and disappear after the next direct mutation.
     */
    Atom *unregistered_source = parse_one(
        persistent,
        "(= (indexed-hot external) external-result)");
    assert(unregistered_source);
    CettaCount before_external = space_length64(&indexed_space);
    space_add(&indexed_space, unregistered_source);
    assert(space_length64(&indexed_space) == before_external + 1u);
    Atom *unregistered = space_get_at64(
        &indexed_space, before_external);
    assert(unregistered);
    candidates = NULL;
    candidate_count = 0u;
    assert(petta_program_candidate_snapshot_profiled(
        program, &indexed_space, hot,
        &candidates, &candidate_count, &stats));
    assert(candidate_count == 5u);
    assert(candidates[4].equation == unregistered);
    assert_candidate_snapshot_receipt_conserves_candidates(
        &stats, candidate_count);
    free(candidates);

    assert(cloned_lease.len == 4u);
    assert(cloned_lease.items[0].equation == first);
    assert(cloned_lease.items[1].equation == wildcard);
    assert(cloned_lease.items[2].equation == duplicate);
    assert(atom_eq(cloned_lease.items[3].equation, duplicate));
    petta_program_candidate_snapshot_lease_release(&cloned_lease);
    assert(atom_eq(petta_program_equation_projection_get(repeated_projection, 0u).equation, duplicate));
    assert(atom_eq(petta_program_equation_projection_get(repeated_projection, 1u).equation, duplicate));
    petta_program_equation_projection_release(repeated_projection);
    assert(petta_program_equation_projection_retained_bytes(projection) < retained_before);
    assert(pthread_join(readers[0], NULL) == 0);
    assert(pthread_join(readers[1], NULL) == 0);
    assert(atom_eq(petta_program_equation_projection_get(projection, 0u).equation, duplicate));
    assert(atom_eq(petta_program_equation_projection_get(projection, 1u).equation, duplicate));
    petta_program_equation_projection_release(projection);

    assert(space_remove(&indexed_space, unregistered));
    candidates = NULL;
    candidate_count = 0u;
    assert(petta_program_candidate_snapshot_profiled(
        program, &indexed_space, hot,
        &candidates, &candidate_count, &stats));
    assert(candidate_count == 4u);
    assert_candidate_snapshot_receipt_conserves_candidates(
        &stats, candidate_count);
    free(candidates);

    candidates = NULL;
    candidate_count = 0u;
    assert(petta_program_candidate_snapshot_profiled(
        program, &indexed_space, absent,
        &candidates, &candidate_count, &stats));
    assert(candidate_count == 1u);
    assert(candidates[0].equation == wildcard);
    assert_candidate_snapshot_receipt_conserves_candidates(
        &stats, candidate_count);
    free(candidates);

    assert(space_remove(&indexed_space, first));
    petta_program_note_remove_one(
        program, &indexed_space, first);
    candidates = NULL;
    candidate_count = 0u;
    assert(petta_program_candidate_snapshot_profiled(
        program, &indexed_space, hot,
        &candidates, &candidate_count, &stats));
    assert(candidate_count == 3u);
    assert(candidates[0].equation == wildcard);
    assert(candidates[1].equation == duplicate);
    assert(atom_eq(candidates[2].equation, duplicate));
    assert_candidate_snapshot_receipt_conserves_candidates(
        &stats, candidate_count);
    free(candidates);

    /*
     * A read-only snapshot must not make PettaProgram the lifetime owner of
     * an evaluator-owned temporary Space.  In particular, caching that Space
     * would leave a stale pointer after its owner releases it.
     */
    Space *transient = malloc(sizeof(*transient));
    assert(transient);
    space_init_with_universe(transient, universe);
    add_equation(
        transient, persistent,
        "(= (indexed-hot transient) transient-result)");
    candidates = NULL;
    candidate_count = 0u;
    assert(petta_program_candidate_snapshot_profiled(
        program, transient, hot,
        &candidates, &candidate_count, &stats));
    assert(candidate_count == 1u);
    assert_candidate_snapshot_receipt_conserves_candidates(
        &stats, candidate_count);
    free(candidates);
    candidates = NULL;
    candidate_count = 0u;
    assert(petta_program_candidate_snapshot_profiled(
        program, transient, hot,
        &candidates, &candidate_count, &stats));
    assert(candidate_count == 1u);
    assert_candidate_snapshot_receipt_conserves_candidates(
        &stats, candidate_count);
    free(candidates);
    PettaCandidateSnapshotLease transient_lease = {0};
    assert(petta_program_candidate_snapshot_lease_profiled(
        program, transient, hot, &transient_lease, &stats));
    assert(transient_lease.len == 1u);
    assert(transient_lease.items);
    assert_candidate_snapshot_receipt_conserves_candidates(
        &stats, transient_lease.len);
    petta_program_candidate_snapshot_lease_release(&transient_lease);
    space_free(transient);
    free(transient);

    Atom *plan_probe = parse_one(
        persistent, "(indexed-hot first)");
    assert(plan_probe);
    assert(petta_program_plan_current(program, plan_probe));

    petta_program_free(program);
    space_free(&indexed_space);
}

static void test_program_wide_occurrence_reconciliation(
    TermUniverse *universe, Arena *persistent) {
    enum { WIDE_EQUATIONS = 2048 };
    Space wide_space;
    space_init_with_universe(&wide_space, universe);
    PettaProgram *program = petta_program_new();
    assert(program);
    Atom *first = NULL;
    Atom *middle = NULL;
    Atom *last = NULL;
    for (size_t index = 0u; index < WIDE_EQUATIONS; index++) {
        char source[160];
        int written = snprintf(
            source, sizeof(source),
            "(= (wide-reconcile key-%zu) value-%zu)",
            index, index);
        assert(written > 0 && (size_t)written < sizeof(source));
        Atom *equation = add_indexed_program_equation(
            program, &wide_space, persistent, source);
        if (index == 0u)
            first = equation;
        if (index == WIDE_EQUATIONS / 2u)
            middle = equation;
        if (index + 1u == WIDE_EQUATIONS)
            last = equation;
    }
    Atom *duplicate = add_indexed_program_equation(
        program, &wide_space, persistent,
        "(= (wide-reconcile key-1024) value-1024)");
    assert(first && middle && last && duplicate);

    SymbolId head =
        symbol_intern_cstr(g_symbols, "wide-reconcile");
    PettaEquationCandidate *candidates = NULL;
    size_t candidate_count = 0u;
    PettaCandidateSnapshotStats stats;
    assert(petta_program_candidate_snapshot_profiled(
        program, &wide_space, head,
        &candidates, &candidate_count, &stats));
    assert(candidate_count == WIDE_EQUATIONS + 1u);
    assert(candidates[0].equation == first);
    assert(candidates[WIDE_EQUATIONS / 2u].equation == middle);
    assert(candidates[WIDE_EQUATIONS - 1u].equation == last);
    assert(candidates[WIDE_EQUATIONS].equation == duplicate);
    assert_candidate_snapshot_receipt_conserves_candidates(
        &stats, candidate_count);
    free(candidates);

    PettaCandidateSnapshotLease lease = {0};
    assert(petta_program_candidate_snapshot_lease_profiled(
        program, &wide_space, head, &lease, &stats));
    assert(lease.len == WIDE_EQUATIONS + 1u);
    assert(lease.items);
    assert(lease.items[0].equation == first);
    assert(lease.items[WIDE_EQUATIONS / 2u].equation == middle);
    assert(lease.items[WIDE_EQUATIONS - 1u].equation == last);
    assert(lease.items[WIDE_EQUATIONS].equation == duplicate);
    assert_candidate_snapshot_receipt_conserves_candidates(
        &stats, lease.len);
    petta_program_candidate_snapshot_lease_release(&lease);

    petta_program_free(program);
    space_free(&wide_space);
}

static Atom *add_unregistered_equation(
        Space *space, Arena *arena, const char *source) {
    Atom *equation = parse_one(arena, source);
    assert(equation && petta_program_is_equation(equation));
    CettaCount before = space_length64(space);
    space_add(space, equation);
    assert(space_length64(space) == before + 1u);
    Atom *stored = space_get_at64(space, before);
    assert(stored);
    return stored;
}

static void assert_catalog_occurrence_bag(PettaProgram *program, Space *space,
        SymbolId head, Atom *const *expected, size_t expected_count) {
    assert(petta_program_synchronize_space(program, space));
    PettaCandidateSnapshotLease lease = {0};
    assert(petta_program_candidate_snapshot_lease_profiled(program, space, head, &lease, NULL));
    assert(lease.len == expected_count);
    bool *seen = calloc(expected_count ? expected_count : 1u, sizeof(*seen));
    assert(seen);
    for (size_t index = 0u; index < lease.len; index++) {
        PettaEquationCandidate candidate = lease.items[index];
        SpaceEquationOccurrence resolved = {0};
        assert(candidate.rhs_plan && candidate.source_root &&
            space_equation_occurrence_resolve(candidate.occurrence, &resolved) &&
            atom_alpha_eq(candidate.equation, resolved.equation));
        size_t match = 0u;
        while (match < expected_count &&
            (seen[match] || !atom_alpha_eq(candidate.equation, expected[match])))
            match++;
        assert(match < expected_count);
        seen[match] = true;
    }
    free(seen);
    petta_program_candidate_snapshot_lease_release(&lease);
}

/* A notified append may retain a synchronized catalog only while its actual
 * old prefix and occurrence plans still match. Other edits require rereading
 * the live space. Compare occurrence bags, not private catalog order. */
static void test_notified_catalog_append(TermUniverse *universe, Arena *persistent) {
    Space space;
    space_init_with_universe(&space, universe);
    PettaProgram *program = petta_program_new();
    assert(program);
    SymbolId head = symbol_intern_cstr(g_symbols, "catalog-append");
    Atom *first = add_compiled_program_equation(program, &space, persistent,
        "(= (catalog-append duplicate) old)");
    assert(petta_program_synchronize_space(program, &space));
    PettaCandidateSnapshotLease prior = {0};
    assert(petta_program_candidate_snapshot_lease_profiled(program, &space, head, &prior, NULL));
    assert(prior.len == 1u && prior.items[0].rhs_plan);

    Atom *duplicate = add_compiled_program_equation(program, &space, persistent,
        "(= (catalog-append duplicate) old)");
    Atom *expected[] = {first, duplicate, NULL, NULL, NULL, NULL, NULL, NULL};
    assert_catalog_occurrence_bag(program, &space, head, expected, 2u);
    PettaCandidateSnapshotLease pair = {0};
    assert(petta_program_candidate_snapshot_lease_profiled(program, &space, head, &pair, NULL));
    assert(pair.len == 2u && pair.items[0].source_root != pair.items[1].source_root &&
        pair.items[0].occurrence.logical_index != pair.items[1].occurrence.logical_index &&
        prior.len == 1u && atom_alpha_eq(prior.items[0].equation, first));
    petta_program_candidate_snapshot_lease_release(&pair);

    /* A second, unnotified edit must not be absorbed by the later notice. */
    Atom *raw = add_unregistered_equation(&space, persistent,
        "(= (catalog-append raw) raw-result)");
    Atom *notified = add_compiled_program_equation(program, &space, persistent,
        "(= (catalog-append notified) notified-result)");
    expected[2] = raw; expected[3] = notified;
    assert_catalog_occurrence_bag(program, &space, head, expected, 4u);

    /* A prefix rewrite followed by an append cannot reuse the old prefix. */
    assert(space_remove(&space, first));
    petta_program_note_remove_one(program, &space, first);
    Atom *later = add_compiled_program_equation(program, &space, persistent,
        "(= (catalog-append later) later-result)");
    expected[0] = duplicate; expected[1] = raw; expected[2] = notified; expected[3] = later;
    assert_catalog_occurrence_bag(program, &space, head, expected, 4u);
    assert(prior.len == 1u && atom_alpha_eq(prior.items[0].equation, first));
    petta_program_candidate_snapshot_lease_release(&prior);

    /* A notification naming a different row cannot certify the live append. */
    Atom *phantom = parse_one(persistent, "(= (catalog-append phantom) absent)");
    const PettaPlanNode *phantom_plan = petta_program_plan_dynamic_add(program, phantom);
    Atom *actual = add_unregistered_equation(&space, persistent,
        "(= (catalog-append actual) present)");
    assert(phantom_plan && petta_program_note_add(program, &space, phantom, phantom_plan));
    expected[4] = actual;
    assert_catalog_occurrence_bag(program, &space, head, expected, 5u);

    /* Data-only edits can change physical positions without changing the
     * equation projection. A later notified equation must still be exact. */
    Atom *data = parse_one(persistent, "catalog-append-data");
    space_add(&space, data);
    assert_catalog_occurrence_bag(program, &space, head, expected, 5u);
    assert(space_remove(&space, data));
    assert_catalog_occurrence_bag(program, &space, head, expected, 5u);
    expected[5] = add_compiled_program_equation(program, &space, persistent,
        "(= (catalog-append after-data) data-result)");
    assert_catalog_occurrence_bag(program, &space, head, expected, 6u);

    /* A catalog edit without a matching Space write must prevent the next
     * real append from certifying that edited catalog as the source prefix. */
    Atom *orphan = parse_one(persistent, "(= (catalog-orphan x) absent)");
    const PettaPlanNode *orphan_plan = petta_program_plan_dynamic_add(program, orphan);
    assert(orphan_plan && petta_program_note_add(program, &space, orphan, orphan_plan));
    expected[6] = add_compiled_program_equation(program, &space, persistent,
        "(= (catalog-append after-orphan) real)");
    assert_catalog_occurrence_bag(program, &space, head, expected, 7u);
    assert(!petta_program_head_declared(program, symbol_intern_cstr(g_symbols, "catalog-orphan")));

    /* A linked module changes the full view; own-row append evidence alone
     * is insufficient for that view. */
    Space provider;
    space_init_with_universe(&provider, universe);
    space_add(&provider, parse_one(persistent, "(= (catalog-import x) imported)"));
    assert(space_add_dependency(&space, &provider));
    assert_catalog_occurrence_bag(program, &space, head, expected, 7u);
    expected[7] = add_compiled_program_equation(program, &space, persistent,
        "(= (catalog-append linked) linked-result)");
    assert_catalog_occurrence_bag(program, &space, head, expected, 8u);

    petta_program_free(program);
    space_free(&space);
    space_free(&provider);

    /* Identical source rows admitted before and after a new callable head
     * retain the plan chosen for each occurrence. */
    Space meanings;
    space_init_with_universe(&meanings, universe);
    program = petta_program_new();
    assert(program);
    add_compiled_program_equation(program, &meanings, persistent,
        "(= (catalog-meaning x) (catalog-later 9))");
    assert(petta_program_synchronize_space(program, &meanings));
    PettaCandidateSnapshotLease old_meaning = {0};
    SymbolId meaning_head = symbol_intern_cstr(g_symbols, "catalog-meaning");
    assert(petta_program_candidate_snapshot_lease_profiled(
        program, &meanings, meaning_head, &old_meaning, NULL));
    assert(old_meaning.len == 1u && old_meaning.items[0].rhs_plan &&
        old_meaning.items[0].rhs_plan->role == PETTA_PLAN_DATA);
    add_compiled_program_equation(program, &meanings, persistent,
        "(= (catalog-later $x) changed)");
    add_compiled_program_equation(program, &meanings, persistent,
        "(= (catalog-meaning x) (catalog-later 9))");
    assert(petta_program_synchronize_space(program, &meanings));
    PettaCandidateSnapshotLease both_meanings = {0};
    assert(petta_program_candidate_snapshot_lease_profiled(
        program, &meanings, meaning_head, &both_meanings, NULL));
    assert(both_meanings.len == 2u && both_meanings.items[0].rhs_plan &&
        both_meanings.items[1].rhs_plan);
    unsigned data_plans = 0u, calls = 0u;
    for (size_t index = 0u; index < both_meanings.len; index++) {
        data_plans += both_meanings.items[index].rhs_plan->role == PETTA_PLAN_DATA;
        calls += both_meanings.items[index].rhs_plan->role == PETTA_PLAN_STATIC_CALL;
    }
    assert(data_plans == 1u && calls == 1u && old_meaning.items[0].rhs_plan->role == PETTA_PLAN_DATA);
    petta_program_candidate_snapshot_lease_release(&both_meanings);
    petta_program_candidate_snapshot_lease_release(&old_meaning);
    petta_program_free(program);
    space_free(&meanings);
    puts("PASS: notified catalog appends retain occurrence plans and decline stale prefixes");
}

/* A single unnotified append can use the same prefix evidence only when the
 * program's callability domain is exactly the live Space view. */
static void test_unnotified_catalog_append(TermUniverse *universe, Arena *persistent) {
    Space space;
    space_init_with_universe(&space, universe);
    PettaProgram *program = petta_program_new();
    assert(program);
    add_compiled_program_equation(program, &space, persistent,
        "(= (raw-meaning x) (raw-later 9))");
    assert(petta_program_synchronize_space(program, &space));
    SymbolId meaning = symbol_intern_cstr(g_symbols, "raw-meaning");
    PettaCandidateSnapshotLease first = {0};
    assert(petta_program_candidate_snapshot_lease_profiled(program, &space, meaning, &first, NULL));
    assert(first.len == 1u && first.items[0].rhs_plan && first.items[0].rhs_plan->role == PETTA_PLAN_DATA);

    add_unregistered_equation(&space, persistent, "(= (raw-later $x) changed)");
    assert(petta_program_synchronize_space(program, &space));
    add_unregistered_equation(&space, persistent, "(= (raw-meaning x) (raw-later 9))");
    assert(petta_program_synchronize_space(program, &space));
    PettaCandidateSnapshotLease both = {0};
    assert(petta_program_candidate_snapshot_lease_profiled(program, &space, meaning, &both, NULL));
    assert(both.len == 2u);
    unsigned data = 0u, calls = 0u;
    for (size_t index = 0u; index < both.len; index++) {
        assert(both.items[index].rhs_plan);
        data += both.items[index].rhs_plan->role == PETTA_PLAN_DATA;
        calls += both.items[index].rhs_plan->role == PETTA_PLAN_STATIC_CALL;
    }
    assert(data == 1u && calls == 1u && first.items[0].rhs_plan->role == PETTA_PLAN_DATA);
    petta_program_candidate_snapshot_lease_release(&both);
    petta_program_candidate_snapshot_lease_release(&first);

    /* The newly added equation's own head is callable in its source plan. */
    add_unregistered_equation(&space, persistent,
        "(= (raw-recursive x) (raw-recursive x))");
    assert(petta_program_synchronize_space(program, &space));
    PettaCandidateSnapshotLease recursive = {0};
    assert(petta_program_candidate_snapshot_lease_profiled(program, &space,
        symbol_intern_cstr(g_symbols, "raw-recursive"), &recursive, NULL));
    assert(recursive.len == 1u && recursive.items[0].rhs_plan &&
        recursive.items[0].rhs_plan->role == PETTA_PLAN_STATIC_CALL);
    petta_program_candidate_snapshot_lease_release(&recursive);

    /* Two unnotified edits need a full view before either new plan is made. */
    add_unregistered_equation(&space, persistent,
        "(= (raw-batch-use x) (raw-batch-target x))");
    add_unregistered_equation(&space, persistent,
        "(= (raw-batch-target x) target)");
    assert(petta_program_synchronize_space(program, &space));
    PettaCandidateSnapshotLease batch = {0};
    assert(petta_program_candidate_snapshot_lease_profiled(program, &space,
        symbol_intern_cstr(g_symbols, "raw-batch-use"), &batch, NULL));
    assert(batch.len == 1u && batch.items[0].rhs_plan &&
        batch.items[0].rhs_plan->role == PETTA_PLAN_STATIC_CALL);
    petta_program_candidate_snapshot_lease_release(&batch);

    /* A variable-headed equation changes callability even for a head that
     * has no named equation of its own. */
    add_unregistered_equation(&space, persistent,
        "(= ($raw-head wildcard) wildcard-result)");
    assert(petta_program_synchronize_space(program, &space));
    Atom *wild_use = add_unregistered_equation(&space, persistent,
        "(= (raw-wild-use x) (raw-unknown 9))");
    assert(petta_program_synchronize_space(program, &space));
    PettaCandidateSnapshotLease wildcard = {0};
    assert(petta_program_candidate_snapshot_lease_profiled(program, &space,
        symbol_intern_cstr(g_symbols, "raw-wild-use"), &wildcard, NULL));
    bool found_wild_use = false;
    for (size_t index = 0u; index < wildcard.len; index++) {
        if (atom_alpha_eq(wildcard.items[index].equation, wild_use)) {
            assert(wildcard.items[index].rhs_plan &&
                wildcard.items[index].rhs_plan->role == PETTA_PLAN_STATIC_CALL);
            found_wild_use = true;
        }
    }
    assert(found_wild_use);
    petta_program_candidate_snapshot_lease_release(&wildcard);
    petta_program_free(program);
    space_free(&space);

    /* A predeclared but absent head is not in this Space's full live view. */
    Space predeclared;
    space_init_with_universe(&predeclared, universe);
    program = petta_program_new();
    assert(program && petta_program_predeclare_equation(program, &predeclared,
        parse_one(persistent, "(= (raw-predeclared $x) absent)")));
    assert(petta_program_synchronize_space(program, &predeclared));
    add_unregistered_equation(&predeclared, persistent,
        "(= (raw-predeclared-use x) (raw-predeclared x))");
    assert(petta_program_synchronize_space(program, &predeclared));
    PettaCandidateSnapshotLease predeclared_use = {0};
    assert(petta_program_candidate_snapshot_lease_profiled(program, &predeclared,
        symbol_intern_cstr(g_symbols, "raw-predeclared-use"), &predeclared_use, NULL));
    assert(predeclared_use.len == 1u && predeclared_use.items[0].rhs_plan &&
        predeclared_use.items[0].rhs_plan->role == PETTA_PLAN_DATA);
    petta_program_candidate_snapshot_lease_release(&predeclared_use);
    petta_program_free(program);
    space_free(&predeclared);

    /* An unrelated Space in the same program is also outside this view. */
    Space root, other;
    space_init_with_universe(&root, universe);
    space_init_with_universe(&other, universe);
    program = petta_program_new();
    assert(program);
    add_compiled_program_equation(program, &root, persistent, "(= (raw-root x) seed)");
    add_compiled_program_equation(program, &other, persistent, "(= (raw-other $x) elsewhere)");
    assert(petta_program_synchronize_space(program, &root));
    add_unregistered_equation(&root, persistent,
        "(= (raw-other-use x) (raw-other x))");
    assert(petta_program_synchronize_space(program, &root));
    PettaCandidateSnapshotLease other_use = {0};
    assert(petta_program_candidate_snapshot_lease_profiled(program, &root,
        symbol_intern_cstr(g_symbols, "raw-other-use"), &other_use, NULL));
    assert(other_use.len == 1u && other_use.items[0].rhs_plan &&
        other_use.items[0].rhs_plan->role == PETTA_PLAN_DATA);
    petta_program_candidate_snapshot_lease_release(&other_use);
    petta_program_free(program);
    space_free(&root);
    space_free(&other);
    puts("PASS: unnotified single appends preserve occurrence plans and local callability");
}

/* A revision view is an opaque selection authority.  Its contract is the
 * declaration-ordered bag of current occurrences, not whether a particular
 * realization borrowed, copied, or compiled those occurrences. */
static void assert_equation_lease_observes(
        const PettaCandidateSnapshotLease *lease, Space *space,
        Atom *const *expected, size_t expected_count) {
    assert(lease && space && expected);
    assert(lease->len == expected_count);
    for (size_t index = 0u; index < expected_count; index++) {
        assert(lease->items[index].equation);
        assert(atom_alpha_eq(lease->items[index].equation, expected[index]));
        SpaceEquationOccurrence resolved = {0};
        assert(space_equation_occurrence_resolve(
            lease->items[index].occurrence, &resolved));
        assert(atom_alpha_eq(resolved.equation, expected[index]));
    }
}

static void test_program_revision_view_transport(
        TermUniverse *source_universe, Arena *source_arena) {
    static const char *equations[] = {
        "(= (view-hot first) result-first)",
        "(= ($view-head wildcard) result-wildcard)",
        "(= (view-hot duplicate) result-duplicate)",
        "(= (view-hot duplicate) result-duplicate)",
        "(= (view-hot (Pair $x $x)) result-pair)",
        "(= (view-cold other) result-cold)",
    };
    enum {
        EQUATION_COUNT = sizeof(equations) / sizeof(equations[0]),
        HOT_COUNT = 5,
    };

    Space source;
    space_init_with_universe(&source, source_universe);
    PettaProgram *program = petta_program_new();
    assert(program);
    Atom *source_equations[EQUATION_COUNT];
    for (size_t index = 0u; index < EQUATION_COUNT; index++) {
        source_equations[index] = add_compiled_program_equation(
            program, &source, source_arena, equations[index]);
    }

    PettaProgramRevisionView *view =
        petta_program_revision_view_capture(program, &source);
    assert(view);
    PettaProgramRevisionView *reused_view =
        petta_program_revision_view_capture(program, &source);
    assert(reused_view);

    /* A data-only source edit changes the complete Space state without
       changing its ordered equation projection.  The same immutable authority
       remains exact and binds by the smaller projection token. */
    SpaceReadToken source_before_data = space_read_token(&source);
    SpaceEquationToken source_equations_before_data =
        space_equation_token(&source);
    space_add(&source, parse_one(source_arena, "view-source-data"));
    assert(!space_read_token_matches_live_space(
        source_before_data, &source));
    assert(space_equation_token_matches_live_space(
        source_equations_before_data, &source));
    PettaProgramRevisionView *data_reused_view =
        petta_program_revision_view_capture(program, &source);
    assert(data_reused_view);
    PettaProgramRevisionProjection data_source_projection = {0};
    assert(petta_program_revision_view_bind(
        data_reused_view, &source, &data_source_projection));
    assert(petta_program_revision_projection_current(
        &data_source_projection, &source));

    Arena target_arena;
    TermUniverse target_universe;
    Space target;
    arena_init(&target_arena);
    arena_set_runtime_kind(
        &target_arena, CETTA_ARENA_RUNTIME_KIND_PERSISTENT);
    term_universe_init(&target_universe);
    term_universe_set_persistent_arena(
        &target_universe, &target_arena);
    space_init_with_universe(&target, &target_universe);
    Atom *target_equations[EQUATION_COUNT];
    for (size_t index = 0u; index < EQUATION_COUNT; index++) {
        target_equations[index] = add_unregistered_equation(
            &target, &target_arena, equations[index]);
    }

    PettaProgramRevisionProjection projection = {0};
    assert(petta_program_revision_view_bind(
        reused_view, &target, &projection));
    assert(petta_program_revision_projection_current(
        &projection, &target));

    SymbolId hot = symbol_intern_cstr(g_symbols, "view-hot");
    SymbolId absent = symbol_intern_cstr(
        g_symbols, "view-absent");
    assert(hot != SYMBOL_ID_NONE && absent != SYMBOL_ID_NONE);
    PettaCandidateSnapshotLease lease = {0};
    Atom *hot_target_equations[] = {
        target_equations[0], target_equations[1], target_equations[2],
        target_equations[3], target_equations[4],
    };
    assert(petta_program_revision_view_equation_lease(
        &projection, &target, hot, &lease, NULL));
    assert_equation_lease_observes(
        &lease, &target, hot_target_equations, HOT_COUNT);
    petta_program_candidate_snapshot_lease_release(&lease);

    /* Identity-bound workers retain the semantic source roles. An
       alpha-equivalent target, including its shallow transaction image,
       has no authority to borrow source-universe execution pointers. */
    assert(petta_program_revision_view_source_candidate_lease(
        &data_source_projection, &source, hot, &lease, NULL));
    assert(lease.len == HOT_COUNT);
    for (size_t i = 0u; i < lease.len; i++)
        assert(lease.items[i].rhs_plan);
    petta_program_candidate_snapshot_lease_release(&lease);
    assert(!petta_program_revision_view_source_candidate_lease(
        &projection, &target, hot, &lease, NULL));
    Space *private_target = space_heap_clone_shallow(&target);
    assert(private_target);
    assert(petta_program_private_image_candidate_lease(
        program, &projection, &target, private_target, hot, &lease, NULL));
    assert(lease.len == HOT_COUNT);
    for (size_t i = 0u; i < lease.len; i++) {
        assert(!lease.items[i].rhs_plan);
        assert(!lease.items[i].equation_template);
    }
    petta_program_candidate_snapshot_lease_release(&lease);
    space_free(private_target);
    free(private_target);

    /* A variable-headed equation remains an authored occurrence and is the
       only candidate for an otherwise absent relation. */
    assert(petta_program_revision_view_equation_lease(
        &projection, &target, absent, &lease, NULL));
    Atom *absent_target_equations[] = {target_equations[1]};
    assert_equation_lease_observes(
        &lease, &target, absent_target_equations, 1u);
    petta_program_candidate_snapshot_lease_release(&lease);

    SpaceReadToken target_before_data = space_read_token(&target);
    SpaceEquationToken target_equations_before_data =
        space_equation_token(&target);
    space_add(&target, parse_one(&target_arena, "view-target-data"));
    assert(!space_read_token_matches_live_space(
        target_before_data, &target));
    assert(space_equation_token_matches_live_space(
        target_equations_before_data, &target));
    assert(petta_program_revision_projection_current(
        &projection, &target));
    assert(petta_program_revision_view_equation_lease(
        &projection, &target, hot, &lease, NULL));
    assert_equation_lease_observes(
        &lease, &target, hot_target_equations, HOT_COUNT);
    petta_program_candidate_snapshot_lease_release(&lease);

    /* The captured program is a logical-update view: a later source edit
       cannot retag the already transported private image. */
    Atom *source_late = add_compiled_program_equation(
        program, &source, source_arena,
        "(= (view-hot source-late) result-source-late)");
    assert(petta_program_revision_projection_current(
        &projection, &target));
    assert(petta_program_revision_view_equation_lease(
        &projection, &target, hot, &lease, NULL));
    assert_equation_lease_observes(
        &lease, &target, hot_target_equations, HOT_COUNT);
    petta_program_candidate_snapshot_lease_release(&lease);

    /* A source equation edit creates a later frozen selection, while the old
       projection continues to denote its original target selection. */
    PettaProgramRevisionView *revised_view =
        petta_program_revision_view_capture(program, &source);
    assert(revised_view);
    PettaProgramRevisionProjection source_projection = {0};
    assert(petta_program_revision_view_bind(
        revised_view, &source, &source_projection));
    assert(petta_program_revision_projection_current(
        &source_projection, &source));
    assert(petta_program_revision_view_equation_lease(
        &source_projection, &source, hot, &lease, NULL));
    Atom *hot_source_equations[] = {
        source_equations[0], source_equations[1], source_equations[2],
        source_equations[3], source_equations[4], source_late,
    };
    assert_equation_lease_observes(
        &lease, &source, hot_source_equations, HOT_COUNT + 1u);
    petta_program_candidate_snapshot_lease_release(&lease);

    /* A target edit invalidates only optimization evidence.  The same API
       takes the complete live route, includes the new equation exactly once,
       and returns no stale compiled plan. */
    Atom *target_late = add_unregistered_equation(
        &target, &target_arena,
        "(= (view-hot target-late) result-target-late)");
    assert(!petta_program_revision_projection_current(
        &projection, &target));
    assert(petta_program_revision_view_equation_lease(
        &projection, &target, hot, &lease, NULL));
    Atom *hot_target_late_equations[] = {
        target_equations[0], target_equations[1], target_equations[2],
        target_equations[3], target_equations[4], target_late,
    };
    assert_equation_lease_observes(
        &lease, &target, hot_target_late_equations, HOT_COUNT + 1u);
    petta_program_candidate_snapshot_lease_release(&lease);

    /* Missing, reordered, and unrelated equation occurrences cannot inherit
       a view merely because some payloads happen to compare equal. */
    Space unrelated;
    space_init_with_universe(&unrelated, &target_universe);
    add_unregistered_equation(
        &unrelated, &target_arena,
        "(= (view-hot unrelated) result-unrelated)");
    PettaProgramRevisionProjection declined = {0};
    assert(!petta_program_revision_view_bind(
        view, &unrelated, &declined));
    assert(!declined.view);

    Space reordered;
    space_init_with_universe(&reordered, &target_universe);
    for (size_t index = EQUATION_COUNT; index > 0u; index--) {
        add_unregistered_equation(
            &reordered, &target_arena, equations[index - 1u]);
    }
    assert(!petta_program_revision_view_bind(
        view, &reordered, &declined));
    assert(!declined.view);

    space_free(&reordered);
    space_free(&unrelated);
    space_free(&target);
    term_universe_free(&target_universe);
    arena_free(&target_arena);
    petta_program_revision_view_free(revised_view);
    petta_program_revision_view_free(data_reused_view);
    petta_program_revision_view_free(reused_view);
    petta_program_revision_view_free(view);
    petta_program_free(program);
    space_free(&source);
    puts("PASS: revision-bound equation selection preserves ordered"
         " occurrences and falls back safely after mutation");
}

typedef struct {
    Space *source, *image;
    PettaTransactionCatalog *catalog;
} TestPrivateProgramImage;

static PettaTransactionCatalog *test_private_program_catalog(void *raw, const Space *space) {
    TestPrivateProgramImage *image = raw;
    return image->image == space ? image->catalog : NULL;
}
static Space *test_private_program_map(void *raw, Space *space) {
    TestPrivateProgramImage *image = raw;
    return image->source == space ? image->image : space;
}
static Space *test_private_program_image_at(void *raw, size_t index) {
    return index == 0u ? ((TestPrivateProgramImage *)raw)->image : NULL;
}
static PettaProgramPrivateScope test_private_program_scope(
        PettaProgram *program, TestPrivateProgramImage *image) {
    return (PettaProgramPrivateScope){.program = program, .context = image,
        .catalog = test_private_program_catalog, .map = test_private_program_map,
        .image_at = test_private_program_image_at};
}

static void test_program_transferred_roles(TermUniverse *universe, Arena *arena) {
    Arena foreign_arena;
    TermUniverse foreign_universe;
    arena_init(&foreign_arena);
    arena_set_runtime_kind(&foreign_arena, CETTA_ARENA_RUNTIME_KIND_PERSISTENT);
    term_universe_init(&foreign_universe);
    term_universe_set_persistent_arena(&foreign_universe, &foreign_arena);
    Space source, target, later;
    space_init_with_universe(&source, &foreign_universe);
    space_init_with_universe(&target, universe);
    space_init_with_universe(&later, universe);
    PettaProgram *program = petta_program_new();
    assert(program && petta_program_enable_analysis(program));
    add_compiled_program_equation(program, &source, &foreign_arena,
        "(= (transport-id $x) $x)");
    add_compiled_program_equation(program, &source, &foreign_arena,
        "(= (transport-id $x) $x)");
    add_compiled_program_equation(program, &source, &foreign_arena,
        "(= (transport-held) (transport-later 7))");
    add_indexed_program_equation(program, &source, &foreign_arena,
        "(: transport-type-marker TransportType)");
    SymbolId held_head = symbol_intern_cstr(g_symbols, "transport-held");
    PettaCandidateSnapshotLease original = {0};
    assert(petta_program_candidate_snapshot_lease_profiled(
        program, &source, held_head, &original, NULL));
    assert(original.len == 1u && original.items[0].rhs_plan &&
           !original.items[0].rhs_plan->contains_call);
    uint8_t original_role = original.items[0].rhs_plan->role;
    petta_program_candidate_snapshot_lease_release(&original);
    /* Recompiling against the new global domain would incorrectly turn the
     * held body into a call. Transport must retain the authored decision. */
    add_compiled_program_equation(program, &later, arena,
        "(= (transport-later $x) $x)");
    for (CettaIndex i = 0u; i < space_length64(&source); i++)
        assert(space_admit_atom(&target, arena,
            atom_deep_copy(arena, space_get_at64(&source, i))));
    assert(petta_program_transfer_space_roles(program, &source, &target));
    PettaCandidateSnapshotLease copied = {0};
    assert(petta_program_candidate_snapshot_lease_profiled(
        program, &target, held_head, &copied, NULL));
    assert(copied.len == 1u && copied.items[0].rhs_plan->role == original_role &&
           !copied.items[0].rhs_plan->contains_call);
    assert(!arena_owns_ptr(&foreign_arena, copied.items[0].equation));
    assert(!arena_owns_ptr(&foreign_arena, copied.items[0].activation_layout.rhs));
    petta_program_candidate_snapshot_lease_release(&copied);
    petta_program_forget_space(program, &source);
    space_free(&source);
    term_universe_free(&foreign_universe);
    arena_free(&foreign_arena);
    assert(petta_program_candidate_snapshot_lease_profiled(program, &target,
        symbol_intern_cstr(g_symbols, "transport-id"), &copied, NULL));
    assert(copied.len == 2u && copied.items[0].equation_template &&
           copied.items[1].equation_template);
    petta_program_candidate_snapshot_lease_release(&copied);
    Atom **types = NULL;
    assert(petta_program_declared_types(program,
        parse_one(arena, "transport-type-marker"), arena, &types) == 1u);
    assert(atom_eq(types[0], parse_one(arena, "TransportType")));
    free(types);
    petta_program_free(program);
    space_free(&target);
    space_free(&later);
    puts("PASS: transported spaces retain occurrence roles, duplicate equations and types after source retirement");
}

static void test_private_transient_value_isolation(TermUniverse *universe, Arena *arena) {
    Space source;
    space_init_with_universe(&source, universe);
    PettaProgram *program = petta_program_new();
    assert(program && petta_program_synchronize_space(program, &source));
    Arena input;
    arena_init_detached(&input);
    const Arena *sources[] = {&input};
    PettaTranslationEnvironment environment = {.source_arenas = sources,
        .source_arena_count = 1u, .host_identity = g_symbols,
        .symbol_table_instance = symbol_table_instance_id(g_symbols)};
    Atom *future = parse_one(&input, "(private-value-future 7)");
    assert(transient_plan_is_value(program, future, &environment));
    Space *working = space_heap_clone_shallow(&source);
    assert(working);
    PettaTransactionCatalog *catalog = petta_program_transaction_catalog_new(
        program, &source, working, true);
    assert(catalog);
    TestPrivateProgramImage image = {&source, working, catalog};
    PettaProgramPrivateScope scope = test_private_program_scope(program, &image);
    petta_program_private_scope_enter(&scope);
    add_compiled_program_equation(program, working, arena,
        "(= (private-value-future $x) $x)");
    /* A public positive value certificate is inapplicable to this private
     * definition revision even when the syntax/arena addresses are identical. */
    assert(!transient_plan_is_value(program, future, &environment));
    Atom *payload = atom_int(&input, 0);
    Atom *head = atom_symbol(&input, "private-payload-box");
    Atom *trees[128];
    for (size_t i = 0u; i < 128u; i++)
        trees[i] = payload = atom_expr2(&input, head, payload);
    const PettaPlanNode *value = petta_program_plan_transient(program, payload, &environment);
    assert(value && value->role == PETTA_PLAN_VALUE && value->child_count == 0u);
    CettaStorageCensus warm = {0};
    petta_program_storage_census(program, &warm);
    cetta_storage_finish(&warm);
    assert(!warm.incomplete && !warm.overflow);
    size_t bytes = warm.bytes;
    cetta_storage_census_free(&warm);
    for (size_t i = 0u; i < 128u; i++) {
        const PettaPlanNode *plan = petta_program_plan_transient(program, trees[i], &environment);
        assert(plan == value);
    }
    CettaStorageCensus after = {0};
    petta_program_storage_census(program, &after);
    cetta_storage_finish(&after);
    assert(!after.incomplete && !after.overflow && after.bytes == bytes);
    cetta_storage_census_free(&after);
    petta_program_private_scope_leave(&scope);
    assert(transient_plan_is_value(program, future, &environment));
    petta_program_transaction_catalog_free(catalog);
    space_free(working); free(working);
    petta_program_free(program);
    space_free(&source);
    arena_free(&input);
    puts("PASS: private value admission isolates public certificates and retains constant plan storage for data shapes");
}

static void test_program_private_catalog_scope(TermUniverse *universe, Arena *arena) {
    Space source;
    space_init_with_universe(&source, universe);
    PettaProgram *program = petta_program_new();
    assert(program);
    add_compiled_program_equation(program, &source, arena, "(= (private-keep $x) $x)");
    assert(petta_program_enable_analysis(program));
    SymbolId keep = symbol_intern_cstr(g_symbols, "private-keep");
    Atom *future = parse_one(arena, "(private-future)");
    const PettaPlanNode *before = petta_program_plan_current(program, future);
    assert(before && !before->relation_head_admitted);
    PettaCandidateSnapshotLease held = {0};
    assert(petta_program_candidate_snapshot_lease_profiled(program, &source, keep, &held, NULL));
    assert(held.len == 1u && held.items[0].rhs_plan && held.items[0].rhs_plan->role == PETTA_PLAN_VALUE);
    const PettaPlanNode *held_plan = held.items[0].rhs_plan;

    Space *outer = space_heap_clone_shallow(&source);
    assert(outer);
    PettaTransactionCatalog *outer_catalog = petta_program_transaction_catalog_new(program, &source, outer, true);
    assert(outer_catalog);
    TestPrivateProgramImage outer_image = {&source, outer, outer_catalog};
    PettaProgramPrivateScope outer_scope = test_private_program_scope(program, &outer_image);
    petta_program_private_scope_enter(&outer_scope);
    add_compiled_program_equation(program, outer, arena, "(= (private-future) 99)");
    Atom *declaration = parse_one(arena, "(: private-type-marker PrivateType)");
    space_add(outer, declaration);
    assert(petta_program_note_add(program, outer, declaration, NULL));
    Atom *type_subject = parse_one(arena, "private-type-marker");
    Atom **types = NULL;
    assert(petta_program_declared_types(program, type_subject, arena, &types) == 1u);
    free(types); types = NULL;
    const PettaPlanNode *inside = petta_program_plan_current(program, future);
    assert(inside && inside->relation_head_admitted && space_length64(&source) == 1u);

    Space *inner = space_heap_clone_shallow(outer);
    assert(inner);
    PettaTransactionCatalog *inner_catalog = petta_program_transaction_catalog_new(program, outer, inner, true);
    assert(inner_catalog);
    TestPrivateProgramImage inner_image = {outer, inner, inner_catalog};
    PettaProgramPrivateScope inner_scope = test_private_program_scope(program, &inner_image);
    petta_program_private_scope_enter(&inner_scope);
    add_compiled_program_equation(program, inner, arena, "(= (private-inner $x) $x)");
    PettaCandidateSnapshotLease private_lease = {0};
    assert(petta_program_candidate_snapshot_lease_profiled(program, inner, keep, &private_lease, NULL));
    assert(private_lease.len == 1u && private_lease.items[0].rhs_plan == held_plan);
    petta_program_candidate_snapshot_lease_release(&private_lease);
    assert(petta_program_transaction_reserve_publication(program, 1u));
    space_replace_contents(outer, inner);
    petta_program_transaction_catalog_publish(program, outer, inner_catalog);
    petta_program_private_scope_leave(&inner_scope);
    petta_program_transaction_catalog_free(inner_catalog);
    space_free(inner); free(inner);
    Atom *inner_call = parse_one(arena, "(private-inner x)");
    const PettaPlanNode *nested = petta_program_plan_current(program, inner_call);
    assert(nested && nested->relation_head_admitted && space_length64(outer) == 4u);

    /* Leaving a private scope must restore public callability, including
       after a nested publication. A failed reservation publishes nothing. */
    petta_program_private_scope_leave(&outer_scope);
    const PettaPlanNode *outside = petta_program_plan_current(program, future);
    assert(outside && !outside->relation_head_admitted);
    assert(petta_program_declared_types(program, type_subject, arena, &types) == 0u);
    free(types); types = NULL;
    assert(!petta_program_transaction_reserve_publication(program, SIZE_MAX));
    assert(space_length64(&source) == 1u);
    petta_program_private_scope_enter(&outer_scope);
    assert(petta_program_transaction_reserve_publication(program, 1u));
    space_replace_contents(&source, outer);
    petta_program_transaction_catalog_publish(program, &source, outer_catalog);
    petta_program_private_scope_leave(&outer_scope);
    petta_program_transaction_catalog_free(outer_catalog);
    space_free(outer); free(outer);
    const PettaPlanNode *published = petta_program_plan_current(program, future);
    assert(published && published->relation_head_admitted && space_length64(&source) == 4u);
    assert(petta_program_declared_types(program, type_subject, arena, &types) == 1u);
    free(types);
    assert(held.items[0].rhs_plan == held_plan && held_plan->role == PETTA_PLAN_VALUE);
    petta_program_candidate_snapshot_lease_release(&held);

    Arena foreign_arena;
    TermUniverse foreign_universe;
    Space foreign;
    arena_init(&foreign_arena);
    arena_set_runtime_kind(&foreign_arena, CETTA_ARENA_RUNTIME_KIND_PERSISTENT);
    term_universe_init(&foreign_universe);
    term_universe_set_persistent_arena(&foreign_universe, &foreign_arena);
    space_init_with_universe(&foreign, &foreign_universe);
    assert(!petta_program_transaction_catalog_new(program, &source, &foreign, true));
    space_free(&foreign); term_universe_free(&foreign_universe); arena_free(&foreign_arena);
    petta_program_free(program); space_free(&source);
    puts("PASS: private catalogs isolate callability, compose nested publication and retain active source plans");
}

static void test_program_analysis_sidecar_interop(
    TermUniverse *universe, Arena *persistent, Arena *scratch) {
    Space shared_space;
    space_init_with_universe(&shared_space, universe);
    PettaProgram *program = petta_program_new();
    assert(program);
    assert(!petta_program_analysis_enabled(program));

    Atom *ordinary_annotation = add_indexed_program_equation(
        program, &shared_space, persistent,
        "(: ordinary-shared-value OrdinarySharedType)");
    assert(space_length64(&shared_space) == 1u);
    assert(space_get_at64(&shared_space, 0u) == ordinary_annotation);
    Atom *code_shaped = add_indexed_program_equation(program, &shared_space, persistent,
        "(sidecar-row (+ 1 2))");
    Atom *duplicate = add_indexed_program_equation(program, &shared_space, persistent,
        "(sidecar-row (+ 1 2))");
    assert(space_length64(&shared_space) == 3u && atom_eq(code_shaped, duplicate));
    assert(atom_eq(space_get_at64(&shared_space, 1u), code_shaped) &&
        atom_eq(space_get_at64(&shared_space, 2u), duplicate));

    Atom **types = NULL;
    assert(petta_program_declared_types(
               program, ordinary_annotation->expr.elems[1],
               scratch, &types) == 0u);
    free(types);

    assert(petta_program_enable_analysis(program));
    assert(petta_program_analysis_enabled(program));
    assert(space_length64(&shared_space) == 3u &&
        atom_eq(space_get_at64(&shared_space, 1u), parse_one(scratch, "(sidecar-row (+ 1 2))")) &&
        atom_eq(space_get_at64(&shared_space, 2u), parse_one(scratch, "(sidecar-row (+ 1 2))")));
    types = NULL;
    assert(petta_program_declared_types(
               program, ordinary_annotation->expr.elems[1],
               scratch, &types) == 1u);
    assert(atom_alpha_eq(
        types[0], parse_one(scratch, "OrdinarySharedType")));
    free(types);

    Atom *typed_annotation = add_indexed_program_equation(
        program, &shared_space, persistent,
        "(: typed-shared-value TypedSharedType)");
    assert(space_length64(&shared_space) == 4u);
    assert(space_get_at64(&shared_space, 0u) == ordinary_annotation);
    assert(space_get_at64(&shared_space, 3u) == typed_annotation);
    types = NULL;
    assert(petta_program_declared_types(
               program, typed_annotation->expr.elems[1],
               scratch, &types) == 1u);
    assert(atom_alpha_eq(
        types[0], parse_one(scratch, "TypedSharedType")));
    free(types);

    petta_program_free(program);
    space_free(&shared_space);
    puts("PASS: semantic-ledger analysis sidecar preserves source rows and duplicate occurrences");
}

static void test_typed_data_purity_boundary(
    TermUniverse *universe, Arena *persistent) {
    Space typed_space;
    space_init_with_universe(&typed_space, universe);
    PettaProgram *program = petta_program_new();
    assert(program);

    add_compiled_program_equation(
        program, &typed_space, persistent,
        "(= (safe-typed-data $x) (: payload (id $x)))");
    add_compiled_program_equation(
        program, &typed_space, persistent,
        "(= (effectful-typed-data $state $x)"
        "   (: payload (change-state! $state $x)))");
    add_compiled_program_equation(
        program, &typed_space, persistent,
        "(= (effectful-arrow-data $state $x)"
        "   (-> (change-state! $state $x) result))");
    add_compiled_program_equation(
        program, &typed_space, persistent,
        "(= (safe-let-star $x)"
        "   (let* (((pair $left $right) (pair $x payload)))"
        "     (id $left)))");
    add_compiled_program_equation(
        program, &typed_space, persistent,
        "(= (let-star-pattern-is-data $x)"
        "   (let* (((change-state! $state $value)"
        "            (pair inert $x)))"
        "     ok))");
    add_compiled_program_equation(
        program, &typed_space, persistent,
        "(= (effectful-let-star $state $x)"
        "   (let* (($value (change-state! $state $x)))"
        "     $value))");

    assert(petta_program_relation_table_safe(
        program, &typed_space,
        symbol_intern_cstr(g_symbols, "safe-typed-data"), 1u));
    assert(!petta_program_relation_table_safe(
        program, &typed_space,
        symbol_intern_cstr(g_symbols, "effectful-typed-data"), 2u));
    assert(!petta_program_relation_table_safe(
        program, &typed_space,
        symbol_intern_cstr(g_symbols, "effectful-arrow-data"), 2u));
    assert(petta_program_relation_table_safe(
        program, &typed_space,
        symbol_intern_cstr(g_symbols, "safe-let-star"), 1u));
    assert(petta_program_relation_table_safe(
        program, &typed_space,
        symbol_intern_cstr(
            g_symbols, "let-star-pattern-is-data"), 1u));
    assert(!petta_program_relation_table_safe(
        program, &typed_space,
        symbol_intern_cstr(g_symbols, "effectful-let-star"), 2u));

    assert(petta_program_classify_resolved_call(
               program, &typed_space,
               parse_one(persistent, "(if True yes no)")) ==
           PETTA_RESOLVED_CALL_MACHINE_LOCAL);
    assert(petta_program_classify_resolved_call(
               program, &typed_space,
               parse_one(persistent, "(unknown-constructor payload)")) ==
           PETTA_RESOLVED_CALL_MACHINE_LOCAL);
    assert(petta_program_classify_resolved_call(
               program, &typed_space,
               parse_one(persistent, "(safe-typed-data payload)")) ==
           PETTA_RESOLVED_CALL_RELATION);
    assert(petta_program_classify_resolved_call(
               program, &typed_space,
               parse_one(
                   persistent,
                   "(effectful-typed-data state payload)")) ==
           PETTA_RESOLVED_CALL_UNSAFE);

    petta_program_free(program);
    space_free(&typed_space);
}

static void test_compiled_module_view_callability(
    TermUniverse *universe, Arena *persistent) {
    Space provider, importer;
    space_init_with_universe(&provider, universe);
    space_init_with_universe(&importer, universe);
    PettaProgram *program = petta_program_new();
    assert(program);
    space_add(&provider, parse_one(persistent,
        "(= (module-provided $x) (answer $x))"));
    assert(space_add_dependency(&importer, &provider));
    space_add(&importer, parse_one(persistent,
        "(= (module-local $x) (module-provided $x))"));
    assert(petta_program_synchronize_space(program, &importer));
    PettaEquationCandidate *candidates = NULL;
    size_t count = 0u;
    SymbolId head = symbol_intern_cstr(g_symbols, "module-local");
    assert(petta_program_candidate_snapshot(
        program, &importer, head, &candidates, &count));
    assert(count == 1u && candidates[0].rhs_plan);
    assert(candidates[0].rhs_plan->role == PETTA_PLAN_STATIC_CALL);
    assert(candidates[0].rhs_plan->relation_head_admitted);
    free(candidates);

    /* The provider's equations are not copied into the importer's catalog.
     * A newly admitted equation observes the current module view; an older
     * equation retains the plan with which it was originally admitted. */
    uint64_t previous = space_revision(&importer);
    space_add(&provider, parse_one(persistent,
        "(= (module-added $x) (later $x))"));
    assert(space_revision(&importer) != previous);
    space_add(&importer, parse_one(persistent,
        "(= (module-new-local $x) (module-added $x))"));
    assert(petta_program_synchronize_space(program, &importer));
    candidates = NULL;
    count = 0u;
    assert(petta_program_candidate_snapshot(program, &importer,
        symbol_intern_cstr(g_symbols, "module-new-local"),
        &candidates, &count));
    assert(count == 1u && candidates[0].rhs_plan);
    assert(candidates[0].rhs_plan->role == PETTA_PLAN_STATIC_CALL);
    free(candidates);
    assert(space_length64(&importer) == 2u);
    assert(space_view_length64(&importer) == 4u);
    petta_program_free(program);
    space_free(&importer);
    space_free(&provider);
    puts("PASS: compiled callability includes linked module equations");
}

static void test_evaluator_neutral_structural_equation_classification(
    TermUniverse *universe, Arena *persistent) {
    Space structural_space;
    space_init_with_universe(&structural_space, universe);
    PettaProgram *program = petta_program_new();
    assert(program);

    space_add(
        &structural_space,
        parse_one(persistent, "(= (portable Z) base)"));
    space_add(
        &structural_space,
        parse_one(
            persistent,
            "(= (portable (S $n)) (portable $n))"));
    Atom *portable_call =
        parse_one(persistent, "(portable (S (S Z)))");
    assert(petta_program_synchronize_space(
        program, &structural_space));
    assert(petta_program_relational_execution_class(
               program, &structural_space, portable_call) ==
           CETTA_RELATIONAL_EXECUTION_STRUCTURAL_EQUATIONS_V1);

    /* A revision change invalidates the qualification until the complete
     * occurrence catalog has been rebuilt from that exact Space revision. */
    space_add(
        &structural_space,
        parse_one(persistent, "unrelated-data"));
    assert(petta_program_relational_execution_class(
               program, &structural_space, portable_call) ==
           CETTA_RELATIONAL_EXECUTION_UNQUALIFIED);
    assert(petta_program_synchronize_space(
        program, &structural_space));
    assert(petta_program_relational_execution_class(
               program, &structural_space, portable_call) ==
           CETTA_RELATIONAL_EXECUTION_STRUCTURAL_EQUATIONS_V1);

    Space intrinsic_space;
    space_init_with_universe(&intrinsic_space, universe);
    space_add(
        &intrinsic_space,
        parse_one(
            persistent,
            "(= (portable-intrinsic $x) (+ $x 1))"));
    assert(petta_program_synchronize_space(
        program, &intrinsic_space));
    assert(petta_program_relational_execution_class(
               program, &intrinsic_space,
               parse_one(persistent, "(portable-intrinsic 2)")) ==
           CETTA_RELATIONAL_EXECUTION_UNQUALIFIED);

    Space list_space;
    space_init_with_universe(&list_space, universe);
    space_add(
        &list_space,
        parse_one(
            persistent,
            "(= (portable-cons $x) (cons $x ()))"));
    assert(petta_program_synchronize_space(program, &list_space));
    assert(petta_program_relational_execution_class(
               program, &list_space,
               parse_one(persistent, "(portable-cons item)")) ==
           CETTA_RELATIONAL_EXECUTION_UNQUALIFIED);

    Space open_head_space;
    space_init_with_universe(&open_head_space, universe);
    space_add(
        &open_head_space,
        parse_one(persistent, "(= (portable-open $x) ok)"));
    space_add(
        &open_head_space,
        parse_one(persistent, "(= ($callable $x) dynamic)"));
    assert(petta_program_synchronize_space(
        program, &open_head_space));
    assert(petta_program_relational_execution_class(
               program, &open_head_space,
               parse_one(persistent, "(portable-open item)")) ==
           CETTA_RELATIONAL_EXECUTION_UNQUALIFIED);

    petta_program_free(program);
    space_free(&open_head_space);
    space_free(&list_space);
    space_free(&intrinsic_space);
    space_free(&structural_space);
    puts("PASS: evaluator-neutral structural equations qualify exactly");
}

static void expect_answers(
    Space *space, Arena *arena, const char *query_source,
    const char *const *expected_sources, size_t expected_count) {
    Atom *query = parse_one(arena, query_source);
    assert(query);
    PettaMachine machine;
    assert(petta_machine_init(
        &machine, space, arena, query, NULL, NULL));

    for (size_t index = 0u; index < expected_count; index++) {
        Atom *answer = NULL;
        Bindings environment;
        PettaMachineStep step =
            petta_machine_next(&machine, &answer, &environment);
        if (step != PETTA_MACHINE_STEP_ANSWER) {
            fprintf(stderr,
                    "PeTTa machine stopped at step %d while solving ",
                    (int)step);
            atom_print(query, stderr);
            fputc('\n', stderr);
            abort();
        }
        const char *source = expected_sources[index];
        bool retained = strncmp(source, "@retained ", 10u) == 0;
        Atom *expected = parse_one(arena, source + (retained ? 10u : 0u));
        assert(expected);
        if (retained) {
            assert(expected->kind == ATOM_EXPR && expected->expr.len == 3u);
            Atom *base = NULL;
            Atom *arguments = NULL;
            assert(petta_semantics_partial_view(answer, &base, &arguments));
            assert(atom_alpha_eq(base, expected->expr.elems[1]));
            assert(atom_alpha_eq(arguments, expected->expr.elems[2]));
            assert(!atom_alpha_eq(answer, expected));
        }
        if (!retained && !atom_alpha_eq(answer, expected)) {
            fputs("unexpected PeTTa machine answer: ", stderr);
            atom_print(answer, stderr);
            fputs(" expected ", stderr);
            atom_print(expected, stderr);
            fputc('\n', stderr);
            abort();
        }
        bindings_free(&environment);
    }

    Atom *answer = NULL;
    Bindings environment;
    PettaMachineStep final_step = petta_machine_next(
        &machine, &answer, &environment);
    if (final_step != PETTA_MACHINE_STEP_EXHAUSTED) {
        fprintf(stderr,
                "PeTTa machine produced step %d after %zu expected answers for ",
                (int)final_step, expected_count);
        atom_print(query, stderr);
        if (answer) {
            fputs(": ", stderr);
            atom_print(answer, stderr);
        }
        fputc('\n', stderr);
        abort();
    }
    bindings_free(&environment);
    PettaMachineStats stats;
    assert(petta_machine_stats(&machine, &stats));
    assert(stats.answers == expected_count);
    assert(stats.transitions >= expected_count);
    petta_machine_destroy(&machine);
}

static bool match_decision_receipt_relation_admissible(
    void *context, Space *space,
    SymbolId head, CettaExprLen arity) {
    (void)context;
    (void)space;
    (void)head;
    (void)arity;
    return true;
}

typedef struct {
    SymbolId nested_head;
    uint64_t revision;
    size_t classification_calls;
    bool unavailable;
} MatchDecisionCallabilityAuthorityProbe;

static bool match_decision_callability_authority_token(
    void *context, PettaMachineAuthorityToken *token) {
    MatchDecisionCallabilityAuthorityProbe *probe = context;
    if (!probe || !token || probe->unavailable)
        return false;
    *token = (PettaMachineAuthorityToken){
        .words = {
            UINT64_C(0x6d61746368), UINT64_C(0x617574686f726974),
            probe->revision,
        },
        .length = 3u,
    };
    return true;
}

static PettaMachineHostMode match_decision_callability_classify(
    void *context, Space *space, Atom *expression) {
    (void)space;
    MatchDecisionCallabilityAuthorityProbe *probe = context;
    if (!probe || !expression || expression->kind != ATOM_EXPR ||
        expression->expr.len != 2u ||
        !atom_is_symbol_id(expression->expr.elems[0],
                           probe->nested_head)) {
        return PETTA_MACHINE_HOST_NONE;
    }
    probe->classification_calls++;
    return probe->revision >= 2u
        ? PETTA_MACHINE_HOST_READY_APPLICATION
        : PETTA_MACHINE_HOST_NONE;
}

/* Mechanism qualification: a still-valid exact key may be reused, but a
 * changed or unavailable authority must not authorize the cached decision.
 * The answer stream is identical in all three cases; compilation counters
 * distinguish correct dependency checking from an accidental stale hit. */
static void test_match_decision_cache_entry_authority(
    TermUniverse *universe, Arena *persistent, Arena *answers) {
    for (unsigned change = 0u; change < 3u; change++) {
        Space cache_space;
        space_init_with_universe(&cache_space, universe);
        add_equation(&cache_space, persistent,
                   "(= (cache-authority-lookup $x) first)");
        add_equation(&cache_space, persistent,
                   "(= (cache-authority-lookup $x) second)");
        MatchDecisionCallabilityAuthorityProbe probe = {.revision = 1u};
        PettaMachineHost host = {
            .context = &probe,
            .tabled_relation_admissible =
                match_decision_receipt_relation_admissible,
            .callability_authority_token =
                match_decision_callability_authority_token,
        };
        Atom *query = parse_one(answers,
            "(let $ignored (superpose (left right))"
            " (cache-authority-lookup payload))");
        assert(query);
        PettaMachine machine;
        assert(petta_machine_init(
            &machine, &cache_space, answers, query, NULL, &host));
        PettaMachineStats before = {0};
        for (unsigned result = 0u; result < 4u; result++) {
            Atom *answer = NULL;
            Bindings environment;
            assert(petta_machine_next(&machine, &answer, &environment) ==
                   PETTA_MACHINE_STEP_ANSWER);
            assert(atom_alpha_eq(answer, parse_one(answers,
                result % 2u == 0u ? "first" : "second")));
            bindings_free(&environment);
            if (result == 1u) {
                assert(petta_machine_stats(&machine, &before));
                assert(before.match_decision_compilations > 0u);
                if (change == 1u) probe.revision++;
                if (change == 2u) probe.unavailable = true;
            }
        }
        Atom *answer = NULL;
        Bindings environment;
        assert(petta_machine_next(&machine, &answer, &environment) ==
               PETTA_MACHINE_STEP_EXHAUSTED);
        bindings_free(&environment);
        PettaMachineStats after;
        assert(petta_machine_stats(&machine, &after));
        if (change == 0u) {
            assert(after.match_decision_cache_hits > before.match_decision_cache_hits);
            assert(after.match_decision_compilations == before.match_decision_compilations);
        } else {
            assert(after.match_decision_compilations > before.match_decision_compilations);
        }
        petta_machine_destroy(&machine);
        space_free(&cache_space);
    }
    puts("PASS: cached selection rechecks changed and unavailable authority");
}

static void test_match_decision_callability_authority_receipt(
    TermUniverse *universe, Arena *persistent, Arena *answers) {
    Space authority_space;
    space_init_with_universe(&authority_space, universe);
    add_equation(
        &authority_space, persistent,
        "(= (authority-receipt (authority-nested $x)) first)");
    add_equation(
        &authority_space, persistent,
        "(= (authority-receipt $x) second)");
    /* A third shape makes the argument a guaranteed discriminator, so a
     * bound call is selected, and verified, rather than kept in order. */
    add_equation(
        &authority_space, persistent,
        "(= (authority-receipt (authority-other $x)) third)");

    MatchDecisionCallabilityAuthorityProbe probe = {
        .nested_head = symbol_intern_cstr(
            g_symbols, "authority-nested"),
        .revision = 1u,
    };
    assert(probe.nested_head != SYMBOL_ID_NONE);
    Atom *query = parse_one(
        answers, "(authority-receipt (authority-nested payload))");
    assert(query);
    PettaMachineHost host = {
        .context = &probe,
        .tabled_relation_admissible =
            match_decision_receipt_relation_admissible,
        .classify = match_decision_callability_classify,
        .callability_authority_token =
            match_decision_callability_authority_token,
    };
#if CETTA_BUILD_WITH_RUNTIME_STATS
    bool stats_were_enabled = cetta_runtime_stats_is_enabled();
    cetta_runtime_stats_reset();
    cetta_runtime_stats_enable();
#endif
    PettaMachine machine;
    assert(petta_machine_init(
        &machine, &authority_space, answers, query, NULL, &host));
    Atom *answer = NULL;
    Bindings environment;
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_ANSWER);
    assert(atom_alpha_eq(answer, parse_one(answers, "first")));
    bindings_free(&environment);

    /* The first answer is already observed under authority revision one.
     * Before retrying the remaining alternative, make the nested occurrence
     * host-callable.  A retained structural receipt is no longer a proof
     * about the current authority, so canonical matching must resume. */
    probe.revision = 2u;
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_ANSWER);
    assert(atom_alpha_eq(answer, parse_one(answers, "second")));
    bindings_free(&environment);
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_EXHAUSTED);
    bindings_free(&environment);
    assert(probe.classification_calls > 0u);

#if CETTA_BUILD_WITH_RUNTIME_STATS
    CettaRuntimeStats authority_stats = {0};
    cetta_runtime_stats_snapshot(&authority_stats);
    uint64_t attempts = authority_stats.counters[
        CETTA_RUNTIME_COUNTER_PETTA_MATCH_DECISION_SHAPE_RECEIPT_ATTEMPT];
    uint64_t reuses = authority_stats.counters[
        CETTA_RUNTIME_COUNTER_PETTA_MATCH_DECISION_SHAPE_RECEIPT_REUSE];
    uint64_t stale = authority_stats.counters[
        CETTA_RUNTIME_COUNTER_PETTA_MATCH_DECISION_SHAPE_RECEIPT_STALE];
    assert(attempts == reuses + stale);
    assert(stale > 0u);
    if (!stats_were_enabled)
        cetta_runtime_stats_disable();
#endif
    petta_machine_destroy(&machine);
    space_free(&authority_space);
    puts("PASS: structural receipt expires on host callability authority");
}

static void test_match_decision_verification_receipt_revision(
    TermUniverse *universe, Arena *persistent, Arena *answers) {
    Space receipt_space;
    space_init_with_universe(&receipt_space, universe);
    add_equation(
        &receipt_space, persistent,
        "(= (receipt-revision (node $x)) receipt-first)");
    add_equation(
        &receipt_space, persistent,
        "(= (receipt-revision (node $x)) receipt-second)");
    /* A third shape makes the argument a guaranteed discriminator, so a
     * bound call is selected, and verified, rather than kept in order. */
    add_equation(
        &receipt_space, persistent,
        "(= (receipt-revision (leaf $x)) receipt-leaf)");

    Atom *query = parse_one(
        answers, "(receipt-revision (node payload))");
    assert(query);
    PettaMachineHost host = {
        .tabled_relation_admissible =
            match_decision_receipt_relation_admissible,
    };
#if CETTA_BUILD_WITH_RUNTIME_STATS
    bool stats_were_enabled = cetta_runtime_stats_is_enabled();
    cetta_runtime_stats_reset();
    cetta_runtime_stats_enable();
#endif
    PettaMachine machine;
    assert(petta_machine_init(
        &machine, &receipt_space, answers, query, NULL, &host));
    Atom *answer = NULL;
    Bindings environment;
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_ANSWER);
    assert(atom_alpha_eq(
        answer, parse_one(answers, "receipt-first")));
    bindings_free(&environment);

    /* The retained candidate set and query are unchanged, but the dynamic
     * structural predicate may consult callability derived from Space
     * contents.  A real external mutation therefore invalidates only the
     * verifier receipt; the canonical candidate snapshot remains usable. */
    add_equation(
        &receipt_space, persistent,
        "(= (receipt-unrelated) changed)");
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_ANSWER);
    assert(atom_alpha_eq(
        answer, parse_one(answers, "receipt-second")));
    bindings_free(&environment);
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_EXHAUSTED);
    bindings_free(&environment);

#if CETTA_BUILD_WITH_RUNTIME_STATS
    CettaRuntimeStats receipt_stats = {0};
    cetta_runtime_stats_snapshot(&receipt_stats);
    uint64_t attempts = receipt_stats.counters[
        CETTA_RUNTIME_COUNTER_PETTA_MATCH_DECISION_SHAPE_RECEIPT_ATTEMPT];
    uint64_t reuses = receipt_stats.counters[
        CETTA_RUNTIME_COUNTER_PETTA_MATCH_DECISION_SHAPE_RECEIPT_REUSE];
    uint64_t stale = receipt_stats.counters[
        CETTA_RUNTIME_COUNTER_PETTA_MATCH_DECISION_SHAPE_RECEIPT_STALE];
    assert(attempts == reuses + stale);
    /* This test mutates Space between alternatives: at least one retained
     * receipt must therefore be rejected, without prescribing how many
     * scheduler-level attempts occurred before that transition. */
    assert(reuses > 0u);
    assert(stale > 0u);
    if (!stats_were_enabled)
        cetta_runtime_stats_disable();
#endif
    petta_machine_destroy(&machine);
    space_free(&receipt_space);
    puts("PASS: structural receipt expires on Space mutation");
}

#if CETTA_BUILD_WITH_RUNTIME_STATS
static void test_survivor_allocation_role_account(void) {
    bool stats_were_enabled = cetta_runtime_stats_is_enabled();
    cetta_runtime_stats_reset();
    cetta_runtime_stats_enable();

    Arena survivor;
    arena_init(&survivor);
    arena_set_runtime_kind(
        &survivor, CETTA_ARENA_RUNTIME_KIND_SURVIVOR);
    assert(arena_alloc(&survivor, 8u));

    CettaSurvivorAllocationScope result_scope =
        cetta_survivor_allocation_scope_enter(
            CETTA_SURVIVOR_ALLOC_ROLE_EQUATION_RESULT_INSTANTIATION);
    assert(arena_alloc(&survivor, 16u));
    CettaSurvivorAllocationScope match_scope =
        cetta_survivor_allocation_scope_enter(
            CETTA_SURVIVOR_ALLOC_ROLE_MATCH_STORED_EQUATION_VIEW);
    assert(arena_alloc(&survivor, 24u));
    cetta_survivor_allocation_scope_leave(match_scope);
    assert(arena_alloc(&survivor, 32u));
    cetta_survivor_allocation_scope_leave(result_scope);

    CettaSurvivorAllocationScope invalid_scope =
        cetta_survivor_allocation_scope_enter(
            (CettaSurvivorAllocationRole)UINT32_MAX);
    assert(arena_alloc(&survivor, 40u));
    cetta_survivor_allocation_scope_leave(invalid_scope);

    CettaRuntimeStats stats = {0};
    cetta_runtime_stats_snapshot(&stats);
    assert(stats.counters[
               CETTA_RUNTIME_COUNTER_QUERY_EPISODE_SURVIVOR_ARENA_ALLOC_BYTES] ==
           120u);
    assert(stats.counters[
               CETTA_RUNTIME_COUNTER_SURVIVOR_ALLOC_ROLE_OTHER_BYTES] == 48u);
    assert(stats.counters[
               CETTA_RUNTIME_COUNTER_SURVIVOR_ALLOC_ROLE_MATCH_STORED_EQUATION_VIEW_BYTES] ==
           24u);
    assert(stats.counters[
               CETTA_RUNTIME_COUNTER_SURVIVOR_ALLOC_ROLE_EQUATION_RESULT_INSTANTIATION_BYTES] ==
           48u);
    assert(cetta_runtime_stats_survivor_role_total(&stats) == 120u);
    assert(cetta_runtime_stats_survivor_role_account_is_exact(&stats));

    arena_free(&survivor);
    if (!stats_were_enabled)
        cetta_runtime_stats_disable();
    puts("PASS: survivor allocation roles form an exact nested account");
}

static void test_choice_binding_checkpoint_receipt(
    Space *space, Arena *answers) {
    bool stats_were_enabled = cetta_runtime_stats_is_enabled();
    cetta_runtime_stats_reset();
    cetta_runtime_stats_enable();

    const char *expected[] = {"one", "uno", "uno"};
    expect_answers(space, answers, "(f 1)", expected, 3u);

    CettaRuntimeStats stats = {0};
    cetta_runtime_stats_snapshot(&stats);
    uint64_t attempts = stats.counters[
        CETTA_RUNTIME_COUNTER_PETTA_CHOICE_BINDING_CHECKPOINT_ATTEMPT];
    uint64_t commits = stats.counters[
        CETTA_RUNTIME_COUNTER_PETTA_CHOICE_BINDING_CHECKPOINT_COMMIT];
    assert(attempts > 0u);
    assert(commits == attempts);
    assert(stats.counters[
               CETTA_RUNTIME_COUNTER_PETTA_CHOICE_BINDING_CHECKPOINT_DECLINE] ==
           0u);
    assert(stats.counters[
               CETTA_RUNTIME_COUNTER_PETTA_CHOICE_RECORD_BYTES] > 0u);

    if (!stats_were_enabled)
        cetta_runtime_stats_disable();
    puts("PASS: PeTTa choices use non-vacuous binding-only checkpoints");
}
#endif

typedef struct {
    VarId ids[8];
    size_t len;
} FreeVariableProbe;

static bool free_variable_probe_visit(
    void *context, VarId var_id, SymbolId spelling,
    Atom *name_key) {
    (void)spelling;
    (void)name_key;
    FreeVariableProbe *probe = context;
    assert(probe && probe->len < 8u);
    probe->ids[probe->len++] = var_id;
    return true;
}

static bool free_variable_probe_contains(
    const FreeVariableProbe *probe, VarId var_id) {
    for (size_t index = 0u; index < probe->len; index++) {
        if (var_id_eq(probe->ids[index], var_id))
            return true;
    }
    return false;
}

static void test_lexical_free_variable_projection(Arena *arena) {
    Atom *let_query = parse_one(
        arena,
        "(let $local (visible-source $free) $local)");
    assert(let_query && let_query->kind == ATOM_EXPR &&
           let_query->expr.len == 4u);
    Atom *local = let_query->expr.elems[1];
    Atom *free = let_query->expr.elems[2]->expr.elems[1];
    assert(local && local->kind == ATOM_VAR &&
           free && free->kind == ATOM_VAR);
    FreeVariableProbe probe = {0};
    assert(eval_visit_lexical_free_variables(
        let_query, free_variable_probe_visit, &probe));
    assert(probe.len == 1u);
    assert(var_id_eq(probe.ids[0], free->var_id));
    assert(!free_variable_probe_contains(&probe, local->var_id));

    Atom *map_query = parse_one(
        arena,
        "(map-atom $items $item (+ $item $offset))");
    assert(map_query && map_query->kind == ATOM_EXPR &&
           map_query->expr.len == 4u);
    Atom *items = map_query->expr.elems[1];
    Atom *item = map_query->expr.elems[2];
    Atom *offset = map_query->expr.elems[3]->expr.elems[2];
    probe.len = 0u;
    assert(eval_visit_lexical_free_variables(
        map_query, free_variable_probe_visit, &probe));
    assert(probe.len == 2u);
    assert(var_id_eq(probe.ids[0], items->var_id));
    assert(var_id_eq(probe.ids[1], offset->var_id));
    assert(!free_variable_probe_contains(&probe, item->var_id));

    Atom *fold_query = parse_one(
        arena,
        "(foldl-atom $items $initial $acc $item"
        "  (+ $acc (+ $item $offset)))");
    assert(fold_query && fold_query->kind == ATOM_EXPR &&
           fold_query->expr.len == 6u);
    Atom *initial = fold_query->expr.elems[2];
    Atom *accumulator = fold_query->expr.elems[3];
    item = fold_query->expr.elems[4];
    offset = fold_query->expr.elems[5]->expr.elems[2]
                 ->expr.elems[2];
    probe.len = 0u;
    assert(eval_visit_lexical_free_variables(
        fold_query, free_variable_probe_visit, &probe));
    assert(probe.len == 3u);
    assert(var_id_eq(probe.ids[0], fold_query->expr.elems[1]->var_id));
    assert(var_id_eq(probe.ids[1], initial->var_id));
    assert(var_id_eq(probe.ids[2], offset->var_id));
    assert(!free_variable_probe_contains(
        &probe, accumulator->var_id));
    assert(!free_variable_probe_contains(&probe, item->var_id));

    Atom *lambda_query = parse_one(
        arena, "(|-> ($arg) (+ $arg $captured))");
    assert(lambda_query && lambda_query->kind == ATOM_EXPR &&
           lambda_query->expr.len == 3u);
    Atom *argument = lambda_query->expr.elems[1]->expr.elems[0];
    Atom *captured = lambda_query->expr.elems[2]->expr.elems[2];
    probe.len = 0u;
    assert(eval_visit_lexical_free_variables(
        lambda_query, free_variable_probe_visit, &probe));
    assert(probe.len == 1u);
    assert(var_id_eq(probe.ids[0], captured->var_id));
    assert(!free_variable_probe_contains(&probe, argument->var_id));

    Atom *deep = atom_expr2(arena, free, captured);
    Atom *wrapper = atom_symbol(arena, "inert-wrapper");
    for (unsigned i = 0u; i < 100000u; ++i)
        deep = atom_expr2(arena, wrapper, deep);
    Atom *quoted = atom_expr2(arena, atom_symbol(arena, "quote"), deep);
    probe.len = 0u;
    assert(eval_visit_lexical_free_variables(
        quoted, free_variable_probe_visit, &probe));
    assert(probe.len == 2u && var_id_eq(probe.ids[0], free->var_id) &&
        var_id_eq(probe.ids[1], captured->var_id));
    assert(!free_variable_probe_contains(&probe, local->var_id));
}

static void test_machine_query_visible_projection(
    Space *space, Arena *persistent, Arena *answers) {
    add_equation(
        space, persistent,
        "(= (visible-source bound) result)");
    Atom *query = parse_one(
        answers,
        "(let $local (visible-source $free) $local)");
    assert(query && query->kind == ATOM_EXPR &&
           query->expr.len == 4u);
    Atom *local = query->expr.elems[1];
    Atom *free = query->expr.elems[2]->expr.elems[1];
    assert(local && local->kind == ATOM_VAR &&
           free && free->kind == ATOM_VAR);

    PettaMachine machine;
    assert(petta_machine_init(
        &machine, space, answers, query, NULL, NULL));
    Atom *answer = NULL;
    Bindings environment;
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_ANSWER);
    assert(atom_alpha_eq(
        answer, parse_one(answers, "result")));
    Atom *free_value = bindings_lookup_value_id(&environment, free->var_id).skeleton;
    assert(free_value && atom_alpha_eq(
        free_value, parse_one(answers, "bound")));
    assert(!bindings_lookup_value_id(&environment, local->var_id).skeleton);
    assert(environment.len == 1u);
    bindings_free(&environment);
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_EXHAUSTED);
    bindings_free(&environment);
    petta_machine_destroy(&machine);

    query = parse_one(answers, "(visible-source $authored)");
    assert(query && query->kind == ATOM_EXPR &&
           query->expr.len == 2u);
    Atom *authored = query->expr.elems[1];
    Atom *hidden_alias = atom_var_with_id(
        answers, "hidden-visible-alias", fresh_var_id());
    Atom *bound = atom_symbol(answers, "bound");
    assert(authored && authored->kind == ATOM_VAR &&
           hidden_alias && bound);
    Bindings base;
    bindings_init(&base);
    assert(bindings_add_var(&base, authored, hidden_alias));
    assert(bindings_add_var(&base, hidden_alias, bound));
    assert(petta_machine_init(
        &machine, space, answers, query, &base, NULL));
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_ANSWER);
    assert(atom_alpha_eq(
        answer, parse_one(answers, "result")));
    BindingValue authored_value = bindings_lookup_value_id(
        &environment, authored->var_id);
    assert(authored_value.skeleton &&
           atom_alpha_eq(authored_value.skeleton, bound));
    assert(!bindings_lookup_value_id(
        &environment, hidden_alias->var_id).skeleton);
    assert(environment.len == 1u);
    assert(bindings_entry_at(&environment, 0u)->spelling ==
           atom_symbol_current_id(authored));
    bindings_free(&environment);
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_EXHAUSTED);
    bindings_free(&environment);
    petta_machine_destroy(&machine);
    bindings_free(&base);

    query = parse_one(
        answers,
        "(let $local (visible-source bound) $local)");
    assert(query);
    assert(petta_machine_init(
        &machine, space, answers, query, NULL, NULL));
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_ANSWER);
    assert(atom_alpha_eq(
        answer, parse_one(answers, "result")));
    assert(environment.len == 0u);
    bindings_free(&environment);
    petta_machine_destroy(&machine);
}

typedef struct {
    size_t remaining;
} TransitionPermit;

typedef struct {
    SymbolId head;
    size_t remaining;
    size_t transitions;
    int64_t effects[3];
    size_t effect_count;
    bool stop_after_effect;
    CettaSourceStep blocked_source;
    bool source_blocked;
    CettaSourceStep sources[1024];
    size_t source_count;
} ResumeContractProbe;

static bool resume_source_equal(CettaSourceStep left, CettaSourceStep right) {
    return left.machine_instance == right.machine_instance &&
        left.occurrence_instance == right.occurrence_instance &&
        left.debit == right.debit && left.phase == right.phase &&
        left.source.root == right.source.root &&
        left.source.position == right.source.position &&
        left.source.debit == right.source.debit;
}

static CettaSourceStep resume_source_reference[1024];
static size_t resume_source_reference_count;

static bool resume_contract_permit(void *context, const CettaSourceStep *source) {
    ResumeContractProbe *probe = context;
    assert(source && source->machine_instance && source->debit == 1u);
    assert(source->source.root && source->source.debit == source->debit);
    assert((source->phase == CETTA_SOURCE_COMPUTE) == !!source->occurrence_instance);
    if (probe->source_blocked)
        assert(resume_source_equal(probe->blocked_source, *source));
    if (!probe->remaining) {
        probe->blocked_source = *source;
        probe->source_blocked = true;
        return false;
    }
    probe->source_blocked = false;
    assert(probe->source_count < sizeof(probe->sources) / sizeof(*probe->sources));
    probe->sources[probe->source_count++] = *source;
    probe->remaining--;
    probe->transitions++;
    return true;
}

static PettaMachineHostMode resume_contract_classify(
        void *context, Space *space, Atom *expression) {
    (void)space;
    ResumeContractProbe *probe = context;
    if (expression && expression->kind == ATOM_EXPR &&
        expression->expr.len == 2u &&
        atom_is_symbol_id(expression->expr.elems[0], probe->head))
        return PETTA_MACHINE_HOST_READY_APPLICATION;
    return PETTA_MACHINE_HOST_NONE;
}

static bool resume_contract_effect(
        void *context, Space *space, Arena *arena, Atom *expression,
        const Bindings *environment, OutcomeSet *outcomes,
        CettaCallOutcome *end, const CettaDelayView *delay) {
    (void)space;
    (void)environment;
    (void)delay;
    ResumeContractProbe *probe = context;
    assert(arena && expression && expression->kind == ATOM_EXPR &&
           expression->expr.len == 2u);
    Atom *value = expression->expr.elems[1];
    assert(value && value->kind == ATOM_GROUNDED &&
           value->ground.gkind == GV_INT);
    assert(probe->effect_count < sizeof(probe->effects) / sizeof(*probe->effects));
    probe->effects[probe->effect_count++] = value->ground.ival;
    if (probe->stop_after_effect)
        probe->remaining = 0u;
    *end = cetta_call_failure();
    Bindings empty;
    bindings_init(&empty);
    outcome_set_add(outcomes, atom_int(arena, value->ground.ival), &empty);
    return true;
}

static PettaMachineHost resume_contract_host(
        ResumeContractProbe *probe, Arena *arena, Atom *visible) {
    return (PettaMachineHost){
        .context = probe,
        .permit_transition = resume_contract_permit,
        .classify = resume_contract_classify,
        .evaluate = resume_contract_effect,
        .export_variables = atom_expr(arena, &visible, 1u),
    };
}

static size_t resume_contract_run(Space *space, Arena *arena, Atom *query,
        Atom *visible, size_t block, bool stop_after_effect) {
    ResumeContractProbe probe = {
        .head = symbol_intern_cstr(g_symbols, "resume-contract-record"),
        .remaining = block,
        .stop_after_effect = stop_after_effect,
    };
    PettaMachineHost host = resume_contract_host(&probe, arena, visible);
    PettaMachine machine;
    assert(petta_machine_init(&machine, space, arena, query, NULL, &host));
    const int64_t expected[] = {1, 1, 2};
    size_t count = 0u, pauses = 0u;
    for (size_t attempts = 0u;; attempts++) {
        assert(attempts < 1024u);
        Atom *answer = NULL;
        Bindings environment;
        PettaMachineStep step = petta_machine_next(&machine, &answer, &environment);
        if (step == PETTA_MACHINE_STEP_SUSPENDED) {
            if (!block && !pauses)
                assert(count == 0u && probe.effect_count == 0u);
            pauses++;
            probe.remaining = block ? block : 1u;
        } else if (step == PETTA_MACHINE_STEP_ANSWER) {
            assert(count < sizeof(expected) / sizeof(*expected));
            Atom *pair = atom_expr3(arena, atom_symbol(arena, "Pair"),
                atom_int(arena, expected[count]), atom_int(arena, expected[count]));
            if (!atom_eq(answer, pair)) {
                fprintf(stderr, "resumption answer mismatch (block=%zu, effects=%zu): ",
                    block, probe.effect_count);
                atom_print(answer, stderr);
                fputc('\n', stderr);
            }
            assert(atom_eq(answer, pair));
            assert(atom_eq(bindings_apply(&environment, arena, visible),
                           atom_int(arena, expected[count])));
            count++;
        } else {
            assert(step == PETTA_MACHINE_STEP_EXHAUSTED);
            bindings_free(&environment);
            break;
        }
        bindings_free(&environment);
    }
    assert(count == sizeof(expected) / sizeof(*expected));
    assert(probe.effect_count == count);
    assert(memcmp(probe.effects, expected, sizeof(expected)) == 0);
    if (block != SIZE_MAX || stop_after_effect)
        assert(pauses != 0u);
    probe.remaining = SIZE_MAX;
    Atom *completed_answer = NULL;
    Bindings completed_environment;
    assert(petta_machine_next(&machine, &completed_answer, &completed_environment) ==
           PETTA_MACHINE_STEP_EXHAUSTED);
    bindings_free(&completed_environment);
    assert(probe.effect_count == count);
    petta_machine_destroy(&machine);
    assert(probe.source_count == probe.transitions);
    if (block == SIZE_MAX && !stop_after_effect) {
        resume_source_reference_count = probe.source_count;
        memcpy(resume_source_reference, probe.sources,
            sizeof(*probe.sources) * probe.source_count);
    } else {
        assert(probe.source_count == resume_source_reference_count);
        for (size_t i = 0u; i < probe.source_count; i++) {
            CettaSourceStep expected_source = resume_source_reference[i];
            assert(probe.sources[i].machine_instance == probe.sources[0].machine_instance);
            assert(expected_source.machine_instance == resume_source_reference[0].machine_instance);
            expected_source.machine_instance = probe.sources[0].machine_instance;
            /* Independently initialized queries and uncatalogued declarations
             * receive fresh roots; source positions and charges stay fixed. */
            expected_source.source.root = probe.sources[i].source.root;
            assert(resume_source_equal(expected_source, probe.sources[i]));
        }
    }
    return probe.transitions;
}

static void test_resume_contract(TermUniverse *universe, Arena *arena) {
    Space space;
    space_init_with_universe(&space, universe);
    Atom *query = parse_one(arena,
        "(let $x (superpose (1 1 2)) "
        "(let $tag (resume-contract-record $x) (Pair $x $tag)))");
    assert(query && query->kind == ATOM_EXPR);
    Atom *visible = query->expr.elems[1];
    assert(visible && visible->kind == ATOM_VAR);
    space_add(&space, parse_one(arena,
        "(= (resume-contract-arguments $v $tag) (Pair $v $tag))"));
    Atom *argument_query = parse_one(arena,
        "(let $x (superpose (1 1 2)) "
        "(resume-contract-arguments $x (resume-contract-record $x)))");
    space_add(&space, parse_one(arena,
        "(: resume-contract-typed (-> Number Number Atom))"));
    space_add(&space, parse_one(arena,
        "(= (resume-contract-typed $v $tag) (Pair $v $tag))"));
    Atom *typed_query = parse_one(arena,
        "(let $x (superpose (1 1 2)) "
        "(resume-contract-typed $x (resume-contract-record $x)))");
    Atom *force_query = parse_one(arena,
        "(let $x (superpose (1 1 2)) "
        "(let $code (quote (resume-contract-arguments $x (resume-contract-record $x))) "
        "(eval $code)))");
    Atom *native_query = parse_one(arena,
        "(let $x (superpose (1 1 2)) "
        "(car-atom ((Pair $x (resume-contract-record $x)) spare)))");
    Atom *set_query = parse_one(arena,
        "(let $x (superpose (1 1 2)) "
        "(car-atom (list_to_set ((Pair $x (resume-contract-record $x)) (Pair $x $x)))))");
    Atom *progn_query = parse_one(arena,
        "(let $x (superpose (1 1 2)) "
        "(progn (resume-contract-record $x) (Pair $x $x)))");
    Atom *prog1_query = parse_one(arena,
        "(let $x (superpose (1 1 2)) "
        "(prog1 (Pair $x $x) (resume-contract-record $x)))");
    Atom *queries[] = {query, argument_query, typed_query, force_query, native_query,
        set_query, progn_query, prog1_query};
    const size_t query_count = sizeof(queries) / sizeof(*queries);
    for (size_t index = 0u; index < query_count; index++) {
        Atom *active_query = queries[index];
        assert(active_query && active_query->kind == ATOM_EXPR);
        Atom *active_visible = active_query->expr.elems[1];
        size_t uninterrupted = resume_contract_run(
            &space, arena, active_query, active_visible, SIZE_MAX, false);
        for (size_t block = 0u; block <= 17u; block++) {
            assert(resume_contract_run(&space, arena, active_query,
                       active_visible, block, false) == uninterrupted);
            assert(resume_contract_run(&space, arena, active_query,
                       active_visible, block, true) == uninterrupted);
        }
        assert(resume_contract_run(&space, arena, active_query,
                   active_visible, SIZE_MAX, true) == uninterrupted);
    }
    puts("PASS: split execution retains ordered duplicate answers, correlations,"
         " visible bindings, effects and completed residuals");

    for (size_t query_index = 0u; query_index < query_count; query_index++) {
        Atom *active_query = queries[query_index];
        Atom *active_visible = active_query->expr.elems[1];
        ResumeContractProbe cancelled = {
            .head = symbol_intern_cstr(g_symbols, "resume-contract-record"),
            .remaining = SIZE_MAX,
            .stop_after_effect = true,
        };
        ResumeContractProbe retained = {
            .head = cancelled.head,
            .remaining = SIZE_MAX,
        };
        PettaMachineHost cancelled_host = resume_contract_host(&cancelled, arena, active_visible);
        PettaMachineHost retained_host = resume_contract_host(&retained, arena, active_visible);
        PettaMachine first, second;
        assert(petta_machine_init(&first, &space, arena, active_query, NULL, &cancelled_host));
        assert(petta_machine_init(&second, &space, arena, active_query, NULL, &retained_host));
        Atom *answer = NULL;
        Bindings environment;
        assert(petta_machine_next(&first, &answer, &environment) ==
               PETTA_MACHINE_STEP_SUSPENDED);
        bindings_free(&environment);
        assert(cancelled.effect_count == 1u && cancelled.effects[0] == 1);
        assert(petta_machine_next(&second, &answer, &environment) ==
               PETTA_MACHINE_STEP_ANSWER);
        Atom *held_answer = answer;
        Bindings held_environment;
        bindings_move(&held_environment, &environment);
        petta_machine_destroy(&first);
        assert(cancelled.effect_count == 1u);
        for (size_t index = 1u; index < 3u; index++) {
            const int64_t expected = index == 1u ? 1 : 2;
            assert(petta_machine_next(&second, &answer, &environment) ==
                   PETTA_MACHINE_STEP_ANSWER);
            assert(atom_eq(answer, atom_expr3(arena, atom_symbol(arena, "Pair"),
                atom_int(arena, expected), atom_int(arena, expected))));
            assert(atom_eq(bindings_apply(&environment, arena, active_visible),
                           atom_int(arena, expected)));
            bindings_free(&environment);
        }
        assert(petta_machine_next(&second, &answer, &environment) ==
               PETTA_MACHINE_STEP_EXHAUSTED);
        bindings_free(&environment);
        petta_machine_destroy(&second);
        assert(retained.effect_count == 3u && retained.effects[0] == 1 &&
               retained.effects[1] == 1 && retained.effects[2] == 2);
        assert(cancelled.effect_count == 1u);
        assert(atom_eq(held_answer, atom_expr3(arena, atom_symbol(arena, "Pair"),
            atom_int(arena, 1), atom_int(arena, 1))));
        assert(atom_eq(bindings_apply(&held_environment, arena, active_visible), atom_int(arena, 1)));
        bindings_free(&held_environment);
    }
    space_free(&space);
    puts("PASS: cancellation after an effect leaves it performed and preserves"
         " another machine's retained answer and independent alternatives");
}

typedef struct {
    SymbolId head;
    size_t calls;
    uint32_t observed_entries;
} HostProjectionProbe;

static PettaMachineHostMode host_projection_classify(
    void *context, Space *space, Atom *expression) {
    (void)space;
    HostProjectionProbe *probe = context;
    if (!probe || !expression ||
        expression->kind != ATOM_EXPR ||
        expression->expr.len != 2u ||
        expression->expr.elems[0]->kind != ATOM_SYMBOL ||
        atom_symbol_current_id(expression->expr.elems[0]) != probe->head) {
        return PETTA_MACHINE_HOST_NONE;
    }
    return PETTA_MACHINE_HOST_READY_APPLICATION;
}

static bool host_projection_evaluate(
    void *context, Space *space, Arena *arena, Atom *expression,
    const Bindings *environment, OutcomeSet *outcomes,
    CettaCallOutcome *end, const CettaDelayView *delay) {
    (void)delay;
    (void)space;
    *end = cetta_call_failure();
    HostProjectionProbe *probe = context;
    if (!probe || !arena || !expression || !environment ||
        !outcomes || expression->kind != ATOM_EXPR ||
        expression->expr.len != 2u) {
        return false;
    }
    probe->calls++;
    probe->observed_entries = environment->len;
    Bindings empty;
    bindings_init(&empty);
    outcome_set_add(
        outcomes, expression->expr.elems[1], &empty);
    return true;
}

static void test_host_environment_projection(
    Space *space, Arena *arena) {
    HostProjectionProbe probe = {
        .head = symbol_intern_cstr(
            g_symbols, "host-projection-probe"),
    };
    PettaMachineHost host = {
        .context = &probe,
        .classify = host_projection_classify,
        .evaluate = host_projection_evaluate,
    };

    Atom *live = atom_var_with_id(
        arena, "live-host", fresh_var_id());
    Atom *kept = atom_symbol(arena, "kept-host-value");
    Atom *head = atom_symbol_id(arena, probe.head);
    Atom *query_items[] = {head, live};
    Atom *query = atom_expr(arena, query_items, 2u);
    assert(live && kept && head && query);

    Bindings base;
    bindings_init(&base);
    assert(bindings_add_var(&base, live, kept));
    enum { DEAD_BINDING_COUNT = 16 };
    for (size_t index = 0u;
         index < DEAD_BINDING_COUNT; index++) {
        Atom *dead = atom_var_with_id(
            arena, "dead-host", fresh_var_id());
        assert(dead);
        assert(bindings_add_var(&base, dead, kept));
    }

    PettaMachine machine;
    assert(petta_machine_init(
        &machine, space, arena, query, &base, &host));
    Atom *answer = NULL;
    Bindings environment;
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_ANSWER);
    assert(atom_alpha_eq(answer, kept));
    bindings_free(&environment);
    assert(probe.calls == 1u);
    assert(probe.observed_entries == 0u);

    PettaMachineStats stats;
    assert(petta_machine_stats(&machine, &stats));
    assert(stats.host_environment_entries_observed ==
           DEAD_BINDING_COUNT + 1u);
    assert(stats.host_environment_entries_forwarded == 0u);
    assert(stats.maximum_host_environment_entries_forwarded == 0u);
    assert(stats.singleton_outcome_choices_elided == 1u);
    assert(stats.choice_continuation_snapshots == 0u);
    assert(stats.choice_continuation_items_copied == 0u);
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_EXHAUSTED);
    bindings_free(&environment);
    petta_machine_destroy(&machine);
    bindings_free(&base);
}

static bool declined_intrinsic_allowed(void *context, SymbolId head) {
    HostProjectionProbe *probe = context;
    return head != probe->head;
}

static void test_declined_intrinsic_host_dispatch(Space *space, Arena *arena) {
    /* Global intrinsic metadata does not authorize a native implementation
     * in every embedding. A declined pure call must reach its host owner. */
    HostProjectionProbe probe = {.head = g_builtin_syms.abs_math};
    assert(grounded_op_is_type_pure(probe.head));
    PettaMachineHost host = {
        .context = &probe,
        .classify = host_projection_classify,
        .evaluate = host_projection_evaluate,
        .builtin_allowed = declined_intrinsic_allowed,
    };
    Atom *query = parse_one(arena, "(abs-math -7)");
    PettaMachine machine;
    assert(petta_machine_init(&machine, space, arena, query, NULL, &host));
    Atom *answer = NULL;
    Bindings environment;
    assert(petta_machine_next(&machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_ANSWER);
    assert(atom_alpha_eq(answer, parse_one(arena, "-7")));
    assert(probe.calls == 1u);
    bindings_free(&environment);
    assert(petta_machine_next(&machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_EXHAUSTED);
    bindings_free(&environment);
    petta_machine_destroy(&machine);
    puts("PASS: declined pure intrinsic reaches its language owner");
}

static PettaMachineHostMode quoted_result_override_classify(
    void *context, Space *space, Atom *expression) {
    return host_projection_classify(context, space, expression) ==
        PETTA_MACHINE_HOST_READY_APPLICATION
        ? PETTA_MACHINE_HOST_READY_OVERRIDE : PETTA_MACHINE_HOST_NONE;
}

static void test_quoted_result_override(Space *space, Arena *arena) {
    HostProjectionProbe probe = {.head = g_builtin_syms.quote};
    PettaMachineHost host = {
        .context = &probe,
        .classify = quoted_result_override_classify,
        .classify_may_override = true,
        .evaluate = host_projection_evaluate,
        .source_output_constraints = true,
    };
    PettaProgram *program = petta_program_new();
    assert(program);
    const char *queries[] = {
        "(let (kept) (quote (different)) True)",
        "(let (kept) (quote (kept)) True)",
        "(let (kept) (let $x (quote (kept)) (quote $x)) True)",
    };
    for (size_t i = 0u; i < sizeof(queries) / sizeof(*queries); i++) {
        probe.calls = 0u;
        Atom *query = parse_one(arena, queries[i]);
        const PettaPlanNode *plan = petta_program_plan_current(program, query);
        assert(plan);
        PettaMachine machine;
        assert(petta_machine_init_with_plan(&machine, space, arena,
            query, plan, NULL, &host));
        Atom *answer = NULL;
        Bindings environment;
        bindings_init(&environment);
        assert(petta_machine_next(&machine, &answer, &environment) ==
            (i ? PETTA_MACHINE_STEP_ANSWER : PETTA_MACHINE_STEP_EXHAUSTED));
        bindings_free(&environment);
        assert(probe.calls == i);
        if (i) {
            assert(petta_machine_next(&machine, &answer, &environment) ==
                PETTA_MACHINE_STEP_EXHAUSTED);
            bindings_free(&environment);
        }
        petta_machine_destroy(&machine);
    }
    petta_program_free(program);
    puts("PASS: quoted output matches retain host override effects and rejection order");
}

static bool permit_transition(void *context, const CettaSourceStep *source) {
    (void)source;
    TransitionPermit *permit = context;
    if (!permit || permit->remaining == 0u)
        return false;
    permit->remaining--;
    return true;
}

typedef struct {
    SymbolId heads[8];
    CettaExprLen arities[8];
    size_t relation_len;
    size_t remaining;
    bool meter_transitions;
} TableProbe;

static bool table_probe_contains(
    void *context, SymbolId head, CettaExprLen arity) {
    TableProbe *probe = context;
    if (!probe)
        return false;
    for (size_t index = 0u;
         index < probe->relation_len; index++) {
        if (probe->heads[index] == head &&
            probe->arities[index] == arity) {
            return true;
        }
    }
    return false;
}

static bool table_probe_permit(void *context, const CettaSourceStep *source) {
    (void)source;
    TableProbe *probe = context;
    if (!probe || !probe->meter_transitions)
        return true;
    if (probe->remaining == 0u)
        return false;
    probe->remaining--;
    return true;
}

/* Receipt relationships constrain the table implementation without fixing
 * a particular scheduling algorithm or number of fixed-point rounds. */
static void assert_table_receipts_consistent(
        const PettaMachineStats *stats,
        uint64_t minimum_answer_replays) {
    assert(stats);
    assert(stats->table_hits <= stats->table_lookups);
    assert(stats->table_scc_completions <=
           stats->table_generator_rounds);
    assert(stats->table_answer_replays >= minimum_answer_replays);
}


static void expect_capture_answer(
    Space *space, Arena *answers, const char *source,
    const char *const *expected, size_t count) {
    assert(count == 1u);
    PettaMachine machine;
    assert(petta_machine_init(&machine, space, answers,
        parse_one(answers, source), NULL, NULL));
    Atom *answer = NULL;
    Bindings environment;
    assert(petta_machine_next(&machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_ANSWER);
    if (!atom_alpha_eq(answer, parse_one(answers, expected[0]))) {
        fputs("unexpected PeTTa machine answer: ", stderr);
        atom_print(answer, stderr);
        fputc('\n', stderr);
        abort();
    }
    bindings_free(&environment);
    assert(petta_machine_next(&machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_EXHAUSTED);
    bindings_free(&environment);
    petta_machine_destroy(&machine);
}

static void test_collection_return_capture(
    Space *space, Arena *persistent, Arena *answers) {
    add_equation(space, persistent,
        "(= (capture-fresh $x) (capture-node $x (+ $x 1000)))");
    const char *nodes[] = {
        "((capture-node 1 1001) (capture-node 2 1002)"
        " (capture-node 3 1003) (capture-node 4 1004)"
        " (capture-node 5 1005) (capture-node 6 1006)"
        " (capture-node 7 1007) (capture-node 8 1008))",
    };
    expect_capture_answer(space, answers,
        "(collapse (let $x (superpose (1 2 3 4 5 6 7 8))"
        " (capture-fresh $x)))", nodes, 1u);
    const char *numbers[] = {"(1104 2105 3106 4107 5108 6109 7110 8111)"};
    expect_capture_answer(space, answers,
        "(collapse (let $x"
        " (superpose (1001 2002 3003 4004 5005 6006 7007 8008))"
        " (+ $x 103)))", numbers, 1u);
    const char *lists[] = {"((1 1008) (2 1009) (3 1010) (1 1008))"};
    expect_capture_answer(space, answers,
        "(collapse (let $x (superpose (1 2 3 1))"
        " (cons-atom $x (cons-atom (+ $x 1007) ()))))", lists, 1u);
    Atom *query = parse_one(answers,
        "(let $x (superpose (1 2 3)) (capture-fresh $x))");
    PettaMachine machine;
    assert(petta_machine_init(&machine, space, answers, query, NULL, NULL));
    Atom *retained = NULL;
    Bindings environment;
    assert(petta_machine_next(&machine, &retained, &environment) ==
           PETTA_MACHINE_STEP_ANSWER);
    bindings_free(&environment);
    Atom *next = NULL;
    assert(petta_machine_next(&machine, &next, &environment) ==
           PETTA_MACHINE_STEP_ANSWER);
    bindings_free(&environment);
    petta_machine_destroy(&machine);
    assert(atom_alpha_eq(retained, parse_one(answers, "(capture-node 1 1001)")));
    assert(atom_alpha_eq(next, parse_one(answers, "(capture-node 2 1002)")));
    puts("PASS: collection captures computed occurrences before child reuse; public answers survive cancellation");
}

/* Equality is independent of whether a finite value arrived as graph storage
 * or ordinary syntax. Check both admission orders, transient and persistent
 * answer indices, memo multiplicities and session-key replay. */
static void test_table_hash_domains(Arena *owner) {
    CettaTermGraph *graph = term_graph_new();
    assert(graph);
    uint32_t nil = term_graph_add_nil(graph);
    assert(term_graph_seal(graph));
    Atom *view = term_graph_node_value(owner, graph, nil, NULL);
    Atom *plain = atom_expr(owner, NULL, 0u);
    assert(view && atom_eq(view, plain));
    Atom *box = atom_symbol(owner, "HashBox");
    Atom *head = atom_symbol(owner, "hash-domain");
    const unsigned sizes[] = {8u, 96u};
    for (unsigned large = 0u; large < 2u; large++) {
        unsigned count = sizes[large];
        for (unsigned reverse = 0u; reverse < 2u; reverse++) {
            for (unsigned memoized = 0u; memoized < 2u; memoized++) {
                Space space;
                space_init(&space);
                space_add(&space, parse_one(owner, "(: hash-domain (-> Atom %Undefined%))"));
                Atom *values[99];
                for (unsigned i = 0u; i < count; i++)
                    values[i < count / 2u ? i : i + 2u] =
                        atom_expr2(owner, box, atom_int(owner, i));
                values[count / 2u] = atom_expr2(owner, box, reverse ? plain : view);
                values[count / 2u + 1u] = atom_expr2(owner, box, reverse ? view : plain);
                if (large)
                    values[count + 2u] = parse_one(owner, "(HashStep 0)");
                Atom *pattern = atom_expr2(owner, head,
                    atom_var_with_id(owner, "key", fresh_var_id()));
                Atom *body = atom_expr2(owner, atom_symbol(owner, "superpose"),
                    atom_expr(owner, values, count + 2u + large));
                space_add(&space, atom_expr3(owner, atom_symbol(owner, "="), pattern, body));
                if (large)
                    space_add(&space, parse_one(owner,
                        "(= (hash-domain $key)"
                        "   (let (HashStep $n) (hash-domain $key)"
                        "     (if (< $n 2)"
                        "       (let $next (+ $n 1) (HashStep $next)) (empty))))"));
                TableProbe probe = {
                    .heads = {atom_symbol_current_id(head)}, .arities = {1u}, .relation_len = 1u,
                };
                PettaMachineTable *table = petta_machine_table_new();
                assert(table);
                PettaMachineHost host = {
                    .context = &probe,
                    .tabled_relation_contains = memoized ? NULL : table_probe_contains,
                    .memoized_relation_contains = memoized ? table_probe_contains : NULL,
                    .shared_table = table,
                    .measure_stats = true,
                };
                for (unsigned replay = 0u; replay < 2u; replay++) {
                    Atom *key = (reverse != replay) ? plain : view;
                    Atom *query = atom_expr2(owner, head, key);
                    PettaMachine machine;
                    assert(petta_machine_init(&machine, &space, owner, query, NULL, &host));
                    unsigned seen[96] = {0}, steps[3] = {0}, nil_count = 0u, total = 0u;
                    for (;;) {
                        Atom *answer = NULL;
                        Bindings environment;
                        PettaMachineStep step = petta_machine_next(&machine, &answer, &environment);
                        bindings_free(&environment);
                        if (step == PETTA_MACHINE_STEP_EXHAUSTED)
                            break;
                        assert(step == PETTA_MACHINE_STEP_ANSWER && ++total <= count + 5u);
                        assert(answer->kind == ATOM_EXPR && answer->expr.len == 2u);
                        Atom *payload = answer->expr.elems[1];
                        if (atom_head_symbol_id(answer) == symbol_intern_cstr(g_symbols, "HashStep")) {
                            assert(large && payload->kind == ATOM_GROUNDED && payload->ground.gkind == GV_INT);
                            assert(payload->ground.ival >= 0 && payload->ground.ival < 3);
                            steps[payload->ground.ival]++;
                            continue;
                        }
                        assert(atom_head_symbol_id(answer) == atom_symbol_current_id(box));
                        if (atom_eq(payload, plain))
                            nil_count++;
                        else {
                            assert(payload->kind == ATOM_GROUNDED && payload->ground.gkind == GV_INT);
                            assert(payload->ground.ival >= 0 && payload->ground.ival < count);
                            seen[payload->ground.ival]++;
                        }
                    }
                    assert(total == count + 1u + memoized + 3u * large && nil_count == 1u + memoized);
                    for (unsigned i = 0u; i < count; i++)
                        assert(seen[i] == 1u);
                    for (unsigned i = 0u; i < 3u; i++)
                        assert(steps[i] == large);
                    PettaMachineStats stats;
                    assert(petta_machine_stats(&machine, &stats) && stats.table_lookups > 0u);
                    if (replay)
                        assert(stats.table_hits > 0u && stats.table_generator_rounds == 0u);
                    else {
                        PettaTableStats table_stats;
                        assert(petta_machine_table_stats(&machine, &table_stats));
                        assert(large ? table_stats.index_inserts > 0u : table_stats.index_inserts == 0u);
                    }
                    petta_machine_destroy(&machine);
                }
                petta_machine_table_free(table);
                space_free(&space);
            }
        }
    }
    term_graph_release(graph);
    puts("PASS: table hashing preserves graph/tree equality, memo multiplicity and session replay");
}

static void test_ground_slg_tables(
    Space *space, Arena *persistent, Arena *answers) {
    TableProbe probe = {
        .heads = {
            symbol_intern_cstr(g_symbols, "f"),
            symbol_intern_cstr(g_symbols, "table-loop"),
            symbol_intern_cstr(g_symbols, "table-left"),
            symbol_intern_cstr(g_symbols, "table-right"),
            symbol_intern_cstr(g_symbols, "table-dag"),
        },
        .arities = {1u, 1u, 1u, 1u, 1u},
        .relation_len = 5u,
    };
    PettaMachineHost host = {
        .context = &probe,
        .permit_transition = table_probe_permit,
        .tabled_relation_contains = table_probe_contains,
    };

    Atom *query = parse_one(answers, "(f 1)");
    assert(query);
    PettaMachine machine;
    assert(petta_machine_init(
        &machine, space, answers, query, NULL, &host));
    /* Variant tables expose an answer set; duplicate untabled equations still
     * remain observable through the ordinary bag path tested below. */
    const char *expected[] = {"one", "uno"};
    for (size_t index = 0u; index < 2u; index++) {
        Atom *answer = NULL;
        Bindings environment;
        assert(petta_machine_next(
                   &machine, &answer, &environment) ==
               PETTA_MACHINE_STEP_ANSWER);
        assert(atom_alpha_eq(
            answer, parse_one(answers, expected[index])));
        bindings_free(&environment);
    }
    Atom *answer = NULL;
    Bindings environment;
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_EXHAUSTED);
    bindings_free(&environment);
    PettaMachineStats stats;
    assert(petta_machine_stats(&machine, &stats));
    assert(stats.table_lookups > 0u);
    assert_table_receipts_consistent(&stats, 2u);
    petta_machine_destroy(&machine);

    add_equation(
        space, persistent,
        "(= (table-alpha-pair)"
        "   (superpose ((f $left) (f $right))))");
    query = parse_one(answers, "(table-alpha-pair)");
    assert(query);
    assert(petta_machine_init(
        &machine, space, answers, query, NULL, &host));
    const char *alpha_expected[] = {
        "one", "uno", "one", "uno",
    };
    for (size_t index = 0u; index < 4u; index++) {
        assert(petta_machine_next(
                   &machine, &answer, &environment) ==
               PETTA_MACHINE_STEP_ANSWER);
        assert(atom_alpha_eq(
            answer,
            parse_one(answers, alpha_expected[index])));
        bindings_free(&environment);
    }
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_EXHAUSTED);
    bindings_free(&environment);
    assert(petta_machine_stats(&machine, &stats));
    assert(stats.table_lookups >= 2u);
    assert(stats.table_hits > 0u);
    assert_table_receipts_consistent(&stats, 4u);
    petta_machine_destroy(&machine);

    probe.meter_transitions = true;
    probe.remaining = 2u;
    query = parse_one(answers, "(f 1)");
    assert(query);
    assert(petta_machine_init(
        &machine, space, answers, query, NULL, &host));
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_SUSPENDED);
    bindings_free(&environment);
    probe.remaining = 1024u;
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_ANSWER);
    assert(atom_alpha_eq(
        answer, parse_one(answers, "one")));
    bindings_free(&environment);
    petta_machine_destroy(&machine);
    probe.meter_transitions = false;

    add_equation(
        space, persistent,
        "(= (table-loop $x) (table-loop $x))");
    query = parse_one(answers, "(table-loop a)");
    assert(query);
    assert(petta_machine_init(
        &machine, space, answers, query, NULL, &host));
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_EXHAUSTED);
    bindings_free(&environment);
    assert(petta_machine_stats(&machine, &stats));
    assert(stats.table_lookups > 0u);
    assert_table_receipts_consistent(&stats, 0u);
    petta_machine_destroy(&machine);

    add_equation(
        space, persistent,
        "(= (table-left $x) (table-right $x))");
    add_equation(
        space, persistent,
        "(= (table-right $x) (table-left $x))");
    query = parse_one(answers, "(table-left a)");
    assert(query);
    assert(petta_machine_init(
        &machine, space, answers, query, NULL, &host));
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_EXHAUSTED);
    bindings_free(&environment);
    assert(petta_machine_stats(&machine, &stats));
    assert(stats.table_lookups > 0u);
    assert_table_receipts_consistent(&stats, 0u);
    petta_machine_destroy(&machine);

    add_equation(
        space, persistent,
        "(= (table-dag root)"
        "   (superpose ((table-dag left)"
        "               (table-dag right))))");
    add_equation(
        space, persistent,
        "(= (table-dag left) (table-dag leaf))");
    add_equation(
        space, persistent,
        "(= (table-dag right) (table-dag leaf))");
    add_equation(
        space, persistent,
        "(= (table-dag leaf) done)");
    query = parse_one(answers, "(table-dag root)");
    assert(query);
    assert(petta_machine_init(
        &machine, space, answers, query, NULL, &host));
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_ANSWER);
    assert(atom_alpha_eq(
        answer, parse_one(answers, "done")));
    bindings_free(&environment);
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_EXHAUSTED);
    bindings_free(&environment);
    assert(petta_machine_stats(&machine, &stats));
    assert(stats.table_lookups > 0u);
    assert(stats.table_hits >= 1u);
    assert_table_receipts_consistent(&stats, 1u);
    petta_machine_destroy(&machine);

    query = parse_one(answers, "(f 1)");
    assert(query);
    assert(petta_machine_init(
        &machine, space, answers, query, NULL, &host));
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_ANSWER);
    bindings_free(&environment);
    add_equation(
        space, persistent, "(= (unrelated) mutation)");
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_INVALIDATED);
    bindings_free(&environment);
    petta_machine_destroy(&machine);
}

typedef struct {
    size_t remaining;
    size_t begins;
    size_t commits;
    size_t rollbacks;
} TransactionProbe;

static bool transaction_probe_permit(void *context, const CettaSourceStep *source) {
    (void)source;
    TransactionProbe *probe = context;
    if (!probe || probe->remaining == 0u)
        return false;
    probe->remaining--;
    return true;
}

static bool transaction_probe_begin(
    void *context, Space *space, Arena *arena,
    void **transaction, Space **transaction_space) {
    (void)arena;
    TransactionProbe *probe = context;
    if (!probe || !space || !transaction ||
        !transaction_space) {
        return false;
    }
    probe->begins++;
    *transaction = probe;
    *transaction_space = space;
    return true;
}

static bool transaction_probe_commit(
    void *context, void *transaction) {
    TransactionProbe *probe = context;
    if (!probe || transaction != probe)
        return false;
    probe->commits++;
    return true;
}

static void transaction_probe_rollback(
    void *context, void *transaction) {
    TransactionProbe *probe = context;
    assert(probe && transaction == probe);
    probe->rollbacks++;
}

static void test_reachable_binding_projection(Arena *arena) {
    Atom *live = atom_var_with_id(
        arena, "live", fresh_var_id());
    Atom *middle = atom_var_with_id(
        arena, "middle", fresh_var_id());
    Atom *dead = atom_var_with_id(
        arena, "dead", fresh_var_id());
    Atom *kept_value = atom_symbol(arena, "kept");
    Atom *dead_value = atom_symbol(arena, "discarded");
    Atom *wrapper_items[] = {
        atom_symbol(arena, "wrapper"), middle,
    };
    Atom *wrapper = atom_expr(arena, wrapper_items, 2u);
    assert(live && middle && dead && kept_value &&
           dead_value && wrapper);

    Bindings full;
    bindings_init(&full);
    assert(bindings_add_var(&full, live, wrapper));
    assert(bindings_add_var(&full, middle, kept_value));
    assert(bindings_add_var(&full, dead, dead_value));

    Atom *roots[] = {live};
    Bindings projected;
    assert(bindings_project_reachable(
        &full, roots, 1u, &projected));
    assert(projected.len == 2u);
    assert(bindings_lookup_value_id(&projected, live->var_id).skeleton);
    assert(bindings_lookup_value_id(&projected, middle->var_id).skeleton);
    assert(!bindings_lookup_value_id(&projected, dead->var_id).skeleton);
    bindings_free(&projected);

    Atom *ground_roots[] = {kept_value};
    assert(bindings_project_reachable(
        &full, ground_roots, 1u, &projected));
    assert(projected.len == 0u);
    assert(projected.eq_len == 0u);
    bindings_free(&projected);
    bindings_free(&full);

    /*
     * A closure over two variables must not copy a large unrelated logical
     * history.  The projected entries also retain their authoritative
     * relative order even when reachability discovers the later entry
     * transitively.
     */
    Bindings large;
    bindings_init(&large);
    Atom *large_live = atom_var_with_id(
        arena, "large-live", fresh_var_id());
    Atom *large_middle = atom_var_with_id(
        arena, "large-middle", fresh_var_id());
    assert(large_live && large_middle);
    assert(bindings_add_var(
        &large, large_live, large_middle));
    enum { UNRELATED_BINDING_COUNT = 256 };
    for (size_t index = 0u;
         index < UNRELATED_BINDING_COUNT; index++) {
        Atom *unrelated = atom_var_with_id(
            arena, "large-unrelated", fresh_var_id());
        assert(unrelated);
        assert(bindings_add_var(
            &large, unrelated, dead_value));
    }
    assert(bindings_add_var(
        &large, large_middle, kept_value));
    Atom *large_roots[] = {large_live};
    assert(bindings_project_reachable(
        &large, large_roots, 1u, &projected));
    assert(projected.len == 2u);
    assert(var_id_eq(projected.entries[0].var_id, large_live->var_id));
    assert(var_id_eq(projected.entries[1].var_id, large_middle->var_id));
    assert(bindings_lookup_value_id(&projected, large_live->var_id).skeleton == large_middle);
    assert(bindings_lookup_value_id(&projected, large_middle->var_id).skeleton == kept_value);
    bindings_free(&projected);
    bindings_free(&large);

    Atom *left_var = atom_var_with_id(
        arena, "left", fresh_var_id());
    Atom *right_var = atom_var_with_id(
        arena, "right", fresh_var_id());
    Atom *left_items[] = {
        atom_symbol(arena, "left-shape"), left_var,
    };
    Atom *right_items[] = {
        atom_symbol(arena, "right-shape"), right_var,
    };
    Atom *left = atom_expr(arena, left_items, 2u);
    Atom *right = atom_expr(arena, right_items, 2u);
    assert(left_var && right_var && left && right);

    Bindings constrained;
    bindings_init(&constrained);
    assert(bindings_add_constraint(&constrained, left, right));
    assert(constrained.eq_len == 1u);
    assert(bindings_add_var(
        &constrained, right_var, kept_value));
    Atom *constraint_roots[] = {left_var};
    assert(bindings_project_reachable(
        &constrained, constraint_roots, 1u, &projected));
    assert(projected.eq_len == 1u);
    assert(bindings_lookup_value_id(&projected, right_var->var_id).skeleton);
    bindings_free(&projected);

    assert(bindings_project_reachable(
        &constrained, ground_roots, 1u, &projected));
    assert(projected.eq_len == 0u);
    assert(projected.len == 0u);
    bindings_free(&projected);
    bindings_free(&constrained);
}

static void test_deterministic_equation_elision(
    Space *space, Arena *persistent, Arena *answers) {
    add_equation(
        space, persistent,
        "(= (only-equation $x) $x)");
    Atom *query = parse_one(answers, "(only-equation token)");
    assert(query);

    PettaMachine machine;
    assert(petta_machine_init(
        &machine, space, answers, query, NULL, NULL));
    Atom *answer = NULL;
    Bindings environment;
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_ANSWER);
    assert(atom_alpha_eq(
        answer, atom_symbol(answers, "token")));
    bindings_free(&environment);

    PettaMachineStats stats;
    assert(petta_machine_stats(&machine, &stats));
    assert(stats.deterministic_equation_choices_elided == 1u);
    assert(stats.candidate_snapshot_candidates == 1u);
    assert(stats.candidate_snapshot_candidates_copied == 0u);
    assert(stats.equation_match_attempts == 1u);
    assert(stats.equation_branches_scheduled == 1u);
    assert(stats.match_decision_compilations == 0u);
    assert(stats.match_decision_runs == 0u);
    assert(stats.choice_continuation_snapshots == 0u);
    assert(stats.choice_continuation_items_copied == 0u);
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_EXHAUSTED);
    bindings_free(&environment);
    petta_machine_destroy(&machine);

    /* Identity selection must still delegate nonlinear rejection to the
     * authoritative matcher.  An alias mismatch is the negative witness for
     * skipping the redundant one-occurrence decision tree. */
    add_equation(
        space, persistent,
        "(= (only-alias (pair $x $x)) matched)");
    Atom *mismatch = parse_one(
        answers, "(only-alias (pair a b))");
    assert(mismatch);
    assert(petta_machine_init(
        &machine, space, answers, mismatch, NULL, NULL));
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_EXHAUSTED);
    bindings_free(&environment);
    assert(petta_machine_stats(&machine, &stats));
    assert(stats.match_decision_compilations == 0u);
    assert(stats.match_decision_runs == 0u);
    assert(stats.equation_match_attempts == 1u);
    petta_machine_destroy(&machine);
}

static void test_equation_slot_admission_boundary(
    Space *space, Arena *persistent, Arena *answers) {
    add_equation(
        space, persistent,
        "(= (slot-admission $left $right)"
        "   (slot-result first $left $right))");
    add_equation(
        space, persistent,
        "(= (slot-admission $left $right)"
        "   (slot-result second $left $right))");

    /* A closed call has no caller-visible substitution. It uses the
     * isolated matcher, retires each candidate frame at the equation
     * boundary, and preserves bag order. */
    Atom *closed_query = parse_one(
        answers, "(slot-admission left-value right-value)");
    assert(closed_query);
    PettaMachine machine;
    assert(petta_machine_init(
        &machine, space, answers, closed_query, NULL, NULL));
    const char *closed_expected[] = {
        "(slot-result first left-value right-value)",
        "(slot-result second left-value right-value)",
    };
    for (size_t index = 0u; index < 2u; index++) {
        Atom *answer = NULL;
        Bindings environment;
        assert(petta_machine_next(
                   &machine, &answer, &environment) ==
               PETTA_MACHINE_STEP_ANSWER);
        assert(atom_alpha_eq(
            answer, parse_one(answers, closed_expected[index])));
        bindings_free(&environment);
    }
    Atom *answer = NULL;
    Bindings environment;
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_EXHAUSTED);
    bindings_free(&environment);
    PettaMachineStats stats;
    assert(petta_machine_stats(&machine, &stats));
    assert(stats.match_candidate_epoch_views == 0u);
    petta_machine_destroy(&machine);

    /* An authored open call may be closed by its surrounding environment,
     * but its variables still carry that continuation's alias identity.
     * It is the negative witness for direct slot admission and must use the
     * isolated authoritative matcher while returning the same two answers. */
    Atom *open_query = parse_one(
        answers, "(slot-admission $shared $shared)");
    Atom *shared_value = atom_symbol(answers, "shared-value");
    assert(open_query && shared_value);
    assert(open_query->kind == ATOM_EXPR && open_query->expr.len == 3u);
    Bindings base;
    bindings_init(&base);
    assert(bindings_add_var(
        &base, open_query->expr.elems[1], shared_value));
    assert(petta_machine_init(
        &machine, space, answers, open_query, &base, NULL));
    const char *open_expected[] = {
        "(slot-result first shared-value shared-value)",
        "(slot-result second shared-value shared-value)",
    };
    for (size_t index = 0u; index < 2u; index++) {
        answer = NULL;
        assert(petta_machine_next(
                   &machine, &answer, &environment) ==
               PETTA_MACHINE_STEP_ANSWER);
        assert(atom_alpha_eq(
            answer, parse_one(answers, open_expected[index])));
        bindings_free(&environment);
    }
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_EXHAUSTED);
    bindings_free(&environment);
    assert(petta_machine_stats(&machine, &stats));
    assert(stats.match_candidate_epoch_views == 0u);
    petta_machine_destroy(&machine);
    bindings_free(&base);

    /* A genuinely open relational call retains contextual slots, so its
     * returned bindings and resumable alternatives share one logical frame. */
    Atom *relational_query = parse_one(
        answers, "(slot-admission $open-left $open-right)");
    assert(relational_query);
    assert(petta_machine_init(
        &machine, space, answers, relational_query, NULL, NULL));
    const char *relational_expected[] = {
        "(slot-result first $left $right)",
        "(slot-result second $left $right)",
    };
    for (size_t index = 0u; index < 2u; index++) {
        answer = NULL;
        assert(petta_machine_next(
                   &machine, &answer, &environment) ==
               PETTA_MACHINE_STEP_ANSWER);
        assert(atom_alpha_eq(
            answer, parse_one(answers, relational_expected[index])));
        bindings_free(&environment);
    }
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_EXHAUSTED);
    bindings_free(&environment);
    assert(petta_machine_stats(&machine, &stats));
    assert(stats.match_candidate_epoch_views == 2u);
    petta_machine_destroy(&machine);

    /* A closed arithmetic tree reduces in one dispatch and keeps no
     * candidate frame. */
    add_equation(
        space, persistent,
        "(= (closed-sum $x) (+ (- $x 1) (* 2 3)))");
    Atom *scalar_query = parse_one(answers, "(closed-sum 4)");
    assert(scalar_query);
    assert(petta_machine_init(
        &machine, space, answers, scalar_query, NULL, NULL));
    answer = NULL;
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_ANSWER);
    assert(atom_alpha_eq(answer, atom_int(answers, 9)));
    bindings_free(&environment);
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_EXHAUSTED);
    bindings_free(&environment);
    assert(petta_machine_stats(&machine, &stats));
    assert(stats.match_candidate_epoch_views == 0u);
    assert(stats.pure_grounded_slot_frame_direct_dispatches == 1u);
    petta_machine_destroy(&machine);
}

static void test_ground_boolean_choice_elision(
    Space *space, Arena *answers) {
    Atom *query = parse_one(
        answers,
        "(if (or false true)"
        "  (if (or false true)"
        "    (if (or false true) done unreachable)"
        "    unreachable)"
        "  unreachable)");
    assert(query);

    PettaMachine machine;
    assert(petta_machine_init(
        &machine, space, answers, query, NULL, NULL));
    Atom *answer = NULL;
    Bindings environment;
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_ANSWER);
    assert(atom_alpha_eq(
        answer, atom_symbol(answers, "done")));
    bindings_free(&environment);

    PettaMachineStats stats;
    assert(petta_machine_stats(&machine, &stats));
    assert(stats.maximum_choice_depth == 1u);
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_EXHAUSTED);
    bindings_free(&environment);
    petta_machine_destroy(&machine);
}

static void test_cons_shape_equation_index(
    Space *space, Arena *persistent, Arena *answers) {
    add_equation(
        space, persistent,
        "(= (shape-class ()) shape-empty)");
    add_equation(
        space, persistent,
        "(= (shape-class (cons $head $tail)) shape-nonempty)");

    /*
     * A rigid empty input proves that the cons equation is impossible.  It is
     * removed before selection, so the base equation is a WAM `trust` case
     * and no continuation prefix is retained.
     */
    Atom *empty_query = parse_one(
        answers, "(shape-class ())");
    assert(empty_query);
    PettaMachine empty_machine;
    assert(petta_machine_init(
        &empty_machine, space, answers,
        empty_query, NULL, NULL));
    Atom *answer = NULL;
    Bindings environment;
    assert(petta_machine_next(
               &empty_machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_ANSWER);
    assert(atom_alpha_eq(
        answer, atom_symbol(answers, "shape-empty")));
    bindings_free(&environment);
    PettaMachineStats stats;
    assert(petta_machine_stats(&empty_machine, &stats));
    assert(stats.equation_candidates_shape_pruned == 1u);
    assert(stats.candidate_snapshot_candidates == 2u);
    assert(stats.candidate_snapshot_candidates_copied == 0u);
    assert(stats.equation_match_attempts == 1u);
    assert(stats.equation_branches_scheduled == 1u);
    assert(stats.choice_continuation_snapshots == 0u);
    assert(stats.maximum_choice_continuation_trail == 0u);
    assert(petta_machine_next(
               &empty_machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_EXHAUSTED);
    bindings_free(&environment);
    petta_machine_destroy(&empty_machine);

    /*
     * Conversely, a closed non-empty flat list cannot match the rigid empty
     * argument.  Literal indexing removes the first equation, leaving the cons
     * equation as a WAM `trust` case.
     */
    Atom *nonempty_query = parse_one(
        answers, "(shape-class (item))");
    assert(nonempty_query);
    PettaMachine nonempty_machine;
    assert(petta_machine_init(
        &nonempty_machine, space, answers,
        nonempty_query, NULL, NULL));
    assert(petta_machine_next(
               &nonempty_machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_ANSWER);
    assert(atom_alpha_eq(
        answer, atom_symbol(answers, "shape-nonempty")));
    bindings_free(&environment);
    assert(petta_machine_stats(&nonempty_machine, &stats));
    assert(stats.equation_candidates_shape_pruned == 1u);
    assert(stats.candidate_snapshot_candidates == 2u);
    assert(stats.candidate_snapshot_candidates_copied == 0u);
    assert(stats.equation_match_attempts == 1u);
    assert(stats.equation_branches_scheduled == 1u);
    assert(stats.choice_continuation_snapshots == 0u);
    assert(stats.maximum_choice_continuation_trail == 0u);
    assert(petta_machine_next(
               &nonempty_machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_EXHAUSTED);
    bindings_free(&environment);
    petta_machine_destroy(&nonempty_machine);

    /*
     * An unbound input proves nothing.  Both declaration-ordered equations
     * must remain observable, demonstrating that the accelerator cannot
     * specialize a relational query from its first answer.
     */
    Atom *open_query = parse_one(
        answers, "(shape-class $items)");
    assert(open_query);
    PettaMachine open_machine;
    assert(petta_machine_init(
        &open_machine, space, answers,
        open_query, NULL, NULL));
    assert(petta_machine_next(
               &open_machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_ANSWER);
    assert(atom_alpha_eq(
        answer, atom_symbol(answers, "shape-empty")));
    bindings_free(&environment);
    assert(petta_machine_next(
               &open_machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_ANSWER);
    assert(atom_alpha_eq(
        answer, atom_symbol(answers, "shape-nonempty")));
    bindings_free(&environment);
    assert(petta_machine_stats(&open_machine, &stats));
    assert(stats.equation_candidates_shape_pruned == 0u);
    assert(stats.candidate_snapshot_candidates == 2u);
    assert(stats.candidate_snapshot_candidates_copied == 0u);
    assert(stats.equation_match_attempts == 2u);
    assert(stats.equation_branches_scheduled == 2u);
    assert(petta_machine_next(
               &open_machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_EXHAUSTED);
    bindings_free(&environment);
    petta_machine_destroy(&open_machine);
}

static void test_nested_equation_shape_index(
    Space *space, Arena *persistent, Arena *answers) {
    add_equation(
        space, persistent,
        "(= (nested-shape (tuple marker-a $x)) wrong)");
    add_equation(
        space, persistent,
        "(= (nested-shape (tuple marker-b $x)) right)");

    Atom *query = parse_one(
        answers, "(nested-shape (tuple marker-b value))");
    assert(query);
    PettaMachine machine;
    assert(petta_machine_init(
        &machine, space, answers, query, NULL, NULL));
    Atom *answer = NULL;
    Bindings environment;
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_ANSWER);
    assert(atom_alpha_eq(
        answer, atom_symbol(answers, "right")));
    bindings_free(&environment);
    PettaMachineStats stats;
    assert(petta_machine_stats(&machine, &stats));
    assert(stats.equation_candidates_shape_pruned == 1u);
    assert(stats.equation_match_attempts == 1u);
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_EXHAUSTED);
    bindings_free(&environment);
    petta_machine_destroy(&machine);

    /* A shallow query and its binding environment are one observation.
     * Aliases reveal the rigid discriminator; an unbound discriminator must
     * retain both ordered alternatives. */
    query = parse_one(answers, "(nested-shape (tuple $marker value))");
    Atom *marker = query->expr.elems[1]->expr.elems[1];
    Atom *alias = atom_var(answers, "nested-shape-alias");
    Bindings initial;
    bindings_init(&initial);
    assert(bindings_add_var(&initial, marker, alias));
    assert(bindings_add_var(&initial, alias, atom_symbol(answers, "marker-b")));
    assert(petta_machine_init(&machine, space, answers, query, &initial, NULL));
    assert(petta_machine_next(&machine, &answer, &environment) == PETTA_MACHINE_STEP_ANSWER);
    assert(atom_alpha_eq(answer, atom_symbol(answers, "right")));
    bindings_free(&environment);
    assert(petta_machine_next(&machine, &answer, &environment) == PETTA_MACHINE_STEP_EXHAUSTED);
    bindings_free(&environment);
    petta_machine_destroy(&machine);
    bindings_free(&initial);

    assert(petta_machine_init(&machine, space, answers, query, NULL, NULL));
    const char *ordered[] = {"wrong", "right"};
    for (size_t i = 0u; i < 2u; i++) {
        assert(petta_machine_next(&machine, &answer, &environment) == PETTA_MACHINE_STEP_ANSWER);
        assert(atom_alpha_eq(answer, atom_symbol(answers, ordered[i])));
        bindings_free(&environment);
    }
    assert(petta_machine_next(&machine, &answer, &environment) == PETTA_MACHINE_STEP_EXHAUSTED);
    bindings_free(&environment);
    petta_machine_destroy(&machine);

    /*
     * A nested relational pattern may compute a scalar.  Its expression
     * shape is therefore not comparable to the scalar before the relation
     * has run.
     */
    add_equation(
        space, persistent,
        "(= (nested-value $x) $x)");
    add_equation(
        space, persistent,
        "(= (nested-scalar-shape (nested-value $x)) $x)");
    query = parse_one(
        answers, "(nested-scalar-shape scalar-value)");
    assert(query);
    assert(petta_machine_init(
        &machine, space, answers, query, NULL, NULL));
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_ANSWER);
    assert(atom_alpha_eq(
        answer, atom_symbol(answers, "scalar-value")));
    bindings_free(&environment);
    assert(petta_machine_stats(&machine, &stats));
    assert(stats.equation_candidates_shape_pruned == 0u);
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_EXHAUSTED);
    bindings_free(&environment);
    petta_machine_destroy(&machine);

    /*
     * Candidate discovery precedes the first answer, but nested callability
     * is observed when each alternative is attempted.  A relation installed
     * between answers must therefore make the retained relational-head
     * alternative viable without rebuilding the outer candidate snapshot.
     */
    add_equation(
        space, persistent,
        "(= (late-shape $anything) first)");
    add_equation(
        space, persistent,
        "(= (late-shape (late-call a)) late-ok)");
    query = parse_one(
        answers, "(late-shape (tuple marker-b value))");
    assert(query);
    assert(petta_machine_init(
        &machine, space, answers, query, NULL, NULL));
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_ANSWER);
    assert(atom_alpha_eq(
        answer, atom_symbol(answers, "first")));
    bindings_free(&environment);

    add_equation(
        space, persistent,
        "(= (late-call a) (tuple marker-b value))");
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_ANSWER);
    assert(atom_alpha_eq(
        answer, atom_symbol(answers, "late-ok")));
    bindings_free(&environment);
    assert(petta_machine_stats(&machine, &stats));
    assert(stats.equation_candidates_shape_pruned == 0u);
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_EXHAUSTED);
    bindings_free(&environment);
    petta_machine_destroy(&machine);
}

/* Run one call to exhaustion and return its machine counters.  The answers
 * must be exactly `expected`, in order. */
static PettaMachineStats run_indexed_call(
    Space *space, Arena *answers, const char *call,
    const PettaMachineHost *host,
    const char *const *expected, size_t expected_len) {
    Atom *query = parse_one(answers, call);
    assert(query);
    PettaMachine machine;
    assert(petta_machine_init(
        &machine, space, answers, query, NULL, host));
    Atom *answer = NULL;
    Bindings environment;
    for (size_t index = 0u; index < expected_len; index++) {
        assert(petta_machine_next(
                   &machine, &answer, &environment) ==
               PETTA_MACHINE_STEP_ANSWER);
        assert(atom_alpha_eq(
            answer, parse_one(answers, expected[index])));
        bindings_free(&environment);
    }
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_EXHAUSTED);
    bindings_free(&environment);
    PettaMachineStats stats;
    assert(petta_machine_stats(&machine, &stats));
    petta_machine_destroy(&machine);
    return stats;
}

/* Equation selection before LHS unification, in both realizations.
 *
 * Without an admitted relation the decision is linear: every candidate is
 * checked structurally against the whole call, so a known coordinate prunes
 * wherever it sits, including behind an open one.  With an admitted relation
 * the decision is an index: it refutes at a discriminator before any
 * unification, falls back to a weaker discriminator when the strongest is
 * open, and a call open at every discriminator attempts each equation in
 * source order, leaving the decision to the LHS matcher.  Every call returns
 * the same answers either way. */
static void test_argument_index_before_unification(
    Space *space, Arena *persistent, Arena *answers) {
    add_equation(
        space, persistent,
        "(= (budget-gtz $s (: ax (A $x))) (ax-hit $x))");
    add_equation(
        space, persistent,
        "(= (budget-gtz $s (: by (B $x))) (by-hit $x))");
    add_equation(
        space, persistent,
        "(= (budget-gtz $s (: (mp $f $x) (A $b))) mp-hit)");
    add_equation(
        space, persistent,
        "(= (budget-gtz $s (: $p (A $x))) (open-hit $x))");

    const char *hit_answers[] = {"(ax-hit leaf)", "(open-hit leaf)"};
    const char *open_answers[] = {
        "(ax-hit leaf)", "mp-hit", "(open-hit leaf)"};
    PettaMachineHost indexed = {
        .tabled_relation_admissible =
            match_decision_receipt_relation_admissible,
    };

    /* Linear: the structural check refutes (B $x) behind the open tag. */
    PettaMachineStats stats = run_indexed_call(
        space, answers, "(budget-gtz 5 (: dummy (Z leaf)))", NULL, NULL, 0u);
    assert(stats.match_decision_runs == 1u);
    assert(stats.equation_match_attempts == 0u);
    stats = run_indexed_call(
        space, answers, "(budget-gtz 5 (: ax (A leaf)))", NULL,
        hit_answers, 2u);
    assert(stats.match_decision_runs == 1u);
    assert(stats.equation_match_attempts == 2u);
    stats = run_indexed_call(
        space, answers, "(budget-gtz 5 (: $q (A leaf)))", NULL,
        open_answers, 3u);
    assert(stats.match_decision_runs == 1u);
    assert(stats.equation_match_attempts == 3u);

    /* Indexed: the tag refutes before unification; with the tag open, the
     * type is the next guaranteed discriminator and still refutes by. */
    stats = run_indexed_call(
        space, answers, "(budget-gtz 5 (: dummy (Z leaf)))", &indexed,
        NULL, 0u);
    assert(stats.match_decision_runs == 1u);
    assert(stats.equation_match_attempts == 0u);
    stats = run_indexed_call(
        space, answers, "(budget-gtz 5 (: ax (A leaf)))", &indexed,
        hit_answers, 2u);
    assert(stats.match_decision_runs == 1u);
    assert(stats.equation_match_attempts == 2u);
    stats = run_indexed_call(
        space, answers, "(budget-gtz 5 (: $q (A leaf)))", &indexed,
        open_answers, 3u);
    assert(stats.match_decision_runs == 1u);
    assert(stats.match_decision_discriminator_unbound_skips == 0u);
    assert(stats.equation_match_attempts == 3u);

    /* The first argument discriminates best, the second still guarantees
     * pruning: a call open in the first is selected by the second. */
    add_equation(space, persistent, "(= (two-keys a x) first)");
    add_equation(space, persistent, "(= (two-keys b y) second)");
    add_equation(space, persistent, "(= (two-keys c x) third)");
    const char *second_only[] = {"second"};
    stats = run_indexed_call(
        space, answers, "(two-keys $q y)", &indexed, second_only, 1u);
    assert(stats.match_decision_runs == 1u);
    assert(stats.match_decision_discriminator_unbound_skips == 0u);
    assert(stats.equation_match_attempts == 1u);
    const char *all_three[] = {"first", "second", "third"};
    stats = run_indexed_call(
        space, answers, "(two-keys $q $r)", &indexed, all_three, 3u);
    assert(stats.match_decision_runs == 0u);
    assert(stats.match_decision_discriminator_unbound_skips == 1u);
    assert(stats.equation_match_attempts +
               stats.equation_candidates_shape_pruned == 3u);

    /* A relation whose equations share one shape has no discriminator: the
     * index is never consulted, whatever the call instantiates. */
    add_equation(
        space, persistent, "(= (same-shape (pair $x $y)) (left $x))");
    add_equation(
        space, persistent, "(= (same-shape (pair $x $y)) (right $y))");
    const char *pair_answers[] = {"(left a)", "(right b)"};
    stats = run_indexed_call(
        space, answers, "(same-shape (pair a b))", &indexed,
        pair_answers, 2u);
    assert(stats.match_decision_runs == 0u);
    assert(stats.match_decision_discriminator_unbound_skips == 1u);

    Atom *ascription = parse_one(
        answers, "(the RuntimeOnly index-value)");
    assert(ascription);
    add_equation(
        space, persistent,
        "(= (index-ascribe (the RuntimeOnly $v)) $v)");
    const char *ascribed[] = {"index-value"};
    stats = run_indexed_call(
        space, answers, "(index-ascribe (the RuntimeOnly index-value))",
        NULL, ascribed, 1u);
    (void)stats;
    (void)ascription;
    puts("PASS: equation selection refutes at its discriminator and "
         "keeps source order for an open call");
}

static void test_choice_continuation_trail(
    Space *space, Arena *persistent, Arena *answers) {
    add_equation(
        space, persistent,
        "(= (trail-pick) (superpose (trail-a trail-b)))");
    add_equation(
        space, persistent,
        "(= (trail-accept trail-b) trail-ok)");
    Atom *query = parse_one(
        answers,
        "(chain (trail-pick) $x (trail-accept $x))");
    assert(query);

    PettaMachine machine;
    assert(petta_machine_init(
        &machine, space, answers, query, NULL, NULL));
    Atom *answer = NULL;
    Bindings environment;
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_ANSWER);
    assert(atom_alpha_eq(
        answer, atom_symbol(answers, "trail-ok")));
    bindings_free(&environment);

    PettaMachineStats stats;
    assert(petta_machine_stats(&machine, &stats));
    assert(stats.choice_continuation_snapshots > 0u);
    assert(stats.choice_continuation_items_copied == 0u);
    assert(stats.choice_continuation_items_trailed > 0u);
    assert(stats.maximum_choice_continuation_trail > 0u);
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_EXHAUSTED);
    bindings_free(&environment);
    petta_machine_destroy(&machine);
}

static void test_plain_host_plan_snapshot(void) {
    Arena source, owner;
    arena_init(&source);
    arena_init(&owner);
    PettaPlanNode *root = arena_alloc(&source, sizeof(*root));
    PettaPlanNode *child = arena_alloc(&source, sizeof(*child));
    *child = (PettaPlanNode){.role = PETTA_PLAN_VALUE,
        .output = PETTA_PLAN_OUTPUT_VALUE};
    *root = (PettaPlanNode){.role = PETTA_PLAN_STATIC_CALL,
        .contains_call = true, .dispatch_handler = true,
        .child_count = 1u, .children = child};
    PettaPlanSnapshotEntry cache[2] = {0};
    size_t count = 0u;
    const PettaPlanNode *copy = petta_plan_plain_snapshot(
        &owner, root, cache, &count, 2u, 8u);
    assert(copy && copy != root && copy->children != child && count == 1u);
    arena_free(&source);
    assert(copy->dispatch_handler && copy->children[0].output ==
           PETTA_PLAN_OUTPUT_VALUE);
    PettaPlanNode leaf = {.role = PETTA_PLAN_VALUE,
        .output = PETTA_PLAN_OUTPUT_VALUE};
    PettaPlanNode same = {.role = PETTA_PLAN_STATIC_CALL,
        .contains_call = true, .dispatch_handler = true,
        .child_count = 1u, .children = &leaf};
    size_t bytes = arena_accounted_live_bytes(&owner);
    assert(petta_plan_plain_snapshot(&owner, &same, cache, &count, 2u, 8u)
           == copy);
    assert(count == 1u && arena_accounted_live_bytes(&owner) == bytes);
    same.dispatch_handler = false;
    const PettaPlanNode *other = petta_plan_plain_snapshot(
        &owner, &same, cache, &count, 2u, 8u);
    assert(other && other != copy && !other->dispatch_handler && count == 2u);
    same.output = PETTA_PLAN_OUTPUT_TRUE;
    assert(!petta_plan_plain_snapshot(&owner, &same, cache, &count, 2u, 8u));
    count = 0u; /* Unsupported-owner controls must not fail merely on capacity. */
    PettaRegionHoleProgram descriptor = {0};
    leaf.region_hole_program = &descriptor;
    assert(!petta_plan_plain_snapshot(&owner, &same, cache, &count, 2u, 8u));
    assert(count == 0u);
    leaf.region_hole_program = NULL;
    assert(!petta_plan_plain_snapshot(&owner, &same, cache, &count, 2u, 1u));
    assert(count == 0u && copy->dispatch_handler);
    arena_free(&owner);
    puts("PASS: HOST plan snapshots outlive source storage and keep dispatch scope");
}

static void test_deterministic_heap_collection(
    Space *space, Arena *persistent, Arena *answers) {
    add_equation(
        space, persistent,
        "(= (drain ()) done)");
    add_equation(
        space, persistent,
        "(= (drain (cons $head $tail))"
        "   (drain $tail))");

    enum {
        ITEM_COUNT = 8192,
        BOUNDED_BINDING_COLLECTION_WINDOW = 4096,
    };
    Atom **items = cetta_malloc(
        ITEM_COUNT * sizeof(*items));
    Atom *item = atom_symbol(answers, "item");
    assert(item);
    for (size_t i = 0u; i < ITEM_COUNT; i++)
        items[i] = item;
    Atom *list = atom_expr(answers, items, ITEM_COUNT);
    free(items);
    Atom *query_items[] = {
        atom_symbol(answers, "drain"), list,
    };
    Atom *query = atom_expr(answers, query_items, 2u);
    assert(list && query);

    /* The peaks below are gathered only for a host that measures. */
    PettaMachineHost measured = {.measure_stats = true};
    PettaMachine machine;
    assert(petta_machine_init(
        &machine, space, answers, query, NULL, &measured));
    Atom *answer = NULL;
    Bindings environment;
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_ANSWER);
    assert(atom_alpha_eq(
        answer, atom_symbol(answers, "done")));
    bindings_free(&environment);

    PettaMachineStats stats;
    assert(petta_machine_stats(&machine, &stats));
    assert(stats.deterministic_heap_collections > 0u);
    assert(stats.deterministic_minor_heap_collections > 0u);
    assert(
        stats.deterministic_heap_collection_elapsed_ns ==
        stats.deterministic_minor_heap_collection_elapsed_ns +
            stats.deterministic_major_heap_collection_elapsed_ns);
    assert(stats.deterministic_heap_bytes_promoted > 0u);
    assert(
        stats.deterministic_heap_bytes_promoted ==
        stats.deterministic_minor_heap_bytes_promoted +
            stats.deterministic_major_heap_bytes_promoted);
    assert(
        stats.deterministic_heap_bytes_promoted ==
        stats.deterministic_root_atom_bytes_promoted +
            stats.deterministic_binding_atom_bytes_promoted);
    assert(
        stats.deterministic_root_atom_bytes_promoted ==
        stats.deterministic_query_atom_bytes_promoted +
            stats.deterministic_visible_atom_bytes_promoted +
            stats.deterministic_type_atom_bytes_promoted +
            stats.deterministic_goal_atom_bytes_promoted);
    assert(
        stats.deterministic_goal_atom_bytes_promoted ==
        stats.deterministic_goal_context_bytes_promoted +
            stats.deterministic_goal_first_bytes_promoted +
            stats.deterministic_goal_second_bytes_promoted +
            stats.deterministic_goal_third_bytes_promoted +
            stats.deterministic_goal_fourth_bytes_promoted);
    assert(stats.deterministic_heap_bytes_reclaimed > 0u);
    assert(stats.deterministic_binding_entries_discarded > 0u);
    assert(stats.maximum_nursery_live_bytes > 0u);
    assert(stats.maximum_tenured_live_bytes > 0u);
    assert(stats.maximum_binding_entries > 0u);
    /*
     * The two-equation relation retains one semantically live choice point per
     * input cell until its first answer.  Binding storage may therefore grow
     * linearly with ITEM_COUNT, plus at most one bounded collection window,
     * but not with the quadratic total size of all list suffixes.
     */
    assert(
        stats.maximum_binding_entries <=
        (size_t)ITEM_COUNT * 2u +
            BOUNDED_BINDING_COLLECTION_WINDOW);

    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_EXHAUSTED);
    bindings_free(&environment);
    petta_machine_destroy(&machine);
}

static void test_choice_binding_compaction(
    Space *space, Arena *persistent, Arena *answers) {
    add_equation(
        space, persistent,
        "(= (choose-drain $items) (drain $items))");
    add_equation(
        space, persistent,
        "(= (choose-drain $items) fallback)");

    enum {
        ITEM_COUNT = 32768,
        BOUNDED_BINDING_COLLECTION_WINDOW = 4096,
    };
    Atom **items = cetta_malloc(
        ITEM_COUNT * sizeof(*items));
    Atom *item = atom_symbol(answers, "choice-item");
    assert(item);
    for (size_t i = 0u; i < ITEM_COUNT; i++)
        items[i] = item;
    Atom *list = atom_expr(answers, items, ITEM_COUNT);
    free(items);
    Atom *query_items[] = {
        atom_symbol(answers, "choose-drain"), list,
    };
    Atom *query = atom_expr(answers, query_items, 2u);
    assert(list && query);

    /* The binding peak below is gathered only for a host that measures. */
    PettaMachineHost measured = {.measure_stats = true};
    PettaMachine machine;
    assert(petta_machine_init(
        &machine, space, answers, query, NULL, &measured));
    Atom *answer = NULL;
    Bindings environment;
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_ANSWER);
    assert(atom_alpha_eq(
        answer, atom_symbol(answers, "done")));
    bindings_free(&environment);

    PettaMachineStats stats;
    assert(petta_machine_stats(&machine, &stats));
    assert(stats.choice_binding_collections > 0u);
    assert(stats.choice_binding_items_discarded > 0u);
    assert(stats.choice_trail_entries_discarded > 0u);
    assert(stats.choice_nursery_evacuations > 0u);
    assert(stats.choice_nursery_goal_roots_scanned > 0u);
    assert(stats.choice_nursery_bytes_evacuated > 0u);
    assert(stats.choice_nursery_bytes_reclaimed > 0u);
    assert(stats.maximum_binding_entries > 0u);
    assert(
        stats.maximum_binding_entries <=
        (size_t)ITEM_COUNT * 2u +
            BOUNDED_BINDING_COLLECTION_WINDOW);

    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_ANSWER);
    assert(atom_alpha_eq(
        answer, atom_symbol(answers, "fallback")));
    bindings_free(&environment);
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_EXHAUSTED);
    bindings_free(&environment);
    petta_machine_destroy(&machine);
}

typedef struct {
    PettaMachine *machine;
    size_t polls;
} ChoiceMajorProgress;

static bool require_choice_major_progress(void *context, const CettaSourceStep *source) {
    (void)source;
    ChoiceMajorProgress *progress = context;
    if (++progress->polls % 1024u == 0u) {
        PettaMachineStats stats;
        assert(petta_machine_stats(progress->machine, &stats));
        /* This fixture has an admitted movable root profile. Collection must
         * happen before older storage passes twice the initial 8 MiB window.
         * Check while running, so a missing collector fails promptly instead
         * of accumulating every promoted suffix until the final answer. */
        assert(stats.maximum_tenured_live_bytes <= 16u * 1024u * 1024u ||
               stats.choice_major_heap_collections > 0u);
    }
    return true;
}

static void run_choice_major_payloads(
    Space *space, Arena *persistent, Arena *answers, bool omit_read_marks) {
    add_equation(space, persistent,
        "(= (major-drain $items $token)"
        " (chain (drain $items) $done (major-leading $token $token)))");
    add_equation(space, persistent,
        "(= (major-drain $items $token) (major-trailing $token $token))");
    add_equation(space, persistent,
        "(= (major-drain $items $token) (major-trailing $token $token))");
    enum { ITEM_COUNT = 65536, PAYLOAD_BYTES = 4096 };
    Atom **items = cetta_malloc(ITEM_COUNT * sizeof(*items));
#if CETTA_SYMBOL_READ_COVERAGE
    SymbolId item_id = symbol_intern_data_cstr(
        g_symbols, "gc-read-coverage-item");
    assert(item_id != SYMBOL_ID_NONE);
    assert(symbol_flags(g_symbols, item_id) & CETTA_SYMBOL_FLAG_RUNTIME_DATA);
    Atom *item = atom_symbol_id(answers, item_id);
    assert(symbol_read_coverage_watch(g_symbols, item_id));
    symbol_read_coverage_omit_marks_for_test(omit_read_marks);
#else
    (void)omit_read_marks;
    Atom *item = atom_symbol(answers, "major-item");
#endif
    for (size_t i = 0u; i < ITEM_COUNT; i++)
        items[i] = item;
    Atom *list = atom_expr(answers, items, ITEM_COUNT);
    free(items);
    char bytes[PAYLOAD_BYTES];
    for (size_t i = 0u; i < sizeof(bytes); i++)
        bytes[i] = (char)(i % 256u);
    Atom *payload = atom_string_n(answers, bytes, sizeof(bytes));
    Atom *query_items[] = {atom_symbol(answers, "major-drain"), list, payload};
    Atom *query = atom_expr(answers, query_items, 3u);
    PettaMachine machine;
    ChoiceMajorProgress progress = {.machine = &machine};
    PettaMachineHost host = {
        .context = &progress, .permit_transition = require_choice_major_progress,
    };
    assert(petta_machine_init(&machine, space, answers, query, NULL, &host));
    Atom *answer = NULL;
    Bindings environment;
    for (size_t i = 0u; i < 3u; i++) {
        assert(petta_machine_next(&machine, &answer, &environment) ==
               PETTA_MACHINE_STEP_ANSWER);
        assert(answer->kind == ATOM_EXPR && answer->expr.len == 3u);
        assert(atom_is_symbol(answer->expr.elems[0], i == 0u ? "major-leading" : "major-trailing"));
        assert(atom_string_equals_bytes(answer->expr.elems[1], bytes, sizeof(bytes)));
        assert(atom_string_equals_bytes(answer->expr.elems[2], bytes, sizeof(bytes)));
        bindings_free(&environment);
    }
    PettaMachineStats stats;
    assert(petta_machine_stats(&machine, &stats));
    assert(stats.choice_major_heap_collections > 0u);
    assert(stats.choice_major_bytes_reclaimed > 0u);
    assert(stats.choice_major_goal_roots_scanned > 0u);
#if CETTA_SYMBOL_READ_COVERAGE
    assert(symbol_read_coverage_collections() > 0u);
    assert(symbol_read_coverage_marked_copies() > 0u);
    assert(strcmp(symbol_bytes(g_symbols, item_id),
                  "gc-read-coverage-item") == 0);
    assert(symbol_read_coverage_checked_reads() > 0u);
    symbol_read_coverage_clear();
#endif
    assert(petta_machine_next(&machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_EXHAUSTED);
    bindings_free(&environment);
    petta_machine_destroy(&machine);
    puts("PASS: choice major collection preserves ordered duplicates and binary payloads");
}

static void test_choice_major_payloads(
    Space *space, Arena *persistent, Arena *answers) {
#if CETTA_SYMBOL_READ_COVERAGE
    /* Run the actual pending-choice collection with only its diagnostic
     * copy marks suppressed. The ordinary atom copies remain unchanged. */
    int report[2];
    assert(pipe(report) == 0);
    pid_t child = fork();
    assert(child >= 0);
    if (child == 0) {
        close(report[0]);
        assert(dup2(report[1], STDERR_FILENO) == STDERR_FILENO);
        close(report[1]);
        struct rlimit no_core = {0, 0};
        assert(setrlimit(RLIMIT_CORE, &no_core) == 0);
        run_choice_major_payloads(space, persistent, answers, true);
        _exit(0);
    }
    close(report[1]);
    char diagnostic[512] = {0};
    char chunk[256];
    size_t used = 0u;
    ssize_t count;
    while ((count = read(report[0], chunk, sizeof(chunk))) > 0) {
        size_t bytes = (size_t)count;
        if (used + bytes >= sizeof(diagnostic)) {
            size_t drop = used + bytes - (sizeof(diagnostic) - 1u);
            memmove(diagnostic, diagnostic + drop, used - drop);
            used -= drop;
        }
        memcpy(diagnostic + used, chunk, bytes);
        used += bytes;
        diagnostic[used] = '\0';
    }
    close(report[0]);
    int status = 0;
    assert(waitpid(child, &status, 0) == child);
    assert(WIFSIGNALED(status) && WTERMSIG(status) == SIGABRT);
    assert(strstr(diagnostic, "unmarked symbol read after collection"));
#endif
    run_choice_major_payloads(space, persistent, answers, false);
}

static void test_marked_goal_trail_compaction(
    Space *space, Arena *persistent, Arena *answers) {
    add_equation(space, persistent,
        "(= (marked-drain $items)"
        " (chain (superpose (outer-a outer-b)) $outer"
        "  (chain (superpose (inner-a inner-b)) $inner"
        "   (chain (drain $items) $done (result $outer $inner $done)))))");
    enum { ITEM_COUNT = 8192 };
    Atom **items = cetta_malloc(ITEM_COUNT * sizeof(*items));
    Atom *item = atom_symbol(answers, "marked-item");
    assert(items && item);
    for (size_t i = 0u; i < ITEM_COUNT; i++)
        items[i] = item;
    Atom *list = atom_expr(answers, items, ITEM_COUNT);
    free(items);
    Atom *query_items[] = {atom_symbol(answers, "marked-drain"), list};
    Atom *query = atom_expr(answers, query_items, 2u);
    assert(list && query);
    PettaMachine machine;
    assert(petta_machine_init(&machine, space, answers, query, NULL, NULL));
    const char *expected[] = {
        "(result outer-a inner-a done)", "(result outer-a inner-b done)",
        "(result outer-b inner-a done)", "(result outer-b inner-b done)",
    };
    Atom *answer = NULL;
    Bindings environment;
    for (size_t i = 0u; i < sizeof(expected) / sizeof(*expected); i++) {
        assert(petta_machine_next(&machine, &answer, &environment) ==
               PETTA_MACHINE_STEP_ANSWER);
        assert(atom_alpha_eq(answer, parse_one(answers, expected[i])));
        bindings_free(&environment);
    }
    assert(petta_machine_next(&machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_EXHAUSTED);
    bindings_free(&environment);
    PettaMachineStats stats;
    assert(petta_machine_stats(&machine, &stats));
    /* Coverage, not a fixed representation: all four marked resumptions
     * above must run through removal of redundant overwrite history. */
    assert(stats.choice_continuation_trail_compactions > 0u);
    assert(stats.choice_continuation_trail_discarded > 0u);
    petta_machine_destroy(&machine);
}

static void test_checkpoint_goal_writes(
    Space *space, Arena *persistent, Arena *answers) {
    add_equation(space, persistent,
        "(= (checkpoint-drain $n $tag)"
        " (if (> $n 0)"
        "  (let $prior (- $n 1)"
        "   (let $again (+ $prior 1)"
        "    (if (== $again $n) (checkpoint-drain $prior $tag) Empty)))"
        "  $tag))");
    add_equation(space, persistent,
        "(= (checkpoint-writes $n)"
        " (chain (superpose (first second)) $side"
        "  (chain (superpose (10 20)) $number"
        "   (chain (checkpoint-drain $n $side) $tag"
        "    (result $side $number $tag)))))");
    const unsigned sizes[] = {32u, 128u, 512u, 2048u};
    const char *expected[] = {
        "(result first 10 first)", "(result first 20 first)",
        "(result second 10 second)", "(result second 20 second)",
    };
    for (size_t size = 0u; size < sizeof(sizes) / sizeof(*sizes); size++) {
        Atom *query = atom_expr2(
            answers, atom_symbol(answers, "checkpoint-writes"),
            atom_int(answers, sizes[size]));
        PettaMachine machine;
        assert(query && petta_machine_init(
            &machine, space, answers, query, NULL, NULL));
        Atom *answer = NULL;
        Bindings environment;
        for (size_t i = 0u; i < sizeof(expected) / sizeof(*expected); i++) {
            assert(petta_machine_next(&machine, &answer, &environment) ==
                   PETTA_MACHINE_STEP_ANSWER);
            assert(atom_alpha_eq(answer, parse_one(answers, expected[i])));
            bindings_free(&environment);
        }
        assert(petta_machine_next(&machine, &answer, &environment) ==
               PETTA_MACHINE_STEP_EXHAUSTED);
        bindings_free(&environment);
        PettaMachineStats stats;
        assert(petta_machine_stats(&machine, &stats));
        assert(stats.choice_continuation_items_trailed > 0u);
        petta_machine_destroy(&machine);
    }
    puts("PASS: checkpoint writes preserve nested ordered alternatives and shared tags across the size ladder");
}

static void test_choice_heap_instant_reclaiming(
    Space *space, Arena *persistent, Arena *answers) {
    enum {
        ROW_COUNT = 512,
        VARIABLE_ROW_COUNT = 32,
        UNRELATED_COUNT = 1024,
    };
    Atom *head = atom_symbol(persistent, "heap-row");
    Atom *unrelated_head =
        atom_symbol(persistent, "unrelated-heap-row");
    assert(head);
    assert(unrelated_head);
    for (int64_t index = 0; index < ROW_COUNT; index++) {
        Atom *items[] = {
            head,
            atom_int(persistent, index),
        };
        Atom *row = atom_expr(persistent, items, 2u);
        assert(row);
        space_add(space, row);
    }
    for (int64_t index = 0; index < VARIABLE_ROW_COUNT; index++) {
        Atom *items[] = {
            head,
            atom_var(persistent, "stored-heap-value"),
        };
        Atom *row = atom_expr(persistent, items, 2u);
        assert(row);
        space_add(space, row);
    }
    for (int64_t index = 0; index < UNRELATED_COUNT; index++) {
        Atom *items[] = {
            unrelated_head,
            atom_int(persistent, index),
        };
        Atom *row = atom_expr(persistent, items, 2u);
        assert(row);
        space_add(space, row);
    }
    {
        Atom *duplicate_items[] = {
            head,
            atom_int(persistent, 7),
        };
        Atom *duplicate =
            atom_expr(persistent, duplicate_items, 2u);
        assert(duplicate);
        space_add(space, duplicate);
    }
    add_equation(
        space, persistent,
        "(not-heap-row ignored)");

    Atom *query = parse_one(
        answers,
        "(length"
        "  (collapse"
        "    (match &self (heap-row $x) $x)))");
    assert(query);
    PettaMachine machine;
    assert(petta_machine_init(
        &machine, space, answers, query, NULL, NULL));
    Atom *answer = NULL;
    Bindings environment;
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_ANSWER);
    assert(answer && answer->kind == ATOM_GROUNDED);
    assert(answer->ground.gkind == GV_INT);
    assert(
        answer->ground.ival ==
        ROW_COUNT + VARIABLE_ROW_COUNT + 1);
    bindings_free(&environment);
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_EXHAUSTED);
    bindings_free(&environment);

    PettaMachineStats stats;
    assert(petta_machine_stats(&machine, &stats));
    assert(
        stats.count_aggregate_answers ==
        ROW_COUNT + VARIABLE_ROW_COUNT + 1u);
    assert(
        stats.match_candidates <
        (uint64_t)(ROW_COUNT + UNRELATED_COUNT));
    assert(
        stats.choice_heap_resets >=
        ROW_COUNT + VARIABLE_ROW_COUNT);
    assert(stats.choice_heap_bytes_reclaimed > 0u);
    petta_machine_destroy(&machine);

    /* A stored variable is an activation-local slot, not a request to copy
     * the whole stored row.  Every occurrence must still contribute one bag
     * answer while the epoch view standardizes only the variable it touches. */
    query = parse_one(
        answers,
        "(match &self (heap-row epoch-view-probe) epoch-view-hit)");
    assert(query);
    assert(petta_machine_init(
        &machine, space, answers, query, NULL, NULL));
    uint64_t epoch_view_answers = 0u;
    for (;;) {
        PettaMachineStep step = petta_machine_next(
            &machine, &answer, &environment);
        if (step == PETTA_MACHINE_STEP_EXHAUSTED) {
            bindings_free(&environment);
            break;
        }
        assert(step == PETTA_MACHINE_STEP_ANSWER);
        assert(atom_alpha_eq(
            answer, atom_symbol(answers, "epoch-view-hit")));
        bindings_free(&environment);
        epoch_view_answers++;
    }
    assert(epoch_view_answers == VARIABLE_ROW_COUNT);
    assert(petta_machine_stats(&machine, &stats));
    assert(
        stats.match_candidate_epoch_views ==
        VARIABLE_ROW_COUNT);
    petta_machine_destroy(&machine);
}

static PettaMachineHostMode test_admit_ground_atom_classify(
    void *context, Space *space, Atom *expression) {
    (void)context;
    (void)space;
    if (!expression || expression->kind != ATOM_EXPR ||
        expression->expr.len != 3u ||
        !expression->expr.elems[0] ||
        expression->expr.elems[0]->kind != ATOM_SYMBOL ||
        atom_symbol_current_id(expression->expr.elems[0]) != g_builtin_syms.add_atom)
        return PETTA_MACHINE_HOST_NONE;
    return PETTA_MACHINE_HOST_STRICT_FIRST_APPLICATION;
}

static bool test_admit_ground_atom(
    void *context, Space *space, Arena *arena,
    Atom *call, Atom **result) {
    (void)context;
    if (result)
        *result = NULL;
    if (!space || !arena || !call || !result ||
        call->kind != ATOM_EXPR || call->expr.len != 3u)
        return false;
    Atom *payload = call->expr.elems[2];
    if (!payload || atom_has_vars(payload) ||
        petta_program_atom_affects_metadata(payload))
        return false;
    if (!space_admit_atom(space, arena, payload))
        return false;
    *result = petta_semantics_success_value(arena);
    return *result != NULL;
}

static void test_same_machine_add_atom_ground_fact(
    Space *space, Arena *persistent, Arena *answers) {
    CettaCount before = space_length64(space);
    PettaMachineHost host = {
        .classify = test_admit_ground_atom_classify,
        .admit_atom = test_admit_ground_atom,
    };
    Atom *query = parse_one(answers, "(add-atom &self (admit-row 7))");
    assert(query);
    PettaMachine machine;
    assert(petta_machine_init(
        &machine, space, answers, query, NULL, &host));
    Atom *answer = NULL;
    Bindings environment;
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_ANSWER);
    assert(atom_alpha_eq(
        answer, petta_semantics_success_value(answers)));
    bindings_free(&environment);
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_EXHAUSTED);
    bindings_free(&environment);
    petta_machine_destroy(&machine);
    assert(space_length64(space) == before + 1u);

    add_equation(
        space, persistent,
        "(= (admit-row-present)"
        "   (match &self (admit-row $x) $x))");
    const char *present[] = {"7"};
    expect_answers(
        space, answers, "(admit-row-present)", present, 1u);
}

static void test_bound_match_candidate_snapshot(
    Space *space, Arena *persistent, Arena *answers) {
    enum { ROW_COUNT = 512 };
    Atom *head = atom_symbol(persistent, "bound-index-row");
    assert(head);
    for (int64_t index = 0; index < ROW_COUNT; index++) {
        Atom *items[] = {
            head,
            atom_int(persistent, index),
            atom_int(persistent, index * 10),
        };
        Atom *row = atom_expr(persistent, items, 3u);
        assert(row);
        space_add(space, row);
    }
    space_add(
        space,
        parse_one(persistent, "(bound-index-row 7 duplicate)"));
    space_add(
        space,
        parse_one(persistent, "(bound-index-row $stored wildcard)"));
    add_equation(
        space, persistent,
        "(= (bound-index-select $key)"
        "   (match &self (bound-index-row $key $value) $value))");

    Atom *query = parse_one(answers, "(bound-index-select 7)");
    assert(query);
    PettaMachine machine;
    assert(petta_machine_init(
        &machine, space, answers, query, NULL, NULL));
    const char *expected[] = {"70", "duplicate", "wildcard"};
    Atom *after_snapshot = NULL;
    Atom *answer = NULL;
    Bindings environment;
    for (size_t index = 0u;
         index < sizeof(expected) / sizeof(*expected); index++) {
        assert(petta_machine_next(
                   &machine, &answer, &environment) ==
               PETTA_MACHINE_STEP_ANSWER);
        assert(atom_alpha_eq(
            answer, parse_one(answers, expected[index])));
        bindings_free(&environment);
        if (index == 0u) {
            /* A match observes exactly the ordered occurrence snapshot at its
             * start.  A later append belongs only to the next query. */
            after_snapshot = parse_one(
                persistent,
                "(bound-index-row 7 after-snapshot)");
            assert(after_snapshot);
            space_add(space, after_snapshot);
        }
    }
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_EXHAUSTED);
    bindings_free(&environment);
    PettaMachineStats stats;
    assert(petta_machine_stats(&machine, &stats));
    assert(stats.match_candidates == 3u);
    petta_machine_destroy(&machine);

    const char *next_expected[] = {
        "70", "duplicate", "wildcard", "after-snapshot",
    };
    expect_answers(
        space, answers, "(bound-index-select 7)",
        next_expected,
        sizeof(next_expected) / sizeof(*next_expected));

    /* A removal changes the next logical snapshot and its trie projection,
     * without changing occurrence order among the surviving rows. */
    assert(space_remove(space, after_snapshot));
    expect_answers(
        space, answers, "(bound-index-select 7)", expected,
        sizeof(expected) / sizeof(*expected));
}

static void test_match_prefix_cursor_reuse(
    Space *space, Arena *persistent, Arena *answers) {
    Atom *head = atom_symbol(persistent, "prefix-share-row");
    assert(head);
    enum { ROW_COUNT = 32 };
    for (int64_t index = 0; index < ROW_COUNT; index++) {
        Atom *items[] = { head, atom_int(persistent, index) };
        Atom *row = atom_expr(persistent, items, 2u);
        assert(row);
        space_add(space, row);
    }
    add_equation(
        space, persistent,
        "(= (prefix-share $p)"
        "   (match &self $p (match &self $p 1)))");
    Atom *query = parse_one(
        answers, "(prefix-share (prefix-share-row 1))");
    assert(query);
    PettaMachine machine;
    assert(petta_machine_init(
        &machine, space, answers, query, NULL, NULL));
    Atom *answer = NULL;
    Bindings environment;
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_ANSWER);
    assert(atom_alpha_eq(answer, atom_int(answers, 1)));
    bindings_free(&environment);
    PettaMachineStats stats;
    assert(petta_machine_stats(&machine, &stats));
    assert(stats.match_prefix_cursor_reuse >= 1u);
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_EXHAUSTED);
    bindings_free(&environment);
    petta_machine_destroy(&machine);
}

static void test_bound_match_in_flight_remove_invalidates_pin(
    Space *space, Arena *persistent, Arena *answers) {
    Atom *head = atom_symbol(persistent, "in-flight-remove-row");
    assert(head);
    Atom *first_row_items[] = {
        head, atom_int(persistent, 1), atom_symbol(persistent, "first"),
    };
    Atom *second_row_items[] = {
        head, atom_int(persistent, 1), atom_symbol(persistent, "second"),
    };
    Atom *third_row_items[] = {
        head, atom_int(persistent, 1), atom_symbol(persistent, "third"),
    };
    Atom *first_row = atom_expr(persistent, first_row_items, 3u);
    Atom *second_row = atom_expr(persistent, second_row_items, 3u);
    Atom *third_row = atom_expr(persistent, third_row_items, 3u);
    assert(first_row && second_row && third_row);
    space_add(space, first_row);
    space_add(space, second_row);
    space_add(space, third_row);
    add_equation(
        space, persistent,
        "(= (in-flight-remove-select $key)"
        "   (match &self (in-flight-remove-row $key $value) $value))");

    Atom *query = parse_one(answers, "(in-flight-remove-select 1)");
    assert(query);
    PettaMachine machine;
    assert(petta_machine_init(
        &machine, space, answers, query, NULL, NULL));
    Atom *answer = NULL;
    Bindings environment;
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_ANSWER);
    assert(atom_alpha_eq(answer, parse_one(answers, "first")));
    bindings_free(&environment);

    /*
     * Removal after capture is invisible to the in-flight cursor.  The next
     * query sees the survivor order.
     */
    assert(space_remove(space, third_row));
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_ANSWER);
    assert(atom_alpha_eq(answer, parse_one(answers, "second")));
    bindings_free(&environment);
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_ANSWER);
    assert(atom_alpha_eq(answer, parse_one(answers, "third")));
    bindings_free(&environment);
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_EXHAUSTED);
    bindings_free(&environment);
    petta_machine_destroy(&machine);

    const char *survivors[] = {"first", "second"};
    expect_answers(
        space, answers, "(in-flight-remove-select 1)",
        survivors, 2u);
}

static void test_terminal_match_count_fold(
    Space *space, Arena *answers) {
    enum {
        EXPECTED_ROWS = 512 + 32 + 1,
    };
    PettaPlanNode template_children[2] = {
        {.role = PETTA_PLAN_VALUE},
        {.role = PETTA_PLAN_VALUE},
    };
    PettaPlanNode template_plan = {
        .role = PETTA_PLAN_DATA,
        .child_count = 2u,
        .children = template_children,
    };
    PettaPlanNode match_children[4] = {
        {.role = PETTA_PLAN_VALUE},
        {.role = PETTA_PLAN_VALUE},
        {.role = PETTA_PLAN_VALUE},
        template_plan,
    };
    PettaPlanNode match_plan = {
        .role = PETTA_PLAN_STATIC_CALL,
        .child_count = 4u,
        .children = match_children,
    };
    PettaPlanNode collapse_children[2] = {
        {.role = PETTA_PLAN_VALUE},
        match_plan,
    };
    PettaPlanNode collapse_plan = {
        .role = PETTA_PLAN_STATIC_CALL,
        .child_count = 2u,
        .children = collapse_children,
    };
    PettaPlanNode length_children[2] = {
        {.role = PETTA_PLAN_VALUE},
        collapse_plan,
    };
    PettaPlanNode length_plan = {
        .role = PETTA_PLAN_STATIC_CALL,
        .child_count = 2u,
        .children = length_children,
    };

    Atom *query = parse_one(
        answers,
        "(length"
        "  (collapse"
        "    (match &self"
        "      (heap-row $x)"
        "      (heap-row $x))))");
    assert(query);
    PettaMachine machine;
    assert(petta_machine_init_with_plan(
        &machine, space, answers, query, &length_plan,
        NULL, NULL));
    Atom *answer = NULL;
    Bindings environment;
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_ANSWER);
    assert(answer && answer->kind == ATOM_GROUNDED);
    assert(answer->ground.gkind == GV_INT);
    assert(answer->ground.ival == EXPECTED_ROWS);
    bindings_free(&environment);
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_EXHAUSTED);
    bindings_free(&environment);
    PettaMachineStats stats;
    assert(petta_machine_stats(&machine, &stats));
    assert(stats.count_aggregate_match_folds == 1u);
    assert(
        stats.count_aggregate_match_answers ==
        EXPECTED_ROWS);
    assert(stats.count_aggregate_answers == EXPECTED_ROWS);
    assert(stats.count_aggregate_match_view_folds > 0u);
    assert(
        stats.count_aggregate_match_view_folds <=
        stats.count_aggregate_match_folds);
    petta_machine_destroy(&machine);

    add_equation(
        space, answers,
        "(error-data-row (Error source hidden))");
    add_equation(
        space, answers,
        "(error-data-row ordinary)");
    match_children[3] = (PettaPlanNode){
        .role = PETTA_PLAN_VALUE,
    };
    query = parse_one(
        answers,
        "(length"
        "  (collapse"
        "    (match &self (error-data-row $value) $value)))");
    assert(query);
    assert(petta_machine_init_with_plan(
        &machine, space, answers, query, &length_plan,
        NULL, NULL));
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_ANSWER);
    assert(answer && answer->kind == ATOM_GROUNDED);
    assert(answer->ground.gkind == GV_INT);
    assert(answer->ground.ival == 2);
    bindings_free(&environment);
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_EXHAUSTED);
    bindings_free(&environment);
    assert(petta_machine_stats(&machine, &stats));
    assert(stats.count_aggregate_match_folds == 1u);
    assert(stats.count_aggregate_match_answers == 2u);
    assert(stats.count_aggregate_answers == 2u);
    assert(stats.count_aggregate_match_view_folds == 1u);
    petta_machine_destroy(&machine);

    add_equation(
        space, answers,
        "(dynamic-count-left unique-count-marker unique-count-tail)");
    add_equation(
        space, answers,
        "(dynamic-count-left unique-count-marker unique-count-tail)");
    add_equation(
        space, answers,
        "(dynamic-count-right unique-count-marker unique-count-tail)");
    add_equation(
        space, answers,
        "(dynamic-count-right other-count-marker unique-count-tail)");
    match_children[3].role = PETTA_PLAN_DYNAMIC_CALL;
    query = parse_one(
        answers,
        "(length"
        "  (collapse"
        "    (match &self"
        "      ($relation unique-count-marker unique-count-tail)"
        "      ($relation unique-count-marker unique-count-tail))))");
    assert(query);
    assert(petta_machine_init_with_plan(
        &machine, space, answers, query, &length_plan,
        NULL, NULL));
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_ANSWER);
    assert(answer && answer->kind == ATOM_GROUNDED);
    assert(answer->ground.gkind == GV_INT);
    assert(answer->ground.ival == 3);
    bindings_free(&environment);
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_EXHAUSTED);
    bindings_free(&environment);
    assert(petta_machine_stats(&machine, &stats));
    /* A dynamic template can change answer multiplicity and classification,
     * so only the enclosing count observer may aggregate its realized rows. */
    assert(stats.count_aggregate_match_folds == 0u);
    assert(stats.count_aggregate_match_answers == 0u);
    assert(stats.count_aggregate_answers == 3u);
    petta_machine_destroy(&machine);

    PettaPlanNode empty_children[1] = {
        {.role = PETTA_PLAN_VALUE},
    };
    PettaPlanNode empty_plan = {
        .role = PETTA_PLAN_STATIC_CALL,
        .child_count = 1u,
        .children = empty_children,
    };
    match_children[3] = empty_plan;
    query = parse_one(
        answers,
        "(length"
        "  (collapse"
        "    (match &self (heap-row $x) (empty))))");
    assert(query);
    assert(petta_machine_init_with_plan(
        &machine, space, answers, query, &length_plan,
        NULL, NULL));
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_ANSWER);
    assert(answer && answer->kind == ATOM_GROUNDED);
    assert(answer->ground.gkind == GV_INT);
    assert(answer->ground.ival == 0);
    bindings_free(&environment);
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_EXHAUSTED);
    bindings_free(&environment);
    assert(petta_machine_stats(&machine, &stats));
    assert(stats.count_aggregate_match_folds == 0u);
    assert(stats.count_aggregate_match_answers == 0u);
    petta_machine_destroy(&machine);
}

static PettaMachineBoundaryResult test_analysis_boundary_accept(
    void *context, Space *space, Atom *call,
    char *diagnostic, size_t diagnostic_size) {
    (void)context;
    (void)space;
    (void)call;
    if (diagnostic && diagnostic_size > 0u)
        diagnostic[0] = '\0';
    return PETTA_MACHINE_BOUNDARY_ACCEPTED;
}

typedef struct {
    uint64_t calls;
    bool mutate_during_first_judgment;
} TestAnalysisAuthority;

static bool test_analysis_authority_token(
    void *opaque, PettaMachineAuthorityToken *token) {
    TestAnalysisAuthority *authority = opaque;
    if (!authority || !token)
        return false;
    authority->calls++;
    uint64_t revision =
        authority->mutate_during_first_judgment &&
        authority->calls >= 3u ? 2u : 1u;
    *token = (PettaMachineAuthorityToken){
        .words = {UINT64_C(7), revision},
        .length = 2u,
    };
    return true;
}

static uint32_t test_analysis_policy_identity(void *opaque) {
    (void)opaque;
    return 0u;
}

static bool test_analysis_judge_value(
    void *opaque, Space *space, Arena *scratch,
    Atom *value, Atom *requirement,
    PettaAnalysisCallableFn callable, void *callable_context,
    PettaAnalysisResult *result) {
    (void)opaque;
    PettaTypecheckHooks hooks = {
        .context = callable_context,
        .callable = callable,
    };
    return petta_typecheck_value(
        space, scratch, value, requirement, &hooks, result);
}

static bool test_analysis_has_runtime_classifier(
    void *opaque, Space *space, Atom *requirement) {
    (void)opaque;
    return petta_typecheck_type_has_runtime_classifier(
        space, requirement);
}

static Atom *test_analysis_type_error_atom(
    void *opaque, Arena *arena, Atom *value, Atom *requirement,
    PettaAnalysisReason reason) {
    (void)opaque;
    (void)reason;
    return petta_semantics_type_mismatch_error(arena, value, requirement);
}

static Atom *test_analysis_overload_error_atom(
    void *opaque, Arena *arena, Atom *function) {
    (void)opaque;
    return petta_semantics_no_matching_overload_error(arena, function);
}

static const char *test_analysis_reason_name(
    void *opaque, PettaAnalysisReason reason) {
    (void)opaque;
    return petta_typecheck_reason_name(reason);
}

static const CettaNikDirectAuthorityV1 test_direct_authority = {
    .alias = "TEST-ANALYSIS",
    .system_id = "test.analysis",
    .authority_identity = UINT64_C(0x746573746a756467),
    .realization_identity = UINT64_C(0x74657374616e6c79),
    .authority_revision = 1u,
    .realization_abi = 1u,
};

static const PettaAnalysisService test_analysis_service = {
    .authority = &test_direct_authority,
    .capabilities = PETTA_MACHINE_ANALYSIS_TYPE_OBLIGATIONS,
    .policy_identity = test_analysis_policy_identity,
    .mutable_authority_token = test_analysis_authority_token,
    .judge_value = test_analysis_judge_value,
    .type_has_runtime_classifier =
        test_analysis_has_runtime_classifier,
    .type_error_atom = test_analysis_type_error_atom,
    .overload_error_atom = test_analysis_overload_error_atom,
    .reason_name = test_analysis_reason_name,
    .validate_ready_call = test_analysis_boundary_accept,
};

static PettaMachineHostMode preparation_error_classify(
        void *context, Space *space, Atom *expression) {
    (void)context;
    (void)space;
    return atom_is_error(expression)
        ? PETTA_MACHINE_HOST_READY_OVERRIDE : PETTA_MACHINE_HOST_NONE;
}

static bool preparation_error_evaluate(
        void *context, Space *space, Arena *arena, Atom *expression,
        const Bindings *environment, OutcomeSet *outcomes,
        CettaCallOutcome *end, const CettaDelayView *delay) {
    (void)context;
    (void)space;
    (void)arena;
    (void)environment;
    (void)outcomes;
    (void)delay;
    assert(atom_is_error(expression));
    *end = cetta_call_raised(expression);
    return true;
}

static void test_preparation_installation_contract(
        TermUniverse *universe, Arena *syntax, Arena *answers) {
    Space space;
    space_init_with_universe(&space, universe);
    space_add(&space, parse_one(syntax,
        "(: preparation-native-error (-> (| Number (Error $detail $context)) Number))"));
    space_add(&space, parse_one(syntax,
        "(= (preparation-native-error $value) 7)"));
    TestAnalysisAuthority authority = {0};
    PettaMachineHost host = {
        .context = &authority,
        .analysis = &test_analysis_service,
        .classify_may_override = true,
        .classify = preparation_error_classify,
        .evaluate = preparation_error_evaluate,
    };
    Atom *query = parse_one(answers,
        "(preparation-native-error (Error payload context))");
    PettaMachine machine;
    assert(query && petta_machine_init(&machine, &space, answers, query, NULL, &host));
    Atom *answer = NULL;
    Bindings environment;
    assert(petta_machine_next(&machine, &answer, &environment) == PETTA_MACHINE_STEP_ANSWER);
    assert(atom_eq(answer, atom_int(answers, 7)));
    bindings_free(&environment);
    assert(petta_machine_next(&machine, &answer, &environment) == PETTA_MACHINE_STEP_EXHAUSTED);
    bindings_free(&environment);
    petta_machine_destroy(&machine);
    space_free(&space);
    puts("PASS: native typed preparation installs Error-as-data authority before argument evaluation");
}

static void test_direct_authority_identity_contract(void) {
    CettaNikDirectAuthorityV1 authority =
        *test_analysis_service.authority;
    assert(cetta_nik_direct_authority_v1_is_valid(&authority));

    CettaNikDirectAuthorityStampV1 stamp;
    assert(cetta_nik_direct_authority_v1_stamp(
        &authority, 3u, &stamp));
    CettaNikDirectAuthorityStampV1 same_stamp;
    assert(cetta_nik_direct_authority_v1_stamp(
        &authority, 3u, &same_stamp));
    assert(cetta_nik_direct_authority_stamp_v1_equal(
        &stamp, &same_stamp));
    same_stamp.policy_identity++;
    assert(!cetta_nik_direct_authority_stamp_v1_equal(
        &stamp, &same_stamp));

    CettaNikDirectAuthorityTokenV1 mutable = {
        .words = {11u, 12u, 13u, 14u},
        .length = 4u,
    };
    CettaNikDirectAuthorityTokenV1 token;
    assert(cetta_nik_direct_authority_v1_token(
        &authority, 3u, &mutable, &token));
    assert(token.length ==
        CETTA_NIK_DIRECT_AUTHORITY_TOKEN_BASE_WORDS + mutable.length);
    assert(token.words[0] == authority.authority_identity);
    assert(token.words[1] == authority.realization_identity);
    assert(token.words[2] ==
        (((uint64_t)authority.authority_revision << 48u) |
         ((uint64_t)authority.realization_abi << 32u) | 3u));
    assert(token.words[3] == 11u && token.words[6] == 14u);

    CettaNikDirectAuthorityTokenV1 maximal_mutable = {
        .words = {21u, 22u, 23u, 24u, 25u},
        .length = 5u,
    };
    CettaNikDirectAuthorityTokenV1 maximal_token;
    assert(cetta_nik_direct_authority_v1_token(
        &authority, 3u, &maximal_mutable, &maximal_token));
    assert(maximal_token.length == PETTA_MACHINE_AUTHORITY_WORD_CAPACITY);
    assert(maximal_token.words[7] == 25u);

    CettaNikDirectAuthorityTokenV1 same_token;
    assert(cetta_nik_direct_authority_v1_token(
        &authority, 3u, &mutable, &same_token));
    assert(cetta_nik_direct_authority_token_v1_equal(
        &token, &same_token));

    CettaNikDirectAuthorityV1 replacement = authority;
    replacement.realization_identity++;
    CettaNikDirectAuthorityTokenV1 replacement_token;
    assert(cetta_nik_direct_authority_v1_token(
        &replacement, 3u, &mutable, &replacement_token));
    assert(!cetta_nik_direct_authority_token_v1_equal(
        &token, &replacement_token));

    CettaNikDirectAuthorityV1 revised = authority;
    revised.authority_revision++;
    CettaNikDirectAuthorityTokenV1 revised_token;
    assert(cetta_nik_direct_authority_v1_token(
        &revised, 3u, &mutable, &revised_token));
    assert(!cetta_nik_direct_authority_token_v1_equal(
        &token, &revised_token));

    CettaNikDirectAuthorityTokenV1 oversized = {.length = 6u};
    CettaNikDirectAuthorityTokenV1 rejected = {
        .words = {UINT64_MAX},
        .length = 1u,
    };
    assert(!cetta_nik_direct_authority_v1_token(
        &authority, 3u, &oversized, &rejected));
    assert(rejected.length == 0u && rejected.words[0] == 0u);

    CettaNikDirectAuthorityV1 invalid = authority;
    invalid.authority_identity = 0u;
    assert(!cetta_nik_direct_authority_v1_is_valid(&invalid));
    invalid = authority;
    invalid.realization_identity = 0u;
    assert(!cetta_nik_direct_authority_v1_is_valid(&invalid));
    invalid = authority;
    invalid.authority_revision = 0u;
    assert(!cetta_nik_direct_authority_v1_is_valid(&invalid));
    invalid = authority;
    invalid.realization_abi = 0u;
    assert(!cetta_nik_direct_authority_v1_is_valid(&invalid));
    invalid = authority;
    invalid.authority_revision =
        (uint32_t)CETTA_NIK_DIRECT_AUTHORITY_REVISION_MAX + 1u;
    assert(!cetta_nik_direct_authority_v1_is_valid(&invalid));
    invalid = authority;
    invalid.realization_abi =
        (uint32_t)CETTA_NIK_DIRECT_AUTHORITY_REALIZATION_ABI_MAX + 1u;
    assert(!cetta_nik_direct_authority_v1_is_valid(&invalid));
    invalid = authority;
    invalid.alias = "";
    assert(!cetta_nik_direct_authority_v1_is_valid(&invalid));
    invalid = authority;
    invalid.system_id = NULL;
    assert(!cetta_nik_direct_authority_v1_is_valid(&invalid));
}

static void test_direct_source_binding_contract(void) {
    const CettaNikDirectSourceBindingV1 *binding =
        &petta_typecheck_v2_source_binding_v1;
    assert(cetta_nik_direct_source_binding_v1_is_valid(binding));
    assert(binding->authority ==
        &petta_typecheck_v2_direct_authority_v1);
    assert(strcmp(binding->schema_id, "finite-horn-gslt-v1") == 0);
    assert(strcmp(
        binding->presentation_id, "petta-typecheck-v2-guard") == 0);
    assert(strcmp(
        binding->semantic_scope,
        "petta.typecheck-v2.guard-core") == 0);
    assert(binding->coverage ==
        CETTA_NIK_DIRECT_SOURCE_AUTHORED_FRAGMENT);
    assert(binding->coverage !=
        CETTA_NIK_DIRECT_SOURCE_COMPLETE_PRESENTATION);

    CettaNikDirectSourceBindingV1 invalid = *binding;
    invalid.semantic_scope = "";
    assert(!cetta_nik_direct_source_binding_v1_is_valid(&invalid));
    invalid = *binding;
    invalid.source_sha256 = "short";
    assert(!cetta_nik_direct_source_binding_v1_is_valid(&invalid));
    invalid = *binding;
    invalid.package_sha256 =
        "EF8FBACD54E350DC0A25A965A457137714F06AEBBD1FD4756FFBB0838A8F84E2";
    assert(!cetta_nik_direct_source_binding_v1_is_valid(&invalid));
    invalid = *binding;
    invalid.coverage = (CettaNikDirectSourceCoverageV1)0;
    assert(!cetta_nik_direct_source_binding_v1_is_valid(&invalid));
    invalid = *binding;
    invalid.authority = NULL;
    assert(!cetta_nik_direct_source_binding_v1_is_valid(&invalid));

    const CettaNikDirectSourceBindingV1 *boundary_binding =
        &petta_typecheck_v2_boundary_core_source_binding_v1;
    assert(cetta_nik_direct_source_binding_v1_is_valid(
        boundary_binding));
    assert(boundary_binding->authority == binding->authority);
    assert(strcmp(
        boundary_binding->presentation_id,
        "petta-typecheck-v2-boundary-core-v1") == 0);
    assert(strcmp(
        boundary_binding->semantic_scope,
        "petta.typecheck-v2.direct-boundary-requirement-core") == 0);
    assert(boundary_binding->coverage ==
        CETTA_NIK_DIRECT_SOURCE_AUTHORED_FRAGMENT);
    invalid = *boundary_binding;
    invalid.presentation_id = "";
    assert(!cetta_nik_direct_source_binding_v1_is_valid(&invalid));
}

static void add_boundary_signature(
    Space *space, Arena *arena, const char *head) {
    char source[256];
    int length = snprintf(
        source, sizeof(source),
        "(: %s (-[det]-> (List Atom) Atom))", head);
    assert(length > 0 && (size_t)length < sizeof(source));
    Atom *signature = parse_one(arena, source);
    assert(signature);
    space_add(space, signature);
}

static PettaTypecheckBoundaryRequirement boundary_requirement_for(
    PettaProgram *program, Space *space, const char *head) {
    PettaTypecheckBoundaryRequirement requirement =
        PETTA_TYPECHECK_BOUNDARY_NONE;
    SymbolId head_id = symbol_intern_cstr(g_symbols, head);
    assert(head_id != SYMBOL_ID_NONE);
    assert(petta_typecheck_call_boundary_requirement(
        program, space, head_id, 1u, 0u, &requirement));
    return requirement;
}

static void test_boundary_requirement_calculus(
    TermUniverse *universe, Arena *arena) {
    PettaProgram *program = petta_program_new();
    assert(program);
    Space space;
    space_init_with_universe(&space, universe);

    add_boundary_signature(&space, arena, "boundary-list");
    add_compiled_program_equation(
        program, &space, arena,
        "(= (boundary-list $items) (length $items))");
    assert(boundary_requirement_for(
               program, &space, "boundary-list") ==
           PETTA_TYPECHECK_BOUNDARY_PROPER_LIST);

    add_boundary_signature(&space, arena, "boundary-bool");
    add_compiled_program_equation(
        program, &space, arena,
        "(= (boundary-bool $value) (not $value))");
    assert(boundary_requirement_for(
               program, &space, "boundary-bool") ==
           PETTA_TYPECHECK_BOUNDARY_NONVAR);

    add_compiled_program_equation(
        program, &space, arena,
        "(= (boundary-car-open $items) (car-atom $items))");
    assert(boundary_requirement_for(
               program, &space, "boundary-car-open") ==
           PETTA_TYPECHECK_BOUNDARY_NONE);

    add_compiled_program_equation(
        program, &space, arena,
        "(= (boundary-list-open $items) (length $items))");
    assert(boundary_requirement_for(
               program, &space, "boundary-list-open") ==
           PETTA_TYPECHECK_BOUNDARY_NONE);

    add_boundary_signature(&space, arena, "boundary-guarded-list");
    add_compiled_program_equation(
        program, &space, arena,
        "(= (boundary-guarded-list $items)"
        "   (if (is-expr $items) (length $items) fallback))");
    assert(boundary_requirement_for(
               program, &space, "boundary-guarded-list") ==
           PETTA_TYPECHECK_BOUNDARY_NONE);

    add_boundary_signature(&space, arena, "boundary-guarded-car");
    add_compiled_program_equation(
        program, &space, arena,
        "(= (boundary-guarded-car $items)"
        "   (if (== $items ()) fallback (car-atom $items)))");
    assert(boundary_requirement_for(
               program, &space, "boundary-guarded-car") ==
           PETTA_TYPECHECK_BOUNDARY_NONE);

    add_boundary_signature(&space, arena, "boundary-joined");
    add_compiled_program_equation(
        program, &space, arena,
        "(= (boundary-joined $items)"
        "   (and $items (length $items)))");
    assert(boundary_requirement_for(
               program, &space, "boundary-joined") ==
           PETTA_TYPECHECK_BOUNDARY_PROPER_LIST);

    add_boundary_signature(&space, arena, "boundary-mutation");
    add_compiled_program_equation(
        program, &space, arena,
        "(= (boundary-mutation $items) unchanged)");
    assert(boundary_requirement_for(
               program, &space, "boundary-mutation") ==
           PETTA_TYPECHECK_BOUNDARY_NONE);
    Atom *mutation_equation = add_compiled_program_equation(
        program, &space, arena,
        "(= (boundary-mutation $items) (length $items))");
    assert(boundary_requirement_for(
               program, &space, "boundary-mutation") ==
           PETTA_TYPECHECK_BOUNDARY_PROPER_LIST);
    assert(space_remove(&space, mutation_equation));
    petta_program_note_remove_one(program, &space, mutation_equation);
    assert(boundary_requirement_for(
               program, &space, "boundary-mutation") ==
           PETTA_TYPECHECK_BOUNDARY_NONE);

    space_free(&space);
    petta_program_free(program);
}

static void test_inferred_signature_authority_provenance(
    TermUniverse *universe, Arena *arena) {
    PettaProgram *program = petta_program_new();
    assert(program);
    assert(petta_program_enable_analysis(program));
    Space space;
    space_init_with_universe(&space, universe);

    CettaNikDirectAuthorityStampV1 first;
    assert(cetta_nik_direct_authority_v1_stamp(
        &test_direct_authority, 1u, &first));
    CettaNikDirectAuthorityV1 replacement_authority =
        test_direct_authority;
    replacement_authority.realization_identity++;
    CettaNikDirectAuthorityStampV1 replacement;
    assert(cetta_nik_direct_authority_v1_stamp(
        &replacement_authority, 1u, &replacement));
    CettaNikDirectAuthorityStampV1 other_policy;
    assert(cetta_nik_direct_authority_v1_stamp(
        &test_direct_authority, 2u, &other_policy));
    CettaNikDirectAuthorityV1 revised_authority =
        test_direct_authority;
    revised_authority.authority_revision++;
    CettaNikDirectAuthorityStampV1 revised;
    assert(cetta_nik_direct_authority_v1_stamp(
        &revised_authority, 1u, &revised));

    Atom *signature = parse_one(arena, "(-> Number Number)");
    Atom *head = parse_one(arena, "typed-head");
    assert(signature && head && head->kind == ATOM_SYMBOL);
    petta_program_inferred_signatures_reset_under_authority(
        program, &space, &first);
    assert(petta_program_inferred_signature_put_under_authority(
        program, &space, &first, atom_symbol_current_id(head), 1u, signature));
    assert(petta_program_inferred_signatures_current_under_authority(
        program, &space, &first));
    assert(!petta_program_inferred_signatures_current_under_authority(
        program, &space, &replacement));
    assert(!petta_program_inferred_signatures_current_under_authority(
        program, &space, &other_policy));
    assert(!petta_program_inferred_signatures_current_under_authority(
        program, &space, &revised));
    assert(!petta_program_inferred_signatures_current(
        program, &space));

    Atom *copy = NULL;
    assert(petta_program_inferred_signature_lookup_under_authority(
        program, &space, &first, atom_symbol_current_id(head), 1u, arena, &copy));
    assert(copy && atom_alpha_eq(copy, signature));
    copy = NULL;
    assert(!petta_program_inferred_signature_lookup_under_authority(
        program, &space, &replacement,
        atom_symbol_current_id(head), 1u, arena, &copy));
    assert(!copy);

    space_add(&space, parse_one(arena, "authority-mutation"));
    assert(!petta_program_inferred_signatures_current_under_authority(
        program, &space, &first));
    petta_program_inferred_signatures_rebase_under_authority(
        program, &space, &replacement);
    assert(!petta_program_inferred_signatures_current_under_authority(
        program, &space, &first));
    petta_program_inferred_signatures_rebase_under_authority(
        program, &space, &first);
    assert(petta_program_inferred_signatures_current_under_authority(
        program, &space, &first));

    petta_program_inferred_signatures_reset(program, &space);
    assert(petta_program_inferred_signature_put(
        program, &space, atom_symbol_current_id(head), 1u, signature));
    assert(petta_program_inferred_signatures_current(program, &space));
    assert(!petta_program_inferred_signatures_current_under_authority(
        program, &space, &first));

    space_free(&space);
    petta_program_free(program);
}

static void assert_typecheck_block_results_equal(
    const PettaTypecheckBlockResult *left,
    const PettaTypecheckBlockResult *right) {
    assert(left && right);
    assert(left->verdict == right->verdict);
    assert(left->fault == right->fault);
    assert(left->declarations_seen == right->declarations_seen);
    assert(left->equations_checked == right->equations_checked);
    assert(strcmp(left->diagnostic, right->diagnostic) == 0);
}

static void test_declaration_authority_parity(
    TermUniverse *universe, Arena *arena) {
    PettaProgram *legacy_program = petta_program_new();
    PettaProgram *authority_program = petta_program_new();
    PettaProgram *selected_program = petta_program_new();
    assert(legacy_program && authority_program && selected_program);
    Space legacy_space;
    Space authority_space;
    Space selected_space;
    space_init_with_universe(&legacy_space, universe);
    space_init_with_universe(&authority_space, universe);
    space_init_with_universe(&selected_space, universe);

    Atom *positive[] = {
        parse_one(arena, "(: typed-id (-> Number Number))"),
        parse_one(arena, "(= (typed-id $x) $x)"),
    };
    assert(positive[0] && positive[1]);
    PettaTypecheckBlockResult legacy_positive;
    PettaTypecheckBlockResult authority_positive;
    bool legacy_judged = petta_typecheck_declaration_block(
        legacy_program, &legacy_space, NULL,
        positive, 2u, PETTA_TYPECHECK_POLICY_DEFAULT,
        &legacy_positive);
    bool authority_judged =
        petta_typecheck_declaration_block_under_authority(
            &petta_typecheck_v2_direct_authority_v1,
            authority_program, &authority_space, NULL,
            positive, 2u, PETTA_TYPECHECK_POLICY_DEFAULT,
            &authority_positive);
    assert(legacy_judged == authority_judged);
    assert_typecheck_block_results_equal(
        &legacy_positive, &authority_positive);
    assert(authority_positive.verdict == PETTA_TYPECHECK_ESTABLISHED);

    Atom *negative[] = {
        parse_one(arena, "(: typed-bad (-> Number Number))"),
        parse_one(arena, "(= (typed-bad $x) True)"),
    };
    assert(negative[0] && negative[1]);
    PettaTypecheckBlockResult legacy_negative;
    PettaTypecheckBlockResult authority_negative;
    legacy_judged = petta_typecheck_declaration_block(
        legacy_program, &legacy_space, NULL,
        negative, 2u, PETTA_TYPECHECK_POLICY_DEFAULT,
        &legacy_negative);
    authority_judged =
        petta_typecheck_declaration_block_under_authority(
            &petta_typecheck_v2_direct_authority_v1,
            authority_program, &authority_space, NULL,
            negative, 2u, PETTA_TYPECHECK_POLICY_DEFAULT,
            &authority_negative);
    assert(legacy_judged == authority_judged);
    assert_typecheck_block_results_equal(
        &legacy_negative, &authority_negative);
    assert(authority_negative.verdict == PETTA_TYPECHECK_REFUTED);

    /* Declaring an admission boundary changes observability only: the direct
     * negative judgment and diagnostic remain byte-for-byte identical. */
    PettaTypecheckBlockResult admission_negative;
    assert(petta_typecheck_declaration_admission_under_authority(
        &petta_typecheck_v2_direct_authority_v1,
        authority_program, &authority_space, NULL,
        negative, 2u, PETTA_TYPECHECK_POLICY_DEFAULT,
        &admission_negative));
    assert_typecheck_block_results_equal(
        &authority_negative, &admission_negative);

    CettaNikDirectAuthorityV1 invalid =
        petta_typecheck_v2_direct_authority_v1;
    invalid.realization_identity = 0u;
    PettaTypecheckBlockResult invalid_result;
    assert(!petta_typecheck_declaration_block_under_authority(
        &invalid, authority_program, &authority_space, NULL,
        positive, 2u, PETTA_TYPECHECK_POLICY_DEFAULT,
        &invalid_result));
    assert(invalid_result.fault == PETTA_TYPECHECK_FAULT_INVALID_ARGUMENT);
    assert(!petta_typecheck_declaration_admission_under_authority(
        &invalid, authority_program, &authority_space, NULL,
        positive, 2u, PETTA_TYPECHECK_POLICY_DEFAULT,
        &invalid_result));
    assert(invalid_result.fault == PETTA_TYPECHECK_FAULT_INVALID_ARGUMENT);

    /* The qualified alternative is now the production selection.  An
     * inferred fact must therefore be visible only under its exact direct
     * authority and policy, never through the unqualified legacy index. */
    Atom *selected_forms[] = {
        parse_one(arena, "(= (selected-id 1) 2)"),
    };
    assert(selected_forms[0]);
    PettaTypecheckBlockResult selected_result;
    assert(petta_typecheck_declaration_admission_selected(
        selected_program, &selected_space, NULL,
        selected_forms, 1u, PETTA_TYPECHECK_POLICY_DEFAULT,
        &selected_result));
    assert(selected_result.verdict == PETTA_TYPECHECK_ESTABLISHED);
    CettaNikDirectAuthorityStampV1 selected_stamp;
    assert(cetta_nik_direct_authority_v1_stamp(
        &petta_typecheck_v2_direct_authority_v1,
        (uint32_t)PETTA_TYPECHECK_POLICY_DEFAULT,
        &selected_stamp));
    assert(petta_program_inferred_signatures_current_under_authority(
        selected_program, &selected_space, &selected_stamp));
    assert(!petta_program_inferred_signatures_current(
        selected_program, &selected_space));
    Atom *selected_head = parse_one(arena, "selected-id");
    Atom *selected_signature = NULL;
    assert(selected_head && selected_head->kind == ATOM_SYMBOL);
    assert(petta_program_inferred_signature_lookup_under_authority(
        selected_program, &selected_space, &selected_stamp,
        atom_symbol_current_id(selected_head), 1u, arena, &selected_signature));
    assert(selected_signature);

    space_free(&selected_space);
    space_free(&authority_space);
    space_free(&legacy_space);
    petta_program_free(selected_program);
    petta_program_free(authority_program);
    petta_program_free(legacy_program);
}

static void test_analysis_capability_contract(
    Space *space, Arena *answers) {
    Atom *query = parse_one(answers, "1");
    assert(query);
    PettaMachine machine;
    TestAnalysisAuthority authority = {0};

    PettaMachineHost callback_without_capability = {
        .context = &authority,
        .analysis = &(const PettaAnalysisService){
            .authority = &test_direct_authority,
            .capabilities = PETTA_MACHINE_ANALYSIS_NONE,
            .policy_identity = test_analysis_policy_identity,
            .mutable_authority_token = test_analysis_authority_token,
            .validate_ready_call = test_analysis_boundary_accept,
        },
    };
    assert(!petta_machine_init(
        &machine, space, answers, query, NULL,
        &callback_without_capability));

    PettaMachineHost capability_without_boundary = {
        .context = &authority,
        .analysis = &(const PettaAnalysisService){
            .authority = &test_direct_authority,
            .capabilities = PETTA_MACHINE_ANALYSIS_TYPE_OBLIGATIONS,
            .policy_identity = test_analysis_policy_identity,
            .mutable_authority_token = test_analysis_authority_token,
            .judge_value = test_analysis_judge_value,
            .type_has_runtime_classifier =
                test_analysis_has_runtime_classifier,
            .type_error_atom = test_analysis_type_error_atom,
            .overload_error_atom = test_analysis_overload_error_atom,
            .reason_name = test_analysis_reason_name,
        },
    };
    assert(!petta_machine_init(
        &machine, space, answers, query, NULL,
        &capability_without_boundary));

    PettaMachineHost capability_without_authority = {
        .analysis = &(const PettaAnalysisService){
            .capabilities = PETTA_MACHINE_ANALYSIS_TYPE_OBLIGATIONS,
            .policy_identity = test_analysis_policy_identity,
            .judge_value = test_analysis_judge_value,
            .type_has_runtime_classifier =
                test_analysis_has_runtime_classifier,
            .type_error_atom = test_analysis_type_error_atom,
            .overload_error_atom = test_analysis_overload_error_atom,
            .reason_name = test_analysis_reason_name,
            .validate_ready_call = test_analysis_boundary_accept,
        },
    };
    assert(!petta_machine_init(
        &machine, space, answers, query, NULL,
        &capability_without_authority));

    PettaMachineHost complete = {
        .context = &authority,
        .analysis = &test_analysis_service,
    };
    assert(petta_machine_init(
        &machine, space, answers, query, NULL, &complete));
    petta_machine_destroy(&machine);
}

static void test_analysis_authority_retry(
    Space *space, Arena *answers) {
    Atom *query = parse_one(
        answers,
        "(let $typed (the Number $x)"
        "     (let 1 $x $typed))");
    assert(query);
    TestAnalysisAuthority authority = {
        .mutate_during_first_judgment = true,
    };
    PettaMachineHost host = {
        .context = &authority,
        .analysis = &test_analysis_service,
    };
    PettaMachine machine;
    assert(petta_machine_init(
        &machine, space, answers, query, NULL, &host));
    Atom *answer = NULL;
    Bindings environment;
    bindings_init(&environment);
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_ANSWER);
    assert(answer && answer->kind == ATOM_GROUNDED &&
           answer->ground.gkind == GV_INT &&
           answer->ground.ival == 1);
    assert(authority.calls >= 5u);
    bindings_free(&environment);
    petta_machine_destroy(&machine);
}

static void test_relational_obligation_guard_gc(
    Space *space, Arena *persistent, Arena *answers) {
    add_equation(
        space, persistent,
        "(= (get-type foo) RuntimeOnly)");
    add_equation(
        space, persistent,
        "(= (guard-drain ()) done)");
    add_equation(
        space, persistent,
        "(= (guard-drain (cons $head $tail))"
        "   (guard-drain $tail))");

    enum { ITEM_COUNT = 8192 };
    Atom **items = cetta_malloc(
        ITEM_COUNT * sizeof(*items));
    Atom *item = atom_symbol(answers, "guard-item");
    assert(item);
    for (size_t index = 0u; index < ITEM_COUNT; index++)
        items[index] = item;
    Atom *list = atom_expr(answers, items, ITEM_COUNT);
    free(items);
    assert(list);

    Atom *let_head = atom_symbol(answers, "let");
    Atom *the_head = atom_symbol(answers, "the");
    Atom *drain_head = atom_symbol(answers, "guard-drain");
    Atom *runtime_only = atom_symbol(answers, "RuntimeOnly");
    Atom *foo = atom_symbol(answers, "foo");
    Atom *value = atom_var_with_id(
        answers, "guard-value", fresh_var_id());
    Atom *typed = atom_var_with_id(
        answers, "guard-typed", fresh_var_id());
    Atom *ignored = atom_var_with_id(
        answers, "guard-ignored", fresh_var_id());
    assert(let_head && the_head && drain_head && runtime_only && foo &&
           value && typed && ignored);

    Atom *ascription_items[] = {the_head, runtime_only, value};
    Atom *ascription = atom_expr(answers, ascription_items, 3u);
    Atom *drain_items[] = {drain_head, list};
    Atom *drain = atom_expr(answers, drain_items, 2u);
    Atom *after_drain_items[] = {let_head, ignored, drain, typed};
    Atom *after_drain = atom_expr(answers, after_drain_items, 4u);
    Atom *bind_items[] = {let_head, foo, value, after_drain};
    Atom *bind = atom_expr(answers, bind_items, 4u);
    Atom *query_items[] = {let_head, typed, ascription, bind};
    Atom *query = atom_expr(answers, query_items, 4u);
    assert(ascription && drain && after_drain && bind && query);

    TestAnalysisAuthority authority = {0};
    PettaMachineHost host = {
        .context = &authority,
        .analysis = &test_analysis_service,
    };
    PettaMachine machine;
    assert(petta_machine_init(
        &machine, space, answers, query, NULL, &host));
    Atom *answer = NULL;
    Bindings environment;
    bindings_init(&environment);
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_ANSWER);
    assert(atom_alpha_eq(answer, foo));
    bindings_free(&environment);
    PettaMachineStats stats;
    assert(petta_machine_stats(&machine, &stats));
    assert(stats.deterministic_heap_collections > 0u);
    assert(stats.deterministic_heap_bytes_promoted > 0u);
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_EXHAUSTED);
    bindings_free(&environment);
    petta_machine_destroy(&machine);
}

typedef struct {
    uint64_t revision;
    size_t calls;
    size_t remaining;
    uint64_t domain;
    bool operation_suspended;
    size_t operation_checks;
} OwnedContinuationAuthority;

static CettaBranchAdmission
admit_effect_free_continuation(
    void *opaque, Space *space) {
    (void)space;
    OwnedContinuationAuthority *state = opaque;
    assert(state);
    state->calls++;
    return (CettaBranchAdmission){
        .status = CETTA_BRANCH_ADMISSION_AVAILABLE,
        .capacity = CETTA_BRANCH_CAPTURE_MULTI_SHOT,
        .authority = {
            .words = {
                UINT64_C(0x4f574e45442d4142),
                state->revision,
            },
            .length = 2u,
        },
    };
}

static CettaContinuationStatus capture_relational_continuation(
    PettaMachine *machine, CettaOwnedContinuation *continuation) {
    return cetta_continuation_capture(
        petta_machine_continuation_machine(machine), continuation);
}

static CettaContinuationStatus restore_relational_continuation(
    PettaMachine *machine, CettaOwnedContinuation *continuation) {
    return cetta_continuation_restore(
        petta_machine_continuation_machine(machine), continuation);
}

typedef struct {
    size_t live;
    size_t restored;
    size_t destroyed;
} UncountedContinuationOwner;

typedef struct {
    UncountedContinuationOwner *owner;
} UncountedContinuationPayload;

static CettaContinuationStatus uncounted_continuation_capture(
        void *machine, void **payload) {
    UncountedContinuationOwner *owner = machine;
    if (!owner || !payload || *payload)
        return CETTA_CONTINUATION_UNSUPPORTED;
    UncountedContinuationPayload *image = malloc(sizeof(*image));
    assert(image);
    image->owner = owner;
    owner->live++;
    *payload = image;
    return CETTA_CONTINUATION_READY;
}

static CettaContinuationStatus uncounted_continuation_restore(
        void *machine, void **payload) {
    UncountedContinuationPayload *image = payload ? *payload : NULL;
    if (!image || image->owner != machine)
        return CETTA_CONTINUATION_INVALIDATED;
    assert(image->owner->live > 0u);
    image->owner->live--;
    image->owner->restored++;
    free(image);
    *payload = NULL;
    return CETTA_CONTINUATION_READY;
}

static void uncounted_continuation_destroy(void *payload) {
    UncountedContinuationPayload *image = payload;
    assert(image && image->owner->live > 0u);
    image->owner->live--;
    image->owner->destroyed++;
    free(image);
}

static void test_continuation_ownership_without_census(void) {
    const CettaContinuationProvider provider = {
        .representation_name = "owned-without-census",
        .ownership = {
            .capture = uncounted_continuation_capture,
            .restore = uncounted_continuation_restore,
            .destroy = uncounted_continuation_destroy,
        },
    };
    UncountedContinuationOwner owner = {0}, other = {0};
    CettaContinuationMachine machine = {&owner, &provider};
    CettaOwnedContinuation image = {0};
    assert(strcmp(cetta_continuation_machine_representation_name(machine),
                  "owned-without-census") == 0);
    assert(cetta_continuation_capture(machine, &image) == CETTA_CONTINUATION_READY);
    CettaContinuationStorage storage = {0};
    assert(!cetta_owned_continuation_storage(&image, &storage));
    assert(owner.live == 1u);
    assert(cetta_continuation_restore(
               (CettaContinuationMachine){&other, &provider}, &image) ==
           CETTA_CONTINUATION_INVALIDATED);
    assert(owner.live == 1u && image.payload);
    assert(cetta_continuation_restore(machine, &image) == CETTA_CONTINUATION_READY);
    assert(owner.live == 0u && owner.restored == 1u && !image.payload);
    assert(cetta_continuation_restore(machine, &image) == CETTA_CONTINUATION_UNSUPPORTED);
    cetta_owned_continuation_destroy(&image);
    assert(owner.destroyed == 0u);

    assert(cetta_continuation_capture(machine, &image) == CETTA_CONTINUATION_READY);
    CettaContinuationStore store;
    cetta_continuation_store_init(&store);
    assert(cetta_continuation_store_append(&store, &image));
    assert(!image.payload && owner.live == 1u);
    size_t shared = 0u, exclusive = 0u;
    assert(!cetta_continuation_store_storage(&store, &shared, &exclusive));
    cetta_continuation_store_destroy(&store);
    assert(owner.live == 0u && owner.destroyed == 1u);

    CettaContinuationProvider invalid = provider;
    invalid.ownership.destroy = NULL;
    assert(cetta_continuation_capture(
               (CettaContinuationMachine){&owner, &invalid}, &image) ==
           CETTA_CONTINUATION_UNSUPPORTED);
    assert(owner.live == 0u && !image.payload);
    puts("PASS: continuation ownership survives unavailable census; storage and stale-owner checks decline");
}

typedef struct {
    size_t calls;
    CettaControllerRankStatus status;
    bool malformed;
} ControllerRankProbe;

static CettaControllerRankStatus controller_rank_probe(
        void *opaque,
        const CettaControllerCandidateView *candidates,
        size_t length, size_t *permutation) {
    ControllerRankProbe *probe = opaque;
    assert(probe && candidates && permutation);
    probe->calls++;
    for (size_t i = 0u; i < length; i++)
        permutation[i] = probe->malformed ? 0u : length - i - 1u;
    return probe->status;
}

static void test_controller_batch_ranker(void) {
    CettaOwnedContinuation handles[3] = {
        {.payload = (void *)(uintptr_t)1u},
        {.payload = (void *)(uintptr_t)1u},
        {.payload = (void *)(uintptr_t)2u},
    };
    CettaControllerCandidateView candidates[3] = {
        {.occurrence_id = 11u, .age = 0u, .continuation = &handles[0]},
        {.occurrence_id = 12u, .age = 1u, .continuation = &handles[1]},
        {.occurrence_id = 13u, .age = 2u, .continuation = &handles[2]},
    };
    size_t permutation[3] = {SIZE_MAX, SIZE_MAX, SIZE_MAX};
    ControllerRankProbe probe = {
        .status = CETTA_CONTROLLER_RANK_READY,
    };
    CettaControllerBatchRanker ranker = {
        .rank = controller_rank_probe,
        .context = &probe,
        .scorer_identity = 29u,
        .model_revision = 7u,
    };
    CettaControllerRankingReceipt receipt;
    assert(cetta_controller_rank_complete(
               &ranker, candidates, 3u, permutation, &receipt) ==
           CETTA_CONTROLLER_RANKING_APPLIED);
    assert(probe.calls == 1u);
    assert(permutation[0] == 2u && permutation[1] == 1u &&
           permutation[2] == 0u);
    assert(receipt.decision == CETTA_CONTROLLER_RANKING_APPLIED);
    assert(receipt.scorer_identity == 29u &&
           receipt.model_revision == 7u && receipt.candidates == 3u);

    /* Equal payloads remain separate occurrences, while a malformed scorer
     * cannot duplicate either occurrence or prune the third one. */
    probe.malformed = true;
    assert(cetta_controller_rank_complete(
               &ranker, candidates, 3u, permutation, &receipt) ==
           CETTA_CONTROLLER_RANKING_IDENTITY_INVALID);
    assert(permutation[0] == 0u && permutation[1] == 1u &&
           permutation[2] == 2u);

    probe.malformed = false;
    probe.status = CETTA_CONTROLLER_RANK_DEFERRED;
    assert(cetta_controller_rank_complete(
               &ranker, candidates, 3u, permutation, &receipt) ==
           CETTA_CONTROLLER_RANKING_IDENTITY_DEFERRED);
    assert(permutation[0] == 0u && permutation[1] == 1u &&
           permutation[2] == 2u);

    assert(cetta_controller_rank_complete(
               NULL, candidates, 3u, permutation, &receipt) ==
           CETTA_CONTROLLER_RANKING_IDENTITY_DEFAULT);
    assert(receipt.scorer_identity == 0u &&
           receipt.model_revision == 0u);

    size_t calls_before_empty = probe.calls;
    assert(cetta_controller_rank_complete(
               &ranker, NULL, 0u, NULL, &receipt) ==
           CETTA_CONTROLLER_RANKING_IDENTITY_DEFAULT);
    assert(probe.calls == calls_before_empty);
    assert(receipt.candidates == 0u);

    CettaControllerCandidateView invalid[1] = {{0}};
    permutation[0] = SIZE_MAX;
    assert(cetta_controller_rank_complete(
               &ranker, invalid, 1u, permutation, &receipt) ==
           CETTA_CONTROLLER_RANKING_IDENTITY_INVALID);
    assert(permutation[0] == 0u);
    puts("PASS: scorer batches preserve complete occurrence permutations");
}

typedef struct {
    uint32_t value;
} ReclamationProbePayload;

typedef enum {
    RECLAMATION_PROBE_READY = 0,
    RECLAMATION_PROBE_DEFERRED,
    RECLAMATION_PROBE_MALFORMED,
    RECLAMATION_PROBE_INVALID_STORAGE,
} ReclamationProbeMode;

static ReclamationProbeMode g_reclamation_probe_mode;
static size_t g_reclamation_probe_destroyed;

static CettaContinuationStatus reclamation_probe_capture(
        void *machine, void **payload) {
    (void)machine;
    (void)payload;
    return CETTA_CONTINUATION_UNSUPPORTED;
}

static CettaContinuationStatus reclamation_probe_restore(
        void *machine, void **payload) {
    (void)machine;
    (void)payload;
    return CETTA_CONTINUATION_UNSUPPORTED;
}

static void reclamation_probe_destroy(void *opaque) {
    g_reclamation_probe_destroyed++;
    free(opaque);
}

static bool reclamation_probe_storage(
        const void *payload, CettaContinuationStorage *storage) {
    if (!payload || !storage)
        return false;
    const ReclamationProbePayload *probe = payload;
    if (probe->value == UINT32_MAX)
        return false;
    *storage = (CettaContinuationStorage){
        .shared_identity = payload,
        .shared_bytes = sizeof(ReclamationProbePayload),
    };
    return true;
}

static CettaContinuationStatus reclamation_probe_reclaim(
        const void *const *sources, size_t length,
        void ***replacements,
        CettaContinuationReclamationReceipt *receipt) {
    assert(sources && length != 0u && replacements && !*replacements);
    assert(receipt);
    if (g_reclamation_probe_mode == RECLAMATION_PROBE_DEFERRED)
        return CETTA_CONTINUATION_DEFERRED;
    void **prepared = calloc(length, sizeof(*prepared));
    assert(prepared);
    size_t limit = g_reclamation_probe_mode == RECLAMATION_PROBE_MALFORMED
        ? length - 1u : length;
    for (size_t i = 0u; i < limit; i++) {
        const ReclamationProbePayload *source = sources[i];
        ReclamationProbePayload *replacement = malloc(sizeof(*replacement));
        assert(source && replacement);
        replacement->value = source->value + 100u;
        if (g_reclamation_probe_mode ==
                RECLAMATION_PROBE_INVALID_STORAGE && i + 1u == length) {
            replacement->value = UINT32_MAX;
        }
        prepared[i] = replacement;
    }
    *replacements = prepared;
    *receipt = (CettaContinuationReclamationReceipt){
        .live_occurrences = length,
        .shared_bytes_before = length * 20u,
        .shared_bytes_after = length * 7u,
        .exclusive_bytes_before = length * 3u,
        .exclusive_bytes_after = length * 3u,
    };
    return CETTA_CONTINUATION_READY;
}

static const CettaContinuationProvider kReclamationProbeProvider = {
    .representation_name = "reclamation-probe",
    .ownership = {
        .capture = reclamation_probe_capture,
        .restore = reclamation_probe_restore,
        .destroy = reclamation_probe_destroy,
        .storage = reclamation_probe_storage,
    },
    .maintenance = {
        .reclaim = reclamation_probe_reclaim,
    },
};

static const CettaContinuationProvider kOtherReclamationProbeProvider = {
    .representation_name = "other-reclamation-probe",
    .ownership = {
        .capture = reclamation_probe_capture,
        .restore = reclamation_probe_restore,
        .destroy = reclamation_probe_destroy,
        .storage = reclamation_probe_storage,
    },
    .maintenance = {
        .reclaim = reclamation_probe_reclaim,
    },
};

static CettaOwnedContinuation reclamation_probe_continuation(
        uint32_t value, uint64_t parent_occurrence_id) {
    ReclamationProbePayload *payload = malloc(sizeof(*payload));
    assert(payload);
    payload->value = value;
    return (CettaOwnedContinuation){
        .payload = payload,
        .provider = &kReclamationProbeProvider,
        .parent_occurrence_id = parent_occurrence_id,
    };
}

static void test_continuation_hub_atomic_reclamation(void) {
    CettaControlPlan plan;
    assert(cetta_control_plan_derive(
        (CettaObservationDemand){
            .completion = CETTA_OBSERVATION_ORDERED_STREAM,
        },
        CETTA_CONTROL_BRANCH_GENERAL,
        CETTA_CONTROL_BATCH_SINGLETON_ONLY, &plan));
    CettaSelectionAutomaton ratio;
    assert(cetta_selection_automaton_ratio(2u, &ratio));
    CettaContinuationHub hub = {0};
    assert(cetta_continuation_hub_init(
        &hub, &ratio, CETTA_SELECTION_DUTY_RECURRENT_OLDEST, &plan));
    CettaOwnedContinuation first = reclamation_probe_continuation(1u, 41u);
    CettaOwnedContinuation second = reclamation_probe_continuation(2u, 42u);
    assert(cetta_continuation_hub_append(&hub, &first));
    assert(cetta_continuation_hub_append(&hub, &second));
    const CettaOwnedContinuation *old_first =
        cetta_continuation_hub_at(&hub, 0u);
    const CettaOwnedContinuation *old_second =
        cetta_continuation_hub_at(&hub, 1u);
    assert(old_first && old_second);
    void *old_first_payload = old_first->payload;
    void *old_second_payload = old_second->payload;
    uint64_t first_occurrence = old_first->occurrence_id;
    uint64_t second_occurrence = old_second->occurrence_id;
    CettaSelectionLane lane;
    size_t selected;
    assert(cetta_continuation_hub_select(&hub, &lane, &selected));
    uint32_t schedule_state = hub.schedule.state;

    g_reclamation_probe_destroyed = 0u;
    g_reclamation_probe_mode = RECLAMATION_PROBE_READY;
    CettaContinuationReclamationReceipt receipt;
    assert(cetta_continuation_hub_reclaim(&hub, &receipt) ==
           CETTA_CONTINUATION_READY);
    assert(g_reclamation_probe_destroyed == 2u);
    const CettaOwnedContinuation *new_first =
        cetta_continuation_hub_at(&hub, 0u);
    const CettaOwnedContinuation *new_second =
        cetta_continuation_hub_at(&hub, 1u);
    assert(new_first && new_second);
    assert(new_first->payload != old_first_payload &&
           new_second->payload != old_second_payload);
    assert(((ReclamationProbePayload *)new_first->payload)->value == 101u);
    assert(((ReclamationProbePayload *)new_second->payload)->value == 102u);
    assert(new_first->occurrence_id == first_occurrence &&
           new_second->occurrence_id == second_occurrence);
    assert(new_first->parent_occurrence_id == 41u &&
           new_second->parent_occurrence_id == 42u);
    assert(hub.schedule.state == schedule_state);
    assert(receipt.live_occurrences == 2u &&
           receipt.shared_bytes_before == 40u &&
           receipt.shared_bytes_after == 14u &&
           receipt.exclusive_bytes_before == 6u &&
           receipt.exclusive_bytes_after == 6u);

    void *stable_first_payload = new_first->payload;
    void *stable_second_payload = new_second->payload;
    g_reclamation_probe_mode = RECLAMATION_PROBE_DEFERRED;
    assert(cetta_continuation_hub_reclaim(&hub, &receipt) ==
           CETTA_CONTINUATION_DEFERRED);
    assert(cetta_continuation_hub_at(&hub, 0u)->payload ==
           stable_first_payload);
    assert(cetta_continuation_hub_at(&hub, 1u)->payload ==
           stable_second_payload);
    assert(g_reclamation_probe_destroyed == 2u);

    g_reclamation_probe_mode = RECLAMATION_PROBE_MALFORMED;
    assert(cetta_continuation_hub_reclaim(&hub, &receipt) ==
           CETTA_CONTINUATION_UNSUPPORTED);
    assert(cetta_continuation_hub_at(&hub, 0u)->payload ==
           stable_first_payload);
    assert(cetta_continuation_hub_at(&hub, 1u)->payload ==
           stable_second_payload);
    assert(g_reclamation_probe_destroyed == 3u);

    g_reclamation_probe_mode = RECLAMATION_PROBE_INVALID_STORAGE;
    assert(cetta_continuation_hub_reclaim(&hub, &receipt) ==
           CETTA_CONTINUATION_UNSUPPORTED);
    assert(cetta_continuation_hub_at(&hub, 0u)->payload ==
           stable_first_payload);
    assert(cetta_continuation_hub_at(&hub, 1u)->payload ==
           stable_second_payload);
    assert(g_reclamation_probe_destroyed == 5u);

    hub.store.items[hub.store.begin + 1u].provider =
        &kOtherReclamationProbeProvider;
    assert(cetta_continuation_hub_reclaim(&hub, &receipt) ==
           CETTA_CONTINUATION_UNSUPPORTED);
    assert(g_reclamation_probe_destroyed == 5u);
    hub.store.items[hub.store.begin + 1u].provider =
        &kReclamationProbeProvider;
    cetta_continuation_hub_destroy(&hub);
    assert(g_reclamation_probe_destroyed == 7u);
    puts("PASS: hub reclamation is atomic and preserves occurrence control state");
}

static void test_observation_frozen_environment(Arena *arena) {
    Atom *key = atom_var(arena, "privacy-key");
    Atom *reachable = atom_var(arena, "privacy-reachable");
    Atom *local = atom_var(arena, "privacy-local");
    Atom *absent = atom_var(arena, "privacy-absent");
    BindingsBuilder builder;
    Bindings captured;
    assert(bindings_builder_init(&builder, NULL));
    assert(bindings_builder_add_var_fresh(&builder, key, reachable));
    assert(bindings_clone(&captured, &builder.current));
    assert(bindings_builder_add_var_fresh(
        &builder, local, atom_int(arena, 7)));
    assert(builder.current.shared_len > 0u);
    assert(!cetta_observation_environment_var_is_private(
        &builder.current, key->var_id));
    assert(!cetta_observation_environment_var_is_private(
        &builder.current, reachable->var_id));
    assert(!cetta_observation_environment_var_is_private(
        &builder.current, local->var_id));
    assert(cetta_observation_environment_var_is_private(
        &builder.current, absent->var_id));
    assert(cetta_observation_environment_var_is_private(
        &captured, local->var_id));
    Binding contextual_binding = {
        .var_id = key->var_id,
        .spelling = atom_symbol_current_id(key),
        .value = binding_value_from_context(reachable, (CettaFrameIdentity){401u}),
    };
    Bindings contextual = {.entries = &contextual_binding, .len = 1u};
    assert(!cetta_observation_environment_var_is_private(
        &contextual, var_epoch_id(reachable->var_id, (CettaFrameIdentity){401u})));
    assert(cetta_observation_environment_var_is_private(
        &contextual, reachable->var_id));
    assert(cetta_observation_environment_var_is_private(
        &contextual, var_epoch_id(reachable->var_id, (CettaFrameIdentity){402u})));
    Atom *serialized = bindings_to_atom(arena, &contextual);
    Bindings roundtrip;
    assert(serialized && bindings_from_atom(serialized, &roundtrip));
    assert(bindings_eq(&contextual, &roundtrip));
    bindings_free(&roundtrip);
    bindings_free(&captured);
    bindings_builder_free(&builder);
    puts("PASS: observation privacy covers frozen bindings and private suffixes");
}

static void test_observation_indexed_control_plan(void) {
    CettaObservationContract count_contract = {
        .demand = {
            .completion = CETTA_OBSERVATION_COMPLETE_BAG,
        },
        .algebra =
            CETTA_OBSERVATION_ALGEBRA_PREFERRED_FALLBACK_COUNT,
    };
    assert(cetta_observation_contract_valid(count_contract));
    assert(cetta_observation_contract_is_complete_preferred_count(
        count_contract));

    CettaObservationContract exact_contract = count_contract;
    exact_contract.algebra =
        CETTA_OBSERVATION_ALGEBRA_EXACT_OCCURRENCES;
    assert(cetta_observation_contract_valid(exact_contract));
    assert(!cetta_observation_contract_is_complete_preferred_count(
        exact_contract));

    CettaObservationContract existence_contract = {
        .demand = {
            .completion = CETTA_OBSERVATION_FIRST,
        },
        .algebra = CETTA_OBSERVATION_ALGEBRA_EXISTENCE,
    };
    assert(cetta_observation_contract_valid(existence_contract));
    assert(cetta_observation_contract_is_existence(
        existence_contract));
    assert(!cetta_observation_contract_is_complete_preferred_count(
        existence_contract));

    CettaObservationContract complete_existence_contract =
        existence_contract;
    complete_existence_contract.demand.completion =
        CETTA_OBSERVATION_COMPLETE_BAG;
    assert(!cetta_observation_contract_valid(
        complete_existence_contract));
    assert(!cetta_observation_contract_is_existence(
        complete_existence_contract));

    CettaObservationContract ordered_count_contract = count_contract;
    ordered_count_contract.demand.completion =
        CETTA_OBSERVATION_ORDERED_STREAM;
    assert(!cetta_observation_contract_valid(
        ordered_count_contract));
    assert(!cetta_observation_contract_is_complete_preferred_count(
        ordered_count_contract));

    CettaObservationContract malformed_contract = count_contract;
    malformed_contract.algebra = (CettaObservationAlgebra)99;
    assert(!cetta_observation_contract_valid(malformed_contract));
    assert(!cetta_observation_contract_is_complete_preferred_count(
        malformed_contract));

    CettaPreferredFallbackCount presentation = {0};
    assert(cetta_preferred_fallback_count_observe(&presentation) == 0u);
    assert(cetta_preferred_fallback_count_present(
        &presentation, CETTA_OBSERVATION_CHANNEL_FALLBACK,
        5u, (uint64_t)INT64_MAX));
    assert(cetta_preferred_fallback_count_observe(&presentation) == 5u);
    assert(cetta_preferred_fallback_count_present(
        &presentation, CETTA_OBSERVATION_CHANNEL_PREFERRED,
        2u, (uint64_t)INT64_MAX));
    assert(cetta_preferred_fallback_count_observe(&presentation) == 2u);
    CettaPreferredFallbackCount stable_presentation = presentation;
    assert(!cetta_preferred_fallback_count_present(
        &presentation, (CettaObservationChannel)99,
        1u, (uint64_t)INT64_MAX));
    assert(memcmp(&presentation, &stable_presentation,
                  sizeof(presentation)) == 0);
    assert(!cetta_preferred_fallback_count_present(
        &presentation, CETTA_OBSERVATION_CHANNEL_PREFERRED,
        (uint64_t)INT64_MAX, (uint64_t)INT64_MAX));
    assert(memcmp(&presentation, &stable_presentation,
                  sizeof(presentation)) == 0);

    uint64_t product = 17u;
    assert(cetta_observation_count_multiply_bounded(
        3u, 7u, (uint64_t)INT64_MAX, &product));
    assert(product == 21u);
    assert(!cetta_observation_count_multiply_bounded(
        (uint64_t)INT64_MAX, 2u,
        (uint64_t)INT64_MAX, &product));
    assert(product == 21u);

    CettaControlPlan plan = {
        .readout = CETTA_OBSERVATION_UNDETERMINED,
        .activation = CETTA_CONTROL_ACTIVATE_CONTROLLED,
        .prefix_limit = UINT64_MAX,
    };
    assert(cetta_control_plan_derive(
        (CettaObservationDemand){
            .completion = CETTA_OBSERVATION_FIRST,
        },
        CETTA_CONTROL_BRANCH_GENERAL,
        CETTA_CONTROL_BATCH_SINGLETON_ONLY, &plan));
    assert(plan.readout == CETTA_OBSERVATION_FIRST &&
           plan.activation == CETTA_CONTROL_ACTIVATE_CONTROLLED &&
           plan.prefix_limit == 0u);
    assert(!cetta_control_plan_observation_satisfied(&plan, 0u));
    assert(cetta_control_plan_observation_satisfied(&plan, 1u));
    assert(cetta_control_plan_observation_satisfied(&plan, 2u));

    CettaSelectionAutomaton fifo;
    assert(cetta_selection_automaton_fifo(&fifo));
    CettaContinuationHub first_hub = {0};
    assert(cetta_continuation_hub_init(
        &first_hub, &fifo,
        CETTA_SELECTION_DUTY_RECURRENT_OLDEST, &plan));
    CettaSelectionLane empty_lane = CETTA_SELECTION_LANE_NEWEST;
    size_t empty_index = SIZE_MAX;
    assert(!cetta_continuation_hub_select(
        &first_hub, &empty_lane, &empty_index));
    assert(!cetta_continuation_hub_observe(&first_hub, 0u));
    assert(cetta_continuation_hub_observe(&first_hub, 1u));
    assert(first_hub.observed_occurrences == 1u);
    cetta_continuation_hub_destroy(&first_hub);

    CettaSelectionAutomaton lifo;
    assert(cetta_selection_automaton_lifo(&lifo));
    CettaContinuationHub unrestricted_hub = {0};
    assert(cetta_continuation_hub_init(
        &unrestricted_hub, &lifo,
        CETTA_SELECTION_DUTY_NONE, &plan));
    assert(cetta_continuation_hub_switch_schedule(
        &unrestricted_hub, &fifo));
    assert(cetta_continuation_hub_switch_schedule(
        &unrestricted_hub, &lifo));
    cetta_continuation_hub_destroy(&unrestricted_hub);

    assert(cetta_control_plan_derive(
        (CettaObservationDemand){
            .completion = CETTA_OBSERVATION_FIRST,
        },
        CETTA_CONTROL_BRANCH_SINGLE_PATH,
        CETTA_CONTROL_BATCH_SINGLETON_ONLY, &plan));
    assert(plan.readout == CETTA_OBSERVATION_FIRST &&
           plan.activation == CETTA_CONTROL_ACTIVATE_SINGLE_PATH &&
           plan.prefix_limit == 0u);
    CettaContinuationHub single_path_hub = {0};
    assert(!cetta_continuation_hub_init(
        &single_path_hub, &fifo,
        CETTA_SELECTION_DUTY_RECURRENT_OLDEST, &plan));

    assert(cetta_control_plan_derive(
        (CettaObservationDemand){
            .completion = CETTA_OBSERVATION_FINITE_PREFIX,
            .prefix_limit = 0u,
        },
        CETTA_CONTROL_BRANCH_SINGLE_PATH,
        CETTA_CONTROL_BATCH_SERIALIZABLE, &plan));
    assert(plan.readout == CETTA_OBSERVATION_FINITE_PREFIX &&
           plan.activation == CETTA_CONTROL_ACTIVATE_NONE &&
           plan.prefix_limit == 0u);
    assert(cetta_control_plan_observation_satisfied(&plan, 0u));
    assert(cetta_control_plan_derive(
        (CettaObservationDemand){
            .completion = CETTA_OBSERVATION_FINITE_PREFIX,
            .prefix_limit = 4u,
        },
        CETTA_CONTROL_BRANCH_GENERAL,
        CETTA_CONTROL_BATCH_SINGLETON_ONLY, &plan));
    assert(plan.readout == CETTA_OBSERVATION_FINITE_PREFIX &&
           plan.activation == CETTA_CONTROL_ACTIVATE_CONTROLLED &&
           plan.prefix_limit == 4u);
    assert(!cetta_control_plan_observation_satisfied(&plan, 3u));
    assert(cetta_control_plan_observation_satisfied(&plan, 4u));

    assert(cetta_control_plan_derive(
        (CettaObservationDemand){
            .completion = CETTA_OBSERVATION_COMPLETE_BAG,
        },
        CETTA_CONTROL_BRANCH_GENERAL,
        CETTA_CONTROL_BATCH_SERIALIZABLE, &plan));
    assert(plan.readout == CETTA_OBSERVATION_COMPLETE_BAG &&
           plan.activation == CETTA_CONTROL_ACTIVATE_BULK &&
           plan.prefix_limit == 0u);
    assert(!cetta_control_plan_observation_satisfied(&plan, UINT64_MAX));
    assert(cetta_control_plan_derive(
        (CettaObservationDemand){
            .completion = CETTA_OBSERVATION_COMPLETE_BAG,
        },
        CETTA_CONTROL_BRANCH_GENERAL,
        CETTA_CONTROL_BATCH_SINGLETON_ONLY, &plan));
    assert(plan.readout == CETTA_OBSERVATION_COMPLETE_BAG &&
           plan.activation == CETTA_CONTROL_ACTIVATE_CONTROLLED &&
           plan.prefix_limit == 0u);

    assert(cetta_control_plan_derive(
        (CettaObservationDemand){
            .completion = CETTA_OBSERVATION_ORDERED_STREAM,
        },
        CETTA_CONTROL_BRANCH_GENERAL,
        CETTA_CONTROL_BATCH_SERIALIZABLE, &plan));
    assert(plan.readout == CETTA_OBSERVATION_ORDERED_STREAM &&
           plan.activation == CETTA_CONTROL_ACTIVATE_CONTROLLED &&
           plan.prefix_limit == 0u);
    assert(cetta_control_plan_derive(
        (CettaObservationDemand){
            .completion = CETTA_OBSERVATION_UNDETERMINED,
        },
        CETTA_CONTROL_BRANCH_GENERAL,
        CETTA_CONTROL_BATCH_SERIALIZABLE, &plan));
    assert(plan.readout == CETTA_OBSERVATION_UNDETERMINED &&
           plan.activation == CETTA_CONTROL_ACTIVATE_CONTROLLED &&
           plan.prefix_limit == 0u);

    CettaControlPlan unchanged = {
        .readout = CETTA_OBSERVATION_FINITE_PREFIX,
        .activation = CETTA_CONTROL_ACTIVATE_SINGLE_PATH,
        .prefix_limit = 17u,
    };
    assert(!cetta_control_plan_derive(
        (CettaObservationDemand){
            .completion = CETTA_OBSERVATION_FIRST,
            .prefix_limit = 9u,
        },
        CETTA_CONTROL_BRANCH_GENERAL,
        CETTA_CONTROL_BATCH_SERIALIZABLE, &unchanged));
    assert(unchanged.readout == CETTA_OBSERVATION_FINITE_PREFIX &&
           unchanged.activation == CETTA_CONTROL_ACTIVATE_SINGLE_PATH &&
           unchanged.prefix_limit == 17u);
    assert(!cetta_control_plan_derive(
        (CettaObservationDemand){
            .completion = CETTA_OBSERVATION_COMPLETE_BAG,
        },
        CETTA_CONTROL_BRANCH_GENERAL,
        (CettaControlBatchAuthority)99, &unchanged));
    assert(unchanged.readout == CETTA_OBSERVATION_FINITE_PREFIX &&
           unchanged.activation == CETTA_CONTROL_ACTIVATE_SINGLE_PATH &&
           unchanged.prefix_limit == 17u);
    assert(!cetta_control_plan_derive(
        (CettaObservationDemand){
            .completion = CETTA_OBSERVATION_COMPLETE_BAG,
        },
        (CettaControlBranchAuthority)99,
        CETTA_CONTROL_BATCH_SERIALIZABLE, &unchanged));
    assert(unchanged.readout == CETTA_OBSERVATION_FINITE_PREFIX &&
           unchanged.activation == CETTA_CONTROL_ACTIVATE_SINGLE_PATH &&
           unchanged.prefix_limit == 17u);

    CettaControlPlan malformed = plan;
    malformed.prefix_limit = 1u;
    assert(!cetta_control_plan_observation_satisfied(
        &malformed, UINT64_MAX));

    puts("PASS: readout demand never manufactures branch authority");
}

static void test_branch_capture_algebra(void) {
    CettaSearchControllerPolicy policy =
        CETTA_SEARCH_CONTROLLER_FIFO;
    assert(cetta_search_controller_policy_parse(
        "inline-depth-first", &policy));
    assert(policy == CETTA_SEARCH_CONTROLLER_INLINE_DEPTH_FIRST);
    assert(cetta_search_controller_policy_parse("fifo", &policy));
    assert(policy == CETTA_SEARCH_CONTROLLER_FIFO);
    assert(!cetta_search_controller_policy_parse("dfs", &policy));
    assert(!cetta_search_controller_policy_parse("bfs", &policy));
    assert(cetta_branch_capture_weakest(
        CETTA_BRANCH_CAPTURE_MULTI_SHOT,
        CETTA_BRANCH_CAPTURE_ONE_SHOT) ==
        CETTA_BRANCH_CAPTURE_ONE_SHOT);
    assert(cetta_branch_capture_admits(
        CETTA_BRANCH_CAPTURE_MULTI_SHOT,
        CETTA_BRANCH_STORAGE_OWNED_MULTI_SHOT));
    assert(!cetta_branch_capture_admits(
        CETTA_BRANCH_CAPTURE_ONE_SHOT,
        CETTA_BRANCH_STORAGE_OWNED_MULTI_SHOT));
    CettaBranchStorageMode admitted = CETTA_BRANCH_STORAGE_INLINE;
    assert(cetta_branch_storage_admit_exact(
        CETTA_BRANCH_CAPTURE_MULTI_SHOT,
        CETTA_BRANCH_STORAGE_OWNED_MULTI_SHOT, &admitted));
    assert(admitted == CETTA_BRANCH_STORAGE_OWNED_MULTI_SHOT);
    admitted = CETTA_BRANCH_STORAGE_INLINE;
    assert(!cetta_branch_storage_admit_exact(
        CETTA_BRANCH_CAPTURE_ONE_SHOT,
        CETTA_BRANCH_STORAGE_OWNED_MULTI_SHOT, &admitted));
    assert(admitted == CETTA_BRANCH_STORAGE_INLINE);
    assert(!cetta_branch_storage_admit_exact(
        CETTA_BRANCH_CAPTURE_INLINE_ONLY,
        CETTA_BRANCH_STORAGE_OWNED_MULTI_SHOT, &admitted));

    CettaContinuationStore malformed_queue = {
        .begin = 1u,
        .end = 0u,
    };
    CettaOwnedContinuation empty;
    cetta_owned_continuation_init(&empty);
    assert(!cetta_continuation_store_append(
        &malformed_queue, &empty));

    CettaContinuationStore queue;
    cetta_continuation_store_init(&queue);
    CettaContinuationBatch malformed_frontier = {
        .items = calloc(1u, sizeof(*malformed_frontier.items)),
        .length = 1u,
    };
    assert(malformed_frontier.items);
    assert(!cetta_continuation_store_append_batch(
        &queue, &malformed_frontier));
    cetta_continuation_batch_destroy(&malformed_frontier);
    cetta_continuation_store_destroy(&queue);
    puts("PASS: branch storage follows capture capacity, not evaluator dialect");
}

static bool permit_owned_continuation_transition(void *opaque, const CettaSourceStep *source) {
    (void)source;
    OwnedContinuationAuthority *state = opaque;
    if (!state || state->remaining == 0u)
        return false;
    state->remaining--;
    return true;
}

static bool admit_owned_continuation_transfer(
        void *destination, const void *source, Space *space) {
    (void)space;
    const OwnedContinuationAuthority *left = destination, *right = source;
    return left && right && left->revision == right->revision &&
        left->domain == right->domain;
}

static bool permit_owned_operation(void *raw, Space *space,
        PettaMachineOperation operation, const PettaMachineOperationView *view) {
    (void)space; (void)operation; (void)view;
    OwnedContinuationAuthority *authority = raw;
    authority->operation_checks++;
    return !authority->operation_suspended;
}

static void test_owned_operation_view(Arena *arena) {
    CETTA_FRAME_IDENTITY_SCOPE(frame_identity_scope);
    Atom *x = atom_var_with_id(arena, "operation-x", fresh_var_id());
    Atom *y = atom_var_with_id(arena, "operation-y", fresh_var_id());
    Atom *open = atom_var_with_id(arena, "operation-open", fresh_var_id());
    Atom *seven = atom_int(arena, 7);
    Atom *eleven = atom_int(arena, 11);
    Atom *effect = parse_one(arena, "(add-atom &self (OperationEffect 7))");
    Bindings environment;
    bindings_init(&environment);
    assert(bindings_add_var(&environment, x, y));
    assert(bindings_add_var(&environment, y, seven));
    PettaMachineOperationView view = {.expression=x, .environment=&environment};
    Bindings before;
    assert(bindings_clone(&before, &environment));
    size_t allocated = arena_accounted_live_bytes(arena);
    Atom *root = NULL;
    assert(petta_machine_operation_view_root(&view, &root) == CETTA_GSLT_TERM_VIEW_OK_V1);
    assert(root == seven && bindings_eq(&before, &environment));
    assert(arena_accounted_live_bytes(arena) == allocated);
    bindings_free(&before);

    assert(bindings_rewrite_value_id(&environment, y->var_id,
        binding_value_from_atom(effect)));
    assert(petta_machine_operation_view_root(&view, &root) == CETTA_GSLT_TERM_VIEW_OK_V1);
    assert(root == effect); /* Readiness must still inspect this actual call. */
    view.expression = open;
    assert(petta_machine_operation_view_root(&view, &root) == CETTA_GSLT_TERM_VIEW_OK_V1);
    assert(root == open && root->kind == ATOM_VAR);
    view.expression = x;
    assert(bindings_rewrite_value_id(&environment, y->var_id,
        binding_value_from_atom(x)));
    assert(petta_machine_operation_view_root(&view, &root) == CETTA_GSLT_TERM_VIEW_DEFER_V1);
    assert(root == NULL);
    CettaFrameIdentity epoch =
        cetta_frame_identity_scope_fresh(&frame_identity_scope);
    Atom *contextual = atom_expr2(arena, atom_symbol(arena, "OperationBox"), open);
    assert(bindings_rewrite_value_id(&environment, y->var_id,
        binding_value_from_context(contextual, epoch)));
    assert(petta_machine_operation_view_root(&view, &root) == CETTA_GSLT_TERM_VIEW_DEFER_V1);
    assert(root == NULL);
    bindings_free(&environment);

    BindingsBuilder builder;
    assert(bindings_builder_init(&builder, NULL));
    assert(bindings_builder_add_var_fresh(&builder, y, eleven));
    uint32_t first = builder.current.len;
    VarId ids[] = {x->var_id};
    Atom *variables[] = {x};
    BindingsActivationView frame;
    bindings_activation_view_init(&frame);
    assert(bindings_activation_view_prepare(&frame, &builder, ids, variables,
        1u, epoch, first));
    Atom *slot = atom_var_like(arena, x, var_epoch_id(x->var_id, epoch));
    assert(slot && bindings_builder_add_var_fresh(&builder, slot, y));
    view = (PettaMachineOperationView){.expression=x, .environment=&builder.current,
        .activation_epoch=epoch, .activation_first_entry=first};
    assert(petta_machine_operation_view_root(&view, &root) == CETTA_GSLT_TERM_VIEW_OK_V1);
    assert(root == eleven);
    view.activation_epoch = cetta_frame_identity_scope_fresh(&frame_identity_scope);
    assert(petta_machine_operation_view_root(&view, &root) == CETTA_GSLT_TERM_VIEW_DEFER_V1);
    assert(root == NULL); /* A different activation cannot borrow this slot. */
    view.activation_epoch = epoch;
    view.activation_first_entry = builder.current.len + 1u;
    assert(petta_machine_operation_view_root(&view, &root) == CETTA_GSLT_TERM_VIEW_INVALID_V1);
    assert(root == NULL);
    bindings_activation_view_free(&frame);
    bindings_builder_free(&builder);
    puts("PASS: operation view follows captured aliases without forcing and refuses cycles or foreign/open activation roots");
}

typedef struct {
    size_t remaining;
    size_t variable_returns;
    size_t denied_calls;
    size_t typed_calls;
    PettaMachineOperation last_operation;
    bool deny_all;
} OperandPermitProbe;

static bool permit_operand_transition(void *raw, const CettaSourceStep *source) {
    OperandPermitProbe *probe = raw;
    if (!source || source->debit > probe->remaining) return false;
    probe->remaining -= source->debit;
    return true;
}

static bool permit_operand_operation(void *raw, Space *space,
        PettaMachineOperation operation, const PettaMachineOperationView *view) {
    (void)space;
    OperandPermitProbe *probe = raw;
    probe->last_operation = operation;
    if (operation == PETTA_MACHINE_OPERATION_LOCAL && view &&
        view->expression && view->expression->kind == ATOM_VAR)
        probe->variable_returns++;
    Atom *root = NULL;
    if (operation == PETTA_MACHINE_OPERATION_CALL &&
        petta_machine_operation_view_root(view, &root) == CETTA_GSLT_TERM_VIEW_OK_V1 &&
        atom_head_symbol_id(root) == g_builtin_syms.add_atom) {
        probe->denied_calls++;
        return false;
    }
    return !probe->deny_all;
}

static bool prepare_operand_he_type(void *raw, Space *space, Arena *arena,
        Atom *source, Atom *type, bool *handled, bool *untyped,
        PettaTypeCall **calls, uint32_t *count, OutcomeSet *outcomes) {
    (void)space; (void)arena; (void)source; (void)type;
    (void)handled; (void)untyped; (void)calls; (void)count; (void)outcomes;
    ((OperandPermitProbe *)raw)->typed_calls++;
    return false;
}

static void test_owned_operation_source_role(
        Space *space, Arena *arena) {
    Atom *variable = atom_var_with_id(arena, "operation-value", fresh_var_id());
    Atom *effect = parse_one(arena, "(add-atom &self (OperationNotExecuted 7))");
    Bindings seed;
    bindings_init(&seed);
    assert(bindings_add_var(&seed, variable, effect));
    OperandPermitProbe probe = {.remaining=1000u, .deny_all=true};
    PettaMachineHost host = {.context=&probe,
        .permit_transition=permit_operand_transition,
        .permit_operation=permit_operand_operation};
    PettaMachine machine = {0};
    assert(petta_machine_init(&machine, space, arena, variable, &seed, &host));
    Atom *answer = NULL; Bindings environment;
    for (size_t i=0u; i<3u; ++i) {
        assert(petta_machine_next(&machine, &answer, &environment) == PETTA_MACHINE_STEP_SUSPENDED);
        assert(answer == NULL && probe.remaining == 1000u && probe.denied_calls == 0u);
        bindings_free(&environment);
    }
    assert(probe.variable_returns == 3u);
    probe.deny_all = false;
    assert(petta_machine_next(&machine, &answer, &environment) == PETTA_MACHINE_STEP_ANSWER);
    assert(atom_eq(answer, effect) && probe.denied_calls == 0u);
    bindings_free(&environment);
    petta_machine_destroy(&machine);

    /* The same captured value becomes executable only through explicit eval.
     * Its effect must stop at CALL, before that transition spends any fuel. */
    Atom *forced = atom_expr2(arena, atom_symbol_id(arena, g_builtin_syms.eval), variable);
    probe.remaining = 1000u;
    assert(petta_machine_init(&machine, space, arena, forced, &seed, &host));
    assert(petta_machine_next(&machine, &answer, &environment) == PETTA_MACHINE_STEP_SUSPENDED);
    assert(probe.denied_calls == 1u && answer == NULL);
    bindings_free(&environment);
    size_t remaining = probe.remaining;
    PettaMachineStats before, after;
    assert(petta_machine_stats(&machine, &before));
    for (size_t i=0u; i<3u; ++i) {
        assert(petta_machine_next(&machine, &answer, &environment) == PETTA_MACHINE_STEP_SUSPENDED);
        assert(answer == NULL && probe.remaining == remaining);
        assert(petta_machine_stats(&machine, &after) && after.transitions == before.transitions);
        bindings_free(&environment);
    }
    assert(probe.denied_calls == 4u);
    petta_machine_destroy(&machine);

    /* HE's source-variable interpretation still owns its type obligation. */
    probe.remaining = 1000u;
    probe.deny_all = true;
    host.prepare_he_type = prepare_operand_he_type;
    assert(petta_machine_init(&machine, space, arena, variable, &seed, &host));
    assert(petta_machine_next(&machine, &answer, &environment) == PETTA_MACHINE_STEP_SUSPENDED);
    assert(probe.last_operation == PETTA_MACHINE_OPERATION_CALL &&
        probe.typed_calls == 0u && probe.remaining == 1000u);
    bindings_free(&environment);
    petta_machine_destroy(&machine);
    bindings_free(&seed);
    puts("PASS: source-variable return preserves effect-shaped data while explicit force retains its denied call before fuel");
}

static void test_owned_operation_permit(Space *space, Arena *persistent, Arena *answers) {
    add_equation(space, persistent, "(= (permit-operation-row) (Same 1 1))");
    add_equation(space, persistent, "(= (permit-operation-row) (Same 2 2))");
    Atom *query = parse_one(answers, "(permit-operation-row)");
    OwnedContinuationAuthority authority = {.revision=8u, .remaining=1000u,
        .operation_suspended=true};
    PettaMachineHost host = {.context=&authority,
        .admit_branch_capture=admit_effect_free_continuation,
        .permit_transition=permit_owned_continuation_transition,
        .permit_operation=permit_owned_operation};
    PettaMachine machine = {0};
    assert(petta_machine_init(&machine, space, answers, query, NULL, &host));
    Atom *answer; Bindings environment;
    for (size_t i=0u; i<3u; ++i) {
        assert(petta_machine_next(&machine, &answer, &environment) == PETTA_MACHINE_STEP_SUSPENDED);
        bindings_free(&environment);
        PettaMachineStats stats;
        assert(petta_machine_stats(&machine, &stats) && stats.transitions == 0u);
        assert(authority.remaining == 1000u && answer == NULL);
    }
    CettaOwnedContinuation image = {0};
    assert(capture_relational_continuation(&machine, &image) == CETTA_CONTINUATION_READY);
    void *payload = image.payload;
    authority.revision++;
    assert(restore_relational_continuation(&machine, &image) == CETTA_CONTINUATION_INVALIDATED);
    assert(image.payload == payload);
    authority.revision--;
    assert(restore_relational_continuation(&machine, &image) == CETTA_CONTINUATION_READY);
    authority.operation_suspended=false;
    assert(petta_machine_next(&machine, &answer, &environment) == PETTA_MACHINE_STEP_ANSWER);
    assert(atom_alpha_eq(answer, parse_one(answers, "(Same 1 1)")));
    bindings_free(&environment);
    size_t remaining=authority.remaining;
    authority.operation_suspended=true;
    assert(petta_machine_next(&machine, &answer, &environment) == PETTA_MACHINE_STEP_SUSPENDED);
    assert(authority.remaining == remaining);
    bindings_free(&environment);
    authority.operation_suspended=false;
    assert(petta_machine_next(&machine, &answer, &environment) == PETTA_MACHINE_STEP_ANSWER);
    assert(atom_alpha_eq(answer, parse_one(answers, "(Same 2 2)")));
    bindings_free(&environment);
    assert(petta_machine_next(&machine, &answer, &environment) == PETTA_MACHINE_STEP_EXHAUSTED);
    bindings_free(&environment);
    assert(authority.operation_checks > 4u);
    petta_machine_destroy(&machine);
    puts("PASS: denied operation retains goal and choice before fuel, with source authority on resume");
}

typedef struct {
    SymbolId head;
    size_t inspected;
    bool every_operation;
} OperationPauseProbe;

static bool pause_before_operation(void *raw, Space *space,
        PettaMachineOperation operation, const PettaMachineOperationView *view) {
    (void)space;
    OperationPauseProbe *probe=raw;
    probe->inspected++;
    if (probe->every_operation) return true;
    Atom *root=NULL;
    return operation==PETTA_MACHINE_OPERATION_CALL &&
        petta_machine_operation_view_root(view,&root)==CETTA_GSLT_TERM_VIEW_OK_V1 &&
        atom_head_symbol_id(root)==probe->head;
}

static void test_operation_pause_control(Space *space, Arena *persistent, Arena *answers) {
    add_equation(space,persistent,"(= (pause-operation-row) (Same 7))");
    add_equation(space,persistent,"(= (pause-operation-row) (Same 7))");
    OwnedContinuationAuthority authority={.revision=31u,.remaining=1000u,.domain=6u};
    OperationPauseProbe pause={.every_operation=true};
    PettaMachineOperationControl control={.authorize=permit_owned_operation,
        .authority_context=&authority,.stop_before=pause_before_operation,.stop_context=&pause};
    PettaMachineHost host={.context=&authority,
        .admit_branch_capture=admit_effect_free_continuation,
        .admit_branch_transfer=admit_owned_continuation_transfer,
        .permit_transition=permit_owned_continuation_transition,
        .permit_operation=petta_machine_operation_control_permit,
        .permit_operation_context=&control};
    Atom *query=parse_one(answers,"(pause-operation-row)");
    PettaMachine machine={0};
    assert(petta_machine_init(&machine,space,answers,query,NULL,&host));
    Atom *answer=NULL;Bindings environment;
    for(size_t i=0u;i<3u;i++) {
        assert(petta_machine_next(&machine,&answer,&environment)==PETTA_MACHINE_STEP_SUSPENDED);
        assert(control.breakpoint && !answer && authority.remaining==1000u);
        bindings_free(&environment);
    }
    CettaOwnedContinuation image={0};
    assert(capture_relational_continuation(&machine,&image)==CETTA_CONTINUATION_READY);
    void *payload=image.payload;
    /* Equal callback code cannot substitute a different external gate owner. */
    OwnedContinuationAuthority destination=authority;
    PettaMachineOperationControl different=control;
    different.authority_context=&destination;
    PettaMachineHost other=host;
    other.context=&destination;other.permit_operation_context=&different;
    PettaMachine target={0};
    assert(petta_machine_init(&target,space,answers,query,NULL,&other));
    assert(petta_machine_transfer_continuation(&target,&machine,&image)!=CETTA_CONTINUATION_READY);
    assert(image.payload==payload);
    petta_machine_destroy(&target);
    authority.revision++;
    assert(restore_relational_continuation(&machine,&image)==CETTA_CONTINUATION_INVALIDATED);
    assert(image.payload==payload);
    authority.revision--;
    assert(restore_relational_continuation(&machine,&image)==CETTA_CONTINUATION_READY);
    size_t inspected=pause.inspected;
    authority.operation_suspended=true;
    assert(petta_machine_next(&machine,&answer,&environment)==PETTA_MACHINE_STEP_SUSPENDED);
    assert(!control.breakpoint && pause.inspected==inspected && authority.remaining==1000u);
    bindings_free(&environment);
    authority.operation_suspended=false;
    control.stop_before=NULL;
    assert(petta_machine_next(&machine,&answer,&environment)==PETTA_MACHINE_STEP_ANSWER);
    assert(atom_eq(answer,parse_one(answers,"(Same 7)")));
    bindings_free(&environment);
    size_t remaining=authority.remaining;
    control.stop_before=pause_before_operation;
    assert(petta_machine_next(&machine,&answer,&environment)==PETTA_MACHINE_STEP_SUSPENDED);
    assert(control.breakpoint && authority.remaining==remaining);
    bindings_free(&environment);
    control.stop_before=NULL;
    assert(petta_machine_next(&machine,&answer,&environment)==PETTA_MACHINE_STEP_ANSWER);
    assert(atom_eq(answer,parse_one(answers,"(Same 7)")));
    bindings_free(&environment);
    assert(petta_machine_next(&machine,&answer,&environment)==PETTA_MACHINE_STEP_EXHAUSTED);
    bindings_free(&environment);
    petta_machine_destroy(&machine);

    /* The separate operation context leaves effect and budget callbacks using
     * their actual host. This linear client grants no multi-shot capture. */
    ResumeContractProbe execution={.head=symbol_intern_cstr(g_symbols,"pause-operation-effect"),
        .remaining=1000u};
    pause=(OperationPauseProbe){.head=execution.head};
    control.stop_before=pause_before_operation;
    host=(PettaMachineHost){.context=&execution,
        .permit_transition=resume_contract_permit,.classify=resume_contract_classify,
        .evaluate=resume_contract_effect,.permit_operation=petta_machine_operation_control_permit,
        .permit_operation_context=&control};
    query=parse_one(answers,
        "(chain (pause-operation-effect 7) $ignored (pause-operation-effect 11))");
    assert(petta_machine_init(&machine,space,answers,query,NULL,&host));
    assert(petta_machine_next(&machine,&answer,&environment)==PETTA_MACHINE_STEP_SUSPENDED);
    assert(control.breakpoint && execution.effect_count==0u);
    bindings_free(&environment);
    remaining=execution.remaining;
    assert(petta_machine_next(&machine,&answer,&environment)==PETTA_MACHINE_STEP_SUSPENDED);
    assert(control.breakpoint && execution.remaining==remaining && execution.effect_count==0u);
    bindings_free(&environment);
    control.stop_before=NULL;
    assert(petta_machine_next(&machine,&answer,&environment)==PETTA_MACHINE_STEP_ANSWER);
    assert(atom_eq(answer,atom_int(answers,11)) && execution.effect_count==2u &&
        execution.effects[0]==7 && execution.effects[1]==11);
    bindings_free(&environment);
    assert(petta_machine_next(&machine,&answer,&environment)==PETTA_MACHINE_STEP_EXHAUSTED);
    assert(execution.effect_count==2u);
    bindings_free(&environment);
    petta_machine_destroy(&machine);
    control.authorize=NULL;
    assert(!petta_machine_operation_control_permit(&control,space,
        PETTA_MACHINE_OPERATION_LOCAL,NULL) && !control.breakpoint);
    puts("PASS: native breakpoint retains operation before budget; current authorization, duplicate answers, restored images and one-shot host effects remain distinct");
}

static bool project_owned_transfer_environment(
        void *context, Arena *arena, Atom *value,
        const Bindings *environment, Bindings *projected) {
    (void)context;
    (void)arena;
    Atom *roots[] = {value};
    return bindings_project_reachable(environment, roots, 1u, projected);
}

static void test_owned_continuation_transfer(
        Space *space, Arena *persistent, Arena *answers) {
    add_equation(space, persistent, "(= (owned-transfer-choice) 1)");
    add_equation(space, persistent, "(= (owned-transfer-choice) 1)");
    add_equation(space, persistent, "(= (owned-transfer-choice) 2)");
    Atom *query = parse_one(answers,
        "(let $x (owned-transfer-choice) (TransferPair $x $x))");
    Atom *expected[] = {
        parse_one(answers, "(TransferPair 1 1)"),
        parse_one(answers, "(TransferPair 1 1)"),
        parse_one(answers, "(TransferPair 2 2)"),
    };
    PettaProgram *program = petta_program_new_with_host_intrinsics(NULL);
    assert(program && petta_program_synchronize_space(program, space));
    const PettaPlanNode *original =
        petta_program_plan_transient(program, query, NULL);
    assert(original);
    size_t transfers = 0u;
    for (size_t budget = 0u; budget < 32u; ++budget) {
        Arena source_plans;
        arena_init(&source_plans);
        const PettaPlanNode *plan = petta_plan_copy_semantics(&source_plans, original);
        assert(plan);
        OwnedContinuationAuthority from = {.revision=41u, .remaining=budget, .domain=3u};
        OwnedContinuationAuthority to = {.revision=41u, .remaining=1000u, .domain=3u};
        PettaMachineHost source_host = {
            .context=&from, .admit_branch_capture=admit_effect_free_continuation,
            .admit_branch_transfer=admit_owned_continuation_transfer,
            .permit_transition=permit_owned_continuation_transition,
            .project_environment=project_owned_transfer_environment,
        };
        PettaMachineHost target_host = source_host;
        target_host.context = &to;
        PettaMachine source = {0}, target = {0};
        assert(petta_machine_init_with_plan(
            &source, space, answers, query, plan, NULL, &source_host));
        assert(petta_machine_init(&target, space, answers, query, NULL, &target_host));
        Atom *answer = NULL;
        Bindings environment;
        PettaMachineStep step = petta_machine_next(&source, &answer, &environment);
        size_t seen = step == PETTA_MACHINE_STEP_ANSWER ? 1u : 0u;
        if (seen) assert(atom_alpha_eq(answer, expected[0]));
        bindings_free(&environment);
        assert(step == PETTA_MACHINE_STEP_SUSPENDED || step == PETTA_MACHINE_STEP_ANSWER);
        CettaOwnedContinuation image = {0};
        assert(capture_relational_continuation(&source, &image) == CETTA_CONTINUATION_READY);
        void *original_payload = image.payload;
        /* Equal capture tokens alone do not establish context equivalence. */
        to.domain++;
        assert(petta_machine_transfer_continuation(&target, &source, &image) ==
            CETTA_CONTINUATION_UNSUPPORTED);
        assert(image.payload == original_payload);
        to.domain--;
        to.revision++;
        assert(petta_machine_transfer_continuation(&target, &source, &image) ==
            CETTA_CONTINUATION_INVALIDATED);
        assert(image.payload == original_payload);
        to.revision--;
        assert(restore_relational_continuation(&target, &image) == CETTA_CONTINUATION_UNSUPPORTED);
        if (budget == 0u) {
            petta_machine_destroy(&target);
            target_host.empty_symbol_is_no_result = true;
            assert(petta_machine_init(&target, space, answers, query, NULL, &target_host));
            assert(petta_machine_transfer_continuation(&target, &source, &image) ==
                CETTA_CONTINUATION_UNSUPPORTED);
            assert(image.payload == original_payload);
            petta_machine_destroy(&target);
            target_host.empty_symbol_is_no_result = false;
            target_host.project_environment = NULL;
            assert(petta_machine_init(&target, space, answers, query, NULL, &target_host));
            assert(petta_machine_transfer_continuation(&target, &source, &image) ==
                CETTA_CONTINUATION_UNSUPPORTED);
            assert(image.payload == original_payload);
            petta_machine_destroy(&target);
            target_host.project_environment = source_host.project_environment;
            assert(petta_machine_init(&target, space, answers, query, NULL, &target_host));
        }
        assert(petta_machine_transfer_continuation(&target, &source, &image) ==
            CETTA_CONTINUATION_READY);
        assert(image.payload == NULL);
        petta_machine_destroy(&source);
        arena_free(&source_plans);
        while ((step = petta_machine_next(&target, &answer, &environment)) ==
                PETTA_MACHINE_STEP_ANSWER) {
            assert(seen < 3u && atom_alpha_eq(answer, expected[seen++]));
            bindings_free(&environment);
        }
        bindings_free(&environment);
        assert(step == PETTA_MACHINE_STEP_EXHAUSTED && seen == 3u);
        petta_machine_destroy(&target);
        transfers++;
    }
    assert(transfers == 32u);
    petta_program_free(program);
    puts("PASS: checked machine transfer retains duplicate answers and source plans after source destruction");
    puts("PASS: transfer refuses context, authority and dialect changes without consuming the image");
}

static void assert_owned_carrier_environment(
        const Bindings *environment, uint64_t cell_id,
        VarId visible, VarId branch_variable, VarId coefficient,
        StateCell *state, uint64_t occurrence) {
    assert(environment);
    Bindings inspected;
    assert(bindings_clone(&inspected, environment));
    PrimeNeedCellView cell = {0};
    Atom *branch_value = NULL;
    const CettaWeightLedger *weights = bindings_weight_view(&inspected);
    assert(prime_need_snapshot_lookup(bindings_need_view(&inspected), cell_id, &cell));
    assert(cell.origin == cell.cached &&
        bindings_lookup_value_id(&inspected, visible).skeleton == cell.origin);
    assert(prime_need_branch_state_value(bindings_branch_state_view(&inspected),
        state, &branch_value) &&
        bindings_lookup_value_id(&inspected, branch_variable).skeleton == branch_value);
    assert(weights->length == 1u && weights->last &&
        weights->last->occurrence == 711u && weights->last->dependency == 811u &&
        weights->last->value == bindings_lookup_value_id(&inspected, coefficient).skeleton &&
        cetta_weight_ledger_handler(weights, 711u) == 911u);
    assert(cell.origin != branch_value && cell.origin != weights->last->value &&
        branch_value != weights->last->value && atom_eq(cell.origin, branch_value) &&
        atom_eq(cell.origin, weights->last->value));
    assert(bindings_need_view(&inspected)->max_storage_key == 911u &&
        bindings_occurrence_token(&inspected) == occurrence);
    bindings_free(&inspected);
}

static void test_owned_continuation_carrier_transfer(
        Space *space, Arena *persistent, Arena *answers) {
    add_equation(space, persistent, "(= (carrier-transfer-choice) 1)");
    add_equation(space, persistent, "(= (carrier-transfer-choice) 1)");
    add_equation(space, persistent, "(= (carrier-transfer-choice) 2)");
    Atom *query = parse_one(answers,
        "(let $x (carrier-transfer-choice) (CarrierPair $x $x))");
    Atom *expected[] = {
        parse_one(answers, "(CarrierPair 1 1)"),
        parse_one(answers, "(CarrierPair 1 1)"),
        parse_one(answers, "(CarrierPair 2 2)"),
    };
    for (size_t budget = 0u; budget < 32u; ++budget) {
        Arena seed_owner;
        arena_init(&seed_owner);
        Atom *value = atom_expr2(&seed_owner, atom_symbol(&seed_owner, "Carrier"),
                                 atom_int(&seed_owner, 17));
        PrimeNeedSnapshot root = {0}, allocated, running, completed, elided;
        uint64_t cell_id = 0u, dead_cell = 0u;
        assert(prime_need_snapshot_begin(&root) &&
            prime_need_snapshot_allocate_persisted(&seed_owner, &root, value, 41u,
                &allocated, &cell_id) &&
            prime_need_snapshot_start_evaluation(&seed_owner, &allocated, cell_id,
                83u, &running) &&
            prime_need_snapshot_resolve_value(&seed_owner, &running, cell_id, 83u,
                value, &completed) &&
            prime_need_snapshot_allocate_persisted(&seed_owner, &completed, value,
                911u, &elided, &dead_cell));
        completed.max_storage_key = elided.max_storage_key;
        /* The external state identity outlives both machines; this control
         * retires the captured Atom owner, not that separately owned resource. */
        StateCell state = {0};
        PrimeNeedBranchState branch = {0}, written;
        assert(prime_need_branch_state_begin(&seed_owner, &branch) &&
            prime_need_branch_state_write(&seed_owner, &branch, &state, value,
                value, &written));
        Atom *branch_value = NULL;
        assert(prime_need_branch_state_value(&written, &state, &branch_value));
        CettaWeightLedger empty = {0}, factors, handled, selected;
        assert(cetta_weight_ledger_append(&seed_owner, &empty, 711u, 811u, value,
                &factors) &&
            cetta_weight_ledger_handle(&seed_owner, &factors, &empty, 911u,
                &handled, &selected));
        Bindings seed;
        bindings_init(&seed);
        VarId visible = fresh_var_id(), branch_variable = fresh_var_id();
        VarId coefficient = fresh_var_id();
        assert(bindings_add_id(&seed, visible, SYMBOL_ID_NONE, value) &&
            bindings_add_id(&seed, branch_variable, SYMBOL_ID_NONE, branch_value) &&
            bindings_add_id(&seed, coefficient, SYMBOL_ID_NONE, handled.last->value) &&
            bindings_refresh_occurrence_token(&seed));
        *bindings_need_mut(&seed) = completed;
        *bindings_branch_state_mut(&seed) = written;
        *bindings_weight_mut(&seed) = handled;
        uint64_t occurrence = bindings_occurrence_token(&seed);
        assert_owned_carrier_environment(&seed, cell_id, visible, branch_variable,
            coefficient, &state, occurrence);
        OwnedContinuationAuthority from = {.revision=61u, .remaining=budget, .domain=7u};
        OwnedContinuationAuthority to = {.revision=61u, .remaining=1000u, .domain=7u};
        PettaMachineHost host = {
            .context=&from, .admit_branch_capture=admit_effect_free_continuation,
            .admit_branch_transfer=admit_owned_continuation_transfer,
            .permit_transition=permit_owned_continuation_transition,
        };
        PettaMachineHost target_host = host;
        target_host.context = &to;
        PettaMachine source = {0}, target = {0};
        assert(petta_machine_init(&source, space, answers, query, &seed, &host) &&
            petta_machine_init(&target, space, answers, query, NULL, &target_host));
        Atom *answer = NULL;
        Bindings environment;
        PettaMachineStep step = petta_machine_next(&source, &answer, &environment);
        size_t seen = step == PETTA_MACHINE_STEP_ANSWER ? 1u : 0u;
        if (seen) assert(atom_alpha_eq(answer, expected[0]));
        bindings_free(&environment);
        assert(step == PETTA_MACHINE_STEP_SUSPENDED || step == PETTA_MACHINE_STEP_ANSWER);
        assert_owned_carrier_environment(petta_machine_pending_environment(&source),
            cell_id, visible, branch_variable, coefficient, &state, occurrence);
        CettaOwnedContinuation image = {0};
        assert(capture_relational_continuation(&source, &image) == CETTA_CONTINUATION_READY &&
            petta_machine_transfer_continuation(&target, &source, &image) == CETTA_CONTINUATION_READY);
        assert_owned_carrier_environment(petta_machine_pending_environment(&target),
            cell_id, visible, branch_variable, coefficient, &state, occurrence);
        petta_machine_destroy(&source);
        bindings_free(&seed);
        arena_free(&seed_owner);
        assert_owned_carrier_environment(petta_machine_pending_environment(&target),
            cell_id, visible, branch_variable, coefficient, &state, occurrence);
        while ((step = petta_machine_next(&target, &answer, &environment)) ==
                PETTA_MACHINE_STEP_ANSWER) {
            assert(seen < 3u && atom_alpha_eq(answer, expected[seen++]));
            bindings_free(&environment);
        }
        bindings_free(&environment);
        assert(step == PETTA_MACHINE_STEP_EXHAUSTED && seen == 3u);
        petta_machine_destroy(&target);
    }
    puts("PASS: owned provider transfer preserves actual carrier aliases and distinct equal roots at 32 cuts");
    puts("PASS: carrier transfer keeps claims, key reservations and duplicate answers after source retirement");
}

typedef struct {
    size_t references;
    size_t *destroyed;
    Space space;
} OwnedResourceProbe;

typedef struct {
    OwnedContinuationAuthority authority;
    OwnedResourceProbe *resource;
    const void *scope;
    bool admitted;
} ResourceCaptureProbe;

static void owned_resource_probe_retain(void *raw) {
    OwnedResourceProbe *resource = raw;
    assert(resource->references > 0u && resource->references < SIZE_MAX);
    resource->references++;
}

static void owned_resource_probe_release(void *raw) {
    OwnedResourceProbe *resource = raw;
    assert(resource->references > 0u);
    if (--resource->references) return;
    ++*resource->destroyed;
    space_free(&resource->space);
    free(resource);
}

static bool capture_probe_resource(void *raw, const Atom *atom,
                                   PettaMachineResourceLease *lease) {
    ResourceCaptureProbe *probe = raw;
    if (!probe->admitted || !atom || atom->kind != ATOM_GROUNDED ||
        atom->ground.gkind != GV_SPACE || atom->ground.ptr != &probe->resource->space)
        return false;
    *lease = (PettaMachineResourceLease){.scope=probe->scope,.owner=probe->resource,
        .retain=owned_resource_probe_retain,.release=owned_resource_probe_release};
    return true;
}

static void test_owned_resource_transfer(Space *space) {
    size_t destroyed = 0u;
    unsigned scope = 1u, other_scope = 2u;
    OwnedResourceProbe *resource = calloc(1u, sizeof(*resource));
    assert(resource);
    resource->references = 1u;
    resource->destroyed = &destroyed;
    space_init(&resource->space);
    Space *identity = &resource->space;
    Arena authored, answers;
    arena_init(&authored); arena_init(&answers);
    Atom *query = atom_expr2(&authored, atom_symbol(&authored,"HeldResource"),
        atom_space(&authored,identity));
    assert(query && !atom_graph_is_closed_for_arena(&authored,query));
    ResourceCaptureProbe from = {
        .authority={.revision=3u,.domain=7u},.resource=resource,.scope=&scope};
    ResourceCaptureProbe to = from;
    to.authority.remaining = 1000u;
    PettaMachineHost source_host = {.context=&from,
        .admit_branch_capture=admit_effect_free_continuation,
        .admit_branch_transfer=admit_owned_continuation_transfer,
        .permit_transition=permit_owned_continuation_transition,
        .resource_scope=&scope,.capture_resource=capture_probe_resource};
    PettaMachineHost target_host = source_host;
    target_host.context=&to;
    PettaMachine source={0}, target={0};
    assert(petta_machine_init(&source,space,&answers,query,NULL,&source_host));
    Atom *answer=NULL; Bindings environment;
    assert(petta_machine_next(&source,&answer,&environment)==PETTA_MACHINE_STEP_SUSPENDED);
    bindings_free(&environment);
    CettaOwnedContinuation image={0};
    assert(capture_relational_continuation(&source,&image)==CETTA_CONTINUATION_UNSUPPORTED);
    assert(image.payload==NULL && from.authority.remaining==0u && resource->references==1u);
    from.admitted=true;to.admitted=true;
    assert(capture_relational_continuation(&source,&image)==CETTA_CONTINUATION_READY);
    assert(resource->references>1u);
    void *original=image.payload;
    target_host.resource_scope=&other_scope;
    assert(petta_machine_init(&target,space,&answers,query,NULL,&target_host));
    assert(petta_machine_transfer_continuation(&target,&source,&image)==CETTA_CONTINUATION_UNSUPPORTED);
    assert(image.payload==original && destroyed==0u);
    petta_machine_destroy(&target);
    target_host.resource_scope=&scope;
    assert(petta_machine_init(&target,space,&answers,query,NULL,&target_host));
    to.authority.revision++;
    assert(petta_machine_transfer_continuation(&target,&source,&image)==CETTA_CONTINUATION_INVALIDATED);
    assert(image.payload==original && destroyed==0u);
    to.authority.revision--;
    assert(petta_machine_transfer_continuation(&target,&source,&image)==CETTA_CONTINUATION_READY);
    petta_machine_destroy(&source);
    arena_free(&authored);
    owned_resource_probe_release(resource);
    assert(destroyed==0u);
    assert(petta_machine_next(&target,&answer,&environment)==PETTA_MACHINE_STEP_ANSWER);
    assert(answer && answer->kind==ATOM_EXPR && answer->expr.len==2u &&
        answer->expr.elems[1]->kind==ATOM_GROUNDED &&
        answer->expr.elems[1]->ground.gkind==GV_SPACE &&
        answer->expr.elems[1]->ground.ptr==identity);
    bindings_free(&environment);
    assert(petta_machine_next(&target,&answer,&environment)==PETTA_MACHINE_STEP_EXHAUSTED);
    bindings_free(&environment);
    petta_machine_destroy(&target);
    assert(destroyed==0u);
    arena_free(&answers);
    assert(destroyed==1u);
    puts("PASS: captured resource identity outlives source and destination machines through an exported owner pin");
    puts("PASS: resource capture and transfer refuse missing leases, foreign scope and changed authority without consuming work");
}

static CettaContinuationStatus expand_relational_frontier(
    PettaMachine *machine, CettaContinuationBatch *frontier) {
    return cetta_continuation_expand(
        petta_machine_continuation_machine(machine), frontier);
}

static size_t collect_partition_answers(
    PettaMachine *machine, OwnedContinuationAuthority *authority,
    Arena *answers, Atom **out, size_t capacity) {
    authority->remaining = 10000u;
    size_t length = 0u;
    for (;;) {
        Atom *answer = NULL;
        Bindings environment;
        PettaMachineStep step = petta_machine_next(machine, &answer, &environment);
        if (step == PETTA_MACHINE_STEP_EXHAUSTED) {
            bindings_free(&environment);
            return length;
        }
        assert(step == PETTA_MACHINE_STEP_ANSWER && length < capacity);
        out[length++] = atom_deep_copy(answers,
            bindings_apply_if_vars(&environment, answers, answer));
        bindings_free(&environment);
    }
}

static void test_nested_frontier_partition(
    Space *space, Arena *persistent, Arena *answers) {
    const char *equations[] = {
        "(= (partition-outer) (partition-middle A))",
        "(= (partition-outer) (partition-middle B))",
        "(= (partition-middle $x) (partition-inner $x u))",
        "(= (partition-middle $x) (partition-inner $x v))",
        "(= (partition-inner $x $y) (triple $x $y 1))",
        "(= (partition-inner $x $y) (triple $x $y 1))",
        "(= (partition-inner $x $y) (triple $x $y 2))",
    };
    for (size_t i = 0u; i < sizeof(equations) / sizeof(*equations); i++)
        add_equation(space, persistent, equations[i]);
    Atom *query = parse_one(answers, "(partition-outer)");
    Atom *expected[12];
    size_t length = 0u;
    for (size_t x = 0u; x < 2u; x++) {
        for (size_t y = 0u; y < 2u; y++) {
            for (size_t z = 0u; z < 3u; z++) {
                char text[64];
                snprintf(text, sizeof(text), "(triple %s %s %u)",
                    x ? "B" : "A", y ? "v" : "u", z == 2u ? 2u : 1u);
                expected[length++] = parse_one(answers, text);
            }
        }
    }
    bool three_levels = false;
    size_t partitions = 0u;
    for (size_t prefix = 0u; prefix <= 7u; prefix++) {
        PettaMachine machine = {0};
        OwnedContinuationAuthority authority = {.revision = 71u};
        PettaMachineHost host = {
            .context = &authority,
            .admit_branch_capture = admit_effect_free_continuation,
            .permit_transition = permit_owned_continuation_transition,
        };
        CettaContinuationBatch frontier;
        cetta_continuation_batch_init(&frontier);
        bool found = false;
        for (size_t budget = 1u; budget < 64u; budget++) {
            authority.remaining = 10000u;
            assert(petta_machine_init(&machine, space, answers, query, NULL, &host));
            for (size_t i = 0u; i < prefix; i++) {
                Atom *answer = NULL;
                Bindings environment;
                assert(petta_machine_next(&machine, &answer, &environment) ==
                    PETTA_MACHINE_STEP_ANSWER);
                assert(atom_eq(bindings_apply_if_vars(&environment, answers, answer),
                    expected[i]));
                bindings_free(&environment);
            }
            authority.remaining = budget;
            Atom *answer = NULL;
            Bindings environment;
            PettaMachineStep step = petta_machine_next(&machine, &answer, &environment);
            bindings_free(&environment);
            bool admitted = step == PETTA_MACHINE_STEP_SUSPENDED &&
                expand_relational_frontier(&machine, &frontier) ==
                    CETTA_CONTINUATION_READY && frontier.length >= 3u;
            if (!admitted) {
                cetta_continuation_batch_destroy(&frontier);
                petta_machine_destroy(&machine);
                continue;
            }
            found = true;
            three_levels = three_levels || frontier.length == 4u;
            partitions++;
            Atom *source_answers[64];
            size_t source_length = collect_partition_answers(
                &machine, &authority, answers, source_answers, 64u);
            assert(source_length == length - prefix);
            for (size_t i = 0u; i < source_length; i++)
                assert(atom_eq(source_answers[i], expected[prefix + i]));

            Atom *partition_answers[64];
            size_t partition_length = 0u;
            for (size_t branch = 0u; branch < frontier.length; branch++) {
                assert(restore_relational_continuation(&machine, &frontier.items[branch]) ==
                    CETTA_CONTINUATION_READY);
                size_t added = collect_partition_answers(&machine, &authority, answers,
                    partition_answers + partition_length, 64u - partition_length);
                assert(added > 0u);
                partition_length += added;
            }
            assert(partition_length == source_length);
            for (size_t i = 0u; i < partition_length; i++)
                assert(atom_eq(partition_answers[i], expected[prefix + i]));
            cetta_continuation_batch_destroy(&frontier);
            petta_machine_destroy(&machine);
        }
        /* Some prefixes reach the next answer without another nested
         * choice. The first two retain nested alternatives. */
        if (prefix <= 1u)
            assert(found);
    }
    assert(three_levels && partitions >= 8u);
    puts("PASS: nested equation frontiers partition older alternatives once, preserving bindings, duplicates and delivered prefixes");
}

static void test_relational_frontier_expansion(
    Space *space, Arena *persistent, Arena *answers) {
    add_equation(
        space, persistent,
        "(= (frontier-split-answer) frontier-left)");
    add_equation(
        space, persistent,
        "(= (frontier-split-answer) frontier-right)");
    SymbolId left_id = symbol_intern_cstr(g_symbols, "frontier-left");
    SymbolId right_id = symbol_intern_cstr(g_symbols, "frontier-right");
    assert(left_id != SYMBOL_ID_NONE && right_id != SYMBOL_ID_NONE);

    Atom *query = parse_one(answers, "(frontier-split-answer)");
    assert(query);
    OwnedContinuationAuthority authority = {.revision = 11u};
    PettaMachine machine = {0};
    CettaContinuationBatch frontier;
    cetta_continuation_batch_init(&frontier);
    bool expanded = false;
    for (size_t budget = 1u; budget <= 64u && !expanded; budget++) {
        authority.remaining = budget;
        PettaMachineHost host = {
            .context = &authority,
            .admit_branch_capture = admit_effect_free_continuation,
            .permit_transition = permit_owned_continuation_transition,
        };
        assert(petta_machine_init(
            &machine, space, answers, query, NULL, &host));
        assert(strcmp(
            cetta_continuation_machine_representation_name(
                petta_machine_continuation_machine(&machine)),
            "shared-terms-owned-state") == 0);
        Atom *answer = NULL;
        Bindings environment;
        PettaMachineStep step = petta_machine_next(
            &machine, &answer, &environment);
        bindings_free(&environment);
        if (step == PETTA_MACHINE_STEP_SUSPENDED &&
            expand_relational_frontier(&machine, &frontier) ==
                CETTA_CONTINUATION_READY) {
            expanded = true;
            break;
        }
        cetta_continuation_batch_destroy(&frontier);
        petta_machine_destroy(&machine);
    }
    assert(expanded);
    assert(frontier.length == 2u);
    PettaMachineStats expansion_stats;
    assert(petta_machine_stats(&machine, &expansion_stats));
    assert(expansion_stats.owned_continuation_expansion_attempts == 1u);
    assert(expansion_stats.owned_continuation_expansions == 1u);
    assert(expansion_stats.owned_continuation_expansion_successors == 2u);

    authority.remaining = 128u;
    Atom *answer = NULL;
    Bindings environment;
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_ANSWER);
    assert(atom_is_symbol_id(answer, left_id));
    bindings_free(&environment);
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_ANSWER);
    assert(atom_is_symbol_id(answer, right_id));
    bindings_free(&environment);
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_EXHAUSTED);
    bindings_free(&environment);

    /* The controller store owns each physical payload once.  Selecting a
     * different discipline chooses an index; it does not convert or clone
     * the stored representation. */
    void *left_payload = frontier.items[0].payload;
    void *right_payload = frontier.items[1].payload;
    CettaSelectionAutomaton ratio;
    assert(cetta_selection_automaton_ratio(1u, &ratio));
    CettaControlPlan ordered_plan;
    assert(cetta_control_plan_derive(
        (CettaObservationDemand){
            .completion = CETTA_OBSERVATION_ORDERED_STREAM,
        },
        CETTA_CONTROL_BRANCH_GENERAL,
        CETTA_CONTROL_BATCH_SINGLETON_ONLY, &ordered_plan));
    CettaContinuationHub hub = {0};
    assert(cetta_continuation_hub_init(
        &hub, &ratio,
        CETTA_SELECTION_DUTY_RECURRENT_OLDEST,
        &ordered_plan));
    assert(cetta_continuation_hub_append_batch(&hub, &frontier));
    assert(cetta_continuation_hub_length(&hub) == 2u);
    const CettaOwnedContinuation *stored_left =
        cetta_continuation_hub_at(&hub, 0u);
    const CettaOwnedContinuation *stored_right =
        cetta_continuation_hub_at(&hub, 1u);
    assert(stored_left && stored_right);
    CettaContinuationStorage left_storage = {0};
    CettaContinuationStorage right_storage = {0};
    assert(cetta_owned_continuation_storage(
        stored_left, &left_storage));
    assert(cetta_owned_continuation_storage(
        stored_right, &right_storage));
    assert(left_storage.shared_identity != NULL &&
           left_storage.shared_identity == right_storage.shared_identity &&
           left_storage.shared_bytes == right_storage.shared_bytes &&
           left_storage.shared_bytes > 0u);
    assert(stored_left->occurrence_id != 0u &&
           stored_right->occurrence_id != 0u &&
           stored_left->occurrence_id != stored_right->occurrence_id);
    uint64_t left_occurrence = stored_left->occurrence_id;
    uint64_t right_occurrence = stored_right->occurrence_id;
    size_t before_shared = 0u;
    size_t before_exclusive = 0u;
    assert(cetta_continuation_hub_storage(
        &hub, &before_shared, &before_exclusive));
    size_t component_exclusive = 0u;
    for (CettaContinuationComponent component =
             CETTA_CONTINUATION_COMPONENT_AUTHORITY;
         component < CETTA_CONTINUATION_COMPONENT_COUNT;
         component++) {
        size_t shared = 0u;
        size_t exclusive = 0u;
        assert(cetta_continuation_hub_component_storage(
            &hub, component, &shared, &exclusive));
        assert(component_exclusive <= SIZE_MAX - exclusive);
        component_exclusive += exclusive;
        if (component == CETTA_CONTINUATION_COMPONENT_TERMS)
            assert(shared == before_shared);
        else
            assert(shared == 0u);
    }
    assert(component_exclusive == before_exclusive);
    CettaSelectionAutomaton lifo;
    assert(cetta_selection_automaton_lifo(&lifo));
    assert(!cetta_continuation_hub_switch_schedule(&hub, &lifo));
    CettaSelectionAutomaton fifo;
    assert(cetta_selection_automaton_fifo(&fifo));
    assert(cetta_continuation_hub_switch_schedule(&hub, &fifo));
    assert(cetta_continuation_hub_at(&hub, 0u)->payload == left_payload);
    assert(cetta_continuation_hub_at(&hub, 1u)->payload == right_payload);
    assert(cetta_continuation_hub_at(&hub, 0u)->occurrence_id ==
           left_occurrence);
    assert(cetta_continuation_hub_at(&hub, 1u)->occurrence_id ==
           right_occurrence);
    size_t after_shared = 0u;
    size_t after_exclusive = 0u;
    assert(cetta_continuation_hub_storage(
        &hub, &after_shared, &after_exclusive));
    assert(after_shared == before_shared &&
           after_exclusive == before_exclusive);
    assert(cetta_continuation_hub_switch_schedule(&hub, &ratio));
    CettaContinuationTrace left_trace;
    CettaContinuationTrace right_trace;
    cetta_continuation_trace_init(&left_trace);
    cetta_continuation_trace_init(&right_trace);
    assert(cetta_owned_continuation_trace(
               stored_left, &left_trace) ==
           CETTA_CONTINUATION_READY);
    assert(cetta_owned_continuation_trace(
               stored_right, &right_trace) ==
           CETTA_CONTINUATION_READY);
    assert(left_trace.length != 0u && right_trace.length != 0u);
    assert(left_trace.projection_identity ==
           right_trace.projection_identity);
    cetta_continuation_trace_destroy(&left_trace);
    cetta_continuation_trace_destroy(&right_trace);
    CettaOwnedContinuation selected_right;
    cetta_owned_continuation_init(&selected_right);
    CettaSelectionLane selected_lane = CETTA_SELECTION_LANE_OLDEST;
    size_t selected_index = SIZE_MAX;
    assert(cetta_continuation_hub_select(
        &hub, &selected_lane, &selected_index));
    assert(selected_lane == CETTA_SELECTION_LANE_NEWEST &&
           selected_index == 1u);
    assert(cetta_continuation_hub_take(
        &hub, selected_index, &selected_right));
    assert(selected_right.payload == right_payload);
    CettaOwnedContinuation selected_left;
    cetta_owned_continuation_init(&selected_left);
    assert(cetta_continuation_hub_select(
        &hub, &selected_lane, &selected_index));
    assert(selected_index == 0u);
    assert(cetta_continuation_hub_take(
        &hub, selected_index, &selected_left));
    assert(selected_left.payload == left_payload);
    assert(cetta_continuation_hub_length(&hub) == 0u);

    assert(restore_relational_continuation(
               &machine, &selected_left) ==
           CETTA_CONTINUATION_READY);
    authority.remaining = 128u;
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_ANSWER);
    assert(atom_is_symbol_id(answer, left_id));
    bindings_free(&environment);
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_EXHAUSTED);
    bindings_free(&environment);

    assert(restore_relational_continuation(
               &machine, &selected_right) ==
           CETTA_CONTINUATION_READY);
    authority.remaining = 128u;
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_ANSWER);
    assert(atom_is_symbol_id(answer, right_id));
    bindings_free(&environment);
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_EXHAUSTED);
    bindings_free(&environment);

    cetta_continuation_hub_destroy(&hub);
    cetta_continuation_batch_destroy(&frontier);
    petta_machine_destroy(&machine);
    puts("PASS: relational frontier expansion preserves source and independent successors");
}

static bool test_fifo_controller_run(
    PettaMachine *machine, OwnedContinuationAuthority *authority,
    Atom **answers, size_t answer_capacity, size_t stop_after,
    size_t round_limit, size_t *answer_count, bool *exhausted) {
    if (!machine || !machine->impl || !authority ||
        !answers || answer_capacity == 0u || !answer_count ||
        !exhausted) {
        return false;
    }
    *answer_count = 0u;
    *exhausted = false;
    CettaContinuationStore queue;
    cetta_continuation_store_init(&queue);
    bool live = true;
    bool ok = true;

    for (size_t round = 0u; round < round_limit; round++) {
        if (!live) {
            CettaOwnedContinuation next;
            cetta_owned_continuation_init(&next);
            if (!cetta_continuation_store_take(&queue, 0u, &next)) {
                *exhausted = true;
                break;
            }
            if (restore_relational_continuation(machine, &next) !=
                CETTA_CONTINUATION_READY) {
                cetta_owned_continuation_destroy(&next);
                ok = false;
                break;
            }
            live = true;
        }

        authority->remaining = 1u;
        Atom *answer = NULL;
        Bindings environment;
        PettaMachineStep step = petta_machine_next(
            machine, &answer, &environment);
        bindings_free(&environment);

        if (step == PETTA_MACHINE_STEP_ANSWER) {
            if (*answer_count >= answer_capacity) {
                ok = false;
                break;
            }
            answers[(*answer_count)++] = answer;
            CettaOwnedContinuation remainder;
            cetta_owned_continuation_init(&remainder);
            if (capture_relational_continuation(
                    machine, &remainder) !=
                    CETTA_CONTINUATION_READY ||
                !cetta_continuation_store_append(
                    &queue, &remainder)) {
                cetta_owned_continuation_destroy(&remainder);
                ok = false;
                break;
            }
            live = false;
            if (stop_after && *answer_count >= stop_after)
                break;
            continue;
        }
        if (step == PETTA_MACHINE_STEP_EXHAUSTED) {
            live = false;
            continue;
        }
        if (step != PETTA_MACHINE_STEP_SUSPENDED) {
            ok = false;
            break;
        }

        CettaContinuationBatch frontier;
        cetta_continuation_batch_init(&frontier);
        CettaContinuationStatus expansion =
            expand_relational_frontier(machine, &frontier);
        if (expansion == CETTA_CONTINUATION_READY) {
            if (!cetta_continuation_store_append_batch(
                    &queue, &frontier)) {
                cetta_continuation_batch_destroy(&frontier);
                ok = false;
                break;
            }
        } else if (expansion == CETTA_CONTINUATION_DEFERRED ||
                   expansion == CETTA_CONTINUATION_UNSUPPORTED) {
            CettaOwnedContinuation remainder;
            cetta_owned_continuation_init(&remainder);
            if (capture_relational_continuation(
                    machine, &remainder) !=
                    CETTA_CONTINUATION_READY ||
                !cetta_continuation_store_append(
                    &queue, &remainder)) {
                cetta_owned_continuation_destroy(&remainder);
                cetta_continuation_batch_destroy(&frontier);
                ok = false;
                break;
            }
            cetta_continuation_batch_destroy(&frontier);
        } else {
            cetta_continuation_batch_destroy(&frontier);
            ok = false;
            break;
        }
        live = false;
    }

    cetta_continuation_store_destroy(&queue);
    return ok && (stop_after == 0u ? *exhausted
                                   : *answer_count >= stop_after);
}

static void test_fifo_starvation_and_duplicate_canaries(
    Space *space, Arena *persistent, Arena *answers) {
    add_equation(
        space, persistent,
        "(= (fair-dig $n) (fair-dig (S $n)))");
    add_equation(
        space, persistent,
        "(= (fair-dig $n) (fair-found $n))");
    Atom *query = parse_one(answers, "(fair-dig Z)");
    assert(query);

    OwnedContinuationAuthority dfs_budget = {
        .revision = 21u,
        .remaining = 256u,
    };
    PettaMachineHost dfs_host = {
        .context = &dfs_budget,
        .permit_transition = permit_owned_continuation_transition,
    };
    PettaMachine machine;
    assert(petta_machine_init(
        &machine, space, answers, query, NULL, &dfs_host));
    Atom *answer = NULL;
    Bindings environment;
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_SUSPENDED);
    bindings_free(&environment);
    PettaMachineStats stats;
    assert(petta_machine_stats(&machine, &stats));
    assert(stats.answers == 0u);
    petta_machine_destroy(&machine);

    OwnedContinuationAuthority fifo = {.revision = 22u};
    PettaMachineHost fifo_host = {
        .context = &fifo,
        .admit_branch_capture = admit_effect_free_continuation,
        .permit_transition = permit_owned_continuation_transition,
    };
    assert(petta_machine_init(
        &machine, space, answers, query, NULL, &fifo_host));
    Atom *fifo_answers[3] = {0};
    size_t answer_count = 0u;
    bool exhausted = false;
    assert(test_fifo_controller_run(
        &machine, &fifo, fifo_answers, 3u, 3u, 4096u,
        &answer_count, &exhausted));
    assert(answer_count == 3u && !exhausted);
    assert(atom_alpha_eq(
        fifo_answers[0], parse_one(answers, "(fair-found Z)")));
    assert(atom_alpha_eq(
        fifo_answers[1],
        parse_one(answers, "(fair-found (S Z))")));
    assert(atom_alpha_eq(
        fifo_answers[2],
        parse_one(answers, "(fair-found (S (S Z)))")));
    petta_machine_destroy(&machine);

    add_equation(
        space, persistent,
        "(= (fifo-duplicate) fifo-same)");
    add_equation(
        space, persistent,
        "(= (fifo-duplicate) fifo-same)");
    Atom *duplicate_query = parse_one(answers, "(fifo-duplicate)");
    assert(duplicate_query);
    fifo.revision++;
    assert(petta_machine_init(
        &machine, space, answers, duplicate_query, NULL,
        &fifo_host));
    Atom *duplicate_answers[4] = {0};
    assert(test_fifo_controller_run(
        &machine, &fifo, duplicate_answers, 4u, 0u, 1024u,
        &answer_count, &exhausted));
    assert(exhausted && answer_count == 2u);
    assert(atom_alpha_eq(duplicate_answers[0], duplicate_answers[1]));
    petta_machine_destroy(&machine);

    puts("PASS: FIFO reaches DFS-starved answers and preserves duplicate occurrences");
}

static void test_owned_equation_continuation_roundtrip(
    Space *space, Arena *persistent, Arena *answers) {
    add_equation(
        space, persistent,
        "(= (owned-continuation-answer) owned-first)");
    add_equation(
        space, persistent,
        "(= (owned-continuation-answer) owned-second)");
    SymbolId first_id = symbol_intern_cstr(
        g_symbols, "owned-first");
    SymbolId second_id = symbol_intern_cstr(
        g_symbols, "owned-second");
    assert(first_id != SYMBOL_ID_NONE &&
           second_id != SYMBOL_ID_NONE);

    Atom *query = parse_one(
        answers, "(owned-continuation-answer)");
    assert(query);
    PettaMachine machine;
    Atom *answer = NULL;
    Bindings environment;
    CettaOwnedContinuation declined;
    cetta_owned_continuation_init(&declined);
    assert(petta_machine_init(
        &machine, space, answers, query, NULL, NULL));
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_ANSWER);
    assert(atom_is_symbol_id(answer, first_id));
    bindings_free(&environment);
    assert(capture_relational_continuation(
               &machine, &declined) ==
           CETTA_CONTINUATION_DEFERRED);
    cetta_owned_continuation_destroy(&declined);
    petta_machine_destroy(&machine);

    OwnedContinuationAuthority authority = {.revision = 1u};
    PettaMachineHost host = {
        .context = &authority,
        .admit_branch_capture = admit_effect_free_continuation,
    };
    CettaOwnedContinuation first_image;
    CettaOwnedContinuation second_image;
    cetta_owned_continuation_init(&first_image);
    cetta_owned_continuation_init(&second_image);
    assert(petta_machine_init(
        &machine, space, answers, query, NULL, &host));
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_ANSWER);
    assert(atom_is_symbol_id(answer, first_id));
    bindings_free(&environment);
    CettaContinuationStatus first_capture =
        capture_relational_continuation(
            &machine, &first_image);
    assert(first_capture == CETTA_CONTINUATION_READY);
    assert(capture_relational_continuation(
               &machine, &second_image) ==
           CETTA_CONTINUATION_READY);
    PettaMachine other_machine;
    assert(petta_machine_init(
        &other_machine, space, answers, query, NULL, &host));
    assert(restore_relational_continuation(
               &other_machine, &first_image) ==
           CETTA_CONTINUATION_UNSUPPORTED);
    petta_machine_destroy(&other_machine);
    CettaContinuationStorage storage = {0};
    assert(cetta_owned_continuation_storage(
        &first_image, &storage));
    assert(storage.shared_identity != NULL);
    assert(storage.shared_bytes > 0u && storage.exclusive_bytes > 0u);
    static const char *const component_representations[] = {
        [CETTA_CONTINUATION_COMPONENT_AUTHORITY] =
            "revision-authority",
        [CETTA_CONTINUATION_COMPONENT_TERMS] =
            "shared-term-pool",
        [CETTA_CONTINUATION_COMPONENT_BINDINGS] =
            "owned-abt-bindings",
        [CETTA_CONTINUATION_COMPONENT_CONTROL] =
            "owned-control-vectors",
        [CETTA_CONTINUATION_COMPONENT_OBLIGATIONS] =
            "owned-obligation-vectors",
        [CETTA_CONTINUATION_COMPONENT_READOUT] =
            "inline-readout-state",
    };
    size_t component_shared = 0u;
    size_t component_exclusive = 0u;
    for (CettaContinuationComponent component =
             CETTA_CONTINUATION_COMPONENT_AUTHORITY;
         component < CETTA_CONTINUATION_COMPONENT_COUNT;
         component++) {
        const char *representation =
            cetta_owned_continuation_component_representation(
                &first_image, component);
        assert(representation && strcmp(
            representation,
            component_representations[component]) == 0);
        CettaContinuationStorage component_storage = {0};
        assert(cetta_owned_continuation_component_storage(
            &first_image, component, &component_storage));
        assert(component_exclusive <=
               SIZE_MAX - component_storage.exclusive_bytes);
        component_exclusive += component_storage.exclusive_bytes;
        if (component == CETTA_CONTINUATION_COMPONENT_TERMS) {
            assert(component_storage.shared_identity ==
                   storage.shared_identity);
            assert(component_storage.shared_bytes ==
                   storage.shared_bytes);
            component_shared = component_storage.shared_bytes;
        } else {
            assert(component_storage.shared_identity == NULL);
            assert(component_storage.shared_bytes == 0u);
        }
    }
    assert(component_shared == storage.shared_bytes);
    assert(component_exclusive == storage.exclusive_bytes);
    assert(!cetta_owned_continuation_component_storage(
        &first_image,
        (CettaContinuationComponent)CETTA_CONTINUATION_COMPONENT_COUNT,
        &storage));

    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_ANSWER);
    assert(atom_is_symbol_id(answer, second_id));
    bindings_free(&environment);
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_EXHAUSTED);
    bindings_free(&environment);

    assert(restore_relational_continuation(
               &machine, &first_image) ==
           CETTA_CONTINUATION_READY);
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_ANSWER);
    assert(atom_is_symbol_id(answer, second_id));
    bindings_free(&environment);
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_EXHAUSTED);
    bindings_free(&environment);
    assert(restore_relational_continuation(
               &machine, &second_image) ==
           CETTA_CONTINUATION_READY);
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_ANSWER);
    assert(atom_is_symbol_id(answer, second_id));
    bindings_free(&environment);
    PettaMachineStats stats;
    assert(petta_machine_stats(&machine, &stats));
    assert(stats.owned_continuation_capture_attempts == 2u);
    assert(stats.owned_continuation_captures == 2u);
    assert(stats.owned_continuation_restores == 2u);
    assert(stats.owned_continuation_atom_bytes_captured > 0u);
    assert(stats.owned_continuation_vector_bytes_captured >=
           2u * storage.exclusive_bytes);
    cetta_owned_continuation_destroy(&first_image);
    cetta_owned_continuation_destroy(&second_image);
    petta_machine_destroy(&machine);

    CettaOwnedContinuation invalidated;
    cetta_owned_continuation_init(&invalidated);
    authority.revision = 2u;
    assert(petta_machine_init(
        &machine, space, answers, query, NULL, &host));
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_ANSWER);
    bindings_free(&environment);
    assert(capture_relational_continuation(
               &machine, &invalidated) ==
           CETTA_CONTINUATION_READY);
    authority.revision++;
    assert(restore_relational_continuation(
               &machine, &invalidated) ==
           CETTA_CONTINUATION_INVALIDATED);
    assert(petta_machine_stats(&machine, &stats));
    assert(stats.owned_continuation_restore_invalidated == 1u);
    cetta_owned_continuation_destroy(&invalidated);
    petta_machine_destroy(&machine);

    CettaOwnedContinuation superpose_image;
    cetta_owned_continuation_init(&superpose_image);
    Atom *superpose = parse_one(
        answers, "(superpose (owned-left owned-right))");
    assert(superpose);
    assert(petta_machine_init(
        &machine, space, answers, superpose, NULL, &host));
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_ANSWER);
    assert(atom_is_symbol(answer, "owned-left"));
    bindings_free(&environment);
    assert(capture_relational_continuation(
               &machine, &superpose_image) ==
           CETTA_CONTINUATION_READY);
    for (unsigned replay = 0u; replay < 2u; ++replay) {
        assert(petta_machine_next(&machine, &answer, &environment) ==
               PETTA_MACHINE_STEP_ANSWER);
        assert(atom_is_symbol(answer, "owned-right"));
        bindings_free(&environment);
        assert(petta_machine_next(&machine, &answer, &environment) ==
               PETTA_MACHINE_STEP_EXHAUSTED);
        bindings_free(&environment);
        if (replay == 0u)
            assert(restore_relational_continuation(
                       &machine, &superpose_image) == CETTA_CONTINUATION_READY);
    }
    cetta_owned_continuation_destroy(&superpose_image);
    petta_machine_destroy(&machine);

    bool once_captured = false;
    Atom *once_query = parse_one(
        answers, "(once (owned-continuation-answer))");
    assert(once_query);
    for (size_t budget = 1u; budget <= 64u && !once_captured;
         budget++) {
        CettaOwnedContinuation once_image;
        cetta_owned_continuation_init(&once_image);
        authority.remaining = budget;
        PettaMachineHost once_host = {
            .context = &authority,
            .admit_branch_capture =
                admit_effect_free_continuation,
            .permit_transition =
                permit_owned_continuation_transition,
        };
        assert(petta_machine_init(
            &machine, space, answers, once_query, NULL,
            &once_host));
        PettaMachineStep step = petta_machine_next(
            &machine, &answer, &environment);
        bindings_free(&environment);
        if (step == PETTA_MACHINE_STEP_SUSPENDED &&
            capture_relational_continuation(
                &machine, &once_image) ==
                CETTA_CONTINUATION_READY) {
            authority.remaining = 128u;
            assert(petta_machine_next(
                       &machine, &answer, &environment) ==
                   PETTA_MACHINE_STEP_ANSWER);
            assert(atom_is_symbol_id(answer, first_id));
            bindings_free(&environment);
            assert(petta_machine_next(
                       &machine, &answer, &environment) ==
                   PETTA_MACHINE_STEP_EXHAUSTED);
            bindings_free(&environment);
            assert(restore_relational_continuation(
                       &machine, &once_image) ==
                   CETTA_CONTINUATION_READY);
            authority.remaining = 128u;
            assert(petta_machine_next(
                       &machine, &answer, &environment) ==
                   PETTA_MACHINE_STEP_ANSWER);
            assert(atom_is_symbol_id(answer, first_id));
            bindings_free(&environment);
            assert(petta_machine_next(
                       &machine, &answer, &environment) ==
                   PETTA_MACHINE_STEP_EXHAUSTED);
            bindings_free(&environment);
            once_captured = true;
        }
        cetta_owned_continuation_destroy(&once_image);
        petta_machine_destroy(&machine);
    }
    assert(once_captured);

    CettaControlPlan first_plan;
    CettaControlPlan ordered_plan;
    assert(cetta_control_plan_derive(
        (CettaObservationDemand){
            .completion = CETTA_OBSERVATION_FIRST,
        },
        CETTA_CONTROL_BRANCH_GENERAL,
        CETTA_CONTROL_BATCH_SINGLETON_ONLY,
        &first_plan));
    assert(cetta_control_plan_derive(
        (CettaObservationDemand){
            .completion = CETTA_OBSERVATION_ORDERED_STREAM,
        },
        CETTA_CONTROL_BRANCH_GENERAL,
        CETTA_CONTROL_BATCH_SINGLETON_ONLY,
        &ordered_plan));
    size_t once_expansion_budget = 0u;
    for (size_t budget = 1u;
         budget <= 64u && once_expansion_budget == 0u; budget++) {
        authority.remaining = budget;
        PettaMachineHost first_host = {
            .context = &authority,
            .control_plan = &first_plan,
            .admit_branch_capture = admit_effect_free_continuation,
            .permit_transition = permit_owned_continuation_transition,
        };
        assert(petta_machine_init(
            &machine, space, answers, once_query, NULL, &first_host));
        PettaMachineStep step = petta_machine_next(
            &machine, &answer, &environment);
        bindings_free(&environment);
        CettaContinuationBatch first_frontier;
        cetta_continuation_batch_init(&first_frontier);
        if (step == PETTA_MACHINE_STEP_SUSPENDED &&
            expand_relational_frontier(&machine, &first_frontier) ==
                CETTA_CONTINUATION_READY) {
            assert(first_frontier.length == 2u);
            once_expansion_budget = budget;
        }
        cetta_continuation_batch_destroy(&first_frontier);
        petta_machine_destroy(&machine);
    }
    assert(once_expansion_budget != 0u);

    authority.remaining = once_expansion_budget;
    PettaMachineHost ordered_host = {
        .context = &authority,
        .control_plan = &ordered_plan,
        .admit_branch_capture = admit_effect_free_continuation,
        .permit_transition = permit_owned_continuation_transition,
    };
    assert(petta_machine_init(
        &machine, space, answers, once_query, NULL, &ordered_host));
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_SUSPENDED);
    bindings_free(&environment);
    CettaContinuationBatch ordered_frontier;
    cetta_continuation_batch_init(&ordered_frontier);
    assert(expand_relational_frontier(&machine, &ordered_frontier) ==
           CETTA_CONTINUATION_UNSUPPORTED);
    assert(ordered_frontier.length == 0u);
    cetta_continuation_batch_destroy(&ordered_frontier);
    petta_machine_destroy(&machine);

    CettaOwnedContinuation stale_space;
    cetta_owned_continuation_init(&stale_space);
    authority.revision = 4u;
    assert(petta_machine_init(
        &machine, space, answers, query, NULL, &host));
    assert(petta_machine_next(
               &machine, &answer, &environment) ==
           PETTA_MACHINE_STEP_ANSWER);
    bindings_free(&environment);
    assert(capture_relational_continuation(
               &machine, &stale_space) ==
           CETTA_CONTINUATION_READY);
    Atom *mutation = parse_one(
        persistent,
        "(= (owned-continuation-unrelated)"
        "   owned-continuation-space-mutation)");
    assert(mutation);
    space_add(space, mutation);
    assert(restore_relational_continuation(
               &machine, &stale_space) ==
           CETTA_CONTINUATION_INVALIDATED);
    cetta_owned_continuation_destroy(&stale_space);
    petta_machine_destroy(&machine);

    puts("PASS: owned ordinary-equation continuations are multi-shot and authority-pinned");
}

static void test_selection_automaton_lane_recurrence(void) {
    CettaSelectionAutomaton automaton;
    /* FIFO: one OLDEST state; the lane-recurrence check accepts it. */
    assert(cetta_selection_automaton_fifo(&automaton));
    assert(cetta_selection_automaton_has_recurrent_oldest(&automaton));
    /* Bare LIFO is representable data but fails the check: its single
     * cycle never visits an OLDEST state. */
    assert(cetta_selection_automaton_lifo(&automaton));
    assert(!cetta_selection_automaton_has_recurrent_oldest(&automaton));
    /* ratio:2 cycles NEWEST,NEWEST,OLDEST and passes the check. */
    assert(cetta_selection_automaton_ratio(2u, &automaton));
    assert(cetta_selection_automaton_has_recurrent_oldest(&automaton));
    size_t index = 99u;
    assert(cetta_selection_automaton_select(&automaton, 5u, &index));
    assert(index == 4u);
    assert(cetta_selection_automaton_select(&automaton, 5u, &index));
    assert(index == 4u);
    assert(cetta_selection_automaton_select(&automaton, 5u, &index));
    assert(index == 0u);
    assert(cetta_selection_automaton_select(&automaton, 5u, &index));
    assert(index == 4u);
    /* A singleton frontier is controller-invariant: every lane selects
     * the sole live occurrence. */
    uint32_t phase_before_singleton = automaton.state;
    assert(cetta_selection_automaton_select(&automaton, 1u, &index));
    assert(index == 0u);
    assert(automaton.state == phase_before_singleton);
    /* An empty frontier refuses and leaves INDEX unchanged. */
    index = 7u;
    assert(!cetta_selection_automaton_select(&automaton, 0u, &index));
    assert(index == 7u);
    assert(cetta_selection_automaton_parse("fifo", &automaton));
    assert(automaton.state_count == 1u);
    assert(cetta_selection_automaton_parse("ratio:3", &automaton));
    assert(automaton.state_count == 4u);
    assert(!cetta_selection_automaton_parse("ratio:", &automaton));
    assert(!cetta_selection_automaton_parse(
        "ratio:banana", &automaton));
    assert(!cetta_selection_automaton_parse("ratio:+3", &automaton));
    assert(!cetta_selection_automaton_parse("ratio: 3", &automaton));
    assert(!cetta_selection_automaton_parse("ratio:64", &automaton));
    assert(!cetta_selection_automaton_parse("dfs", &automaton));
    CettaSearchControllerPolicy policy = CETTA_SEARCH_CONTROLLER_FIFO;
    assert(cetta_search_controller_policy_parse("ratio:5", &policy));
    assert(policy == CETTA_SEARCH_CONTROLLER_RATIO);
    assert(cetta_search_controller_policy_parse("ratio", &policy));
    assert(policy == CETTA_SEARCH_CONTROLLER_RATIO);
    policy = CETTA_SEARCH_CONTROLLER_FIFO;
    assert(!cetta_search_controller_policy_parse(
        "ratio:banana", &policy));
    assert(policy == CETTA_SEARCH_CONTROLLER_FIFO);
    puts("PASS: selection disciplines have exact parsing and checked"
         " recurrent-oldest data");
}

static void test_whistle_embedding_and_ambient_monitor(Arena *arena) {
    Atom *base = parse_one(arena, "(loop $x)");
    Atom *deeper = parse_one(arena, "(loop (loop $x))");
    Atom *unrelated = parse_one(arena, "(found $x)");
    assert(base && deeper && unrelated);
    /* Homeomorphic embedding: the recursive-first shape embeds into its
     * own unfolding; the unfolding does not embed back; an unrelated head
     * is untouched. */
    assert(cetta_atom_homeomorphically_embedded(base, deeper));
    assert(!cetta_atom_homeomorphically_embedded(deeper, base));
    assert(!cetta_atom_homeomorphically_embedded(unrelated, deeper));
    CettaWhistle whistle;
    assert(cetta_whistle_init(&whistle));
    assert(!cetta_whistle_observe(&whistle, base, 1u, 0u));
    /* Structural similarity on a sibling is not an ancestor whistle. */
    assert(!cetta_whistle_observe(&whistle, deeper, 2u, 0u));
    assert(!cetta_whistle_demoted(&whistle, 2u));
    assert(cetta_whistle_observe(&whistle, deeper, 3u, 1u));
    assert(cetta_whistle_demoted(&whistle, 3u));
    assert(!cetta_whistle_demoted(&whistle, 1u));
    assert(cetta_whistle_count(&whistle) == 1u);
    cetta_whistle_destroy(&whistle);
    /* Retention is physically bounded: evicting old observations also frees
     * their independent arenas instead of growing one monotone arena. */
    assert(cetta_whistle_init(&whistle));
    for (uint64_t occurrence = 1u;
         occurrence <= CETTA_WHISTLE_ANCESTOR_CAPACITY + 9u;
         occurrence++) {
        assert(!cetta_whistle_observe(
            &whistle, base, occurrence, 0u));
    }
    assert(whistle.term_length == CETTA_WHISTLE_ANCESTOR_CAPACITY);
    size_t retained_arenas = 0u;
    for (size_t i = 0u; i < CETTA_WHISTLE_ANCESTOR_CAPACITY; i++) {
        if (whistle.term_arenas[i])
            retained_arenas++;
    }
    assert(retained_arenas == CETTA_WHISTLE_ANCESTOR_CAPACITY);
    cetta_whistle_destroy(&whistle);
    /* The ambient monitor computes the same advice on an OS thread; stop
     * drains the ring before joining, so the verdicts are deterministic
     * once the submitter has quiesced. */
    assert(cetta_whistle_init(&whistle));
    CettaWhistleMonitor monitor;
    assert(cetta_whistle_monitor_start(&monitor, &whistle));
    Arena transient;
    arena_init(&transient);
    Atom *transient_base = atom_deep_copy(&transient, base);
    Atom *transient_deeper = atom_deep_copy(&transient, deeper);
    Atom *transient_unrelated = atom_deep_copy(&transient, unrelated);
    assert(cetta_whistle_monitor_submit(
        &monitor, transient_base, 10u, 0u));
    assert(cetta_whistle_monitor_submit(
        &monitor, transient_deeper, 11u, 10u));
    assert(cetta_whistle_monitor_submit(
        &monitor, transient_unrelated, 12u, 10u));
    /* Accepted submissions own snapshots; the producer arena may die before
     * the worker drains them. */
    arena_free(&transient);
    cetta_whistle_monitor_stop(&monitor);
    assert(cetta_whistle_count(&whistle) == 1u);
    assert(cetta_whistle_demoted(&whistle, 11u));
    assert(!cetta_whistle_demoted(&whistle, 12u));
    cetta_whistle_destroy(&whistle);
    puts("PASS: ancestor-embedding whistle advises inline and from an"
         " ambient thread");
}

static void test_act_profile_memory(void) {
    char directory[] = "runtime/act-profile-test-XXXXXX";
    assert(mkdtemp(directory));
    CettaActKey key = {
        .language_id = 2u,
        .profile_id = 7u,
        .space_revision = 11u,
        .program_hash = 0xC0FFEEu,
    };
    CettaActRecord record = {
        .key = key,
        .policy = "ratio:4",
        .outcome = CETTA_ACT_OUTCOME_COMPLETE,
        .transitions = 100u,
        .answers = 3u,
        .expansions = 7u,
        .max_frontier = 5u,
        .whistles = 0u,
    };
    assert(cetta_act_profile_store(directory, &record));
    CettaActRecord loaded;
    assert(cetta_act_profile_lookup(directory, &key, &loaded));
    assert(loaded.answers == 3u);
    assert(strcmp(loaded.policy, "ratio:4") == 0);
    CettaActKey other_key = key;
    other_key.space_revision++;
    assert(!cetta_act_profile_lookup(directory, &other_key, &loaded));
    CettaSearchControllerPolicy policy;
    CettaSelectionAutomaton automaton;
    /* Reuse what worked: the recorded ratio discipline comes back. */
    assert(cetta_act_profile_choose(
        directory, &key, &policy, &automaton));
    assert(policy == CETTA_SEARCH_CONTROLLER_RATIO);
    assert(automaton.state_count == 5u);
    assert(cetta_selection_automaton_has_recurrent_oldest(&automaton));
    /* Finite zero-answer closure is absence, not starvation. */
    record.answers = 0u;
    record.outcome = CETTA_ACT_OUTCOME_COMPLETE;
    assert(cetta_act_profile_store(directory, &record));
    assert(!cetta_act_profile_choose(
        directory, &key, &policy, &automaton));
    /* Only explicit incompleteness escalates to recurrent-oldest control. */
    record.outcome = CETTA_ACT_OUTCOME_INCOMPLETE;
    assert(cetta_act_profile_store(directory, &record));
    assert(cetta_act_profile_choose(
        directory, &key, &policy, &automaton));
    assert(policy == CETTA_SEARCH_CONTROLLER_FIFO);
    assert(automaton.state_count == 1u);
    record.outcome = CETTA_ACT_OUTCOME_REFUSED;
    assert(cetta_act_profile_store(directory, &record));
    assert(!cetta_act_profile_choose(
        directory, &key, &policy, &automaton));
    /* No exact key means no advice, never a fabricated policy. */
    assert(!cetta_act_profile_choose(
        directory, &other_key, &policy, &automaton));
    CettaActRecord unterminated = record;
    memset(unterminated.policy, 'x', sizeof(unterminated.policy));
    assert(!cetta_act_profile_store(directory, &unterminated));
    char path[4200];
    snprintf(
        path, sizeof(path), "%s/%u-%u-%" PRIu64 "-%08x.act",
        directory, key.language_id, key.profile_id,
        key.space_revision, key.program_hash);
    remove(path);
    rmdir(directory);
    puts("PASS: act profile is revision-scoped and distinguishes closure,"
         " incompleteness, and refusal");
}

typedef struct {
    const uint8_t *bytes;
    size_t length;
    uint64_t projection_identity;
} CompressionTracePayload;

static CettaContinuationStatus compression_trace_capture(
        void *machine, void **payload) {
    (void)machine;
    (void)payload;
    return CETTA_CONTINUATION_UNSUPPORTED;
}

static CettaContinuationStatus compression_trace_restore(
        void *machine, void **payload) {
    (void)machine;
    (void)payload;
    return CETTA_CONTINUATION_UNSUPPORTED;
}

static void compression_trace_destroy(void *payload) {
    (void)payload;
}

static bool compression_trace_storage(
        const void *payload, CettaContinuationStorage *storage) {
    if (!payload || !storage)
        return false;
    *storage = (CettaContinuationStorage){
        .shared_identity = payload,
        .shared_bytes = 1u,
    };
    return true;
}

static CettaContinuationStatus compression_trace_project(
        const void *opaque, CettaContinuationTrace *trace) {
    const CompressionTracePayload *payload = opaque;
    if (!payload || !trace || trace->bytes || payload->length == 0u ||
        payload->projection_identity == 0u)
        return CETTA_CONTINUATION_UNSUPPORTED;
    uint8_t *bytes = malloc(payload->length);
    if (!bytes)
        return CETTA_CONTINUATION_CAPACITY;
    memcpy(bytes, payload->bytes, payload->length);
    *trace = (CettaContinuationTrace){
        .bytes = bytes,
        .length = payload->length,
        .projection_identity = payload->projection_identity,
    };
    return CETTA_CONTINUATION_READY;
}

static const CettaContinuationProvider kCompressionTraceProvider = {
    .representation_name = "compression-test-trace",
    .ownership = {
        .capture = compression_trace_capture,
        .restore = compression_trace_restore,
        .destroy = compression_trace_destroy,
        .storage = compression_trace_storage,
    },
    .projection = {
        .trace = compression_trace_project,
    },
};

static void test_act_incremental_compression(void) {
    char directory[] = "runtime/act-compression-test-XXXXXX";
    assert(mkdtemp(directory));
    CettaActKey key = {
        .language_id = 3u,
        .profile_id = 9u,
        .space_revision = 17u,
        .program_hash = UINT32_C(0x1234abcd),
    };
    CettaActCompressionModel model;
    assert(cetta_act_compression_model_init(&model, &key));
    uint8_t familiar[512];
    uint8_t noise[512];
    for (size_t i = 0u; i < sizeof(familiar); i++) {
        familiar[i] = (uint8_t)("successful-branch-shape"[
            i % (sizeof("successful-branch-shape") - 1u)]);
        uint32_t mixed = (uint32_t)i * UINT32_C(2654435761) +
            UINT32_C(0x9e3779b9);
        noise[i] = (uint8_t)(mixed ^ (mixed >> 11u));
    }
    CettaContinuationTrace successful = {
        .bytes = familiar,
        .length = sizeof(familiar),
        .projection_identity = UINT64_C(0xabcddcba12344321),
    };
    assert(cetta_act_compression_model_observe_success(
        &model, &successful));
    assert(model.revision == 1u && model.observations == 1u &&
           model.dictionary_length == sizeof(familiar));
    CettaActCompressionMeasurement familiar_measurement;
    CettaActCompressionMeasurement noise_measurement;
    CettaContinuationTrace unfamiliar = {
        .bytes = noise,
        .length = sizeof(noise),
        .projection_identity = successful.projection_identity,
    };
    assert(cetta_act_compression_measure(
        &model, &successful, &familiar_measurement));
    assert(cetta_act_compression_measure(
        &model, &unfamiliar, &noise_measurement));
    assert(familiar_measurement.saved_bits >
           noise_measurement.saved_bits);
    assert(familiar_measurement.ordinary_bits ==
           familiar_measurement.residual_bits +
               familiar_measurement.saved_bits);

    CettaContinuationTrace wrong_projection = successful;
    wrong_projection.projection_identity++;
    assert(!cetta_act_compression_measure(
        &model, &wrong_projection, &familiar_measurement));
    assert(!cetta_act_compression_model_observe_success(
        &model, &wrong_projection));

    CettaActCompressionModel lineage_model;
    assert(cetta_act_compression_model_init(&lineage_model, &key));
    CettaActCompressionLineage lineage;
    cetta_act_compression_lineage_init(&lineage);
    CompressionTracePayload lineage_payloads[3] = {
        {familiar, sizeof(familiar), successful.projection_identity},
        {familiar, sizeof(familiar), successful.projection_identity},
        {noise, sizeof(noise), successful.projection_identity},
    };
    CettaContinuationTrace lineage_traces[3] = {{0}};
    for (size_t i = 0u; i < 3u; i++) {
        assert(compression_trace_project(
                   &lineage_payloads[i], &lineage_traces[i]) ==
               CETTA_CONTINUATION_READY);
    }
    assert(cetta_act_compression_lineage_record(
        &lineage, 41u, 0u, &lineage_traces[0]));
    assert(cetta_act_compression_lineage_record(
        &lineage, 42u, 41u, &lineage_traces[1]));
    assert(cetta_act_compression_lineage_record(
        &lineage, 43u, 41u, &lineage_traces[2]));
    assert(!lineage_traces[0].bytes && !lineage_traces[1].bytes &&
           !lineage_traces[2].bytes);
    assert(cetta_act_compression_lineage_resident_bytes(&lineage) ==
           sizeof(lineage) + 3u * sizeof(familiar));
    size_t lineage_updates = 0u;
    assert(cetta_act_compression_lineage_credit_answer(
        &lineage, 42u, &lineage_model, &lineage_updates));
    assert(lineage_updates == 2u &&
           lineage_model.observations == 2u &&
           lineage_model.revision == 2u);
    assert(!cetta_act_compression_lineage_credit_answer(
        &lineage, 99u, &lineage_model, &lineage_updates));
    assert(lineage_updates == 0u);
    CettaContinuationTrace invalid_parent = {0};
    assert(compression_trace_project(
               &lineage_payloads[0], &invalid_parent) ==
           CETTA_CONTINUATION_READY);
    assert(!cetta_act_compression_lineage_record(
        &lineage, 44u, 44u, &invalid_parent));
    assert(invalid_parent.bytes);
    cetta_continuation_trace_destroy(&invalid_parent);
    CettaContinuationTrace missing_parent = {0};
    assert(compression_trace_project(
               &lineage_payloads[0], &missing_parent) ==
           CETTA_CONTINUATION_READY);
    assert(cetta_act_compression_lineage_record(
        &lineage, 44u, 40u, &missing_parent));
    assert(!missing_parent.bytes);
    assert(!cetta_act_compression_lineage_credit_answer(
        &lineage, 44u, &lineage_model, &lineage_updates));
    assert(lineage_updates == 0u &&
           lineage_model.observations == 2u &&
           lineage_model.revision == 2u);
    cetta_act_compression_lineage_destroy(&lineage);

    assert(cetta_act_compression_model_store(directory, &model));
    CettaActCompressionModel loaded;
    assert(cetta_act_compression_model_lookup(
        directory, &key, &loaded));
    assert(loaded.digest == model.digest &&
           loaded.revision == model.revision &&
           loaded.dictionary_length == model.dictionary_length &&
           memcmp(loaded.dictionary, model.dictionary,
                  model.dictionary_length) == 0);
    CettaActCompressionModel tampered = loaded;
    tampered.observations++;
    assert(!cetta_act_compression_measure(
        &tampered, &successful, &familiar_measurement));
    assert(!cetta_act_compression_model_observe_success(
        &tampered, &successful));
    assert(!cetta_act_compression_model_store(directory, &tampered));
    CettaActKey stale_key = key;
    stale_key.space_revision++;
    assert(!cetta_act_compression_model_lookup(
        directory, &stale_key, &loaded));

    CompressionTracePayload payloads[3] = {
        {noise, sizeof(noise), successful.projection_identity},
        {familiar, sizeof(familiar), successful.projection_identity},
        {familiar, sizeof(familiar), successful.projection_identity},
    };
    CettaOwnedContinuation handles[3] = {
        {.payload = &payloads[0], .provider = &kCompressionTraceProvider,
         .occurrence_id = 31u},
        {.payload = &payloads[1], .provider = &kCompressionTraceProvider,
         .occurrence_id = 32u},
        {.payload = &payloads[2], .provider = &kCompressionTraceProvider,
         .occurrence_id = 33u},
    };
    CettaControllerCandidateView candidates[3] = {
        {.occurrence_id = 31u, .age = 0u, .continuation = &handles[0]},
        {.occurrence_id = 32u, .age = 1u, .continuation = &handles[1]},
        {.occurrence_id = 33u, .age = 2u, .continuation = &handles[2]},
    };
    CettaActCompressionRankContext rank_context;
    CettaControllerBatchRanker ranker;
    cetta_act_compression_ranker_init(
        &model, &rank_context, &ranker);
    size_t permutation[3] = {SIZE_MAX, SIZE_MAX, SIZE_MAX};
    CettaControllerRankingReceipt receipt;
    assert(cetta_controller_rank_complete(
               &ranker, candidates, 3u, permutation, &receipt) ==
           CETTA_CONTROLLER_RANKING_APPLIED);
    assert(permutation[0] == 1u && permutation[1] == 2u &&
           permutation[2] == 0u);
    assert(receipt.scorer_identity ==
           CETTA_ACT_COMPRESSION_SCORER_IDENTITY);
    assert(receipt.model_revision == model.revision);
    assert(rank_context.attempts == 1u &&
           rank_context.applied == 1u);
    size_t first_peak_working = rank_context.maximum_working_bytes;
    size_t pair_permutation[2] = {SIZE_MAX, SIZE_MAX};
    assert(cetta_controller_rank_complete(
               &ranker, &candidates[1], 2u,
               pair_permutation, &receipt) ==
           CETTA_CONTROLLER_RANKING_APPLIED);
    assert(pair_permutation[0] == 0u && pair_permutation[1] == 1u);
    assert(rank_context.attempts == 2u &&
           rank_context.applied == 2u &&
           rank_context.maximum_working_bytes == first_peak_working);

    CettaActCompressionModel empty;
    assert(cetta_act_compression_model_init(&empty, &key));
    cetta_act_compression_ranker_init(
        &empty, &rank_context, &ranker);
    assert(cetta_controller_rank_complete(
               &ranker, candidates, 3u, permutation, &receipt) ==
           CETTA_CONTROLLER_RANKING_IDENTITY_DEFERRED);
    assert(permutation[0] == 0u && permutation[1] == 1u &&
           permutation[2] == 2u);

    char path[4200];
    snprintf(
        path, sizeof(path),
        "%s/%u-%u-%" PRIu64 "-%08x.compression.act",
        directory, key.language_id, key.profile_id,
        key.space_revision, key.program_hash);
    FILE *corrupt = fopen(path, "wb");
    assert(corrupt);
    assert(fputs("act-compression-v1\tcorrupt\n", corrupt) >= 0);
    assert(fclose(corrupt) == 0);
    assert(!cetta_act_compression_model_lookup(
        directory, &key, &loaded));
    assert(unlink(path) == 0);
    assert(rmdir(directory) == 0);
    puts("PASS: incremental compression persists successful structure,"
         " ranks a complete stable frontier, and declines stale or corrupt"
         " advice");
}

typedef struct {
    OwnedContinuationAuthority authority;
    bool refuse;
} SuperposeCaptureProbe;

static CettaBranchAdmission admit_superpose_capture(void *raw, Space *space) {
    SuperposeCaptureProbe *probe = raw;
    CettaBranchAdmission admission = admit_effect_free_continuation(raw, space);
    if (probe->refuse)
        admission.capacity = CETTA_BRANCH_CAPTURE_INLINE_ONLY;
    return admission;
}

static void superpose_expect(PettaMachine *machine,
        SuperposeCaptureProbe *probe, const SymbolId *names, size_t count) {
    probe->authority.remaining = 1000u;
    Atom *answer = NULL;
    Bindings environment;
    for (size_t i = 0u; i < count; ++i) {
        assert(petta_machine_next(machine, &answer, &environment) ==
            PETTA_MACHINE_STEP_ANSWER);
        assert(atom_is_symbol_id(answer, names[i]));
        bindings_free(&environment);
    }
    assert(petta_machine_next(machine, &answer, &environment) ==
        PETTA_MACHINE_STEP_EXHAUSTED);
    bindings_free(&environment);
}

static void test_owned_superpose_partition(Space *space, Arena *answers) {
    SymbolId expected[] = {symbol_intern_cstr(g_symbols, "partition-left"),
        symbol_intern_cstr(g_symbols, "partition-left"),
        symbol_intern_cstr(g_symbols, "partition-right")};
    Atom *query = parse_one(answers,
        "(superpose (partition-left partition-left partition-right))");
    for (unsigned cancel = 0u; cancel < 2u; ++cancel) {
        SuperposeCaptureProbe probe = {.authority={.revision=731u}};
        PettaMachineHost host = {.context=&probe,
            .admit_branch_capture=admit_superpose_capture,
            .permit_transition=permit_owned_continuation_transition};
        PettaMachine machine = {0};
        probe.authority.remaining = 1u;
        assert(petta_machine_init(&machine,space,answers,query,NULL,&host));
        Atom *answer = NULL; Bindings environment;
        assert(petta_machine_next(&machine,&answer,&environment) == PETTA_MACHINE_STEP_SUSPENDED);
        bindings_free(&environment);
        Bindings before;
        assert(bindings_clone(&before,petta_machine_pending_environment(&machine)));
        size_t remaining = probe.authority.remaining;
        CettaContinuationBatch refused = {0};
        probe.refuse = true;
        assert(expand_relational_frontier(&machine,&refused) == CETTA_CONTINUATION_UNSUPPORTED);
        assert(refused.length == 0u && refused.items == NULL);
        assert(probe.authority.remaining == remaining);
        Bindings after;
        assert(bindings_clone(&after,petta_machine_pending_environment(&machine)));
        assert(bindings_eq(&before,&after));
        bindings_free(&after);
        probe.refuse = false;
        CettaContinuationBatch frontier = {0};
        assert(expand_relational_frontier(&machine,&frontier) == CETTA_CONTINUATION_READY);
        assert(frontier.length == 3u && probe.authority.remaining == remaining);
        CettaContinuationStore store;
        cetta_continuation_store_init(&store);
        assert(cetta_continuation_store_append_batch(&store,&frontier));
        for (size_t i = 0u; i < 3u; ++i) {
            const CettaOwnedContinuation *item = cetta_continuation_store_at(&store,i);
            assert(item && item->payload && item->occurrence_id != 0u);
            for (size_t j = 0u; j < i; ++j) {
                const CettaOwnedContinuation *prior = cetta_continuation_store_at(&store,j);
                assert(item->occurrence_id != prior->occurrence_id && item->payload != prior->payload);
            }
        }
        bindings_free(&before);
        if (cancel) {
            cetta_continuation_store_destroy(&store);
            superpose_expect(&machine,&probe,expected,3u);
        } else {
            /* Preparing the images preserves the original cursor. Each
             * selected image owns exactly its one partitioned alternative. */
            superpose_expect(&machine,&probe,expected,3u);
            for (size_t i = 0u; i < 3u; ++i) {
                CettaOwnedContinuation selected = {0};
                assert(cetta_continuation_store_take(&store,0u,&selected));
                assert(restore_relational_continuation(&machine,&selected) == CETTA_CONTINUATION_READY);
                superpose_expect(&machine,&probe,&expected[i],1u);
                cetta_owned_continuation_destroy(&selected);
            }
            cetta_continuation_store_destroy(&store);
        }
        petta_machine_destroy(&machine);
    }
    puts("PASS: superpose partitions equal siblings once, refusal and cancellation preserve original cursor");
}

/* A host generation may be replaced while an open equation cursor keeps
 * exported ground data.  Its next answer must not read the retired arena. */
static void test_open_cursor_stable_arena_detach(
    Space *space, Arena *persistent, Arena *answers) {
    Arena stable;
    arena_init(&stable);
    PettaProgram *program = petta_program_new();
    assert(program);
    add_compiled_program_equation(
        program, space, persistent,
        "(= (stable-export-root) (let $v (Row \"detached-owned-payload\")"
        " (progn (println! $v) (println! $v) (println! $v) $v)))");
    const char *why = NULL;
    CettaOpenEquationProgram *compiled = cetta_open_equation_program_compile(
        program, space, symbol_intern_cstr(g_symbols, "stable-export-root"),
        0u, NULL, &why);
    assert(compiled);
    CettaOpenEquationRuntime runtime = {.stable = &stable};
    CettaOpenEquationCursor *cursor = cetta_open_equation_cursor_open(
        compiled, answers, NULL, 0u, NULL, NULL, 0u, &runtime);
    assert(cursor);
    CettaCallOutcome returned = {0};
    CettaOpenEquationStep step = cetta_open_equation_cursor_next(
        cursor, NULL, &returned, NULL);
    uint32_t base = 0u;
    for (unsigned index = 0u; index < 3u; index++) {
        assert(step == CETTA_OPEN_EQUATION_HOST);
        base = test_compiled_accept_host_value(
            cursor, answers,
            "(println! (Row \"detached-owned-payload\"))", "()");
        if (index < 2u)
            step = cetta_open_equation_cursor_continue(
                cursor, NULL, base, &returned, NULL);
    }
    assert(arena_accounted_live_bytes(&stable) > 0u);
    inspect_open_cursor_storage(cursor,compiled);
    assert(cetta_open_equation_cursor_detach(cursor, &stable));
    arena_free(&stable);
    arena_init(&stable);
    step = cetta_open_equation_cursor_continue(
        cursor, NULL, base, &returned, NULL);
    assert(step == CETTA_OPEN_EQUATION_ANSWER);
    assert(returned.kind == CETTA_CALL_VALUE &&
           returned.result_form == CETTA_CALL_RESULT_COMPLETED_VALUE);
    Atom *answer = returned.term;
    assert(answer && answer->kind == ATOM_EXPR && answer->expr.len == 2u);
    assert(atom_string_equals_bytes(
        answer->expr.elems[1], "detached-owned-payload", 22u));
    inspect_open_cursor_storage(cursor,compiled);
    cetta_open_equation_cursor_close(cursor);
    cetta_open_equation_program_release(compiled);
    petta_program_free(program);
    arena_free(&stable);
}

static void test_sequence_projection_views(Arena *arena) {
    Atom *a = atom_symbol(arena, "projection-a");
    Atom *b = atom_var_with_id(arena, "projection-b", fresh_var_id());
    Atom *items = atom_expr2(arena, a, b);
    Atom *empty = atom_unit(arena);
    Atom *scalar = atom_int(arena, 7);
    assert(a && b && items && empty && scalar);
    CettaSequenceProjectionCall head = cetta_sequence_projection_call(
        g_builtin_syms.car_atom, 1u, CETTA_SEQUENCE_PETTA_VALUE);
    CettaSequenceProjectionCall tail = cetta_sequence_projection_call(
        g_builtin_syms.cdr_atom, 1u, CETTA_SEQUENCE_PETTA_VALUE);
    ArenaMark before = arena_mark(arena);
    CettaSequenceProjectionView head_view = cetta_sequence_projection_view(
        head, items, true, items->expr.elems, 2u);
    CettaSequenceProjectionView tail_view = cetta_sequence_projection_view(
        tail, items, true, items->expr.elems, 2u);
    /* Reading the structural view constructs no replacement term. */
    assert(arena_at_mark(arena, before));
    assert(head_view.result == CETTA_SEQUENCE_PROJECT_ELEMENT);
    assert(tail_view.result == CETTA_SEQUENCE_PROJECT_SUFFIX);
    assert(cetta_sequence_projection_materialize(arena, &head_view) == a);
    Atom *rest = cetta_sequence_projection_materialize(arena, &tail_view);
    assert(rest && rest->kind == ATOM_EXPR && rest->expr.len == 1u);
    assert(rest->expr.elems[0] == b);
    tail_view.representation = CETTA_SEQUENCE_ORDINARY_EXPRESSION;
    Atom *ordinary_rest = cetta_sequence_projection_materialize(arena, &tail_view);
    assert(ordinary_rest && atom_eq(ordinary_rest, rest) && !atom_is_list(ordinary_rest));
    Atom *list = atom_list(arena, items->expr.elems, 2u);
    Atom *const *list_elements = NULL;
    CettaExprLen list_length = 0u;
    assert(list && atom_sequence_view(list, &list_elements, &list_length));
    CettaSequenceProjectionView list_tail = cetta_sequence_projection_view(
        tail, list, true, list_elements, list_length);
    Atom *list_rest = cetta_sequence_projection_materialize(arena, &list_tail);
    assert(list_rest && atom_is_list(list_rest));
    assert(atom_sequence_view(list_rest, &list_elements, &list_length));
    assert(list_length == 1u && list_elements[0] == b);

    CettaSequenceProjectionView no_sequence = cetta_sequence_projection_view(
        head, scalar, false, NULL, 0u);
    CettaSequenceProjectionView empty_tail = cetta_sequence_projection_view(
        tail, empty, true, NULL, 0u);
    assert(no_sequence.result == CETTA_SEQUENCE_PROJECT_UNIT);
    assert(empty_tail.result == CETTA_SEQUENCE_PROJECT_UNIT);
    assert(atom_eq(cetta_sequence_projection_materialize(arena, &no_sequence), empty));

    head.policy = CETTA_SEQUENCE_PETTA_RAISE_EMPTY_HEAD;
    CettaSequenceProjectionView empty_head = cetta_sequence_projection_view(
        head, empty, true, NULL, 0u);
    assert(empty_head.result == CETTA_SEQUENCE_PROJECT_RAISE);
    assert(!cetta_sequence_projection_materialize(arena, &empty_head));
    no_sequence = cetta_sequence_projection_view(head, scalar, false, NULL, 0u);
    assert(no_sequence.result == CETTA_SEQUENCE_PROJECT_UNIT);
    for (unsigned policy = CETTA_SEQUENCE_HE_LIBRARY_VALUE;
         policy <= CETTA_SEQUENCE_STRICT_VALUE; policy++) {
        head.policy = (CettaSequenceProjectionPolicy)policy;
        empty_head = cetta_sequence_projection_view(head, empty, true, NULL, 0u);
        no_sequence = cetta_sequence_projection_view(head, scalar, false, NULL, 0u);
        assert(empty_head.result == CETTA_SEQUENCE_PROJECT_ARGUMENT_ERROR);
        assert(no_sequence.result == CETTA_SEQUENCE_PROJECT_ARGUMENT_ERROR);
        assert(!cetta_sequence_projection_materialize(arena, &empty_head));
    }

    /* Real occurrence plans retain evaluation mode independently of whether
     * the argument is bound. Computed arguments keep the preparation path. */
    PettaProgram *program = petta_program_new();
    assert(program);
    Atom *variable_call = parse_one(arena, "(car-atom $projection-items)");
    const PettaPlanNode *variable_plan = petta_program_plan_current(program, variable_call);
    assert(variable_plan);
    PettaSequenceCallInterpretation variable_interpretation = petta_plan_sequence_call(
        variable_plan, g_builtin_syms.car_atom, 1u, CETTA_SEQUENCE_PETTA_VALUE);
    assert(variable_call->expr.elems[1]->kind == ATOM_VAR);
    assert(variable_interpretation.argument == petta_plan_child(variable_plan, 1u));
    assert(variable_interpretation.source_arguments_are_values);
    Atom *computed_call = parse_one(arena, "(car-atom (+ 1 2))");
    const PettaPlanNode *computed_plan = petta_program_plan_current(program, computed_call);
    assert(computed_plan);
    assert(!petta_plan_sequence_call(computed_plan, g_builtin_syms.car_atom, 1u,
               CETTA_SEQUENCE_PETTA_VALUE).source_arguments_are_values);
    assert(!petta_plan_sequence_call(NULL, g_builtin_syms.car_atom, 1u,
               CETTA_SEQUENCE_PETTA_VALUE).source_arguments_are_values);
    petta_program_free(program);

    CettaSequenceProjectionCall wrong_arity = cetta_sequence_projection_call(
        g_builtin_syms.car_atom, 2u, CETTA_SEQUENCE_PETTA_VALUE);
    CettaSequenceProjectionCall unrelated = cetta_sequence_projection_call(
        g_builtin_syms.op_plus, 1u, CETTA_SEQUENCE_PETTA_VALUE);
    assert(wrong_arity.projection == CETTA_SEQUENCE_PROJECTION_NONE);
    assert(unrelated.projection == CETTA_SEQUENCE_PROJECTION_NONE);
    assert(cetta_sequence_projection_view(wrong_arity, items, true,
               items->expr.elems, 2u).result == CETTA_SEQUENCE_PROJECT_DEFER);
    assert(cetta_sequence_projection_view(unrelated, items, true,
               items->expr.elems, 2u).result == CETTA_SEQUENCE_PROJECT_DEFER);
    puts("PASS: projection views preserve identity, empty-value policy and separate materialization");
}

/* A service's acceptance bit owns the entered effect, even if its result
 * violates the producer protocol. Budget suspension retains that same entry. */
typedef struct {
    unsigned mode, attempts, effects, host_evaluations;
    CettaOpenEquationCursor *cursor;
    const CettaOpenEquationProgram *program;
    CettaOpenEquationRead read;
} ServiceReturnFixture;

static bool test_service_builtin_allowed(void *opaque, SymbolId head) {
    (void)opaque;
    return head == g_builtin_syms.add_atom;
}

static bool test_service_current(void *opaque, Space *space,
                                  const CettaOpenEquationProgram *program) {
    ServiceReturnFixture *fixture = opaque;
    return program == fixture->program &&
        cetta_open_equation_program_refresh(program, space, &fixture->read);
}

static bool test_service_effect(void *opaque, Space *root, Arena *arena,
                                 Atom **result) {
    ServiceReturnFixture *fixture = opaque;
    fixture->attempts++;
    *result = NULL;
    if (fixture->mode == 1u)
        return false;
    fixture->effects++;
    assert(space_admit_atom(root, arena,
        atom_expr2(arena, atom_symbol(arena, "ServiceEffect"),
                   atom_int(arena, fixture->effects))));
    if (fixture->mode == 3u)
        cetta_open_equation_cursor_set_budget(fixture->cursor, 1u);
    if (fixture->mode == 4u)
        cetta_open_equation_cursor_set_budget(fixture->cursor, 1000000u);
    if (fixture->mode != 2u)
        *result = atom_symbol(arena, "true");
    return true;
}

static bool test_service_admit(void *opaque, Space *root, Space *target,
    Arena *arena, Atom *call, Atom **result) {
    (void)root; (void)call;
    return test_service_effect(opaque, target, arena, result);
}

static bool test_service_state(void *opaque, Space *root, Arena *arena,
                                 Atom *call, Atom **result) {
    (void)call;
    return test_service_effect(opaque, root, arena, result);
}

static bool test_service_ordinary_admit(void *opaque, Space *space,
    Arena *arena, Atom *call, Atom **result) {
    (void)call;
    return test_service_effect(opaque, space, arena, result);
}

static bool test_service_ordinary_fallback(void *opaque, Space *space,
    Arena *arena, Atom *call, const Bindings *environment,
    OutcomeSet *outcomes, CettaCallOutcome *end, const CettaDelayView *delay) {
    (void)delay;
    ServiceReturnFixture *fixture = opaque;
    fixture->host_evaluations++;
    assert(call->kind == ATOM_EXPR && call->expr.len == 3u);
    fixture->effects++;
    assert(space_admit_atom(space, arena,
        atom_expr2(arena, atom_symbol(arena, "ServiceEffect"),
                   atom_int(arena, fixture->effects))));
    outcome_set_add(outcomes, atom_symbol(arena, "true"), environment);
    *end = cetta_call_failure();
    return true;
}

static void test_entered_service_returns(TermUniverse *universe, Arena *arena) {
    const CettaOpenEquationStep expected[] = {
        CETTA_OPEN_EQUATION_ANSWER, CETTA_OPEN_EQUATION_HOST,
        CETTA_OPEN_EQUATION_FAULT, CETTA_OPEN_EQUATION_HANDOFF,
        CETTA_OPEN_EQUATION_FAULT,
    };
    for (unsigned kind = 0u; kind < 2u; kind++) {
        PettaProgram *program = petta_program_new();
        assert(program);
        Space space;
        space_init_with_universe(&space, universe);
        const char *operation = kind
            ? "(change-state! service-name 7)"
            : "(add-atom &self (ServicePayload 7))";
        char source[512];
        snprintf(source, sizeof(source), "(= (service-once) %s)", operation);
        add_compiled_program_equation(program, &space, arena, source);
        snprintf(source, sizeof(source),
            "(= (service-budget) (let $ignored %s (superpose (finished finished))))",
            operation);
        add_compiled_program_equation(program, &space, arena, source);
        snprintf(source, sizeof(source),
            "(= (service-again) (let $ignored %s %s))", operation, operation);
        add_compiled_program_equation(program, &space, arena, source);
        for (unsigned mode = 0u; mode < 5u; mode++) {
            const char *head = mode == 3u ? "service-budget"
                : mode == 4u ? "service-again" : "service-once";
            CettaOpenEquationHost host = {
                .capture_reads = true,
                .builtin_allowed = test_service_builtin_allowed,
            };
            const char *reason = NULL;
            CettaOpenEquationProgram *compiled = cetta_open_equation_program_compile(
                program, &space, symbol_intern_cstr(g_symbols, head), 0u,
                &host, &reason);
            if (!compiled)
                fprintf(stderr, "service compile %u/%u: %s\n", kind, mode, reason);
            assert(compiled);
            for (unsigned raises = 0u; raises < 2u; raises++) {
                Arena answers;
                arena_init(&answers);
                ServiceReturnFixture fixture = {
                    .mode = mode, .program = compiled,
                    .read = cetta_open_equation_program_read(compiled),
                };
                CettaOpenEquationRuntime runtime = {
                    .context = &fixture, .program_current = test_service_current,
                    .admit_atom = test_service_admit,
                    .named_state = test_service_state, .raises_he_errors = raises,
                };
                CettaCount before = space_length64(&space);
                fixture.cursor = cetta_open_equation_cursor_open(
                    compiled, &answers, NULL, 0u, NULL, NULL, 0u, &runtime);
                assert(fixture.cursor);
                Atom *value = NULL;
                CettaOpenEquationStep step = test_open_cursor_value_next(
                    fixture.cursor, NULL, &value, NULL);
                if (step != expected[mode])
                    fprintf(stderr, "service kind=%u mode=%u raises=%u step=%u cause=%u attempts=%u effects=%u\n",
                        kind, mode, raises, step,
                        cetta_open_equation_cursor_handoff(fixture.cursor),
                        fixture.attempts, fixture.effects);
                assert(step == expected[mode]);
                if (mode == 0u) {
                    assert(atom_is_symbol(value, "true"));
                    assert(test_open_cursor_value_next(fixture.cursor, NULL,
                        &value, NULL) == CETTA_OPEN_EQUATION_EXHAUSTED);
                } else if (mode == 1u) {
                    Atom *goal = NULL, *destination = NULL;
                    Atom *const *variables = NULL;
                    uint32_t count = 0u;
                    const PettaPlanNode *plan = NULL;
                    CettaOpenEquationHostMode host_mode;
                    bool recovers = false;
                    assert(cetta_open_equation_cursor_host_goal(fixture.cursor,
                        &goal, &destination, &variables, &count, &plan,
                        &host_mode, &recovers));
                    assert(goal && destination);
                } else if (mode == 2u || mode == 4u) {
                    assert(cetta_open_equation_cursor_handoff(fixture.cursor) ==
                        (mode == 2u ? CETTA_OPEN_EQUATION_HANDOFF_SERVICE_ERROR
                                    : CETTA_OPEN_EQUATION_HANDOFF_UNSUPPORTED));
                } else {
                    assert(cetta_open_equation_cursor_handoff(fixture.cursor) ==
                        CETTA_OPEN_EQUATION_HANDOFF_BUDGET);
                    cetta_open_equation_cursor_set_budget(fixture.cursor, 0u);
                    assert(test_open_cursor_value_next(fixture.cursor, NULL,
                        &value, NULL) == CETTA_OPEN_EQUATION_ANSWER);
                    assert(atom_is_symbol(value, "finished"));
                    assert(test_open_cursor_value_next(fixture.cursor, NULL,
                        &value, NULL) == CETTA_OPEN_EQUATION_ANSWER);
                    assert(atom_is_symbol(value, "finished"));
                    assert(test_open_cursor_value_next(fixture.cursor, NULL,
                        &value, NULL) == CETTA_OPEN_EQUATION_EXHAUSTED);
                }
                assert(fixture.attempts == 1u);
                assert(fixture.effects == (mode == 1u ? 0u : 1u));
                assert(space_length64(&space) == before + fixture.effects);
                cetta_open_equation_cursor_close(fixture.cursor);
                arena_free(&answers);
            }
            cetta_open_equation_program_release(compiled);
        }
        petta_program_free(program);
        space_free(&space);
    }
    for (unsigned mode = 0u; mode < 3u; mode++) {
        Space space;
        space_init_with_universe(&space, universe);
        ServiceReturnFixture fixture = {.mode = mode};
        PettaMachineHost host = {
            .context = &fixture, .classify = test_admit_ground_atom_classify,
            .admit_atom = test_service_ordinary_admit,
            .evaluate = test_service_ordinary_fallback,
        };
        PettaMachine machine;
        Atom *query = parse_one(arena, "(add-atom &self (ServicePayload 7))");
        assert(petta_machine_init(&machine, &space, arena, query, NULL, &host));
        Atom *value = NULL;
        Bindings environment;
        bindings_init(&environment);
        PettaMachineStep step = petta_machine_next(&machine, &value, &environment);
        assert(step == (mode == 2u ? PETTA_MACHINE_STEP_HOST_ERROR
                                   : PETTA_MACHINE_STEP_ANSWER));
        if (mode != 2u)
            assert(atom_is_symbol(value, "true"));
        assert(fixture.attempts == 1u && fixture.effects == 1u);
        assert(fixture.host_evaluations == (mode == 1u ? 1u : 0u));
        assert(space_length64(&space) == 1u);
        bindings_free(&environment);
        petta_machine_destroy(&machine);
        space_free(&space);
    }
    puts("PASS: 23 entered-service controls preserve effects, refusal, faults and exact budget resumption");
}

typedef struct {
    unsigned mode;
    unsigned attempts;
    unsigned entries;
} NativeReturnFixture;

static bool test_compiled_native_invoke(void *opaque, Space *space, Arena *arena,
    const CettaInvocation *invocation, CettaCallOutcome *outcome) {
    (void)space;
    NativeReturnFixture *fixture = opaque;
    fixture->attempts++;
    if (fixture->mode == 11u)
        return false;
    fixture->entries++;
    CettaExprLen arity = 0u;
    assert(cetta_invocation_arity(invocation, &arity) && arity == 4u);
    assert(atom_is_symbol_id(invocation->head.skeleton, g_builtin_syms.lib_str));
    Atom *const *arguments = cetta_invocation_borrow_arguments(invocation);
    assert(arguments && atom_eq(arguments[0], atom_symbol(arena, "byte-slice")));
    assert(atom_eq(arguments[1], atom_string(arena, "abc")));
    assert(arguments[2]->ground.ival == 0 && arguments[3]->ground.ival == 1);
    Atom *code = parse_one(arena, "(function (return (readln!)))");
    switch (fixture->mode) {
    case 0: *outcome = cetta_call_value(atom_int(arena, 7)); break;
    case 1: *outcome = cetta_call_completed_value(code); break;
    case 2:
        *outcome = cetta_call_completed_frontier(
            atom_expr2(arena, code, code));
        break;
    case 3: *outcome = cetta_call_failure(); break;
    case 4:
        *outcome = cetta_call_raised(atom_error(arena,
            atom_symbol(arena, "native"), atom_symbol(arena, "raised")));
        break;
    case 5: *outcome = cetta_call_interrupted(); break;
    case 6: {
        Atom *variable = atom_var(arena, "$conditional");
        *outcome = cetta_call_suspended(
            atom_expr2(arena, atom_symbol(arena, "payload"), variable),
            atom_expr2(arena, atom_symbol(arena, "condition"), variable));
        break;
    }
    case 7: *outcome = cetta_call_value(NULL); break;
    case 8:
        *outcome = (CettaCallOutcome){.kind = (CettaCallOutcomeKind)99,
                                    .term = code};
        break;
    case 9:
        *outcome = (CettaCallOutcome){.kind = CETTA_CALL_VALUE, .term = code,
                                    .result_form = (CettaCallResultForm)99};
        break;
    case 10: {
        Atom *frontier = atom_expr2(arena, code, code);
        frontier->expr.elems[1] = NULL;
        *outcome = cetta_call_completed_frontier(frontier);
        break;
    }
    case 12: *outcome = cetta_call_completed_frontier(atom_unit(arena)); break;
    default: abort();
    }
    return true;
}

static void test_compiled_native_returns(TermUniverse *universe, Arena *arena) {
    PettaProgram *program = petta_program_new();
    assert(program);
    Space space;
    space_init_with_universe(&space, universe);
    add_compiled_program_equation(program, &space, arena,
        "(= (native-packet) (__cetta_lib_str byte-slice \"abc\" 0 1))");
    add_compiled_program_equation(program, &space, arena,
        "(= (native-open $x) (__cetta_lib_str byte-slice $x 0 1))");
    const char *reason = NULL;
    CettaOpenEquationProgram *compiled = cetta_open_equation_program_compile(
        program, &space, symbol_intern_cstr(g_symbols, "native-packet"),
        0u, NULL, &reason);
    if (!compiled) fprintf(stderr, "native packet compile: %s\n", reason);
    assert(compiled);
    for (unsigned mode = 0u; mode <= 12u; mode++) {
        Arena answers;
        arena_init(&answers);
        arena_set_hashcons(&answers, NULL);
        NativeReturnFixture fixture = {.mode = mode};
        CettaOpenEquationRuntime runtime = {
            .context = &fixture, .invoke_native = test_compiled_native_invoke,
        };
        CettaOpenEquationCursor *cursor = cetta_open_equation_cursor_open(
            compiled, &answers, NULL, 0u, NULL, NULL, 0u, &runtime);
        assert(cursor);
        Atom *value = NULL;
        CettaOpenEquationStep step =
            test_open_cursor_value_next(cursor, NULL, &value, NULL);
        CettaOpenEquationStats stats;
        cetta_open_equation_cursor_stats(cursor, &stats);
        assert(fixture.attempts == 1u);
        assert(fixture.entries == (mode == 11u ? 0u : 1u));
        assert(stats.native_calls == fixture.entries);
        CettaCallOutcome returned = cetta_call_failure();
        if (mode == 1u) {
            assert(step == CETTA_OPEN_EQUATION_ANSWER && stats.host_goals == 0u);
            assert(atom_eq(value, mode == 0u ? atom_int(&answers, 7)
                : parse_one(&answers, "(function (return (readln!)))")));
        } else if (mode == 3u) {
            assert(step == CETTA_OPEN_EQUATION_EXHAUSTED && stats.host_goals == 0u);
        } else if (mode == 4u) {
            assert(step == CETTA_OPEN_EQUATION_RAISE && value && atom_is_error(value));
        } else if (mode >= 7u && mode <= 10u) {
            assert(step == CETTA_OPEN_EQUATION_FAULT && stats.host_goals == 0u);
        } else {
            Atom *goal = NULL, *destination = NULL;
            Atom *const *variables = NULL;
            uint32_t count = 0u;
            const PettaPlanNode *plan = NULL;
            CettaOpenEquationHostMode host_mode;
            bool recovers = false;
            if (step != CETTA_OPEN_EQUATION_HOST || stats.host_goals != 1u)
                fprintf(stderr, "native packet mode=%u step=%d host-goals=%llu\n",
                    mode, (int)step, (unsigned long long)stats.host_goals);
            assert(step == CETTA_OPEN_EQUATION_HOST && stats.host_goals == 1u);
            assert(cetta_open_equation_cursor_host_goal(cursor, &goal,
                &destination, &variables, &count, &plan, &host_mode, &recovers));
            if (mode == 11u) {
                assert(host_mode == CETTA_OPEN_EQUATION_HOST_SOLVE);
                assert(goal->kind == ATOM_EXPR && goal->expr.len == 5u);
                assert(atom_is_symbol_id(goal->expr.elems[0], g_builtin_syms.lib_str));
                assert(!cetta_open_equation_cursor_host_return(cursor, &returned));
            } else {
                assert(host_mode == CETTA_OPEN_EQUATION_HOST_NATIVE_RETURN);
                assert(cetta_open_equation_cursor_host_return(cursor, &returned));
                if (mode == 0u) {
                    assert(returned.kind == CETTA_CALL_VALUE &&
                        returned.result_form == CETTA_CALL_RESULT_EXPRESSION &&
                        atom_eq(returned.term, atom_int(&answers, 7)));
                } else if (mode == 2u || mode == 12u) {
                    assert(returned.kind == CETTA_CALL_VALUE);
                    assert(returned.result_form == CETTA_CALL_RESULT_COMPLETED_FRONTIER);
                    if (mode == 2u)
                        assert(returned.term->expr.elems[0] == returned.term->expr.elems[1]);
                    else
                        assert(returned.term->expr.len == 0u);
                } else if (mode == 5u) {
                    assert(returned.kind == CETTA_CALL_INTERRUPTED && !returned.term);
                } else {
                    assert(returned.kind == CETTA_CALL_SUSPENDED && returned.delayed);
                    assert(var_id_eq(returned.term->expr.elems[1]->var_id,
                                      returned.delayed->expr.elems[1]->var_id));
                }
            }
        }
        cetta_open_equation_cursor_close(cursor);
        /* Exported returns remain readable after their producer retires. */
        if (mode == 2u)
            assert(atom_eq(returned.term->expr.elems[0],
                parse_one(&answers, "(function (return (readln!)))")));
        if (mode == 6u)
            assert(var_id_eq(returned.term->expr.elems[1]->var_id,
                              returned.delayed->expr.elems[1]->var_id));
        arena_free(&answers);
    }
    cetta_open_equation_program_release(compiled);
    compiled = cetta_open_equation_program_compile(program, &space,
        symbol_intern_cstr(g_symbols, "native-open"), 1u, NULL, &reason);
    assert(compiled);
    Arena answers;
    arena_init(&answers);
    Atom *variable = atom_var(&answers, "$open");
    Atom *arguments[] = {variable};
    Atom *query_variables[] = {variable};
    NativeReturnFixture fixture = {0};
    CettaOpenEquationRuntime runtime = {
        .context = &fixture, .invoke_native = test_compiled_native_invoke,
    };
    CettaOpenEquationCursor *cursor = cetta_open_equation_cursor_open(
        compiled, &answers, arguments, 1u, NULL, query_variables, 1u, &runtime);
    assert(cursor);
    Atom *value = NULL;
    assert(test_open_cursor_value_next(cursor, query_variables, &value, NULL) ==
           CETTA_OPEN_EQUATION_HOST);
    assert(fixture.attempts == 0u && fixture.entries == 0u);
    cetta_open_equation_cursor_close(cursor);
    arena_free(&answers);
    cetta_open_equation_program_release(compiled);
    petta_program_free(program);
    space_free(&space);
    puts("PASS: native invocation retains admission, tagged returns, aliases, delayed roots and escaped lifetime without replay");
}

static void test_count_binder_visibility(TermUniverse *universe,
        Arena *persistent, Arena *answers) {
    Space space;
    space_init_with_universe(&space, universe);
    PettaProgram *program = petta_program_new();
    assert(program);
    add_compiled_program_equation(program, &space, persistent,
        "(= (count-private-let) (let $r (collapse (superpose (1 2))) (size-atom $r)))");
    add_compiled_program_equation(program, &space, persistent,
        "(= (count-private-sequence) (let* (($r (collapse (superpose (1 2))))) (size-atom $r)))");
    PettaMachineHost host = {.context = program,
        .candidate_snapshot_lease = test_program_equation_snapshot_lease};
    const char *queries[] = {
        "(bar (let $r (collapse (superpose (1 2))) (size-atom $r)) $r)",
        "(bar (let* (($r (collapse (superpose (1 2))))) (size-atom $r)) $r)",
        "(count-private-let)", "(count-private-sequence)",
    };
    for (size_t index = 0u; index < 4u; index++) {
        Atom *query = parse_one(answers, queries[index]);
        Atom *expected = parse_one(answers, index < 2u ? "(bar 2 (1 2))" : "2");
        const PettaPlanNode *plan = petta_program_plan_current(program, query);
        PettaMachine machine;
        assert(query && plan && petta_machine_init_with_plan(
            &machine, &space, answers, query, plan, NULL, &host));
        Atom *answer = NULL;
        Bindings environment;
        assert(petta_machine_next(&machine, &answer, &environment) ==
            PETTA_MACHINE_STEP_ANSWER);
        assert(atom_eq(answer, expected));
        bindings_free(&environment);
        assert(petta_machine_next(&machine, &answer, &environment) ==
            PETTA_MACHINE_STEP_EXHAUSTED);
        bindings_free(&environment);
        PettaMachineStats stats;
        assert(petta_machine_stats(&machine, &stats));
        assert(stats.count_aggregate_let_fusions ==
            (index >= 2u && petta_machine_let_count_fusion_enabled() ? 1u : 0u));
        petta_machine_destroy(&machine);
    }
    petta_program_free(program);
    space_free(&space);
    puts("PASS: root-visible count binders retain their lists; private let/let* collections still fuse");
}

typedef struct {
    PettaProgram *program;
    size_t physical;
    uint64_t purse;
    uint64_t spent;
    CettaSourceStep pending;
    bool blocked;
    CettaSourceStep admitted[512];
    size_t length;
    bool cancel_after_effect;
    SymbolId effect_head;
    int64_t effects[4];
    size_t effect_count;
    size_t condition_entries;
} SourceAccountingProbe;

static bool source_accounting_permit(void *context, const CettaSourceStep *step) {
    SourceAccountingProbe *probe = context;
    assert(step && step->source.root && step->source.debit == step->debit);
    if (probe->blocked)
        assert(resume_source_equal(probe->pending, *step));
    if (!probe->physical || step->debit > probe->purse ||
        (probe->cancel_after_effect && probe->effect_count)) {
        probe->pending = *step;
        probe->blocked = true;
        return false;
    }
    probe->blocked = false;
    probe->physical--;
    probe->purse -= step->debit;
    probe->spent += step->debit;
    assert(probe->length < sizeof(probe->admitted) / sizeof(*probe->admitted));
    probe->admitted[probe->length++] = *step;
    return true;
}

static bool source_accounting_wake(void *context, Arena *arena,
        Atom *expression, Atom *expected, const Bindings *environment,
        OutcomeSet *outcomes, bool *recognized, CettaCallOutcome *end,
        const CettaDelayView *delay) {
    (void)expected;
    (void)delay;
    SourceAccountingProbe *probe = context;
    assert(expression && expression->kind == ATOM_EXPR &&
        expression->expr.len == 2u &&
        atom_is_symbol_id(expression->expr.elems[0],
            symbol_intern_cstr(g_symbols, "callPredicate")));
    probe->effect_count++;
    outcome_set_add(outcomes, atom_bool(arena, true), environment);
    *recognized = true;
    *end = cetta_call_failure();
    return true;
}

/* A quiescent retained client still owns constraint state. These callbacks
 * exercise that admission scope without requiring an embedded solver. */
static void *source_owner_clone(const void *state) {
    unsigned *copy = malloc(sizeof(*copy));
    if (copy) *copy = *(const unsigned *)state;
    return copy;
}
static void source_owner_rollback(void *state, uint32_t mark) {
    (void)state; (void)mark;
}
static void source_owner_commit(void *state) { (void)state; }
static bool source_owner_detach(void *state) { (void)state; return true; }
static bool source_owner_frontier(void *state, const uint32_t *kept, uint32_t count) {
    (void)state; (void)kept; (void)count; return true;
}
static void source_owner_rebase(void *state, const uint32_t *kept, uint32_t count) {
    (void)state; (void)kept; (void)count;
}
static bool source_owner_watches(const void *state, VarId variable) {
    (void)state; (void)variable; return false;
}
static bool source_owner_bound(void *state, uint32_t mark, VarId variable) {
    (void)state; (void)mark; (void)variable; return true;
}
static bool source_owner_reset(void *state, uint32_t mark) {
    (void)state; (void)mark; return true;
}
static bool source_owner_pending(const void *state) { (void)state; return false; }
static CettaDelaySyncStatus source_owner_sync(void *state, uint32_t mark,
        const Bindings *bindings, Arena *arena, Bindings *delta, Atom **raised) {
    (void)state; (void)mark; (void)bindings; (void)arena; (void)delta;
    *raised = NULL; return CETTA_DELAY_SYNC_READY;
}
static bool source_owner_roots(const void *state,
        bool (*visit)(void *, Atom *), void *context) {
    (void)state; (void)visit; (void)context; return true;
}
static bool source_owner_goals(const void *state,
        bool (*visit)(void *, const CettaDelayGoal *), void *context) {
    (void)state; (void)visit; (void)context; return true;
}


static const CettaDelayOwnerOps source_owner_ops = {
    .client = CETTA_DELAY_CLIENT_PROLOG,
    .clone = source_owner_clone, .free = free,
    .detach = source_owner_detach, .frontier = source_owner_frontier,
    .rollback = source_owner_rollback, .commit = source_owner_commit,
    .rebase = source_owner_rebase, .watches = source_owner_watches,
    .bound = source_owner_bound, .withdraw = source_owner_bound,
    .reset = source_owner_reset, .pending = source_owner_pending,
    .sync = source_owner_sync, .roots = source_owner_roots,
    .goals = source_owner_goals,
};

static void test_delayed_source_admission(TermUniverse *universe,
        Arena *answers) {
    const uint32_t prices[] = {0u, 1u, 7u};
    const uint64_t credits[] = {0u, 1u, 2u, 7u};
    const size_t allowances[] = {0u, 1u, 2u, 4u, 1024u};
    unsigned checks = 0u;
    for (unsigned delayed = 0u; delayed < 4u; delayed++)
    for (size_t price = 0u; price < 3u; price++)
    for (size_t credit = 0u; credit < 4u; credit++)
    for (size_t physical = 0u; physical < 5u; physical++) {
        Space space;
        space_init_with_universe(&space, universe);
        SourceAccountingProbe probe = {
            .physical = allowances[physical], .purse = credits[credit]};
        PettaMachineHost host = {.context = &probe,
            .permit_transition = source_accounting_permit,
            .extension_call = source_accounting_wake};
        PettaPlanNode plan = {.role = PETTA_PLAN_VALUE,
            .computation.control = CETTA_CONTROL_RETURN_VALUE_PLAN,
            .source_position = 77u, .source_debit = prices[price]};
        PettaMachine machine;
        assert(petta_machine_init_with_plan(&machine, &space, answers,
            atom_int(answers, 42), &plan, NULL, &host));
        if (delayed) {
            CettaDelayService *service = cetta_delay_service_new();
            VarId watched = fresh_var_id();
            assert(service);
            if (delayed == 3u) {
                unsigned value = 1u;
                void *state = source_owner_clone(&value);
                assert(state && cetta_delay_owner_install(service, &source_owner_ops, state));
            } else {
                assert(cetta_delay_suspend(service, 0u,
                    CETTA_DELAY_CLIENT_PROLOG, atom_symbol(answers, "source-wake"),
                    &watched, 1u, delayed == 2u));
            }
            assert(petta_machine_inherit_delayed_goals(&machine, service));
            cetta_delay_service_free(service);
        }
        uint64_t first_price = delayed ? 1u : prices[price];
        unsigned seen = 0u;
        for (unsigned attempt = 0u;; attempt++) {
            assert(attempt < 64u);
            Atom *answer = NULL;
            Bindings environment;
            PettaMachineStep step = petta_machine_next(&machine, &answer, &environment);
            if (step == PETTA_MACHINE_STEP_ANSWER) {
                assert(answer && answer->kind == ATOM_GROUNDED &&
                    answer->ground.gkind == GV_INT && answer->ground.ival == 42);
                seen++;
            }
            bindings_free(&environment);
            if (attempt == 0u) {
                const CettaSourceStep *first = probe.length
                    ? &probe.admitted[0] : &probe.pending;
                assert(first->debit == first_price);
                assert(first->source.position == (delayed ? 0u : 77u));
                if (!allowances[physical] || first_price > credits[credit])
                    assert(!probe.length && !probe.effect_count);
                if (delayed == 2u && allowances[physical] && credits[credit])
                    assert(probe.effect_count == 1u);
            }
            if (step == PETTA_MACHINE_STEP_EXHAUSTED)
                break;
            if (step == PETTA_MACHINE_STEP_ANSWER)
                continue;
            assert(step == PETTA_MACHINE_STEP_SUSPENDED);
            uint64_t spent = probe.spent;
            size_t effects = probe.effect_count, length = probe.length;
            assert(petta_machine_next(&machine, &answer, &environment) ==
                PETTA_MACHINE_STEP_SUSPENDED);
            bindings_free(&environment);
            assert(probe.spent == spent && probe.effect_count == effects &&
                probe.length == length);
            probe.physical = allowances[physical] ? allowances[physical] : 1u;
            probe.purse = 7u;
        }
        assert(seen == 1u && probe.effect_count == (delayed == 2u));
        size_t exact = 0u;
        for (size_t index = 0u; index < probe.length; index++) {
            const CettaSourceStep *step = &probe.admitted[index];
            if (step->source.position) {
                assert(step->source.position == 77u && step->debit == prices[price]);
                exact++;
            } else {
                assert(step->debit == 1u);
            }
        }
        /* A consumed wake leaves an empty service; it must not prevent
         * exact source admission for the caller that subsequently runs. */
        assert(exact == (delayed == 0u || delayed == 2u));
        petta_machine_destroy(&machine);
        space_free(&space);
        checks++;
    }
    printf("PASS: %u delayed-context source admission controls\n", checks);
}

static bool source_accounting_catalog(void *context, Space *space, SymbolId head,
        PettaCandidateSnapshotLease *lease, PettaCandidateSnapshotStats *stats) {
    SourceAccountingProbe *probe = context;
    return petta_program_candidate_snapshot_lease_profiled(
        probe->program, space, head, lease, stats);
}

static CettaBranchAdmission source_accounting_capture(void *context, Space *space) {
    (void)context;
    (void)space;
    return (CettaBranchAdmission){
        .status = CETTA_BRANCH_ADMISSION_AVAILABLE,
        .capacity = CETTA_BRANCH_CAPTURE_MULTI_SHOT,
        .authority = {.words = {19u}, .length = 1u},
    };
}

static size_t source_accounting_retained_positions(
        const PettaPlanNode *before, const PettaPlanNode *after) {
    assert(before && after && before->source_position == after->source_position &&
        before->source_debit == after->source_debit);
    if (!after->child_count)
        return before->child_count ? 1u : 0u;
    assert(before->child_count == after->child_count);
    size_t pruned = 0u;
    for (CettaExprIndex index = 0u; index < after->child_count; index++)
        pruned += source_accounting_retained_positions(
            &before->children[index], &after->children[index]);
    return pruned;
}

static void test_source_accounting(TermUniverse *universe, Arena *persistent,
        Arena *answers) {
    Space space;
    space_init_with_universe(&space, universe);
    PettaProgram *program = petta_program_new();
    assert(program);
    const char *equation = "(= (source-origin) (let $x (quote same) $x))";
    add_compiled_program_equation(program, &space, persistent, equation);
    add_compiled_program_equation(program, &space, persistent, equation);
    SymbolId head = symbol_intern_cstr(g_symbols, "source-origin");
    PettaCandidateSnapshotLease lease = {0};
    assert(petta_program_candidate_snapshot_lease_profiled(
        program, &space, head, &lease, NULL));
    assert(lease.len == 2u);
    uint64_t roots[] = {lease.items[0].source_root, lease.items[1].source_root};
    assert(roots[0] && roots[1] && roots[0] != roots[1]);
    assert(lease.items[0].rhs_plan && lease.items[1].rhs_plan);
    uint32_t position = lease.items[0].rhs_plan->source_position;
    assert(position > 1u && position == lease.items[1].rhs_plan->source_position);
    petta_program_candidate_snapshot_lease_release(&lease);
    const PettaPlanNode *repeated = petta_program_plan_current(program,
        parse_one(answers, "(progn (quote same) (quote same))"));
    assert(repeated && petta_plan_child(repeated, 1u) &&
        petta_plan_child(repeated, 2u));
    assert(petta_plan_child(repeated, 1u)->source_position &&
        petta_plan_child(repeated, 1u)->source_position <
        petta_plan_child(repeated, 2u)->source_position);
    /* The first data subtree occupies seven preorder positions. Collapsing
     * it cannot move either later quotation or merge their equal syntax. */
    Atom *pruning_query = parse_one(answers,
        "(progn (Tuple alpha (Nested beta gamma)) (quote same) (quote same))");
    const PettaPlanNode *before = petta_program_plan_current(program, pruning_query);
    const PettaPlanNode *after = petta_program_plan_transient(program, pruning_query, NULL);
    assert(before && after && before->child_count == 4u && after->child_count == 4u);
    assert(before->children[1].child_count && !after->children[1].child_count);
    assert(source_accounting_retained_positions(before, after) > 0u);
    assert(after->children[1].source_position == 3u &&
        after->children[2].source_position == 10u &&
        after->children[3].source_position == 13u);
    SourceAccountingProbe probe = {.program = program, .physical = 1024u, .purse = 1024u};
    PettaMachineHost host = {.context = &probe,
        .candidate_snapshot_lease = source_accounting_catalog,
        .permit_transition = source_accounting_permit};
    Atom *query = parse_one(answers, "(source-origin)");
    const PettaPlanNode *query_plan = petta_program_plan_current(program, query);
    assert(query_plan && query_plan->source_position == 1u);
    PettaMachine machine;
    assert(petta_machine_init_with_plan(&machine, &space, answers, query,
        query_plan, NULL, &host));
    size_t answer_count = 0u;
    for (;;) {
        Atom *answer = NULL;
        Bindings environment;
        PettaMachineStep step = petta_machine_next(&machine, &answer, &environment);
        if (step == PETTA_MACHINE_STEP_EXHAUSTED) {
            bindings_free(&environment);
            break;
        }
        assert(step == PETTA_MACHINE_STEP_ANSWER &&
            atom_is_symbol_id(answer, symbol_intern_cstr(g_symbols, "same")));
        answer_count++;
        bindings_free(&environment);
    }
    assert(answer_count == 2u);
    bool seen[] = {false, false};
    for (size_t i = 0u; i < probe.length; i++)
        for (size_t j = 0u; j < 2u; j++)
            seen[j] |= probe.admitted[i].source.root == roots[j] &&
                probe.admitted[i].source.position == position;
    assert(seen[0] && seen[1]);
    petta_machine_destroy(&machine);

    const size_t allowances[] = {0u, 1u, 2u, 4u, 1024u};
    const uint64_t credits[] = {0u, 1u, 2u, 4u, (uint64_t)UINT32_MAX + 8u};
    const uint32_t positions[] = {0u, 7u};
    const uint32_t costs[] = {0u, 1u, 3u, UINT32_MAX};
    uint64_t previous_query_root = 0u;
    for (size_t position = 0u; position < 2u; position++) {
        for (size_t cost = 0u; cost < 4u; cost++) {
            uint64_t charge = positions[position] ? costs[cost] : 1u;
            const PettaPlanNode plan = {.role = PETTA_PLAN_VALUE,
                .computation.control = CETTA_CONTROL_RETURN_VALUE_PLAN,
                .output = PETTA_PLAN_OUTPUT_VALUE,
                .source_position = positions[position], .source_debit = costs[cost]};
            for (size_t physical = 0u; physical < 5u; physical++) {
                for (size_t credit = 0u; credit < 5u; credit++) {
                    probe = (SourceAccountingProbe){.physical = allowances[physical],
                        .purse = credits[credit]};
                    host = (PettaMachineHost){.context = &probe,
                        .permit_transition = source_accounting_permit,
                        .admit_branch_capture = source_accounting_capture};
                    assert(petta_machine_init_with_plan(&machine, &space, answers,
                        atom_int(answers, 37), &plan, NULL, &host));
                    size_t count = 0u;
                    for (size_t attempt = 0u;; attempt++) {
                        assert(attempt < 64u);
                        Atom *answer = NULL;
                        Bindings environment;
                        PettaMachineStep step = petta_machine_next(
                            &machine, &answer, &environment);
                        bindings_free(&environment);
                        if (step == PETTA_MACHINE_STEP_EXHAUSTED)
                            break;
                        if (step == PETTA_MACHINE_STEP_ANSWER) {
                            assert(answer && answer->kind == ATOM_GROUNDED &&
                                answer->ground.gkind == GV_INT && answer->ground.ival == 37);
                            count++;
                            continue;
                        }
                        assert(step == PETTA_MACHINE_STEP_SUSPENDED && probe.blocked);
                        uint64_t spent = probe.spent;
                        CettaOwnedContinuation retained;
                        cetta_owned_continuation_init(&retained);
                        assert(capture_relational_continuation(&machine, &retained) ==
                            CETTA_CONTINUATION_READY);
                        assert(restore_relational_continuation(&machine, &retained) ==
                            CETTA_CONTINUATION_READY);
                        cetta_owned_continuation_destroy(&retained);
                        assert(petta_machine_next(&machine, &answer, &environment) ==
                            PETTA_MACHINE_STEP_SUSPENDED);
                        bindings_free(&environment);
                        assert(probe.spent == spent);
                        probe.physical = allowances[physical] ? allowances[physical] : 1u;
                        probe.purse = charge > 1u ? charge : 1u;
                    }
                    assert(count == 1u && probe.length > 1u);
                    assert(probe.admitted[0].source.position == positions[position] &&
                        probe.admitted[0].debit == charge);
                    assert(probe.admitted[0].source.root != previous_query_root);
                    previous_query_root = probe.admitted[0].source.root;
                    for (size_t index = 1u; index < probe.length; index++)
                        assert(probe.admitted[index].source.position == 0u &&
                            probe.admitted[index].debit == 1u);
                    assert(probe.spent == charge + probe.length - 1u);
                    petta_machine_destroy(&machine);
                }
            }
        }
    }
    petta_program_free(program);
    space_free(&space);
    puts("PASS: declaration origins, retained source positions and 200 independent debit/allowance controls");
}

static PettaMachineHostMode source_accounting_classify(
        void *context, Space *space, Atom *expression) {
    (void)space;
    SourceAccountingProbe *probe = context;
    return expression && expression->kind == ATOM_EXPR &&
        expression->expr.len == 2u &&
        atom_is_symbol_id(expression->expr.elems[0], probe->effect_head)
        ? PETTA_MACHINE_HOST_READY_OVERRIDE : PETTA_MACHINE_HOST_NONE;
}

static bool source_accounting_effect(
        void *context, Space *space, Arena *arena, Atom *expression,
        const Bindings *environment, OutcomeSet *outcomes,
        CettaCallOutcome *end, const CettaDelayView *delay) {
    (void)space;
    (void)environment;
    (void)delay;
    SourceAccountingProbe *probe = context;
    Atom *value = expression->expr.elems[1];
    assert(value && value->kind == ATOM_GROUNDED && value->ground.gkind == GV_INT);
    assert(probe->effect_count < sizeof(probe->effects) / sizeof(*probe->effects));
    probe->effects[probe->effect_count++] = value->ground.ival;
    Bindings empty;
    bindings_init(&empty);
    outcome_set_add(outcomes, atom_int(arena, value->ground.ival), &empty);
    *end = cetta_call_failure();
    return true;
}

/* Price the existing program-owned occurrence tree independently of the
 * machine's physical allowance. Administrative transitions retain unit cost. */
static PettaPlanNode *source_accounting_priced_plan(
        Arena *arena, const PettaPlanNode *source, uint32_t debit) {
    PettaPlanNode *plan = arena_alloc(arena, sizeof(*plan));
    *plan = *source;
    plan->source_debit = debit;
    if (source->child_count) {
        PettaPlanNode *children = arena_alloc(arena,
            sizeof(*children) * (size_t)source->child_count);
        for (CettaExprIndex index = 0u; index < source->child_count; index++)
            children[index] = *source_accounting_priced_plan(
                arena, &source->children[index], debit);
        plan->children = children;
    }
    return plan;
}

static void test_source_effect_accounting(TermUniverse *universe, Arena *answers) {
    const char *queries[] = {
        "(progn (println! 7) (println! 8) 42)",
        "(progn (println! 7) (empty) (println! 8))",
        "(let $x (println! 7) (progn (println! $x) $x))",
    };
    const int64_t expected[][2] = {{7, 8}, {7, 0}, {7, 7}};
    const size_t effect_counts[] = {2u, 1u, 2u};
    const size_t allowances[] = {0u, 1u, 4u, 1024u};
    const uint32_t debits[] = {0u, 1u, 3u};
    Space space;
    space_init_with_universe(&space, universe);
    PettaProgram *program = petta_program_new();
    assert(program);
    for (size_t query_index = 0u; query_index < 3u; query_index++) {
        Atom *query = parse_one(answers, queries[query_index]);
        const PettaPlanNode *original = petta_program_plan_current(program, query);
        assert(original && original->source_position == 1u);
        for (size_t cost = 0u; cost < 3u; cost++) {
            const PettaPlanNode *plan = source_accounting_priced_plan(
                answers, original, debits[cost]);
            for (size_t physical = 0u; physical < 4u; physical++) {
                for (size_t credit = 0u; credit < 4u; credit++) {
                    SourceAccountingProbe probe = {
                        .physical = allowances[physical], .purse = allowances[credit],
                        .effect_head = g_builtin_syms.println_bang,
                    };
                    PettaMachineHost host = {
                        .context = &probe, .permit_transition = source_accounting_permit,
                        .classify = source_accounting_classify, .classify_may_override = true,
                        .evaluate = source_accounting_effect,
                        .admit_branch_capture = source_accounting_capture,
                    };
                    PettaMachine machine;
                    assert(petta_machine_init_with_plan(&machine, &space, answers,
                        query, plan, NULL, &host));
                    size_t count = 0u;
                    for (size_t attempt = 0u;; attempt++) {
                        assert(attempt < 256u);
                        Atom *answer = NULL;
                        Bindings environment;
                        PettaMachineStep step = petta_machine_next(
                            &machine, &answer, &environment);
                        bindings_free(&environment);
                        assert(probe.effect_count <= effect_counts[query_index]);
                        for (size_t effect = 0u; effect < probe.effect_count; effect++)
                            assert(probe.effects[effect] == expected[query_index][effect]);
                        if (step == PETTA_MACHINE_STEP_EXHAUSTED)
                            break;
                        if (step == PETTA_MACHINE_STEP_ANSWER) {
                            assert(query_index != 1u && answer &&
                                answer->kind == ATOM_GROUNDED &&
                                answer->ground.gkind == GV_INT &&
                                answer->ground.ival == (query_index == 2u ? 7 : 42));
                            count++;
                            continue;
                        }
                        assert(step == PETTA_MACHINE_STEP_SUSPENDED && probe.blocked);
                        uint64_t spent = probe.spent;
                        size_t effects = probe.effect_count;
                        CettaOwnedContinuation retained;
                        cetta_owned_continuation_init(&retained);
                        assert(capture_relational_continuation(&machine, &retained) ==
                            CETTA_CONTINUATION_READY);
                        assert(restore_relational_continuation(&machine, &retained) ==
                            CETTA_CONTINUATION_READY);
                        cetta_owned_continuation_destroy(&retained);
                        assert(petta_machine_next(&machine, &answer, &environment) ==
                            PETTA_MACHINE_STEP_SUSPENDED);
                        bindings_free(&environment);
                        assert(probe.spent == spent && probe.effect_count == effects);
                        probe.physical = allowances[physical] ? allowances[physical] : 1u;
                        probe.purse = allowances[credit] > debits[cost]
                            ? allowances[credit] : debits[cost] ? debits[cost] : 1u;
                    }
                    assert(count == (query_index != 1u));
                    assert(probe.effect_count == effect_counts[query_index]);
                    uint64_t invoice = 0u;
                    for (size_t index = 0u; index < probe.length; index++)
                        invoice += probe.admitted[index].source.position ? debits[cost] : 1u;
                    assert(probe.spent == invoice);
                    petta_machine_destroy(&machine);
                }
            }
        }
    }
    petta_program_free(program);
    space_free(&space);
    puts("PASS: 144 priced-source effect, failure and binding continuations preserve independent budgets");
}

/* Compare the actual admitted schedule across slices. Query roots are
 * fresh; declaration roots retain their identity within this program. */
static void source_segment_same_receipts(const CettaSourceStep *first,
        const CettaSourceStep *later, size_t count) {
    for (size_t index = 0u; index < count; index++) {
        assert(first[index].phase == later[index].phase &&
            first[index].debit == later[index].debit &&
            first[index].source.position == later[index].source.position &&
            first[index].source.debit == later[index].source.debit);
        bool first_query = first[index].source.root == first[0].source.root;
        bool later_query = later[index].source.root == later[0].source.root;
        assert(first_query == later_query);
        if (!first_query)
            assert(first[index].source.root == later[index].source.root);
    }
}

static bool source_segment_activation_admitted(void *context, Space *space,
        SymbolId head, CettaExprLen arity) {
    (void)context;
    bool defined = false, dynamic = false;
    return space_query_static_effect_for_head(space, head, &defined, &dynamic) ==
        CETTA_GSLT_QUERY_EFFECT_PURE && defined && !dynamic &&
        space_head_call_untyped(space, head, arity);
}

static bool source_segment_bind_wake(void *context, Arena *arena,
        Atom *expression, Atom *expected, const Bindings *environment,
        OutcomeSet *outcomes, bool *recognized, CettaCallOutcome *end,
        const CettaDelayView *delay) {
    (void)expected; (void)delay;
    SourceAccountingProbe *probe = context;
    assert(expression && expression->kind == ATOM_EXPR && expression->expr.len == 2u);
    Atom *predicate = expression->expr.elems[1];
    assert(predicate && predicate->kind == ATOM_EXPR && predicate->expr.len == 2u);
    Atom *goal = predicate->expr.elems[1];
    assert(goal && goal->kind == ATOM_EXPR && goal->expr.len == 2u);
    Atom *variable = goal->expr.elems[1];
    Bindings next;
    bindings_init(&next);
    bindings_clone(&next, environment);
    assert(variable->kind == ATOM_VAR &&
        bindings_add_var(&next, variable, atom_int(arena, 1)));
    outcome_set_add(outcomes, atom_bool(arena, true), &next);
    bindings_free(&next);
    probe->effect_count++;
    *recognized = true;
    *end = cetta_call_failure();
    return true;
}

static bool source_segment_true(void *context, Space *space, Arena *arena,
        const CettaInvocation *invocation, Atom *source_call,
        CettaCallOutcome *outcome) {
    (void)space;
    (void)source_call;
    CettaExprLen arity = 0u;
    if (!cetta_invocation_arity(invocation, &arity) || arity != 1u ||
        !atom_is_symbol(invocation->head.skeleton, "wake-truth") ||
        !cetta_invocation_argument(invocation, 0u).skeleton ||
        cetta_invocation_argument(invocation, 0u).skeleton->kind != ATOM_GROUNDED)
        return false;
    ((SourceAccountingProbe *)context)->condition_entries++;
    *outcome = cetta_call_completed_value(atom_bool(arena, true));
    return true;
}

static bool source_segment_activation_enabled(void) {
    const char *activation = getenv("CETTA_PETTA_EQUATION_BODY_ACTIVATION");
    const char *reference = getenv("CETTA_PETTA_EQUATION_BODY_ACTIVATION_REFERENCE");
    return (!activation || (activation[0] &&
        strcmp(activation, "0") && strcmp(activation, "false") &&
        strcmp(activation, "off"))) && (!reference || !reference[0] ||
        !strcmp(reference, "0") || !strcmp(reference, "false") ||
        !strcmp(reference, "off"));
}

/* Source credit does not certify the absence of scheduling work. A dormant
 * watch or retained owner keeps canonical boundaries; draining reopens them. */
static void test_unmetered_delayed_segments(TermUniverse *universe,
        Arena *persistent, Arena *answers) {
#if CETTA_BUILD_WITH_RUNTIME_STATS
    bool stats_enabled = cetta_runtime_stats_is_enabled();
    cetta_runtime_stats_enable();
#endif
    const char *bodies[] = {
        "(let $x 7 (if (== $y 1) yes no))",
        "(let* (($x 7)) (if (== $y 1) yes no))",
        "(if (== 1 1) (if (== $y 1) yes no) impossible)",
        "(if (wake-truth 1) (if (== $y 1) yes no) impossible)",
    };
    bool activation_enabled = source_segment_activation_enabled();
    unsigned checks = 0u;
    for (unsigned fixture = 0u; fixture < 4u; fixture++) {
        Space space;
        space_init_with_universe(&space, universe);
        PettaProgram *program = petta_program_new();
        assert(program);
        add_compiled_program_equation(program, &space, persistent,
            "(= (wake-truth $value) True)");
        char definition[240];
        snprintf(definition, sizeof(definition), "(= (wake-dependent $x $y) %s)", bodies[fixture]);
        add_compiled_program_equation(program, &space, persistent, definition);
        for (unsigned context = 0u; context < 4u; context++)
        for (unsigned unlimited = 0u; unlimited < 2u; unlimited++) {
            Atom *query = parse_one(answers, "(wake-dependent $trigger $later)");
            const PettaPlanNode *plan = petta_program_plan_current(program, query);
            SourceAccountingProbe probe = {.program = program};
            PettaMachineHost host = {.context = &probe,
                .candidate_snapshot_lease = source_accounting_catalog,
                .equation_activation_relation_admissible = source_segment_activation_admitted,
                .extension_call = source_segment_bind_wake,
                .execute_prepared_pure_call = source_segment_true,
                .retain_query_variable_identity = true,
                .unlimited_transition_budget = unlimited != 0u};
            PettaMachine machine;
            assert(petta_machine_init_with_plan(&machine, &space, answers, query, plan, NULL, &host));
            if (context) {
                CettaDelayService *service = cetta_delay_service_new();
                assert(service);
                if (context == 2u) {
                    unsigned initial = 1u;
                    void *state = source_owner_clone(&initial);
                    assert(state && cetta_delay_owner_install(service, &source_owner_ops, state));
                } else {
                    Atom *later = query->expr.elems[2];
                    Atom *wake = atom_expr2(answers, atom_symbol(answers, "bind-later"), later);
                    VarId watched = context == 3u ? query->expr.elems[1]->var_id : fresh_var_id();
                    assert(cetta_delay_suspend(service, 0u, CETTA_DELAY_CLIENT_PROLOG,
                        wake, &watched, 1u, context == 3u && fixture >= 2u));
                }
                assert(petta_machine_inherit_delayed_goals(&machine, service));
                cetta_delay_service_free(service);
            }
#if CETTA_BUILD_WITH_RUNTIME_STATS
            CettaRuntimeStats before, after;
            cetta_runtime_stats_snapshot(&before);
#endif
            Atom *answer = NULL;
            Bindings environment;
            assert(petta_machine_next(&machine, &answer, &environment) == PETTA_MACHINE_STEP_ANSWER);
            Atom *value = bindings_apply_if_vars(&environment, answers, answer);
            assert(atom_is_symbol(value, context == 3u ? "yes" : "no") &&
                probe.effect_count == (context == 3u));
            bindings_free(&environment);
            assert(petta_machine_next(&machine, &answer, &environment) == PETTA_MACHINE_STEP_EXHAUSTED);
            bindings_free(&environment);
            /* The ordinary caller's dormant watch/owner blocks native entry.
             * A certified activation retains that context in its caller. */
            size_t expected_entries = fixture == 3u && unlimited &&
                (activation_enabled || context == 0u || context == 3u);
            if (probe.condition_entries != expected_entries)
                fprintf(stderr, "condition entry fixture=%u context=%u unlimited=%u activation=%u actual=%zu expected=%zu\n",
                    fixture, context, unlimited, activation_enabled,
                    probe.condition_entries, expected_entries);
            assert(probe.condition_entries == expected_entries);
#if CETTA_BUILD_WITH_RUNTIME_STATS
            cetta_runtime_stats_snapshot(&after);
            const CettaRuntimeCounter segments[] = {
                CETTA_RUNTIME_COUNTER_PETTA_BODY_RESUME_SEGMENT_COMMIT,
                CETTA_RUNTIME_COUNTER_PETTA_IF_RESUME_SEGMENT_COMMIT,
                CETTA_RUNTIME_COUNTER_PETTA_ACTIVATION_TAIL_SEGMENT_COMMIT};
            uint64_t committed = 0u;
            for (unsigned i = 0u; i < 3u; i++)
                committed += after.counters[segments[i]] - before.counters[segments[i]];
            if (context == 1u || context == 2u)
                assert(!committed);
            else if (activation_enabled && unlimited && (fixture < 2u || context == 0u) &&
                     !getenv("CETTA_PETTA_BODY_RESUME_SEGMENT_REFERENCE") &&
                     !getenv("CETTA_PETTA_IF_RESUME_SEGMENT_REFERENCE") &&
                     !getenv("CETTA_PETTA_ACTIVATION_TAIL_SEGMENT_REFERENCE"))
                if (!committed) {
                    fprintf(stderr, "segment admission fixture=%u context=%u unlimited=%u\n",
                        fixture, context, unlimited);
                    assert(committed);
                }
#endif
            petta_machine_destroy(&machine);
            checks++;
        }
        petta_program_free(program);
        space_free(&space);
    }
#if CETTA_BUILD_WITH_RUNTIME_STATS
    if (!stats_enabled)
        cetta_runtime_stats_disable();
#endif
    printf("PASS: %u retained-context caller segments preserve scheduling admission and draining\n", checks);
}

static void test_metered_body_segments(TermUniverse *universe, Arena *persistent,
        Arena *answers, bool receipts) {
    const char *bodies[] = {
        "(let $v (meter-leaf $x) (let $p (Pair $v $v) $p))",
        "(let 7 (meter-leaf $x) (Pair 7 7))",
        "(let $v (meter-leaf $x) (empty))",
    };
    const int64_t effects[][3] = {{7, 7, 9}, {7, 7, 0}, {7, 0, 0}};
    const size_t counts[] = {3u, 2u, 1u};
    const size_t answers_count[] = {3u, 2u, 0u};
    const size_t allowances[] = {0u, 1u, 2u, 64u, 1024u};
    const uint32_t debits[] = {0u, 1u, 3u};
    unsigned checks = 0u;
#if CETTA_BUILD_WITH_RUNTIME_STATS
    CettaRuntimeStats initial, final;
    bool stats_enabled = cetta_runtime_stats_is_enabled();
    cetta_runtime_stats_enable();
    cetta_runtime_stats_snapshot(&initial);
#endif
    for (size_t fixture = 0u; fixture < 3u; fixture++)
    for (size_t cost = 0u; cost < 3u; cost++) {
        Space space;
        space_init_with_universe(&space, universe);
        PettaProgram *program = petta_program_new();
        assert(program);
        char root[320];
        snprintf(root, sizeof(root), "(= (metered-body $x) %s)", bodies[fixture]);
        const char *definitions[] = {"(= (meter-leaf $x) 7)", "(= (meter-leaf $x) 7)",
            "(= (meter-leaf $x) 9)", root};
        for (size_t index = 0u; index < sizeof(definitions) / sizeof(*definitions); index++) {
            Atom *equation = parse_one(persistent, definitions[index]);
            const PettaPlanNode *authored = petta_program_plan_dynamic_add(program, equation);
            assert(authored);
            const PettaPlanNode *priced = source_accounting_priced_plan(persistent, authored, debits[cost]);
            space_add(&space, equation);
            assert(petta_program_note_add(program, &space,
                space_get_at64(&space, space_length64(&space) - 1u), priced));
        }
        Atom *query = parse_one(answers, fixture == 2u
            ? "(progn (println! 7) (metered-body $input))"
            : "(let (Pair $first $second) (metered-body $input) (let $_ (println! $first) (Pair $first $second)))");
        const PettaPlanNode *query_plan = source_accounting_priced_plan(answers,
            petta_program_plan_current(program, query), debits[cost]);
        CettaSourceStep reference[2][512];
        size_t reference_len[2] = {0u, 0u};
        for (size_t physical = 5u; physical-- > 0u;)
        for (size_t credit = 5u; credit-- > 0u;)
        for (unsigned cancellation = 0u; cancellation < 2u; cancellation++)
        for (unsigned delayed = 0u; delayed < 2u; delayed++) {
            SourceAccountingProbe probe = {.program = program,
                .physical = allowances[physical], .purse = allowances[credit],
                .cancel_after_effect = cancellation != 0u,
                .effect_head = g_builtin_syms.println_bang};
            PettaMachineHost host = {.context = &probe,
                .candidate_snapshot_lease = source_accounting_catalog,
                .equation_activation_relation_admissible = source_segment_activation_admitted,
                .permit_transition = source_accounting_permit,
                .classify = source_accounting_classify, .classify_may_override = true,
                .evaluate = source_accounting_effect,
                .admit_branch_capture = source_accounting_capture};
            PettaMachine machine;
            assert(petta_machine_init_with_plan(&machine, &space, answers, query,
                query_plan, NULL, &host));
            if (delayed) {
                CettaDelayService *service = cetta_delay_service_new();
                VarId pending = fresh_var_id();
                assert(service && cetta_delay_suspend(service, 0u, CETTA_DELAY_CLIENT_PROLOG,
                    atom_symbol(answers, "pending-source-control"), &pending, 1u, false));
                assert(petta_machine_inherit_delayed_goals(&machine, service));
                cetta_delay_service_free(service);
            }
#if CETTA_BUILD_WITH_RUNTIME_STATS
            CettaRuntimeStats before_run, after_run;
            cetta_runtime_stats_snapshot(&before_run);
#endif
            size_t seen = 0u;
            for (unsigned attempt = 0u;; attempt++) {
                assert(attempt < 2048u);
                Atom *answer = NULL;
                Bindings environment;
                PettaMachineStep step = petta_machine_next(&machine, &answer, &environment);
                if (step == PETTA_MACHINE_STEP_ANSWER) {
                    assert(seen < answers_count[fixture]);
                    Atom *value = bindings_apply_if_vars(&environment, answers, answer);
                    char expected[64];
                    int64_t item = effects[fixture][seen];
                    snprintf(expected, sizeof(expected), "(Pair %lld %lld)",
                        (long long)item, (long long)item);
                    assert(value && atom_alpha_eq(value, parse_one(answers, expected)));
                    seen++;
                }
                bindings_free(&environment);
                assert(probe.effect_count <= counts[fixture]);
                for (size_t index = 0u; index < probe.effect_count; index++)
                    assert(probe.effects[index] == effects[fixture][index]);
                if (step == PETTA_MACHINE_STEP_EXHAUSTED)
                    break;
                if (step == PETTA_MACHINE_STEP_ANSWER)
                    continue;
                assert(step == PETTA_MACHINE_STEP_SUSPENDED && probe.blocked);
                uint64_t spent = probe.spent;
                size_t done = probe.effect_count, admitted = probe.length;
                CettaOwnedContinuation saved;
                cetta_owned_continuation_init(&saved);
                CettaContinuationStatus captured = capture_relational_continuation(&machine, &saved);
                if (delayed) {
                    /* This external snapshot API cannot transport the live
                     * solver. Refusal must leave the resident caller usable. */
                    assert(captured == CETTA_CONTINUATION_UNSUPPORTED);
                } else {
                    assert(captured == CETTA_CONTINUATION_READY);
                    assert(restore_relational_continuation(&machine, &saved) == CETTA_CONTINUATION_READY);
                }
                cetta_owned_continuation_destroy(&saved);
                assert(petta_machine_next(&machine, &answer, &environment) == PETTA_MACHINE_STEP_SUSPENDED);
                bindings_free(&environment);
                assert(probe.spent == spent && probe.effect_count == done && probe.length == admitted);
                probe.physical = allowances[physical] ? allowances[physical] : 1u;
                probe.purse = allowances[credit] > debits[cost] ? allowances[credit]
                    : debits[cost] ? debits[cost] : 1u;
                if (probe.effect_count)
                    probe.cancel_after_effect = false;
            }
            assert(seen == answers_count[fixture] && probe.effect_count == counts[fixture]);
            if (physical == 4u && credit == 4u && !cancellation) {
                reference_len[delayed] = probe.length;
                memcpy(reference[delayed], probe.admitted,
                    reference_len[delayed] * sizeof(reference[delayed][0]));
                if (receipts && !delayed) {
                    uint64_t roots[512];
                    size_t root_count = 0u;
                    printf("source-segment %zu %u", fixture, debits[cost]);
                    for (size_t i = 0u; i < reference_len[delayed]; i++) {
                        size_t root = 0u;
                        for (; root < root_count; root++)
                            if (roots[root] == reference[delayed][i].source.root) break;
                        if (root == root_count) roots[root_count++] = reference[delayed][i].source.root;
                        printf(" %u/%zu/%u/%llu", (unsigned)reference[delayed][i].phase, root,
                            reference[delayed][i].source.position, (unsigned long long)reference[delayed][i].debit);
                    }
                    putchar('\n');
                }
            }
            assert(reference_len[delayed] == probe.length);
            source_segment_same_receipts(reference[delayed], probe.admitted,
                reference_len[delayed]);
            uint64_t invoice = 0u;
            for (size_t index = 0u; index < probe.length; index++)
                invoice += probe.admitted[index].source.position ? debits[cost] : 1u;
            assert(invoice == probe.spent);
            PettaMachineStats stats;
            assert(petta_machine_stats(&machine, &stats) && stats.transitions);
            size_t compute_visits = 0u;
            for (size_t i = 0u; i < probe.length; i++)
                compute_visits += probe.admitted[i].phase == CETTA_SOURCE_COMPUTE;
            assert(stats.transitions == compute_visits);
#if CETTA_BUILD_WITH_RUNTIME_STATS
            cetta_runtime_stats_snapshot(&after_run);
            if (delayed || getenv("CETTA_PETTA_BODY_RESUME_SEGMENT_REFERENCE"))
                assert(after_run.counters[CETTA_RUNTIME_COUNTER_PETTA_BODY_RESUME_SEGMENT_COMMIT] ==
                    before_run.counters[CETTA_RUNTIME_COUNTER_PETTA_BODY_RESUME_SEGMENT_COMMIT]);
#endif
            petta_machine_destroy(&machine);
            checks++;
        }
        petta_program_free(program);
        space_free(&space);
    }
#if CETTA_BUILD_WITH_RUNTIME_STATS
    cetta_runtime_stats_snapshot(&final);
    uint64_t committed = final.counters[CETTA_RUNTIME_COUNTER_PETTA_BODY_RESUME_SEGMENT_COMMIT] -
        initial.counters[CETTA_RUNTIME_COUNTER_PETTA_BODY_RESUME_SEGMENT_COMMIT];
    if (getenv("CETTA_PETTA_BODY_RESUME_SEGMENT_REFERENCE"))
        assert(!committed);
    else {
        if (!committed)
            fprintf(stderr, "metered segments attempted=%llu declined=%llu activation=%llu\n",
                (unsigned long long)(final.counters[CETTA_RUNTIME_COUNTER_PETTA_BODY_RESUME_SEGMENT_ATTEMPT] - initial.counters[CETTA_RUNTIME_COUNTER_PETTA_BODY_RESUME_SEGMENT_ATTEMPT]),
                (unsigned long long)(final.counters[CETTA_RUNTIME_COUNTER_PETTA_BODY_RESUME_SEGMENT_DECLINE] - initial.counters[CETTA_RUNTIME_COUNTER_PETTA_BODY_RESUME_SEGMENT_DECLINE]),
                (unsigned long long)(final.counters[CETTA_RUNTIME_COUNTER_PETTA_EQUATION_ACTIVATION_PLAN_ADMITTED] - initial.counters[CETTA_RUNTIME_COUNTER_PETTA_EQUATION_ACTIVATION_PLAN_ADMITTED]));
        assert(committed);
    }
    if (!stats_enabled)
        cetta_runtime_stats_disable();
#endif
    printf("PASS: %u metered caller segments preserve source receipts, independent slices, cancellation and effects\n", checks);
}

typedef struct {
    size_t attempts;
    size_t accepted;
    size_t refusal_queries;
    bool stable_refusal;
} CalleeAdmissionProbe;

static bool callee_admission_declined(void *context, Space *space,
        SymbolId head, CettaExprLen arity) {
    (void)space;
    CalleeAdmissionProbe *probe = context;
    assert(head == symbol_intern_cstr(g_symbols, "callee-admission-loop") && arity == 2u);
    probe->refusal_queries++;
    return probe->stable_refusal;
}

static bool callee_admission_execute(void *context, Space *space, Arena *arena,
        SymbolId head, Atom *const *arguments, uint32_t arity,
        CettaCallOutcome *outcome) {
    (void)space;
    (void)arena;
    CalleeAdmissionProbe *probe = context;
    assert(head == symbol_intern_cstr(g_symbols, "callee-admission-loop") && arity == 2u);
    assert(!atom_has_vars(arguments[0]) && !atom_has_vars(arguments[1]));
    probe->attempts++;
    if (arguments[1]->kind == ATOM_GROUNDED &&
        arguments[1]->ground.gkind == GV_INT && arguments[1]->ground.ival == 13)
        return false;
    probe->accepted++;
    *outcome = cetta_call_completed_value(arguments[1]);
    return true;
}

static void test_callee_admission_scope(TermUniverse *universe, Arena *source) {
    Space space;
    space_init_with_universe(&space, universe);
    PettaProgram *program = petta_program_new();
    assert(program);
    add_compiled_program_equation(program, &space, source,
        "(= (callee-admission-loop $n $x) (if (== $n 0) $x (callee-admission-loop (- $n 1) $x)))");
    add_compiled_program_equation(program, &space, source,
        "(= (callee-admission-bridge $x) (progn (callee-admission-loop 0 $x) (callee-admission-loop 0 7)))");
    const char *reason = NULL;
    CettaOpenEquationProgram *compiled = cetta_open_equation_program_compile(
        program, &space, symbol_intern_cstr(g_symbols, "callee-admission-bridge"),
        1u, NULL, &reason);
    if (!compiled) fprintf(stderr, "callee admission compile: %s\n", reason);
    assert(compiled);
    for (unsigned mode = 0u; mode < 3u; mode++)
    for (unsigned repeat = 0u; repeat < 2u; repeat++) {
        Arena answers;
        arena_init(&answers);
        CalleeAdmissionProbe probe = {.stable_refusal = mode == 2u && repeat == 0u};
        CettaOpenEquationRuntime runtime = {
            .context = &probe, .execute_pure_relation = callee_admission_execute,
            .pure_relation_declined = callee_admission_declined,
        };
        Atom *open = mode == 1u ? atom_int(source, 13)
            : atom_var_with_id(source, "$open-admission", fresh_var_id());
        Atom *arguments[] = {open};
        Atom *const *query_vars = mode == 1u ? NULL : arguments;
        CettaOpenEquationCursor *cursor = cetta_open_equation_cursor_open(
            compiled, &answers, arguments, 1u, NULL, query_vars,
            mode == 1u ? 0u : 1u, &runtime);
        assert(cursor);
        CettaCallOutcome returned = cetta_call_failure();
        assert(cetta_open_equation_cursor_next(cursor, query_vars, &returned, NULL) ==
            CETTA_OPEN_EQUATION_ANSWER);
        assert(returned.kind == CETTA_CALL_VALUE &&
            returned.result_form == CETTA_CALL_RESULT_COMPLETED_VALUE &&
            atom_eq(returned.term, atom_int(&answers, 7)));
        assert(probe.attempts == (probe.stable_refusal ? 0u : mode == 1u ? 2u : 1u));
        assert(probe.accepted == !probe.stable_refusal && probe.refusal_queries == 2u);
        assert(cetta_open_equation_cursor_next(cursor, query_vars, &returned, NULL) ==
            CETTA_OPEN_EQUATION_EXHAUSTED);
        cetta_open_equation_cursor_close(cursor);
        arena_free(&answers);
    }
    cetta_open_equation_program_release(compiled);
    petta_program_free(program);
    space_free(&space);
    puts("PASS: six callee admission controls preserve input-local refusal and current owner authority");
}

int main(int argc, char **argv) {
    bool worker_only = argc == 2 && strcmp(argv[1], "--worker-ownership") == 0;
    bool resume_only = argc == 2 && strcmp(argv[1], "--resume-contract") == 0;
    bool arity_only = argc == 2 && strcmp(argv[1], "--arity-contract") == 0;
    bool transient_only = argc == 2 && strcmp(argv[1], "--transient-plans") == 0;
    bool native_only = argc == 2 && strcmp(argv[1], "--native-return") == 0;
    bool safety_only = argc == 2 && strcmp(argv[1], "--safety-catalog") == 0;
    bool revision_only = argc == 2 && strcmp(argv[1], "--revision-views") == 0;
    bool source_only = argc == 2 && strcmp(argv[1], "--source-accounting") == 0;
    bool admission_only = argc == 2 && strcmp(argv[1], "--callee-admission") == 0;
    bool catalog_only = argc == 2 && strcmp(argv[1], "--catalog-append") == 0;
    bool segments_only = argc == 2 && strcmp(argv[1], "--source-segments") == 0;
    bool collection_only = argc == 2 && strcmp(argv[1], "--collection-offers") == 0;
    bool ledger_only = argc == 2 && strcmp(argv[1], "--semantic-ledger") == 0;
    if (argc != 1 && !ledger_only && !worker_only && !resume_only && !arity_only && !native_only && !source_only && !admission_only && !catalog_only && !segments_only && !collection_only && !safety_only && !revision_only && !transient_only) {
        fputs("usage: test_petta_search_machine [--worker-ownership|--resume-contract|--arity-contract|--transient-plans|--native-return|--safety-catalog|--revision-views|--source-accounting|--callee-admission|--catalog-append|--source-segments|--collection-offers|--semantic-ledger]\n", stderr);
        return 2;
    }
    Arena persistent;
    Arena answers;
    TermUniverse universe;
    Space space;
    SymbolTable symbols;
    VarInternTable variables;

    arena_init(&persistent);
    arena_set_runtime_kind(
        &persistent, CETTA_ARENA_RUNTIME_KIND_PERSISTENT);
    arena_init(&answers);
    arena_set_runtime_kind(
        &answers, CETTA_ARENA_RUNTIME_KIND_EVAL);
    term_universe_init(&universe);
    term_universe_set_persistent_arena(&universe, &persistent);
    symbol_table_init(&symbols);
    symbol_table_init_builtins(&symbols, &g_builtin_syms);
    var_intern_init(&variables);
    g_symbols = &symbols;
    g_var_intern = &variables;
    test_native_argument_observation();
    if (collection_only || argc == 1) {
        test_interleaved_collection_offers();
        test_tiny_collection_policy_offers();
    }
    if (collection_only)
        goto release_owners;
    if (ledger_only) {
        test_program_analysis_sidecar_interop(&universe, &persistent, &answers);
        goto release_owners;
    }
    if (revision_only) {
        test_program_revision_view_transport(&universe, &persistent);
        test_program_private_catalog_scope(&universe, &persistent);
        test_program_transferred_roles(&universe, &persistent);
        test_private_transient_value_isolation(&universe, &persistent);
        goto release_owners;
    }
    if (transient_only) {
        test_transient_value_plan_lifetime();
        test_transient_plan_keys_own_their_storage();
        goto release_owners;
    }
    if (safety_only) {
        test_program_case_safety_projection(&universe, &persistent);
        test_program_safety_foreign_callability(&universe, &persistent);
        test_program_safety_cache_scope(&universe, &persistent);
        goto release_owners;
    }
    if (segments_only) {
        test_unmetered_delayed_segments(&universe, &persistent, &answers);
        test_metered_body_segments(&universe, &persistent, &answers, true);
        goto release_owners;
    }
    if (catalog_only) {
        test_notified_catalog_append(&universe, &persistent);
        test_unnotified_catalog_append(&universe, &persistent);
        goto release_owners;
    }
    if (admission_only) {
        test_callee_admission_scope(&universe, &persistent);
        goto release_owners;
    }
    if (native_only) {
        test_compiled_native_returns(&universe, &persistent);
        test_entered_service_returns(&universe, &persistent);
        goto release_owners;
    }
    if (arity_only) {
        test_type_call_arity(&answers);
        test_type_call_facts(&answers);
        test_preparation_installation_contract(&universe, &persistent, &answers);
        goto release_owners;
    }
    if (worker_only) {
        test_worker_session_decisions(&answers);
        goto release_owners;
    }
    test_count_binder_visibility(&universe, &persistent, &answers);
    test_source_accounting(&universe, &persistent, &answers);
    test_delayed_source_admission(&universe, &answers);
    test_source_effect_accounting(&universe, &answers);
    test_unmetered_delayed_segments(&universe, &persistent, &answers);
    test_metered_body_segments(&universe, &persistent, &answers, false);
    test_callee_admission_scope(&universe, &persistent);
    if (source_only || safety_only || revision_only)
        goto release_owners;
    test_resume_contract(&universe, &answers);
    if (resume_only)
        goto release_owners;
    test_transient_value_plan_lifetime();
    test_transient_plan_keys_own_their_storage();
    test_type_policy_component(&answers);
    test_type_bound_rows(&answers);
    test_type_fact_reuse(&answers);
    test_type_fact_warm_boundary();
    test_type_fact_request_transport();
    test_type_fact_retention();
    test_type_frame_exhaustion(&answers);
    test_type_stack_exhaustion();
    test_type_call_arity(&answers);
    test_type_call_facts(&answers);
    assert_type_pure_symbol_facts();
    puts("PASS: type-pure grounded symbol facts");
    test_search_context_checkpoint_capabilities();
    test_choice_collection_retry_threshold();
    test_flat_fold_overlay_admission(&answers);
    test_native_runtime_named_arity();
    test_semantic_form_facts();
    test_program_metadata_projection(&answers, &universe);
    test_program_callability_head_kinds(&answers);
    test_compiled_graph_transport(&universe, &persistent);
    test_compiled_return_provenance(&universe, &persistent);
    test_compiled_stable_host_answer(&universe, &persistent);
    test_compiled_native_returns(&universe, &persistent);
    test_entered_service_returns(&universe, &persistent);
    test_compiled_borrowed_suffix(&universe, &persistent);
    test_compiled_dependency_appends(&universe, &persistent);
    test_compiled_type_guard_protocol(&universe, &persistent);
    test_compiled_builtin_entry(&universe, &persistent);
    test_compiled_comparison_entry(&universe, &persistent);
    test_compiled_builtin_entry_binders(&universe, &persistent);
    test_compiled_entry_joins(&universe, &persistent);
    test_compiled_host_read_observations(&universe, &persistent);
    test_compiled_terminal_host(&universe, &persistent);
    test_program_case_safety_projection(&universe, &persistent);
    test_program_safety_foreign_callability(&universe, &persistent);
    test_program_safety_cache_scope(&universe, &persistent);
    frame_prefix_transitions(&persistent);
    space_init_with_universe(&space, &universe);

    test_library_context_initialization();
    test_worker_session_decisions(&answers);
    test_plain_scalar_truth_dispatch(&answers);
    test_typing_operator_identity();
    test_analysis_capability_contract(&space, &answers);
    test_preparation_installation_contract(&universe, &persistent, &answers);
    test_direct_authority_identity_contract();
    test_direct_source_binding_contract();
    test_sequence_projection_views(&persistent);
    test_boundary_requirement_calculus(&universe, &persistent);
    test_inferred_signature_authority_provenance(
        &universe, &answers);
    test_declaration_authority_parity(&universe, &answers);
    test_analysis_authority_retry(&space, &answers);
    test_relational_obligation_guard_gc(
        &space, &persistent, &answers);
    test_controller_batch_ranker();
    test_continuation_ownership_without_census();
    test_continuation_hub_atomic_reclamation();
    test_observation_frozen_environment(&answers);
    test_observation_indexed_control_plan();
    test_branch_capture_algebra();
    test_owned_equation_continuation_roundtrip(
        &space, &persistent, &answers);
    test_owned_continuation_transfer(&space, &persistent, &answers);
    test_owned_continuation_carrier_transfer(&space, &persistent, &answers);
    test_owned_resource_transfer(&space);
    test_owned_operation_view(&answers);
    test_owned_operation_source_role(&space, &answers);
    test_owned_operation_permit(&space, &persistent, &answers);
    test_operation_pause_control(&space, &persistent, &answers);
    test_owned_superpose_partition(&space, &answers);
    test_relational_frontier_expansion(
        &space, &persistent, &answers);
    test_nested_frontier_partition(&space, &persistent, &answers);
    test_fifo_starvation_and_duplicate_canaries(
        &space, &persistent, &answers);
    test_selection_automaton_lane_recurrence();
    test_whistle_embedding_and_ambient_monitor(&answers);
    test_act_profile_memory();
    test_act_incremental_compression();

    test_native_residual_typecheck(
        &space, &persistent, &answers);

    test_constructor_slot_frame_plans(
        &universe, &persistent, &answers);
    test_elaborated_functional_pattern_plan(&universe, &persistent, &answers);
    test_unknown_cons_fact_falls_back(
        &universe, &persistent, &answers);
    test_alpha_reconciled_slot_authority(
        &universe, &persistent, &answers);
    test_program_head_occurrence_index(
        &universe, &persistent);
    test_notified_catalog_append(&universe, &persistent);
    test_unnotified_catalog_append(&universe, &persistent);
    test_program_equation_template_c0(
        &universe, &persistent);
    test_open_pattern_support_certificate(
        &universe, &persistent);
    test_compiled_equation_guard_pruning(
        &universe, &persistent, &answers);
    test_activated_empty_authority(&universe, &persistent, &answers);
    test_program_wide_occurrence_reconciliation(
        &universe, &persistent);
    test_program_revision_view_transport(
        &universe, &persistent);
    test_program_private_catalog_scope(&universe, &persistent);
    test_program_transferred_roles(&universe, &persistent);
    test_private_transient_value_isolation(&universe, &persistent);
    test_program_analysis_sidecar_interop(
        &universe, &persistent, &answers);
    test_typed_data_purity_boundary(
        &universe, &persistent);
    test_compiled_module_view_callability(&universe, &persistent);
    test_evaluator_neutral_structural_equation_classification(
        &universe, &persistent);
    test_match_decision_cache_entry_authority(
        &universe, &persistent, &answers);
    test_match_decision_callability_authority_receipt(
        &universe, &persistent, &answers);
    test_match_decision_verification_receipt_revision(
        &universe, &persistent, &answers);
    test_deep_typecheck_source_rewrites(&universe);
    test_shared_value_observation();
    test_improper_value_observation();
    test_deep_cons_semantics(&answers);
    test_logical_cons_binding_views(&answers);
    test_lowered_head_epoch_views(&answers);
    test_contextual_cons_values(&answers);
    test_answer_materialization_boundaries(
        &space, &persistent, &answers);
    test_logical_list_cursor_boundaries(&answers);
    test_private_variant_summary(&answers);
    test_binding_prefix_factoring(&answers);
    test_activation_epoch_suffix_application(&answers);
    test_lexical_free_variable_projection(&answers);
    test_reachable_binding_projection(&answers);
    test_host_environment_projection(&space, &answers);
    test_declined_intrinsic_host_dispatch(&space, &answers);
    test_quoted_result_override(&space, &answers);
    test_deep_callable_detection(
        &space, &persistent, &answers);
    test_root_context_identity_import(&space, &persistent, &answers);
    test_specializer_capacity_fallback(
        &space, &persistent, &answers);
    test_deep_functional_match_pattern(
        &space, &persistent, &answers);
    test_deterministic_equation_elision(
        &space, &persistent, &answers);
    test_equation_slot_admission_boundary(
        &space, &persistent, &answers);
    test_ground_boolean_choice_elision(
        &space, &answers);
    test_cons_shape_equation_index(
        &space, &persistent, &answers);
    test_nested_equation_shape_index(
        &space, &persistent, &answers);
    test_argument_index_before_unification(
        &space, &persistent, &answers);
    test_choice_continuation_trail(
        &space, &persistent, &answers);
    test_deterministic_heap_collection(
        &space, &persistent, &answers);
    test_choice_binding_compaction(
        &space, &persistent, &answers);
    test_choice_major_payloads(&space, &persistent, &answers);
    test_plain_host_plan_snapshot();
    test_marked_goal_trail_compaction(
        &space, &persistent, &answers);
    test_checkpoint_goal_writes(
        &space, &persistent, &answers);

    add_equation(&space, &persistent, "(= (f 1) one)");
    add_equation(&space, &persistent, "(= (f 1) uno)");
    add_equation(&space, &persistent, "(= (f 1) uno)");
    test_machine_query_visible_projection(
        &space, &persistent, &answers);
    test_collection_return_capture(
        &space, &persistent, &answers);
    test_ground_slg_tables(
        &space, &persistent, &answers);
    test_table_hash_domains(&persistent);
    const char *ordered[] = {"one", "uno", "uno"};
    expect_answers(&space, &answers, "(f 1)", ordered, 3u);
#if CETTA_BUILD_WITH_RUNTIME_STATS
    test_survivor_allocation_role_account();
    test_choice_binding_checkpoint_receipt(&space, &answers);
#endif

    add_equation(
        &space, &persistent,
        "(= (second ($first $second $third)) $second)");
    const char *patterned[] = {"b"};
    expect_answers(
        &space, &answers, "(second (a b c))", patterned, 1u);

    add_equation(
        &space, &persistent,
        "(= (cons-second (cons $first (cons $second $rest)))"
        "   $second)");
    expect_answers(
        &space, &answers, "(cons-second (a b c))",
        patterned, 1u);
    expect_answers(
        &space, &answers, "(cons-second ())", NULL, 0u);

    add_equation(&space, &persistent, "(= (identity $x) $x)");
    const char *inverse[] = {"a"};
    expect_answers(
        &space, &answers,
        "(let (identity $x) a $x)", inverse, 1u);

    const char *appended[] = {"(a b c)"};
    expect_answers(
        &space, &answers, "(append (a) (b c))",
        appended, 1u);
    const char *inverse_append[] = {"(a (b c))"};
    expect_answers(
        &space, &answers,
        "(let (append ($head) $tail)"
        "     (a b c)"
        "     ($head $tail))",
        inverse_append, 1u);
    expect_answers(
        &space, &answers,
        "(let (append (a) $tail)"
        "     (b c)"
        "     $tail)",
        NULL, 0u);

    const char *sum_forward[] = {"5"};
    expect_answers(
        &space, &answers, "(#+ 2 3)", sum_forward, 1u);
    const char *sum_inverse_left[] = {"7"};
    expect_answers(
        &space, &answers,
        "(let (#+ $left 35) 42 $left)",
        sum_inverse_left, 1u);
    const char *sum_inverse_right[] = {"35"};
    expect_answers(
        &space, &answers,
        "(let (#+ 7 $right) 42 $right)",
        sum_inverse_right, 1u);
    expect_answers(
        &space, &answers,
        "(let (#+ 7 35) 41 impossible)",
        NULL, 0u);
    expect_answers(
        &space, &answers,
        "(#+ 9223372036854775807 1)",
        NULL, 0u);

    const char *equal_true_false[] = {"true", "false"};
    expect_answers(
        &space, &answers,
        "(= 1 (superpose (1 2)))",
        equal_true_false, 2u);
    const char *equal_open[] = {"true", "true"};
    expect_answers(
        &space, &answers,
        "(= $item (superpose (1 2)))",
        equal_open, 2u);
    /* The machine unifier consumes the live trail lazily.  A transitive
     * alias inside a compound must resolve identically to eager whole-term
     * substitution, while a structurally different leaf remains a negative
     * witness. */
    const char *nested_alias_true[] = {"true"};
    expect_answers(
        &space, &answers,
        "(let $x a"
        "  (let $y $x"
        "    (= (pair $x $y) (pair a a))))",
        nested_alias_true, 1u);
    const char *nested_alias_false[] = {"false"};
    expect_answers(
        &space, &answers,
        "(let $x a"
        "  (let $y $x"
        "    (= (pair $x $y) (pair a b))))",
        nested_alias_false, 1u);
    /* PeTTa's typed-data constructors evaluate authored child computations
     * while preserving fan-out and completed zero. */
    const char *arrow_value[] = {"(-> a Result)"};
    expect_answers(
        &space, &answers,
        "(-> (identity a) Result)",
        arrow_value, 1u);
    const char *arrow_fanout[] = {
        "(-> A Result)", "(-> B Result)",
    };
    expect_answers(
        &space, &answers,
        "(-> (superpose (A B)) Result)",
        arrow_fanout, 2u);
    expect_answers(
        &space, &answers,
        "(-> (empty) Result)", NULL, 0u);
    add_equation(
        &space, &persistent,
        "(= (list-product $tail)"
        "   (append (append (42) (10)) $tail))");
    const char *equal_inverse[] = {"(true (40))"};
    expect_answers(
        &space, &answers,
        "((= (42 10 40) (list-product $tail)) $tail)",
        equal_inverse, 1u);

    add_equation(
        &space, &persistent,
        "(= (pair2 $left $right) ($left $right))");
    const char *partial_pair[] = {"@retained (partial pair2 (a))"};
    expect_answers(
        &space, &answers,
        "(pair2 a)", partial_pair, 1u);
    const char *applied_pair[] = {"(a b)"};
    expect_answers(
        &space, &answers,
        "((pair2 a) b)", applied_pair, 1u);
    const char *partial_intrinsic[] = {"@retained (partial + (1))"};
    expect_answers(
        &space, &answers,
        "(+ 1)", partial_intrinsic, 1u);
    const char *overapplied_intrinsic[] = {
        "(Error (domain_error (function_input_arities + (2)) 3) none)",
    };
    expect_answers(
        &space, &answers,
        "(+ 1 2 3)", overapplied_intrinsic, 1u);
    add_equation(
        &space, &persistent,
        "(= (overloaded one) exact)");
    add_equation(
        &space, &persistent,
        "(= (overloaded one two) larger)");
    const char *exact_precedes_partial[] = {"exact"};
    expect_answers(
        &space, &answers,
        "(overloaded one)", exact_precedes_partial, 1u);
    add_equation(
        &space, &persistent,
        "(= (returns-add) (#+))");
    /* P-DEF-1: the head fixes the arity.  The callable the body returns is
     * the call's value; applying it is an application of its own. */
    const char *returned_callable_overapplied[] = {
        "(Error (domain_error "
        "(function_input_arities returns-add (0)) 2) none)",
    };
    expect_answers(
        &space, &answers,
        "(returns-add 2 3)", returned_callable_overapplied, 1u);
    const char *applied_returned_callable[] = {"5"};
    expect_answers(
        &space, &answers,
        "((returns-add) 2 3)", applied_returned_callable, 1u);
    add_equation(
        &space, &persistent,
        "(= (returns-data) 1)");
    const char *overapplied_data[] = {
        "(Error (domain_error "
        "(function_input_arities returns-data (0)) 1) none)",
    };
    expect_answers(
        &space, &answers,
        "(returns-data extra)", overapplied_data, 1u);
    add_equation(
        &space, &persistent,
        "(= (mixed-arity $x) one)");
    add_equation(
        &space, &persistent,
        "(= (mixed-arity $x $y $z) three)");
    const char *gap_stays_partial[] = {
        "@retained (partial mixed-arity (a b))",
    };
    expect_answers(
        &space, &answers,
        "(mixed-arity a b)", gap_stays_partial, 1u);
    const char *mixed_overapplication[] = {
        "(Error (domain_error "
        "(function_input_arities mixed-arity (1 3)) 4) none)",
    };
    expect_answers(
        &space, &answers,
        "(mixed-arity a b c d)", mixed_overapplication, 1u);

    /* Arity is semantic data, not a machine-word bitmap.  Keep both exact
     * application and the complete overapplication diagnostic correct above
     * the usual 64- and 128-bit shortcut boundaries. */
    enum { WIDE_ARITY = 130 };
    char wide_lhs[4096];
    char wide_equation[8192];
    char wide_exact_call[4096];
    char wide_overapplied_call[4096];
    format_nary_application(
        wide_lhs, sizeof wide_lhs, "wide-arity", "$x", WIDE_ARITY);
    int wide_equation_length = snprintf(
        wide_equation, sizeof wide_equation, "(= %s wide)", wide_lhs);
    assert(wide_equation_length >= 0 &&
           (size_t)wide_equation_length < sizeof wide_equation);
    add_equation(&space, &persistent, wide_equation);
    format_nary_application(
        wide_exact_call, sizeof wide_exact_call,
        "wide-arity", "a", WIDE_ARITY);
    const char *wide_exact[] = {"wide"};
    expect_answers(
        &space, &answers, wide_exact_call, wide_exact, 1u);
    format_nary_application(
        wide_overapplied_call, sizeof wide_overapplied_call,
        "wide-arity", "a", WIDE_ARITY + 1u);
    const char *wide_overapplication[] = {
        "(Error (domain_error "
        "(function_input_arities wide-arity (130)) 131) none)",
    };
    expect_answers(
        &space, &answers, wide_overapplied_call,
        wide_overapplication, 1u);
    add_equation(
        &space, &persistent,
        "(= (select-callable special) (#+ 1))");
    /* The written arity decides first: a surplus argument is an
     * over-application whichever equation would match. */
    const char *selected_overapplied[] = {
        "(Error (domain_error "
        "(function_input_arities select-callable (1)) 2) none)",
    };
    expect_answers(
        &space, &answers,
        "(select-callable special 2)",
        selected_overapplied, 1u);
    const char *selected_applied[] = {"3"};
    expect_answers(
        &space, &answers,
        "((select-callable special) 2)",
        selected_applied, 1u);
    expect_answers(
        &space, &answers,
        "((select-callable other) 2)", NULL, 0u);
    add_equation(
        &space, &persistent,
        "(: typed-map (-> Atom %Undefined%))");
    add_equation(
        &space, &persistent,
        "(= (typed-map ($f ())) ())");
    add_equation(
        &space, &persistent,
        "(= (typed-map ($f (cons $x $xs)))"
        "   (cons ($f $x) (typed-map ($f $xs))))");
    add_equation(
        &space, &persistent,
        "(= (increment $x) (#+ $x 1))");
    const char *typed_relational_head[] = {"(2 3)"};
    expect_answers(
        &space, &answers,
        "(typed-map (increment (1 2)))",
        typed_relational_head, 1u);
    expect_answers(
        &space, &answers,
        "(typed-map (increment not-a-list))", NULL, 0u);
    const char *computed_head_data[] = {"((1 2) 3)"};
    expect_answers(
        &space, &answers,
        "((1 2) 3)", computed_head_data, 1u);

    add_equation(&space, &persistent, "(= (successor b a) True)");
    add_equation(&space, &persistent, "(= (successor c b) True)");
    add_equation(
        &space, &persistent,
        "(= (later $x $y) (successor $x $y))");
    add_equation(
        &space, &persistent,
        "(= (later $x $y)"
        "   (and (successor $x $middle)"
        "        (later $middle $y)))");
    const char *successor_truth[] = {"True"};
    expect_answers(
        &space, &answers,
        "(successor c $answer)", successor_truth, 1u);
    const char *recursive_truths[] = {"True", "true"};
    expect_answers(
        &space, &answers,
        "(later c $answer)", recursive_truths, 2u);
    const char *recursive[] = {"(True b)", "(true a)"};
    expect_answers(
        &space, &answers,
        "((later c $answer) $answer)", recursive, 2u);

    add_equation(
        &space, &persistent,
        "(= (choose) (superpose (first second)))");
    const char *committed[] = {"first"};
    expect_answers(
        &space, &answers,
        "(let $answer (choose)"
        "  (let $_ (cut) $answer))",
        committed, 1u);

    add_equation(&space, &persistent, "(a b)");
    add_equation(&space, &persistent, "(a c)");
    const char *matched[] = {"(a b)", "(a c)"};
    expect_answers(
        &space, &answers,
        "(match &self (a $x) (a $x))",
        matched, 2u);
    add_equation(
        &space, &persistent,
        "(= (first-a)"
        "   (let* (($answer (match &self (a $x) (a $x)))"
        "           ($_ (cut)))"
        "          $answer))");
    const char *matched_committed[] = {"(a b)"};
    expect_answers(
        &space, &answers, "(first-a)",
        matched_committed, 1u);

    Atom *suspended_query = parse_one(&answers, "(f 1)");
    assert(suspended_query);
    TransitionPermit permit = {.remaining = 1u};
    PettaMachineHost suspended_host = {
        .context = &permit,
        .permit_transition = permit_transition,
    };
    PettaMachine suspended;
    assert(petta_machine_init(
        &suspended, &space, &answers, suspended_query, NULL,
        &suspended_host));
    Atom *suspended_answer = NULL;
    Bindings suspended_environment;
    assert(petta_machine_next(
               &suspended, &suspended_answer,
               &suspended_environment) ==
           PETTA_MACHINE_STEP_SUSPENDED);
    bindings_free(&suspended_environment);
    PettaMachineStats suspended_stats;
    assert(petta_machine_stats(&suspended, &suspended_stats));
    assert(suspended_stats.transitions == 1u);
    permit.remaining = 64u;
    assert(petta_machine_next(
               &suspended, &suspended_answer,
               &suspended_environment) ==
           PETTA_MACHINE_STEP_ANSWER);
    assert(atom_alpha_eq(
        suspended_answer, parse_one(&answers, "one")));
    bindings_free(&suspended_environment);
    petta_machine_destroy(&suspended);

    TransitionPermit collapse_permit = {.remaining = 2u};
    PettaMachineHost collapse_host = {
        .context = &collapse_permit,
        .permit_transition = permit_transition,
    };
    Atom *collapse_query =
        parse_one(&answers, "(collapse (f 1))");
    assert(collapse_query);
    PettaMachine collapse_machine;
    assert(petta_machine_init(
        &collapse_machine, &space, &answers,
        collapse_query, NULL, &collapse_host));
    Atom *collapse_answer = NULL;
    Bindings collapse_environment;
    assert(petta_machine_next(
               &collapse_machine, &collapse_answer,
               &collapse_environment) ==
           PETTA_MACHINE_STEP_SUSPENDED);
    bindings_free(&collapse_environment);
    collapse_permit.remaining = 128u;
    assert(petta_machine_next(
               &collapse_machine, &collapse_answer,
               &collapse_environment) ==
           PETTA_MACHINE_STEP_ANSWER);
    assert(atom_alpha_eq(
        collapse_answer,
        parse_one(&answers, "(one uno uno)")));
    bindings_free(&collapse_environment);
    assert(petta_machine_next(
               &collapse_machine, &collapse_answer,
               &collapse_environment) ==
           PETTA_MACHINE_STEP_EXHAUSTED);
    bindings_free(&collapse_environment);
    PettaMachineStats collapse_stats;
    assert(petta_machine_stats(
        &collapse_machine, &collapse_stats));
    /* The public machine owns one defensive query copy.  Its synchronous
     * collapse child borrows the immutable body from the paused parent, so a
     * suspend/resume cycle must not introduce a second query copy. */
    assert(collapse_stats.atom_copy_query_calls == 1u);
    petta_machine_destroy(&collapse_machine);

    TransactionProbe transaction_probe = {
        .remaining = 1u,
    };
    PettaMachineHost transaction_host = {
        .context = &transaction_probe,
        .permit_transition = transaction_probe_permit,
        .transaction_begin = transaction_probe_begin,
        .transaction_commit = transaction_probe_commit,
        .transaction_rollback = transaction_probe_rollback,
    };
    Atom *transaction_query =
        parse_one(&answers, "(transaction (f 1))");
    assert(transaction_query);
    PettaMachine transaction_machine;
    assert(petta_machine_init(
        &transaction_machine, &space, &answers,
        transaction_query, NULL, &transaction_host));
    Atom *transaction_answer = NULL;
    Bindings transaction_environment;
    assert(petta_machine_next(
               &transaction_machine, &transaction_answer,
               &transaction_environment) ==
           PETTA_MACHINE_STEP_SUSPENDED);
    bindings_free(&transaction_environment);
    assert(transaction_probe.begins == 1u);
    assert(transaction_probe.commits == 0u);
    assert(transaction_probe.rollbacks == 0u);
    transaction_probe.remaining = 64u;
    assert(petta_machine_next(
               &transaction_machine, &transaction_answer,
               &transaction_environment) ==
           PETTA_MACHINE_STEP_ANSWER);
    assert(atom_alpha_eq(
        transaction_answer, parse_one(&answers, "one")));
    bindings_free(&transaction_environment);
    assert(transaction_probe.commits == 1u);
    assert(transaction_probe.rollbacks == 0u);
    petta_machine_destroy(&transaction_machine);

    transaction_probe.remaining = 64u;
    Atom *failed_transaction_query =
        parse_one(&answers, "(transaction (empty))");
    assert(failed_transaction_query);
    assert(petta_machine_init(
        &transaction_machine, &space, &answers,
        failed_transaction_query, NULL, &transaction_host));
    assert(petta_machine_next(
               &transaction_machine, &transaction_answer,
               &transaction_environment) ==
           PETTA_MACHINE_STEP_EXHAUSTED);
    bindings_free(&transaction_environment);
    assert(transaction_probe.begins == 2u);
    assert(transaction_probe.commits == 1u);
    assert(transaction_probe.rollbacks == 1u);
    petta_machine_destroy(&transaction_machine);

    Atom *mutable_query = parse_one(&answers, "(f 1)");
    assert(mutable_query);
    PettaMachine logical_view;
    assert(petta_machine_init(
        &logical_view, &space, &answers, mutable_query, NULL, NULL));
    Atom *first_answer = NULL;
    Bindings first_environment;
    assert(petta_machine_next(
               &logical_view, &first_answer, &first_environment) ==
           PETTA_MACHINE_STEP_ANSWER);
    assert(atom_alpha_eq(
        first_answer, parse_one(&answers, "one")));
    bindings_free(&first_environment);
    add_equation(&space, &persistent, "(= (f 1) after)");
    const char *remaining[] = {"uno", "uno"};
    for (size_t index = 0u; index < 2u; index++) {
        Bindings remaining_environment;
        assert(petta_machine_next(
                   &logical_view, &first_answer,
                   &remaining_environment) ==
               PETTA_MACHINE_STEP_ANSWER);
        assert(atom_alpha_eq(
            first_answer,
            parse_one(&answers, remaining[index])));
        bindings_free(&remaining_environment);
    }
    Bindings exhausted_environment;
    assert(petta_machine_next(
               &logical_view, &first_answer,
               &exhausted_environment) ==
           PETTA_MACHINE_STEP_EXHAUSTED);
    bindings_free(&exhausted_environment);
    petta_machine_destroy(&logical_view);

    const char *next_call[] = {"one", "uno", "uno", "after"};
    expect_answers(
        &space, &answers, "(f 1)", next_call, 4u);
    test_choice_heap_instant_reclaiming(
        &space, &persistent, &answers);
    test_same_machine_add_atom_ground_fact(
        &space, &persistent, &answers);
    test_bound_match_candidate_snapshot(
        &space, &persistent, &answers);
    test_match_prefix_cursor_reuse(
        &space, &persistent, &answers);
    test_bound_match_in_flight_remove_invalidates_pin(
        &space, &persistent, &answers);
    test_terminal_match_count_fold(&space, &answers);
    test_open_cursor_stable_arena_detach(
        &space, &persistent, &answers);

    space_free(&space);
release_owners:
    term_universe_free(&universe);
    arena_free(&answers);
    arena_free(&persistent);
    var_intern_free(&variables);
    symbol_table_free(&symbols);
    g_var_intern = NULL;
    g_symbols = NULL;
    puts("PASS: explicit PeTTa search machine");
    return 0;
}
