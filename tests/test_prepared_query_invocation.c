/* Exercise the private query entrance with borrowed, still-scoped operands.
 * Public ready-call routes often resolve those operands before this boundary. */
#include "../src/petta_search_machine.c"
#include "parser.h"
#ifdef NDEBUG
#undef NDEBUG
#endif
#include <assert.h>

typedef struct {
    Atom *expected;
    CettaExprLen arity;
    unsigned mode, entries;
} QueryProbe;

static Atom *query_probe_parse(Arena *arena, const char *text) {
    size_t position = 0u;
    Atom *value = parse_sexpr(arena, text, &position);
    assert(value);
    return value;
}

static bool query_probe_enter(void *context, Space *space, Arena *arena,
        const CettaInvocation *invocation, Atom *source,
        CettaCallOutcome *outcome) {
    (void)space;
    QueryProbe *probe = context;
    CettaExprLen arity = 0u;
    assert(!source && cetta_invocation_arity(invocation, &arity) && arity == probe->arity);
    for (CettaExprIndex index = 0u; index < arity; index++) {
        BindingValue value = cetta_invocation_argument(invocation, index);
        assert(!binding_value_is_contextual(value) &&
            atom_eq(value.skeleton, probe->expected));
    }
    probe->entries++;
    if (probe->mode == 1u)
        return false;
    *outcome = probe->mode == 2u ? cetta_call_failure()
        : probe->mode == 3u ? cetta_call_interrupted()
        : cetta_call_completed_value(arity ? cetta_invocation_argument(invocation, 0u).skeleton
                                         : atom_unit(arena));
    return true;
}

typedef struct {
    CettaPreparedPureProgram *program;
    CettaPreparedPureBranching fact;
    unsigned entries, inquiries;
    bool inspect_call, interrupt;
} BranchProbe;

static bool branch_fact(void *context, Space *space, Arena *scratch, Atom *call,
                        CettaPreparedPureBranching *fact) {
    (void)scratch;
    BranchProbe *p = context;
    ++p->inquiries;
    if (p->inspect_call)
        return cetta_prepared_pure_program_occurrences(p->program, space, call, fact);
    *fact = p->fact;
    return true;
}

static bool branch_enter(void *context, Space *space, Arena *arena,
                         const CettaInvocation *invocation, Atom *source, CettaCallOutcome *outcome) {
    (void)space;
    BranchProbe *p = context;
    Atom *answer = NULL;
    ++p->entries;
    if (p->interrupt) {
        *outcome = cetta_call_interrupted();
        return true;
    }
    assert(source && cetta_prepared_pure_program_rebind_closed_invocation(p->program, invocation));
    assert(cetta_prepared_pure_program_execute_closed(p->program, arena, 0u, &answer));
    *outcome = cetta_call_completed_value(answer);
    return true;
}

static void check_branching(void) {
    Arena arena;
    arena_init(&arena);
    Space space;
    space_init(&space);
    Atom *call = query_probe_parse(&arena, "(office red)");
    Atom *expected = atom_int(&arena, 7);
    space_add(&space, query_probe_parse(&arena, "(= (office red) 7)"));
    space_add(&space, query_probe_parse(&arena, "(= (office blue) 8)"));
    BranchProbe data = {0};
    data.program = cetta_prepared_pure_program_compile_closed(
        &space, call, CETTA_GSLT_PURE_CALL_EAGER, atom_bool, atom_expr,
        cetta_prepared_pure_constructs_expression_always, NULL, NULL, NULL, NULL, NULL, true, true,
        (CettaMatchDecisionSemanticIdentity){0}, NULL);
    assert(data.program && cetta_prepared_pure_program_occurrences(
        data.program, &space, call, &data.fact));
    assert(data.fact.occurrences == CETTA_PREPARED_OCCURRENCES_ONE);
    CettaObservationContract observe = {.demand = {.completion = CETTA_OBSERVATION_ORDERED_STREAM},
                                         .algebra = CETTA_OBSERVATION_ALGEBRA_EXACT_OCCURRENCES};
    PettaMachineHost host = {.context = &data, .unlimited_transition_budget = true,
                             .source_output_constraints = true, .observation_contract = &observe,
                             .prepared_pure_branching = branch_fact, .execute_prepared_pure_call = branch_enter};
    PettaMachine machine;
    assert(petta_machine_init(&machine, &space, &arena, expected, NULL, &host));
    PettaMachineImpl *impl = machine.impl;
    CettaCallOutcome result = {0};
    assert(!petta_machine_he_may_branch(impl, call, 0u));
    assert(petta_machine_execute_prepared_call(impl, call, expected, &result));
    assert(data.entries == 1u && result.kind == CETTA_CALL_VALUE && atom_eq(result.term, expected));
    /* A constrained destination is compared at delivery, including a failure. */
    PettaMachineStep failure = PETTA_MACHINE_STEP_EXHAUSTED;
    assert(!petta_machine_deliver_prepared_return(impl, result, atom_int(&arena, 8), 0u, false, &failure));
    assert(failure == PETTA_MACHINE_STEP_EXHAUSTED);
    assert(!petta_machine_execute_prepared_call(impl, query_probe_parse(&arena, "(office $x)"), expected, &result));
    CettaPreparedPureBranching saved = data.fact;
    Atom *absent = query_probe_parse(&arena, "(office absent)");
    assert(!petta_machine_execute_prepared_call(impl, absent, expected, &result));
    /* A bound for the head permits either zero or one applicable rule.
     * The same bound covers both calls and proves neither exact count. */
    assert(cetta_prepared_pure_program_branching(data.program, &space,
        atom_head_symbol_id(call), 1u, &data.fact));
    for (unsigned i = 0u; i < 2u; ++i) {
        Atom *subject = i ? call : absent;
        CettaPreparedPureBranching checked;
        unsigned asks = data.inquiries;
        assert(petta_machine_at_most_one_data_answer(impl, subject, &checked));
        assert(!checked.subject && checked.occurrences == CETTA_PREPARED_OCCURRENCES_UNKNOWN);
        assert(data.inquiries == asks + 1u && !petta_machine_he_may_branch(impl, subject, 0u));
        assert(data.inquiries == asks + 2u);
    }
    assert(cetta_prepared_pure_program_occurrences(data.program, &space, absent, &data.fact));
    assert(data.fact.occurrences == CETTA_PREPARED_OCCURRENCES_NONE);
    assert(!petta_machine_he_may_branch(impl, absent, 0u));
    assert(petta_machine_execute_prepared_call(impl, absent, expected, &result));
    assert(result.kind == CETTA_CALL_FAILURE && data.entries == 1u);
    impl->host.unmatched_call_is_value = true;
    assert(!petta_machine_execute_prepared_call(impl, absent, expected, &result));
    impl->host.unmatched_call_is_value = false;
    /* A real query enters through borrowed argument coordinates. */
    data.inspect_call = true;
    for (unsigned i = 0u; i < 3u; ++i) {
        Atom *subject = i == 2u ? absent : call;
        BindingValue operand = binding_value_from_atom(subject->expr.elems[1]);
        PettaSpaceQueryView query = {.head = call->expr.elems[0],
            .operands = {.values = &operand, .count = 1u}};
        unsigned asks = data.inquiries, entries = data.entries;
        Atom *target = i == 1u ? atom_int(&arena, 8) : expected;
        bool answered = petta_machine_start_space_query(impl, &query, target, 0u, true, false);
        assert(answered == (i == 0u) && !impl->terminal);
        assert(data.inquiries == asks + 1u && data.entries == entries + (i != 2u));
    }
    data.inspect_call = false;
    /* One matching clause can still be interrupted at execution. The
     * entry must preserve that cause and make no second attempt. */
    data.fact = saved;
    data.interrupt = true;
    unsigned calls = data.entries, probes = data.inquiries;
    assert(petta_machine_execute_prepared_call(impl, call, expected, &result));
    assert(result.kind == CETTA_CALL_INTERRUPTED && !result.term);
    assert(data.entries == calls + 1u && data.inquiries == probes + 1u);
    data.interrupt = false;
    unsigned entries = data.entries;
    for (unsigned i = 0u; i < 25u; ++i) {
        data.fact = saved;
        observe.demand.completion = i == 0u ? CETTA_OBSERVATION_FIRST : CETTA_OBSERVATION_ORDERED_STREAM;
        impl->host.measure_stats = i == 1u;
        impl->host.unlimited_transition_budget = i != 2u;
        if (i == 3u) data.fact.at_most_one_occurrence = false;
        if (i == 4u) data.fact.value_bodies = false;
        if (i == 5u) data.fact.at_most_one_match = false;
        if (i == 6u) data.fact.arity++;
        if (i == 7u) data.fact.head = SYMBOL_ID_NONE;
        impl->host.prepared_pure_branching = i == 8u ? NULL : branch_fact;
        if (i == 9u) data.fact.occurrences = CETTA_PREPARED_OCCURRENCES_MANY;
        if (i == 10u) data.fact.subject = NULL;
        if (i == 11u) data.fact.subject = absent;
        if (i == 12u) data.fact.authority.symbol_table_instance++;
        impl->answer_limit = i == 13u ? 1u : 0u;
        impl->observation_algebra = i == 14u ? CETTA_OBSERVATION_ALGEBRA_PREFERRED_FALLBACK_COUNT :
            CETTA_OBSERVATION_ALGEBRA_EXACT_OCCURRENCES;
        impl->table_generator = i == 15u ? 0u : PETTA_TABLE_ENTRY_NONE;
        if (i == 16u) data.fact.occurrences = CETTA_PREPARED_OCCURRENCES_UNKNOWN;
        if (i == 17u) data.fact.occurrences = (CettaPreparedOccurrences)99u;
        if (i == 18u) data.fact.at_most_one_target = false;
        if (i == 19u) {
            assert(petta_choice_push(impl, (PettaChoice){.kind = PETTA_CHOICE_ONCE}));
            assert(petta_goal_push(impl, &(PettaGoal){.kind = PETTA_GOAL_ONCE_COMMIT,
                .choice_index = impl->choice_len - 1u, .first_transform_firing = true}));
        }
        if (i == 20u) data.fact.authority.profile_identity++;
        if (i == 21u) data.fact.authority.admission_revision++;
        if (i == 22u) data.fact.modules ^= 1u;
        if (i == 23u) data.fact.scoped_types = !data.fact.scoped_types;
        if (i == 24u) space_add(&space, query_probe_parse(&arena, "(= (office red) 7)"));
        assert(petta_machine_he_may_branch(impl, call, 0u));
        assert(!petta_machine_execute_prepared_call(impl, call, expected, &result) && data.entries == entries);
        if (i == 19u) {
            --impl->goal_len;
            petta_choice_pop(impl);
        }
    }
    assert(cetta_prepared_pure_direct_occurrences(&space, call,
        atom_bool, atom_expr, cetta_prepared_pure_constructs_expression_always,
        NULL, NULL, NULL, NULL, NULL, true, (CettaMatchDecisionSemanticIdentity){0}, &data.fact));
    assert(data.fact.at_most_one_target && data.fact.occurrences == CETTA_PREPARED_OCCURRENCES_MANY);
    assert(petta_machine_he_may_branch(impl, call, 0u));
    assert(!petta_machine_execute_prepared_call(impl, call, expected, &result) && data.entries == entries);
    petta_machine_destroy(&machine);
    cetta_prepared_pure_program_free(data.program);
    space_free(&space);
    arena_free(&arena);
    puts("PASS: HE completion and PeTTa destination checks require current occurrence bounds");
}

int main(void) {
    SymbolTable symbols;
    VarInternTable variables;
    symbol_table_init(&symbols);
    symbol_table_init_builtins(&symbols, &g_builtin_syms);
    var_intern_init(&variables);
    g_symbols = &symbols;
    g_var_intern = &variables;
    check_branching();
    const CettaExprLen arities[] = {0u, 1u, 8u, 9u, 65u};
    unsigned checks = 0u;
    for (unsigned width = 0u; width < 5u; width++)
    for (unsigned views = 0u; views < 2u; views++)
    for (unsigned mode = 0u; mode < 4u; mode++) {
        Arena source, output;
        arena_init(&source);
        arena_init(&output);
        Space space;
        space_init(&space);
        Bindings base;
        bindings_init(&base);
        Atom *shared = atom_var_with_id(&source, "$shared", fresh_var_id());
        Atom *alias = atom_var_with_id(&source, "$alias", fresh_var_id());
        Atom *other = atom_var_with_id(&source, "$other", fresh_var_id());
        assert(bindings_add_var(&base, shared, atom_int(&source, 7)) &&
            bindings_add_var(&base, alias, shared) &&
            bindings_add_var(&base, other, atom_int(&source, 9)));
        Atom *payload = atom_expr(&source,
            (Atom *[]){atom_symbol(&source, "Payload"), shared, alias, other}, 4u);
        Atom *arguments[65];
        CettaGsltTermCursorV1 fields[65];
        for (unsigned index = 0u; index < 65u; index++) {
            arguments[index] = payload;
            fields[index] = (CettaGsltTermCursorV1){.source = payload};
        }
        QueryProbe probe = {.expected = query_probe_parse(&source, "(Payload 7 7 9)"),
            .arity = arities[width], .mode = mode};
        PettaMachineHost host = {.context = &probe,
            .unlimited_transition_budget = true,
            .execute_prepared_pure_call = query_probe_enter};
        PettaMachine machine;
        assert(petta_machine_init(&machine, &space, &output,
            atom_int(&source, 0), &base, &host));
        PettaSpaceQueryView query = {
            .head = atom_symbol(&source, "prepared-query-probe"),
            .operands = {.atoms = arguments, .count = probe.arity},
            .argument_views = views ? fields : NULL,
        };
        assert(petta_machine_space_query_closed(machine.impl, &query));
        size_t bindings_before = search_context_bindings(&machine.impl->search)->len;
        CettaCallOutcome outcome = {0};
        bool entered = petta_machine_execute_prepared_query(
            machine.impl, &query, NULL, &outcome);
        assert(entered == (mode != 1u) && probe.entries == 1u &&
            search_context_bindings(&machine.impl->search)->len == bindings_before &&
            atom_has_vars(payload) && payload->expr.elems[1] == shared &&
            payload->expr.elems[2] == alias && payload->expr.elems[3] == other);
        if (entered) {
            assert(outcome.kind == (mode == 2u ? CETTA_CALL_FAILURE
                : mode == 3u ? CETTA_CALL_INTERRUPTED : CETTA_CALL_VALUE));
            if (!mode)
                assert(atom_eq(outcome.term, probe.arity ? probe.expected : atom_unit(&source)));
        }
        petta_machine_destroy(&machine);
        bindings_free(&base);
        space_free(&space);
        arena_free(&output);
        arena_free(&source);
        checks++;
    }
    var_intern_free(&variables);
    symbol_table_free(&symbols);
    g_symbols = NULL;
    g_var_intern = NULL;
    assert(checks == 40u);
    printf("PASS: %u prepared query entries preserve borrowed fields, aliases and outcomes\n", checks);
    return 0;
}
