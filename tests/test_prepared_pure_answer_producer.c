#include "eval.h"
#include "library.h"
#include "parser.h"
#include "petta_semantics.h"
#include "prepared_pure_machine.h"
#include "open_equation_machine.h"
#include "petta_program.h"
#include "symbol.h"

#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
    Arena source;
    Arena scratch;
    TermUniverse universe;
    Space space;
    CettaPreparedPureProgram *program;
    CettaPreparedPureAnswerLimits limits;
    size_t answers;
    size_t stop_after;
    size_t polls;
    size_t poll_limit;
    CettaPreparedPureUnmatchedCall unmatched_call;
    const char *expected[4];
} Fixture;

static Atom *parse(Arena *arena, const char *text) {
    size_t position = 0u;
    Atom *atom = parse_sexpr(arena, text, &position);
    assert(atom);
    return atom;
}

static void init_with_views(Fixture *fixture, const char *const *equations,
                           size_t count, const char *call,
                           CettaPreparedPureExpressionViewFn expression_view,
                           CettaPreparedPurePatternViewFn pattern_view,
                           CettaPreparedPureBooleanValue boolean_value) {
    memset(fixture, 0, sizeof(*fixture));
    fixture->unmatched_call = CETTA_PREPARED_PURE_UNMATCHED_DECLINES;
    fixture->limits = (CettaPreparedPureAnswerLimits){
        .max_transitions = 1024u,
        .max_scratch_bytes = 1024u * 1024u,
        .construct_allocation_bound = atom_expr_allocation_bound,
    };
    arena_init(&fixture->source);
    arena_init(&fixture->scratch);
    arena_set_hashcons(&fixture->source, NULL);
    arena_set_hashcons(&fixture->scratch, NULL);
    term_universe_init(&fixture->universe);
    term_universe_set_persistent_arena(&fixture->universe, &fixture->source);
    space_init_with_universe(&fixture->space, &fixture->universe);
    for (size_t index = 0u; index < count; index++)
        assert(space_admit_atom(&fixture->space, &fixture->source,
                               parse(&fixture->source, equations[index])));
    fixture->program = cetta_prepared_pure_program_compile_closed_answers(
        &fixture->space, parse(&fixture->source, call),
        CETTA_GSLT_PURE_CALL_EAGER, boolean_value, atom_expr,
        cetta_prepared_pure_constructs_expression_always,
        NULL, NULL, expression_view, pattern_view, NULL, true, true,
        (CettaMatchDecisionSemanticIdentity){
            .compiler_identity = cetta_match_decision_compiler_identity(),
        }, NULL);
    if (!fixture->program) {
        fprintf(stderr, "answer producer compilation declined: %s\n", call);
        Atom *entry = parse(&fixture->source, call);
        bool defined = false;
        CettaGsltQueryEffect effect = space_query_effect_for_head(
            &fixture->space, entry->expr.elems[0]->sym_id, CETTA_RULE_SYNTAX_ORDINARY, &defined);
        fprintf(stderr, "defined=%d effect=%u vars=%d arrow=%d\n",
                defined, (unsigned)effect, atom_has_vars(entry),
                space_head_has_arrow_signature(&fixture->space,
                    entry->expr.elems[0]->sym_id, entry->expr.len - 1u));
        abort();
    }
}

static void init_with_view(Fixture *fixture, const char *const *equations,
                           size_t count, const char *call,
                           CettaPreparedPureExpressionViewFn expression_view,
                           CettaPreparedPureBooleanValue boolean_value) {
    init_with_views(fixture, equations, count, call, expression_view,
                    NULL, boolean_value);
}

static void init(Fixture *fixture, const char *const *equations,
                 size_t count, const char *call) {
    init_with_view(fixture, equations, count, call, NULL, atom_bool);
}

static void destroy(Fixture *fixture) {
    cetta_prepared_pure_program_free(fixture->program);
    space_free(&fixture->space);
    term_universe_free(&fixture->universe);
    arena_free(&fixture->scratch);
    arena_free(&fixture->source);
}

static bool visit(Atom *answer, void *context) {
    Fixture *fixture = context;
    assert(answer);
    if (fixture->answers < 4u && fixture->expected[fixture->answers]) {
        char *text = atom_to_string(&fixture->source, answer);
        if (!text || strcmp(text, fixture->expected[fixture->answers]) != 0)
            fprintf(stderr, "prepared answer: observed %s, expected %s\n",
                    text ? text : "<null>", fixture->expected[fixture->answers]);
        assert(text && strcmp(text, fixture->expected[fixture->answers]) == 0);
    }
    fixture->answers++;
    return fixture->stop_after == 0u || fixture->answers < fixture->stop_after;
}

static void test_need_pattern_admission(void) {
    const char *equations[] = {
        "(= (bound-pattern $x) (let (Pair $x $y) (Pair 2 two) $y))",
        "(= (fresh-pattern $x) (let (Pair $a $y) (Pair 2 two) $y))",
    };
    for (unsigned bound = 0u; bound < 2u; bound++) {
        Fixture fixture;
        const char *call_text = bound
            ? "(bound-pattern 2)" : "(fresh-pattern 2)";
        init(&fixture, &equations[bound ? 0u : 1u], 1u, call_text);
        for (unsigned need = 0u; need < 2u; need++) {
            CettaGsltPureCallMode mode = need
                ? CETTA_GSLT_PURE_CALL_CALL_BY_NEED : CETTA_GSLT_PURE_CALL_EAGER;
            /* The answer frontend supports eager calls; Need's supported
             * scalar frontend still admits fresh structural binders. */
            for (unsigned answers = 0u; answers < (need ? 1u : 2u); answers++) {
                Atom *call = parse(&fixture.source, call_text);
                CettaPreparedPureProgram *program = answers
                    ? cetta_prepared_pure_program_compile_closed_answers(
                        &fixture.space, call, mode, atom_bool, atom_expr,
                        cetta_prepared_pure_constructs_expression_always,
                        NULL, NULL, NULL, NULL, NULL, true, true,
                        (CettaMatchDecisionSemanticIdentity){0}, NULL)
                    : cetta_prepared_pure_program_compile_closed(
                        &fixture.space, call, mode, atom_bool, atom_expr,
                        cetta_prepared_pure_constructs_expression_always,
                        NULL, NULL, NULL, NULL, NULL, true, true,
                        (CettaMatchDecisionSemanticIdentity){0}, NULL);
                if (need && bound) {
                    assert(!program);
                } else {
                    assert(program);
                    Atom *value = NULL;
                    if (!answers) {
                        assert(cetta_prepared_pure_program_execute_closed(
                            program, &fixture.scratch, 0u, &value));
                        assert(value && atom_eq(value,
                            parse(&fixture.source, "two")));
                    }
                }
                cetta_prepared_pure_program_free(program);
            }
        }
        destroy(&fixture);
    }
    puts("prepared Need patterns: 6 admission controls passed");
}

static bool interrupt(void *context) {
    Fixture *fixture = context;
    fixture->polls++;
    return fixture->poll_limit > 0u && fixture->polls >= fixture->poll_limit;
}

static CettaPreparedPureAnswersResult run(Fixture *fixture,
                                         uint64_t *tail_calls) {
    uint64_t answers = UINT64_MAX;
    CettaPreparedPureAnswersResult result =
        cetta_prepared_pure_program_visit_closed_answers(
            fixture->program, &fixture->limits,
            fixture->unmatched_call, visit, fixture,
            interrupt, fixture, &answers, tail_calls);
    assert(answers == fixture->answers);
    return result;
}

static bool cold_bounds(Fixture *f, Atom *call, CettaPreparedPureBranching *fact) {
    return cetta_prepared_pure_direct_occurrences(&f->space, call,
        atom_bool, atom_expr, cetta_prepared_pure_constructs_expression_always,
        NULL, NULL, NULL, NULL, NULL, true,
        (CettaMatchDecisionSemanticIdentity){
            .compiler_identity = cetta_match_decision_compiler_identity()}, fact);
}

static void check_direct_bounds(Fixture *f, Atom *call, CettaPreparedOccurrences n,
                                bool one_target) {
    CettaPreparedPureBranching warm, cold;
    bool known = n != CETTA_PREPARED_OCCURRENCES_UNKNOWN;
    assert(cold_bounds(f, call, &cold) == known);
    assert(cetta_prepared_pure_program_occurrences(f->program, &f->space, call, &warm) == known);
    assert(warm.occurrences == n && cold.occurrences == n);
    bool single = known && n != CETTA_PREPARED_OCCURRENCES_MANY;
    assert(cetta_prepared_pure_single_occurrence(&cold, &f->space, call) == single);
    assert(cetta_prepared_pure_single_occurrence(&warm, &f->space, call) == single);
    assert(warm.at_most_one_target == one_target && cold.at_most_one_target == one_target);
    assert(!cetta_prepared_pure_branching_current(&cold, &f->space, parse(&f->source, "(reply b)")));
}

static void test_occurrence_bounds(void) {
    const char *equations[][3] = {
        {"(= (reply a) blue)", "(= (reply b) orange)"},
        {"(= (reply $x) blue)", "(= (reply $y) blue)"},
        {"(= (reply $x) blue)", "(= (reply $y) orange)"},
        {"(= (reply $x) (choose $x))", "(= (choose $x) blue)", "(= (choose $x) orange)"},
        {"(= (reply $x) (Tag $x))"},
    };
    for (unsigned index = 0u; index < 5u; ++index) {
        Fixture f;
        init(&f, equations[index], index == 3u ? 3u : index == 4u ? 1u : 2u, "(reply a)");
        SymbolId reply = atom_symbol(&f.source, "reply")->sym_id;
        Atom *call = parse(&f.source, "(reply a)");
        CettaPreparedPureBranching fact;
        assert(cetta_prepared_pure_program_branching(f.program, &f.space, reply, 1u, &fact));
        bool single = index == 0u || index == 4u;
        assert(fact.at_most_one_match == (single || index == 3u));
        assert(fact.at_most_one_target == (single || index == 1u));
        assert(fact.at_most_one_occurrence == single && fact.value_bodies == (index != 3u));
        assert(cetta_prepared_pure_single_occurrence(&fact, &f.space, call) == single);
        assert(!cetta_prepared_pure_single_occurrence(&fact, &f.space, parse(&f.source, "(reply a b)")));
        assert(!cetta_prepared_pure_single_occurrence(&fact, &f.space, parse(&f.source, "(other a)")));
        check_direct_bounds(&f, call, index == 3u ? CETTA_PREPARED_OCCURRENCES_UNKNOWN :
            single ? CETTA_PREPARED_OCCURRENCES_ONE : CETTA_PREPARED_OCCURRENCES_MANY,
            single || index == 1u);
        if (index == 0u)
            check_direct_bounds(&f, parse(&f.source, "(reply missing)"),
                                CETTA_PREPARED_OCCURRENCES_NONE, true);
        check_direct_bounds(&f, parse(&f.source, "(reply $open)"),
                            CETTA_PREPARED_OCCURRENCES_UNKNOWN, false);
        SymbolTable *prior = g_symbols;
        SymbolTable replacement;
        symbol_table_init(&replacement);
        g_symbols = &replacement;
        assert(!cetta_prepared_pure_branching_current(&fact, &f.space, call));
        assert(!cetta_prepared_pure_program_branching(f.program, &f.space, reply, 1u, &fact));
        g_symbols = prior;
        symbol_table_free(&replacement);
        assert(cetta_prepared_pure_program_branching(f.program, &f.space, reply, 1u, &fact));
        uint64_t tail_calls = 0u;
        assert(run(&f, &tail_calls) == CETTA_PREPARED_PURE_ANSWERS_COMPLETE);
        assert(f.answers == (single ? 1u : 2u));
        assert(space_admit_atom(&f.space, &f.source,
            parse(&f.source, "(= (reply a) green)")));
        assert(!cetta_prepared_pure_single_occurrence(&fact, &f.space, call));
        assert(!cetta_prepared_pure_program_branching(f.program, &f.space, reply, 1u, &fact));
        assert(!fact.at_most_one_occurrence && !fact.at_most_one_target);
        destroy(&f);
    }
    /* Two patterns overlap only on a subfamily of concrete arguments. */
    const char *overlap[] = {
        "(= (reply (Pair $x $x)) $x)", "(= (reply (Pair $x red)) red)",
    };
    Fixture f;
    init(&f, overlap, 2u, "(reply (Pair red red))");
    check_direct_bounds(&f, parse(&f.source, "(reply (Pair red red))"),
                        CETTA_PREPARED_OCCURRENCES_MANY, true);
    check_direct_bounds(&f, parse(&f.source, "(reply (Pair blue red))"),
                        CETTA_PREPARED_OCCURRENCES_ONE, true);
    check_direct_bounds(&f, parse(&f.source, "(reply (Pair blue blue))"),
                        CETTA_PREPARED_OCCURRENCES_ONE, true);
    check_direct_bounds(&f, parse(&f.source, "(reply (Pair blue green))"),
                        CETTA_PREPARED_OCCURRENCES_NONE, true);
    destroy(&f);
    puts("cold and prepared matches, answer occurrences, equal targets and theory revisions passed");
}

static void test_numeric_occurrences(void) {
    CettaLibraryContext *prior = eval_current_library_context();
    const CettaProfile *profiles[] = {
        cetta_profile_he_formal(), cetta_profile_he_compat(), cetta_profile_petta_extended(),
    };
    for (unsigned lane = 0u; lane < 3u; ++lane) {
        CettaLibraryContext *lib = calloc(1u, sizeof(*lib));
        assert(lib);
        cetta_library_context_init_for_language_profile(lib,
            lane == 2u ? CETTA_LANGUAGE_PETTA : CETTA_LANGUAGE_HE, profiles[lane]);
        eval_set_library_context(lib);
        for (unsigned large = 0u; large < 2u; ++large) {
            const char *eqs[] = {
                large ? "(= (reply 9007199254740992) A)" : "(= (reply 1) A)",
                large ? "(= (reply 9007199254740993) B)" : "(= (reply 1.0) B)",
            };
            const char *query = large ? (lane == 2u ? "(reply 9007199254740992)" :
                "(reply 9007199254740992.0)") : "(reply 1)";
            bool overlap = large ? lane == 1u : lane != 2u;
            Fixture f;
            init(&f, eqs, 2u, query);
            Atom *call = parse(&f.source, query);
            CettaPreparedPureBranching fact;
            assert(cetta_prepared_pure_program_branching(
                f.program, &f.space, atom_head_symbol_id(call), 1u, &fact));
            assert(fact.at_most_one_match == !overlap && fact.at_most_one_occurrence == !overlap);
            check_direct_bounds(&f, call, overlap ? CETTA_PREPARED_OCCURRENCES_MANY :
                                CETTA_PREPARED_OCCURRENCES_ONE, !overlap);
            eval_set_library_context(prior);
            assert(!cetta_prepared_pure_branching_current(&fact, &f.space, call));
            assert(!cetta_prepared_pure_program_occurrences(f.program, &f.space, call, &fact));
            eval_set_library_context(lib);
            uint64_t tail = 0u;
            assert(run(&f, &tail) == CETTA_PREPARED_PURE_ANSWERS_COMPLETE);
            assert(f.answers == (overlap ? 2u : 1u));
            if (overlap) {
                CettaPreparedPureProgram *scalar = cetta_prepared_pure_program_compile_closed(
                    &f.space, call, CETTA_GSLT_PURE_CALL_EAGER, atom_bool, atom_expr,
                    cetta_prepared_pure_constructs_expression_always, NULL, NULL, NULL, NULL, NULL,
                    true, true, (CettaMatchDecisionSemanticIdentity){0}, NULL);
                assert(!scalar);
            }
            destroy(&f);
        }
        eval_set_library_context(prior);
        cetta_library_context_free(lib);
        free(lib);
    }
    puts("numeric overlap, rounding witnesses and profile changes passed");
}

static void test_completed_occurrences(void) {
    const char *equations[] = {
        "(= (pick (Cons $x $xs)) $x)",
        "(= (pick (Cons $x (Cons $y $ys))) (pick (Cons $y $ys)))",
    };
    Fixture fixture;
    init(&fixture, equations, 2u, "(pick (Cons same (Cons same (Cons last Nil))))");
    fixture.expected[0] = "same";
    fixture.expected[1] = "same";
    fixture.expected[2] = "last";
    uint64_t tails = 0u;
    assert(run(&fixture, &tails) == CETTA_PREPARED_PURE_ANSWERS_COMPLETE);
    assert(fixture.answers == 3u && tails == 2u);
    destroy(&fixture);
}

static void test_intrinsic_boolean_representation(void) {
    const char *bodies[] = {"(or False True)", "(and True False)",
        "(not True)", "(not False)"};
    const bool truths[] = {true, false, false, true};
    for (size_t i = 0u; i < sizeof(bodies) / sizeof(*bodies); ++i) {
        char equation[96];
        snprintf(equation, sizeof(equation), "(= (truth) %s)", bodies[i]);
        const char *equations[] = {equation};
        for (size_t dialect = 0u; dialect < 2u; ++dialect) {
            Fixture fixture;
            init_with_view(&fixture, equations, 1u, "(truth)", NULL,
                dialect ? petta_semantics_boolean_value : atom_bool);
            fixture.expected[0] = dialect
                ? (truths[i] ? "true" : "false") : (truths[i] ? "True" : "False");
            uint64_t tails = 0u;
            assert(run(&fixture, &tails) == CETTA_PREPARED_PURE_ANSWERS_COMPLETE);
            assert(fixture.answers == 1u);
            destroy(&fixture);
        }
    }
    puts("PASS: prepared intrinsic truths use the program's Boolean representation");
}

static void test_intrinsic_result_roles(void) {
    const struct {
        const char *body;
        const char *answer;
    } cases[] = {
        {"(and True False)", "false"},
        {"(or False True)", "true"},
        {"(not True)", "false"},
        {"(not False)", "true"},
        {"(not (and True False))", "true"},
        {"(and (not True) (not False))", "false"},
        {"(or (not True) (not False))", "true"},
        {"(if (not (and True False)) yes no)", "yes"},
        {"(if (and (not True) (not False)) yes no)", "no"},
        {"(< 0.5 1.0)", "true"},
        {"(> 0.5 1.0)", "false"},
        {"(<= 0.5 1.0)", "true"},
        {"(>= 0.5 1.0)", "false"},
        {"(numeric-eq 0.5 0.5)", "true"},
        {"(car-atom (True marker))", "True"},
        {"(car-atom (False marker))", "False"},
    };
    for (size_t i = 0u; i < sizeof(cases) / sizeof(*cases); i++) {
        char equation[128];
        snprintf(equation, sizeof(equation), "(= (result-role) %s)", cases[i].body);
        const char *equations[] = {equation};
        Fixture fixture;
        init_with_view(&fixture, equations, 1u, "(result-role)", NULL,
                       petta_semantics_boolean_value);
        fixture.expected[0] = cases[i].answer;
        uint64_t tails = 0u;
        assert(run(&fixture, &tails) == CETTA_PREPARED_PURE_ANSWERS_COMPLETE);
        assert(fixture.answers == 1u);
        destroy(&fixture);
    }
    puts("PASS: computed truth roles and Boolean-valued data projections keep their distinct representations");
}

static Atom *collapsed_boolean(Arena *arena, bool value) {
    (void)value;
    return atom_bool(arena, false);
}

static Atom *inverted_boolean(Arena *arena, bool value) {
    return atom_bool(arena, !value);
}

static void test_boolean_representation_admission(void) {
    Arena arena;
    arena_init(&arena);
    TermUniverse universe;
    term_universe_init(&universe);
    term_universe_set_persistent_arena(&universe, &arena);
    Space space;
    space_init_with_universe(&space, &universe);
    assert(space_admit_atom(&space, &arena,
        parse(&arena, "(= (encoded-truth) (not False))")));
    CettaPreparedPureBooleanValue encoders[] = {
        atom_bool, collapsed_boolean, inverted_boolean};
    for (size_t index = 0u; index < 3u; index++) {
        CettaPreparedPureProgram *program =
            cetta_prepared_pure_program_compile_closed_answers(
                &space, parse(&arena, "(encoded-truth)"),
                CETTA_GSLT_PURE_CALL_EAGER, encoders[index], atom_expr,
                cetta_prepared_pure_constructs_expression_always,
                NULL, NULL, NULL, NULL, NULL, true, true,
                (CettaMatchDecisionSemanticIdentity){
                    .compiler_identity = cetta_match_decision_compiler_identity()}, NULL);
        assert((program != NULL) == (index == 0u));
        cetta_prepared_pure_program_free(program);
    }
    space_free(&space);
    term_universe_free(&universe);
    arena_free(&arena);
    puts("PASS: Boolean representation admission refuses collapsed truths and inverted scalar polarity");
}

static void test_late_decline_is_not_completion(void) {
    const char *equations[] = {
        "(= (pick (Cons $x $xs)) $x)",
        "(= (pick (Cons $x $xs)) $x)",
        "(= (pick (Cons $x $xs)) (pick $xs))",
    };
    Fixture fixture;
    init(&fixture, equations, 3u, "(pick (Cons same Nil))");
    fixture.expected[0] = fixture.expected[1] = "same";
    uint64_t tails = 0u;
    assert(run(&fixture, &tails) == CETTA_PREPARED_PURE_ANSWERS_DECLINED);
    assert(fixture.answers == 2u && tails == 1u);
    destroy(&fixture);
}

static void test_visitor_stop_and_reentry(void) {
    const char *equations[] = {
        "(= (pick $x) first)", "(= (pick $x) second)",
    };
    Fixture fixture;
    init(&fixture, equations, 2u, "(pick seed)");
    fixture.expected[0] = "first";
    fixture.stop_after = 1u;
    uint64_t tails = 0u;
    assert(run(&fixture, &tails) == CETTA_PREPARED_PURE_ANSWERS_STOPPED);
    assert(fixture.answers == 1u && tails == 0u);
    fixture.answers = fixture.stop_after = 0u;
    fixture.expected[1] = "second";
    assert(run(&fixture, &tails) == CETTA_PREPARED_PURE_ANSWERS_COMPLETE);
    assert(fixture.answers == 2u);
    destroy(&fixture);
}

static void test_interrupt_without_answers(void) {
    const char *equations[] = {"(= (spin $x) (spin $x))"};
    Fixture fixture;
    init(&fixture, equations, 1u, "(spin seed)");
    fixture.poll_limit = 31u;
    uint64_t tails = 0u;
    assert(run(&fixture, &tails) == CETTA_PREPARED_PURE_ANSWERS_STOPPED);
    assert(fixture.answers == 0u && tails == 30u);
    assert(fixture.polls == fixture.poll_limit);
    destroy(&fixture);
}

static void test_transition_limit_without_answers(void) {
    const char *equations[] = {"(= (spin $x) (spin $x))"};
    Fixture fixture;
    init(&fixture, equations, 1u, "(spin seed)");
    fixture.limits.max_transitions = 31u;
    uint64_t tails = 0u;
    assert(run(&fixture, &tails) == CETTA_PREPARED_PURE_ANSWERS_LIMIT);
    assert(fixture.answers == 0u && tails == 31u);
    fixture.limits.max_transitions = 0u;
    assert(run(&fixture, &tails) == CETTA_PREPARED_PURE_ANSWERS_LIMIT);
    assert(fixture.answers == 0u && tails == 0u);
    destroy(&fixture);
}

static void test_allocation_limit_before_construction(void) {
    const char *equations[] = {
        "(= (grow $x) (Box $x))", "(= (grow $x) (grow (Box $x)))",
    };
    Fixture fixture;
    init(&fixture, equations, 2u, "(grow seed)");
    size_t one_constructor = 0u;
    assert(atom_expr_allocation_bound(2u, &one_constructor));
    fixture.limits.max_scratch_bytes = one_constructor;
    uint64_t tails = 0u;
    assert(run(&fixture, &tails) == CETTA_PREPARED_PURE_ANSWERS_LIMIT);
    /* The cursor's own arena recharges the first answer's storage once it
     * is consumed: the next equation builds its argument, enters the last
     * call, and stops before a second live constructor. */
    assert(fixture.answers == 1u && tails == 1u);
    destroy(&fixture);
}

static void test_constructor_cost_adapters(void) {
    Arena arena;
    arena_init(&arena);
    arena_set_hashcons(&arena, NULL);
    Atom *children[3] = {
        atom_symbol(&arena, "cons"), atom_symbol(&arena, "head"),
        atom_symbol(&arena, "Nil"),
    };
    size_t before = arena_accounted_live_bytes(&arena);
    size_t native_bound = 0u;
    assert(atom_expr_allocation_bound(3u, &native_bound));
    assert(atom_expr(&arena, children, 3u));
    assert(arena_accounted_live_bytes(&arena) - before == native_bound);
    size_t petta_bound = 0u;
    assert(petta_semantics_construct_value_allocation_bound(3u, &petta_bound));
    before = arena_accounted_live_bytes(&arena);
    Atom *value = petta_semantics_construct_value(&arena, children, 3u);
    assert(value && petta_semantics_is_open_cons_value(value));
    assert(arena_accounted_live_bytes(&arena) - before <= petta_bound);
    assert(!atom_expr_allocation_bound(UINT64_MAX, &native_bound));
    arena_free(&arena);
}

static CettaPreparedPureExpressionViewState entry_interpretation;
static CettaPreparedPureProjectionMode entry_projection_mode;
static SymbolId entry_view_head;

static CettaPreparedPureExpressionViewState entry_view(
    const Atom *expression, const CettaComputationPlan *computation,
    CettaPreparedPureExpressionView *view) {
    (void)computation;
    if (expression->kind != ATOM_EXPR || expression->expr.len != 2u ||
        !atom_is_symbol_id(expression->expr.elems[0], entry_view_head))
        return CETTA_PREPARED_PURE_EXPRESSION_DEFAULT;
    view->projected = expression->expr.elems[1];
    view->projection_mode = entry_projection_mode;
    return entry_interpretation;
}

static void test_entry_interpretation_precedes_equations(void) {
    const char *equations[] = {
        "(= (entry $x) wrong)", "(= (payload $x) evaluated)",
    };
    Fixture fixture;
    init(&fixture, equations, 2u, "(entry seed)");
    Atom *call = parse(&fixture.source, "(entry (payload seed))");
    entry_view_head = call->expr.elems[0]->sym_id;
    const CettaPreparedPureExpressionViewState refusals[] = {
        CETTA_PREPARED_PURE_EXPRESSION_DECLINE,
        CETTA_PREPARED_PURE_EXPRESSION_CANONICAL_ONLY,
        CETTA_PREPARED_PURE_EXPRESSION_ZERO,
        CETTA_PREPARED_PURE_EXPRESSION_PROJECT_SINGLE_RESULT,
    };
    for (size_t i = 0u; i < sizeof(refusals) / sizeof(refusals[0]); i++) {
        entry_interpretation = refusals[i];
        CettaPreparedPureProgram *program =
            cetta_prepared_pure_program_compile_closed_answers(
                &fixture.space, call, CETTA_GSLT_PURE_CALL_EAGER,
                atom_bool, atom_expr,
                cetta_prepared_pure_constructs_expression_always,
                NULL, NULL, entry_view,
                NULL, NULL, true, true,
                (CettaMatchDecisionSemanticIdentity){0}, NULL);
        assert(!program);
    }
    entry_interpretation = CETTA_PREPARED_PURE_EXPRESSION_PROJECT;
    const CettaGsltPureCallMode modes[] = {
        CETTA_GSLT_PURE_CALL_EAGER, CETTA_GSLT_PURE_CALL_CALL_BY_NEED,
    };
    for (size_t mode = 0u; mode < 2u; mode++) {
        for (unsigned ready = 0u; ready < 2u; ready++) {
            CettaPreparedPureProgram *program =
                cetta_prepared_pure_program_compile_closed(
                    &fixture.space, call, modes[mode],
                    atom_bool, atom_expr,
                    cetta_prepared_pure_constructs_expression_always,
                    NULL, NULL, entry_view,
                    NULL, NULL, ready != 0u, true,
                    (CettaMatchDecisionSemanticIdentity){0}, NULL);
            assert(program);
            Atom *answer = NULL;
            assert(cetta_prepared_pure_program_execute_closed(
                program, &fixture.scratch, 0u, &answer));
            Atom *expected = ready
                ? call->expr.elems[1] : parse(&fixture.source, "evaluated");
            assert(answer && atom_eq(answer, expected));
            if (ready) {
                Atom *next = parse(&fixture.source, "(entry (payload next))");
                assert(cetta_prepared_pure_program_rebind_closed_entry_call(
                    program, next));
                assert(cetta_prepared_pure_program_execute_closed(
                    program, &fixture.scratch, 0u, &answer));
                assert(answer && atom_eq(answer, next->expr.elems[1]));
            }
            cetta_prepared_pure_program_free(program);
        }
    }
    /* An explicitly evaluated entry is not an identity on a ready argument.
     * The outer payload call still runs, even with ready entry registers. */
    const CettaPreparedPureProjectionMode projections[] = {
        CETTA_PREPARED_PURE_PROJECT_APPLICATION,
        CETTA_PREPARED_PURE_PROJECT_CODE,
    };
    for (size_t i = 0u; i < sizeof(projections) / sizeof(projections[0]); i++) {
        entry_projection_mode = projections[i];
        CettaPreparedPureProgram *program =
            cetta_prepared_pure_program_compile_closed(
                &fixture.space, call, CETTA_GSLT_PURE_CALL_EAGER,
                atom_bool, atom_expr,
                cetta_prepared_pure_constructs_expression_always,
                NULL, NULL, entry_view,
                NULL, NULL, true, true,
                (CettaMatchDecisionSemanticIdentity){0}, NULL);
        assert(program);
        Atom *answer = NULL;
        assert(cetta_prepared_pure_program_execute_closed(
            program, &fixture.scratch, 0u, &answer));
        assert(answer && atom_eq(answer, parse(&fixture.source, "evaluated")));
        cetta_prepared_pure_program_free(program);
    }
    entry_projection_mode = CETTA_PREPARED_PURE_PROJECT_SOURCE;
    destroy(&fixture);
}

static void test_closed_failure_and_refusal(void) {
    const char *equations[] = {
        "(= (probe $p) (let (Pair $x $y) $p 7))",
        "(= (identity $x) $x)",
        "(= (fraction $x) (/ 1 $x))",
    };
    const CettaGsltPureCallMode modes[] = {
        CETTA_GSLT_PURE_CALL_EAGER, CETTA_GSLT_PURE_CALL_CALL_BY_NEED,
    };
    for (size_t mode = 0u; mode < 2u; mode++) {
        Fixture fixture;
        init(&fixture, equations, 3u, "(probe (Single 3))");
        CettaPreparedPureProgram *program = cetta_prepared_pure_program_compile_closed(
            &fixture.space, parse(&fixture.source, "(probe (Single 3))"), modes[mode],
            atom_bool, atom_expr, cetta_prepared_pure_constructs_expression_always,
            NULL, NULL, NULL, NULL, NULL, true, true,
            (CettaMatchDecisionSemanticIdentity){0}, NULL);
        assert(program);
        const char *inputs[] = {"(probe (Single 3))", "(probe (Pair 4 5))",
            "(probe (Single 8))", "(probe (Pair Empty (empty)))"};
        for (size_t index = 0u; index < 4u; index++) {
            assert(cetta_prepared_pure_program_rebind_closed_entry_call(
                program, parse(&fixture.source, inputs[index])));
            CettaCallOutcome returned;
            assert(cetta_prepared_pure_program_execute_closed_controlled(
                program, &fixture.scratch, 65536u, NULL, NULL, &returned));
            if (index % 2u == 0u)
                assert(returned.kind == CETTA_CALL_FAILURE && !returned.term);
            else
                assert(returned.kind == CETTA_CALL_VALUE &&
                    returned.result_form == CETTA_CALL_RESULT_COMPLETED_VALUE &&
                    atom_eq(returned.term, parse(&fixture.source, "7")));
            cetta_prepared_pure_program_release_closed_execution(program);
            cetta_prepared_pure_program_clear_closed_entry_call(program);
        }
        /* Cancellation takes precedence over the pattern mismatch that
         * remains ahead. The next invocation starts with fresh completion. */
        assert(cetta_prepared_pure_program_rebind_closed_entry_call(
            program, parse(&fixture.source, inputs[0])));
        fixture.poll_limit = 1u;
        CettaCallOutcome returned;
        assert(cetta_prepared_pure_program_execute_closed_controlled(program,
            &fixture.scratch, 0u, interrupt, &fixture, &returned));
        assert(returned.kind == CETTA_CALL_INTERRUPTED && fixture.polls == 1u);
        cetta_prepared_pure_program_release_closed_execution(program);
        cetta_prepared_pure_program_clear_closed_entry_call(program);
        fixture.poll_limit = 0u;
        assert(cetta_prepared_pure_program_rebind_closed_entry_call(
            program, parse(&fixture.source, inputs[1])));
        assert(cetta_prepared_pure_program_execute_closed_controlled(program,
            &fixture.scratch, 0u, NULL, NULL, &returned));
        assert(returned.kind == CETTA_CALL_VALUE);
        cetta_prepared_pure_program_release_closed_execution(program);
        cetta_prepared_pure_program_clear_closed_entry_call(program);

        assert(space_admit_atom(&fixture.space, &fixture.source,
            parse(&fixture.source, "(= (probe $p) 8)")));
        assert(!cetta_prepared_pure_program_execute_closed_controlled(program,
            &fixture.scratch, 0u, NULL, NULL, &returned));
        cetta_prepared_pure_program_free(program);

        const char *data[] = {"Empty", "(empty)", "(Error native datum)"};
        for (size_t index = 0u; index < 3u; index++) {
            Atom *datum = parse(&fixture.source, data[index]);
            Atom *call = atom_expr2(&fixture.source,
                parse(&fixture.source, "identity"), datum);
            program = cetta_prepared_pure_program_compile_closed(&fixture.space,
                call, modes[mode], atom_bool, atom_expr,
                cetta_prepared_pure_constructs_expression_always,
                NULL, NULL, NULL, NULL, NULL, true, true,
                (CettaMatchDecisionSemanticIdentity){0}, NULL);
            assert(program);
            bool handled = cetta_prepared_pure_program_execute_closed_controlled(program,
                &fixture.scratch, 0u, NULL, NULL, &returned);
            if (mode == 1u && index > 0u) {
                /* Need's current default adapter cannot certify this
                 * code-shaped entry as data. Keep refusal distinct from
                 * failure until its value/suspension boundary is admitted. */
                assert(!handled && returned.kind != CETTA_CALL_FAILURE);
                cetta_prepared_pure_program_free(program);
                continue;
            }
            if (!handled)
                fprintf(stderr, "closed value mode=%zu datum=%s declined\n", mode, data[index]);
            assert(handled);
            assert(returned.kind == CETTA_CALL_VALUE &&
                returned.result_form == CETTA_CALL_RESULT_COMPLETED_VALUE &&
                atom_eq(returned.term, datum));
            cetta_prepared_pure_program_free(program);
        }
        program = cetta_prepared_pure_program_compile_closed(&fixture.space,
            parse(&fixture.source, "(fraction 0)"), modes[mode], atom_bool, atom_expr,
            cetta_prepared_pure_constructs_expression_always,
            NULL, NULL, NULL, NULL, NULL, true, true,
            (CettaMatchDecisionSemanticIdentity){0}, NULL);
        assert(program);
        /* An operation outside this worker's domain keeps ordinary error
         * interpretation. It cannot be relabelled as logical exhaustion. */
        assert(!cetta_prepared_pure_program_execute_closed_controlled(program,
            &fixture.scratch, 0u, NULL, NULL, &returned));
        cetta_prepared_pure_program_free(program);
        destroy(&fixture);
    }
    puts("PASS: closed register/node returns separate failure, data, cancellation and refusal");
}

/* A handler can be projected only while the entire pure attempt remains
 * private. A streamed producer must not lose it when exporting alternatives. */
static void test_single_result_projection(void) {
    const char *equations[] = {
        "(= (calc $x) (+ $x 1))",
        "(= (guarded $x) (shield (calc $x)))",
    };
    Fixture fixture;
    init(&fixture, equations, 2u, "(calc 7)");
    entry_view_head = symbol_intern_cstr(g_symbols, "shield");
    entry_interpretation =
        CETTA_PREPARED_PURE_EXPRESSION_PROJECT_SINGLE_RESULT;
    Atom *call = parse(&fixture.source, "(guarded 7)");
    CettaPreparedPureProgram *program =
        cetta_prepared_pure_program_compile_closed(
            &fixture.space, call, CETTA_GSLT_PURE_CALL_EAGER,
            atom_bool, atom_expr,
            cetta_prepared_pure_constructs_expression_always,
            NULL, NULL, entry_view,
            NULL, NULL, true, true,
            (CettaMatchDecisionSemanticIdentity){0}, NULL);
    assert(program);
    Atom *answer = NULL;
    assert(cetta_prepared_pure_program_execute_closed(
        program, &fixture.scratch, 0u, &answer));
    assert(answer && atom_eq(answer, parse(&fixture.source, "8")));
    CettaPreparedPureProgram *producer =
        cetta_prepared_pure_program_compile_closed_answers(
            &fixture.space, call, CETTA_GSLT_PURE_CALL_EAGER,
            atom_bool, atom_expr,
            cetta_prepared_pure_constructs_expression_always,
            NULL, NULL, entry_view,
            NULL, NULL, true, true,
            (CettaMatchDecisionSemanticIdentity){0}, NULL);
    assert(!producer);
    /* An invalid operand aborts the private attempt; the original source
     * and its handler remain the fallback authority. */
    assert(cetta_prepared_pure_program_rebind_closed_entry_call(
        program, parse(&fixture.source, "(guarded not-a-number)")));
    answer = NULL;
    assert(!cetta_prepared_pure_program_execute_closed(
        program, &fixture.scratch, 0u, &answer));
    assert(!answer);
    cetta_prepared_pure_program_free(program);
    destroy(&fixture);

    /* The single-result executor cannot silently choose one of several
     * answers, including when the other alternative would raise. */
    const char *ambiguous[] = {
        "(= (calc $x) (+ $x 1))",
        "(= (calc $x) (/ $x 0))",
        "(= (guarded $x) (shield (calc $x)))",
    };
    init(&fixture, ambiguous, 3u, "(calc 7)");
    program = cetta_prepared_pure_program_compile_closed(
        &fixture.space, parse(&fixture.source, "(guarded 7)"),
        CETTA_GSLT_PURE_CALL_EAGER, atom_bool, atom_expr,
        cetta_prepared_pure_constructs_expression_always,
        NULL, NULL, entry_view, NULL, NULL, true, true,
        (CettaMatchDecisionSemanticIdentity){0}, NULL);
    assert(!program);
    destroy(&fixture);
}

static CettaPreparedPureAnswerCursor *open_cursor(
    Fixture *fixture, bool no_match_declines) {
    CettaPreparedPureAnswerCursorOptions options = {
        .limits = fixture->limits,
        .unmatched_call = no_match_declines
            ? CETTA_PREPARED_PURE_UNMATCHED_DECLINES
            : CETTA_PREPARED_PURE_UNMATCHED_FAILS,
        .interrupt_poll = interrupt,
        .interrupt_context = fixture,
        .interrupt_poll_interval = 1u,
        .allow_continuations = true,
    };
    options.limits.max_transitions = UINT64_MAX;
    CettaPreparedPureAnswerCursor *cursor =
        cetta_prepared_pure_answer_cursor_open(fixture->program, &options);
    assert(cursor);
    return cursor;
}

static void expect_answer(Fixture *fixture,
                          CettaPreparedPureAnswerCursor *cursor,
                          const char *expected) {
    Atom *answer = NULL;
    assert(cetta_prepared_pure_answer_cursor_next(cursor, &answer) ==
           CETTA_PREPARED_PURE_CURSOR_ANSWER);
    char *text = atom_to_string(&fixture->source, answer);
    assert(text && strcmp(text, expected) == 0);
}

static void expect_frame(Fixture *fixture,
                         const CettaPreparedPureAnswerCursor *cursor,
                         size_t index, const char *call,
                         uint32_t next_ordinal) {
    CettaPreparedPureAnswerFrame frame;
    assert(cetta_prepared_pure_answer_cursor_frame(cursor, index, &frame));
    Atom *expected = parse(&fixture->source, call);
    assert(atom_is_symbol_id(expected->expr.elems[0], frame.head));
    assert(frame.arity + 1u == expected->expr.len);
    for (uint32_t i = 0u; i < frame.arity; i++)
        assert(atom_eq(frame.arguments[i], expected->expr.elems[i + 1u]));
    assert(frame.next_ordinal == next_ordinal);
    assert((frame.next_ordinal < frame.equation_count) ==
           (frame.next_equation != NULL));
}

/* Suspension yields the enumeration order, and the frontier after each
 * answer is the stack of unfinished calls with their next occurrences. */
static void test_cursor_frontier_between_answers(void) {
    const char *equations[] = {
        "(= (g (S $n)) (g $n))",
        "(= (g $n) $n)",
    };
    Fixture fixture;
    init(&fixture, equations, 2u, "(g (S (S Z)))");
    CettaPreparedPureAnswerCursor *cursor = open_cursor(&fixture, false);
    expect_answer(&fixture, cursor, "Z");
    /* (g Z) has tried both equations; both enclosing calls still owe the
     * second one. */
    assert(cetta_prepared_pure_answer_cursor_frame_count(cursor) == 3u);
    expect_frame(&fixture, cursor, 0u, "(g (S (S Z)))", 1u);
    expect_frame(&fixture, cursor, 1u, "(g (S Z))", 1u);
    expect_frame(&fixture, cursor, 2u, "(g Z)", 2u);
    expect_answer(&fixture, cursor, "(S Z)");
    assert(cetta_prepared_pure_answer_cursor_frame_count(cursor) == 2u);
    expect_answer(&fixture, cursor, "(S (S Z))");
    Atom *answer = NULL;
    assert(cetta_prepared_pure_answer_cursor_next(cursor, &answer) ==
           CETTA_PREPARED_PURE_CURSOR_EXHAUSTED);
    assert(cetta_prepared_pure_answer_cursor_frame_count(cursor) == 0u);
    cetta_prepared_pure_answer_cursor_close(cursor);
    destroy(&fixture);
}

/* A last call replaces its caller, so the frontier stays one call deep. */
static void test_cursor_last_call_replaces_caller(void) {
    const char *equations[] = {
        "(= (pick (Cons $x $xs)) $x)",
        "(= (pick (Cons $x (Cons $y $ys))) (pick (Cons $y $ys)))",
    };
    Fixture fixture;
    init(&fixture, equations, 2u, "(pick (Cons a (Cons b (Cons c Nil))))");
    CettaPreparedPureAnswerCursor *cursor = open_cursor(&fixture, false);
    expect_answer(&fixture, cursor, "a");
    expect_frame(&fixture, cursor, 0u,
                 "(pick (Cons a (Cons b (Cons c Nil))))", 1u);
    expect_answer(&fixture, cursor, "b");
    assert(cetta_prepared_pure_answer_cursor_frame_count(cursor) == 1u);
    expect_frame(&fixture, cursor, 0u, "(pick (Cons b (Cons c Nil)))", 1u);
    expect_answer(&fixture, cursor, "c");
    Atom *answer = NULL;
    assert(cetta_prepared_pure_answer_cursor_next(cursor, &answer) ==
           CETTA_PREPARED_PURE_CURSOR_EXHAUSTED);
    assert(cetta_prepared_pure_answer_cursor_answer_count(cursor) == 3u);
    assert(cetta_prepared_pure_answer_cursor_tail_call_count(cursor) == 2u);
    cetta_prepared_pure_answer_cursor_close(cursor);
    destroy(&fixture);
}

/* A call no equation matches is zero answers, or a decline on request. */
static void test_cursor_unmatched_call(void) {
    const char *equations[] = {
        "(= (pick (Cons $x $xs)) $x)",
        "(= (pick (Cons $x (Cons $y $ys))) (pick (Cons $y $ys)))",
    };
    Fixture fixture;
    init(&fixture, equations, 2u, "(pick Nil)");
    Atom *answer = NULL;
    CettaPreparedPureAnswerCursor *cursor = open_cursor(&fixture, false);
    assert(cetta_prepared_pure_answer_cursor_next(cursor, &answer) ==
           CETTA_PREPARED_PURE_CURSOR_EXHAUSTED);
    cetta_prepared_pure_answer_cursor_close(cursor);
    cursor = open_cursor(&fixture, true);
    assert(cetta_prepared_pure_answer_cursor_next(cursor, &answer) ==
           CETTA_PREPARED_PURE_CURSOR_HANDOFF);
    assert(cetta_prepared_pure_answer_cursor_handoff_reason(cursor) ==
           CETTA_PREPARED_PURE_HANDOFF_NO_MATCH);
    cetta_prepared_pure_answer_cursor_close(cursor);
    destroy(&fixture);
}

/* A program change between answers stops the cursor before any step, with
 * the frontier intact; the cursor keeps its program alive meanwhile. */
static void test_cursor_stale_program_and_retention(void) {
    const char *equations[] = {
        "(= (pick (Cons $x $xs)) $x)",
        "(= (pick (Cons $x (Cons $y $ys))) (pick (Cons $y $ys)))",
    };
    Fixture fixture;
    init(&fixture, equations, 2u, "(pick (Cons a (Cons b Nil)))");
    CettaPreparedPureAnswerCursor *cursor = open_cursor(&fixture, false);
    expect_answer(&fixture, cursor, "a");
    /* The cache's owner releases the program while the cursor reads it. */
    cetta_prepared_pure_program_free(fixture.program);
    fixture.program = NULL;
    assert(space_admit_atom(&fixture.space, &fixture.source,
                           parse(&fixture.source, "(= (pick $l) other)")));
    Atom *answer = NULL;
    assert(cetta_prepared_pure_answer_cursor_next(cursor, &answer) ==
           CETTA_PREPARED_PURE_CURSOR_HANDOFF);
    assert(cetta_prepared_pure_answer_cursor_handoff_reason(cursor) ==
           CETTA_PREPARED_PURE_HANDOFF_STALE);
    assert(cetta_prepared_pure_answer_cursor_frame_count(cursor) == 1u);
    expect_frame(&fixture, cursor, 0u, "(pick (Cons a (Cons b Nil)))", 1u);
    /* Stopped cursors stay stopped. */
    assert(cetta_prepared_pure_answer_cursor_next(cursor, &answer) ==
           CETTA_PREPARED_PURE_CURSOR_HANDOFF);
    cetta_prepared_pure_answer_cursor_close(cursor);
    destroy(&fixture);
}

/* After detaching, the cursor no longer reads the storage of its call. */
static void test_cursor_detach(void) {
    const char *equations[] = {
        "(= (pick (Cons $x $xs)) $x)",
        "(= (pick (Cons $x (Cons $y $ys))) (pick (Cons $y $ys)))",
    };
    Fixture fixture;
    init(&fixture, equations, 2u, "(pick (Cons a Nil))");
    Arena call_arena;
    arena_init(&call_arena);
    arena_set_hashcons(&call_arena, NULL);
    ArenaMark empty = arena_mark(&call_arena);
    Atom *call = parse(&call_arena, "(pick (Cons a (Cons b (Cons c Nil))))");
    assert(cetta_prepared_pure_program_rebind_closed_entry_call(
        fixture.program, call));
    CettaPreparedPureAnswerCursor *cursor = open_cursor(&fixture, false);
    cetta_prepared_pure_program_clear_closed_entry_call(fixture.program);
    expect_answer(&fixture, cursor, "a");
    assert(cetta_prepared_pure_answer_cursor_detach(cursor));
    assert(cetta_prepared_pure_answer_cursor_detach(cursor));
    /* Reuse the released storage for unrelated values. */
    arena_reset(&call_arena, empty);
    for (int i = 0; i < 64; i++)
        (void)parse(&call_arena, "(noise (noise (noise noise)))");
    expect_answer(&fixture, cursor, "b");
    expect_answer(&fixture, cursor, "c");
    Atom *answer = NULL;
    assert(cetta_prepared_pure_answer_cursor_next(cursor, &answer) ==
           CETTA_PREPARED_PURE_CURSOR_EXHAUSTED);
    cetta_prepared_pure_answer_cursor_close(cursor);
    arena_free(&call_arena);
    destroy(&fixture);
}

/* Pending non-tail calls retain locals as well as frontier arguments.  Move
 * both before the consumer reuses the storage of its original call. */
static void test_cursor_detach_continuations(void) {
    const char *equations[] = {
        "(= (pick (Cons $x $xs)) $x)",
        "(= (pick (Cons $x (Cons $y $ys))) (pick (Cons $y $ys)))",
        "(= (pair $xs) (let $x (pick $xs) (Pair $xs $x)))",
        "(= (outer $xs) (Box $xs (pair $xs)))",
    };
    /* Cover detachment before stepping and with nested continuations live. */
    for (int yielded = 0; yielded <= 1; yielded++) {
        Fixture fixture;
        init(&fixture, equations, 4u, "(outer (Cons a Nil))");
        Arena call_arena;
        arena_init(&call_arena);
        arena_set_hashcons(&call_arena, NULL);
        ArenaMark empty = arena_mark(&call_arena);
        Atom *call = parse(&call_arena,
            "(outer (Cons a (Cons b (Cons c Nil))))");
        assert(cetta_prepared_pure_program_rebind_closed_entry_call(
            fixture.program, call));
        CettaPreparedPureAnswerCursor *cursor = open_cursor(&fixture, false);
        cetta_prepared_pure_program_clear_closed_entry_call(fixture.program);
        const char *answers[] = {
            "(Box (Cons a (Cons b (Cons c Nil))) (Pair (Cons a (Cons b (Cons c Nil))) a))",
            "(Box (Cons a (Cons b (Cons c Nil))) (Pair (Cons a (Cons b (Cons c Nil))) b))",
            "(Box (Cons a (Cons b (Cons c Nil))) (Pair (Cons a (Cons b (Cons c Nil))) c))",
        };
        if (yielded)
            expect_answer(&fixture, cursor, answers[0]);
        assert(cetta_prepared_pure_answer_cursor_detach(cursor));
        assert(cetta_prepared_pure_answer_cursor_detach(cursor));
        arena_reset(&call_arena, empty);
        for (int i = 0; i < 64; i++)
            (void)parse(&call_arena, "(noise (noise (noise noise)))");
        for (int i = yielded; i < 3; i++)
            expect_answer(&fixture, cursor, answers[i]);
        Atom *answer = NULL;
        assert(cetta_prepared_pure_answer_cursor_next(cursor, &answer) ==
               CETTA_PREPARED_PURE_CURSOR_EXHAUSTED);
        cetta_prepared_pure_answer_cursor_close(cursor);
        arena_free(&call_arena);
        destroy(&fixture);
    }
}

/* A chain of last calls keeps the frontier one call deep while it grows
 * its argument; the scratch purse, not the frontier, ends the stream. */
static void test_cursor_last_call_chain_is_bounded(void) {
    const char *equations[] = {
        "(= (count (S (S (S (S (S (S (S (S $n))))))))) done)",
        "(= (count $n) (count (S $n)))",
    };
    Fixture fixture;
    init(&fixture, equations, 2u, "(count Z)");
    fixture.limits.max_scratch_bytes = 64u * 1024u;
    CettaPreparedPureAnswerCursor *cursor = open_cursor(&fixture, false);
    Atom *answer = NULL;
    size_t answers = 0u;
    CettaPreparedPureCursorStep step;
    while ((step = cetta_prepared_pure_answer_cursor_next(cursor, &answer)) ==
           CETTA_PREPARED_PURE_CURSOR_ANSWER) {
        char *text = atom_to_string(&fixture.source, answer);
        assert(text && strcmp(text, "done") == 0);
        assert(cetta_prepared_pure_answer_cursor_frame_count(cursor) == 1u);
        answers++;
    }
    assert(step == CETTA_PREPARED_PURE_CURSOR_HANDOFF);
    assert(cetta_prepared_pure_answer_cursor_handoff_reason(cursor) ==
           CETTA_PREPARED_PURE_HANDOFF_LIMIT);
    assert(answers > 64u);
    assert(cetta_prepared_pure_answer_cursor_frame_count(cursor) == 1u);
    cetta_prepared_pure_answer_cursor_close(cursor);
    destroy(&fixture);
}

/* A scalar generator has a fixed live frontier despite an unbounded number
 * of answers. Consuming an answer does not retain its abandoned arithmetic
 * temporaries, and closing the producer does not evaluate another step. */
static void test_cursor_scalar_frontier_reclamation(void) {
    const char *equations[] = {
        "(= (ticks $n) $n)",
        "(= (ticks $n) (ticks (+ $n 1)))",
    };
    Fixture fixture;
    init(&fixture, equations, 2u, "(ticks 0)");
    fixture.limits.max_scratch_bytes = 128u * 1024u;
    CettaPreparedPureAnswerCursor *cursor = open_cursor(&fixture, false);
    Arena selected;
    arena_init_detached(&selected);
    Atom *kept = NULL;
    size_t peak_live = 0u, peak_reserved = 0u, peak_metadata = 0u;
    size_t warmed_metadata = 0u;
    for (unsigned i = 0u; i < 4000u; i++) {
        Atom *answer = NULL;
        CettaPreparedPureCursorStep step =
            cetta_prepared_pure_answer_cursor_next(cursor, &answer);
        if (step != CETTA_PREPARED_PURE_CURSOR_ANSWER)
            fprintf(stderr, "scalar frontier stopped at %u: reason %u\n", i,
                    cetta_prepared_pure_answer_cursor_handoff_reason(cursor));
        assert(step == CETTA_PREPARED_PURE_CURSOR_ANSWER);
        assert(answer && answer->kind == ATOM_GROUNDED &&
               answer->ground.gkind == GV_INT && answer->ground.ival == i);
        assert(cetta_prepared_pure_answer_cursor_frame_count(cursor) == 1u);
        CettaPreparedPureCursorStorage storage =
            cetta_prepared_pure_answer_cursor_storage(cursor);
        if (storage.live_bytes > peak_live)
            peak_live = storage.live_bytes;
        if (storage.reserved_bytes > peak_reserved)
            peak_reserved = storage.reserved_bytes;
        if (storage.metadata_bytes > peak_metadata)
            peak_metadata = storage.metadata_bytes;
        if (i == 32u)
            warmed_metadata = storage.metadata_bytes;
        if (i > 32u)
            assert(storage.metadata_bytes == warmed_metadata);
        if (i == 7u)
            kept = atom_deep_copy(&selected, answer);
    }
    assert(cetta_prepared_pure_answer_cursor_answer_count(cursor) == 4000u);
    assert(cetta_prepared_pure_answer_cursor_tail_call_count(cursor) == 3999u);
    CettaPreparedPureCursorStorage storage =
        cetta_prepared_pure_answer_cursor_storage(cursor);
    assert(storage.collections > 0u);
    assert(peak_live < fixture.limits.max_scratch_bytes);
    assert(peak_reserved <= fixture.limits.max_scratch_bytes);
    assert(peak_metadata == warmed_metadata);
    printf("owned scalar frontier: 4000 answers, peak %zu live / %zu reserved / "
           "%zu metadata bytes, %llu collections\n", peak_live, peak_reserved,
           peak_metadata, (unsigned long long)storage.collections);
    cetta_prepared_pure_answer_cursor_close(cursor);
    assert(kept && kept->ground.ival == 7);
    arena_free(&selected);
    destroy(&fixture);
}

/* Repeated argument roots remain aliases after relocation, while two equal
 * equation occurrences still produce two answers. The caller's input can be
 * reset after detachment and a published answer outlives the whole cursor. */
static void test_cursor_nested_frontier_reclamation(void) {
    const char *equations[] = {
        "(= (ticks $n) $n)",
        "(= (ticks $n) (ticks (+ $n 1)))",
        "(= (wrapped $n $payload) (let $value (ticks $n) (Pair $payload $payload $value)))",
        "(= (outer $n $payload) (Box $payload (wrapped $n $payload)))",
        "(= (outer $n $payload) (Fallback $payload))",
    };
    Fixture fixture;
    init(&fixture, equations, 5u, "(outer 0 (Cons kept Nil))");
    fixture.limits.max_scratch_bytes = 128u * 1024u;
    CettaPreparedPureAnswerCursor *cursor = open_cursor(&fixture, false);
    assert(cetta_prepared_pure_answer_cursor_detach(cursor));
    size_t peak_live = 0u, peak_reserved = 0u, metadata = 0u;
    Arena publication;
    arena_init_detached(&publication);
    Atom *kept = NULL;
    for (unsigned i = 0u; i < 4000u; i++) {
        Atom *answer = NULL;
        CettaPreparedPureCursorStep step =
            cetta_prepared_pure_answer_cursor_next(cursor, &answer);
        if (step != CETTA_PREPARED_PURE_CURSOR_ANSWER)
            fprintf(stderr, "nested frontier stopped at %u: reason %u\n", i,
                    cetta_prepared_pure_answer_cursor_handoff_reason(cursor));
        assert(step == CETTA_PREPARED_PURE_CURSOR_ANSWER);
        assert(answer->kind == ATOM_EXPR && answer->expr.len == 3u);
        Atom *pair = answer->expr.elems[2];
        assert(pair->kind == ATOM_EXPR && pair->expr.len == 4u);
        assert(pair->expr.elems[1] == pair->expr.elems[2]);
        assert(answer->expr.elems[1] == pair->expr.elems[1]);
        assert(pair->expr.elems[3]->ground.ival == i);
        assert(cetta_prepared_pure_answer_cursor_frame_count(cursor) == 2u);
        expect_frame(&fixture, cursor, 0u, "(outer 0 (Cons kept Nil))", 1u);
        CettaPreparedPureCursorStorage storage =
            cetta_prepared_pure_answer_cursor_storage(cursor);
        if (storage.live_bytes > peak_live) peak_live = storage.live_bytes;
        if (storage.reserved_bytes > peak_reserved) peak_reserved = storage.reserved_bytes;
        if (i == 32u) metadata = storage.metadata_bytes;
        if (i > 32u) assert(storage.metadata_bytes == metadata);
        if (i == 7u) kept = atom_deep_copy(&publication, answer);
    }
    CettaPreparedPureCursorStorage storage =
        cetta_prepared_pure_answer_cursor_storage(cursor);
    assert(storage.collections > 0u);
    assert(storage.copied_bytes > 0u && storage.copied_bytes < 64u * 1024u);
    assert(peak_live < 96u * 1024u && peak_reserved <= 128u * 1024u);
    printf("owned nested frontier: 4000 answers, peak %zu live / %zu reserved / "
           "%zu metadata bytes, %llu collections, %llu copied bytes\n",
           peak_live, peak_reserved, metadata,
           (unsigned long long)storage.collections,
           (unsigned long long)storage.copied_bytes);
    cetta_prepared_pure_answer_cursor_close(cursor);
    assert(kept->expr.elems[2]->expr.elems[3]->ground.ival == 7);
    assert(kept->expr.elems[1] == kept->expr.elems[2]->expr.elems[1]);
    arena_free(&publication);
    destroy(&fixture);
}

static void test_cursor_collection_preserves_shared_frontier(void) {
    const char *equations[] = {
        "(= (ticks-pair $n $x $y) (Pair $n $x $y))",
        "(= (ticks-pair $n $x $y) (Pair $n $x $y))",
        "(= (ticks-pair $n $x $y) (ticks-pair (+ $n 1) $x $y))",
    };
    Fixture fixture;
    init(&fixture, equations, 3u, "(ticks-pair 0 a a)");
    fixture.limits.max_scratch_bytes = 128u * 1024u;
    Arena source, selected;
    arena_init_detached(&source);
    arena_init_detached(&selected);
    ArenaMark empty = arena_mark(&source);
    Atom *payload = parse(&source, "(nested (bytes abc) (more xyz))");
    Atom *parts[] = {atom_symbol(&source, "ticks-pair"), atom_int(&source, 0),
                     payload, payload};
    assert(cetta_prepared_pure_program_rebind_closed_entry_call(
        fixture.program, atom_expr(&source, parts, 4u)));
    CettaPreparedPureAnswerCursor *cursor = open_cursor(&fixture, false);
    cetta_prepared_pure_program_clear_closed_entry_call(fixture.program);
    assert(cetta_prepared_pure_answer_cursor_detach(cursor));
    arena_reset(&source, empty);
    Atom *kept = NULL;
    for (unsigned i = 0u; i < 4000u; i++) {
        Atom *answer = NULL;
        assert(cetta_prepared_pure_answer_cursor_next(cursor, &answer) ==
               CETTA_PREPARED_PURE_CURSOR_ANSWER);
        assert(answer && answer->kind == ATOM_EXPR && answer->expr.len == 4u);
        assert(answer->expr.elems[1]->ground.ival == i / 2u);
        assert(answer->expr.elems[2] == answer->expr.elems[3]);
        if (i == 3999u)
            kept = atom_deep_copy(&selected, answer);
    }
    assert(cetta_prepared_pure_answer_cursor_answer_count(cursor) == 4000u);
    assert(cetta_prepared_pure_answer_cursor_tail_call_count(cursor) == 1999u);
    assert(cetta_prepared_pure_answer_cursor_storage(cursor).collections > 0u);
    cetta_prepared_pure_answer_cursor_close(cursor);
    assert(kept && kept->expr.elems[1]->ground.ival == 1999);
    assert(kept->expr.elems[2] == kept->expr.elems[3]);
    assert(atom_eq(kept->expr.elems[2],
                   parse(&source, "(nested (bytes abc) (more xyz))")));
    arena_free(&source);
    arena_free(&selected);
    destroy(&fixture);
}

/* Reclaiming dead values does not refill a finite execution allowance. */
static void test_cursor_collection_keeps_transition_limit(void) {
    const char *equations[] = {
        "(= (ticks $n) $n)",
        "(= (ticks $n) (ticks (+ $n 1)))",
    };
    Fixture fixture;
    init(&fixture, equations, 2u, "(ticks 0)");
    fixture.limits.max_transitions = 20000u;
    fixture.limits.max_scratch_bytes = 128u * 1024u;
    CettaPreparedPureAnswerCursorOptions options = {
        .limits = fixture.limits,
        .unmatched_call = CETTA_PREPARED_PURE_UNMATCHED_FAILS,
        .allow_continuations = true,
    };
    CettaPreparedPureAnswerCursor *cursor =
        cetta_prepared_pure_answer_cursor_open(fixture.program, &options);
    assert(cursor);
    uint64_t answers = 0u;
    Atom *answer = NULL;
    CettaPreparedPureCursorStep step;
    while ((step = cetta_prepared_pure_answer_cursor_next(cursor, &answer)) ==
           CETTA_PREPARED_PURE_CURSOR_ANSWER) {
        assert(answer && answer->kind == ATOM_GROUNDED &&
               answer->ground.gkind == GV_INT && answer->ground.ival == answers);
        assert(++answers < fixture.limits.max_transitions);
    }
    assert(step == CETTA_PREPARED_PURE_CURSOR_HANDOFF);
    assert(cetta_prepared_pure_answer_cursor_handoff_reason(cursor) ==
           CETTA_PREPARED_PURE_HANDOFF_LIMIT);
    assert(cetta_prepared_pure_answer_cursor_storage(cursor).collections > 0u);
    assert(cetta_prepared_pure_answer_cursor_answer_count(cursor) == answers);
    assert(cetta_prepared_pure_answer_cursor_frame_count(cursor) == 1u);
    cetta_prepared_pure_answer_cursor_close(cursor);
    destroy(&fixture);
}

/* A spent purse stops before the step that would exceed it. */
static void test_cursor_limit_keeps_frontier(void) {
    const char *equations[] = {
        "(= (grow $n) $n)",
        "(= (grow $n) (grow (S $n)))",
    };
    Fixture fixture;
    init(&fixture, equations, 2u, "(grow Z)");
    size_t one_constructor = 0u;
    assert(atom_expr_allocation_bound(2u, &one_constructor));
    fixture.limits.max_scratch_bytes = 2u * one_constructor;
    CettaPreparedPureAnswerCursor *cursor = open_cursor(&fixture, false);
    expect_answer(&fixture, cursor, "Z");
    expect_answer(&fixture, cursor, "(S Z)");
    expect_answer(&fixture, cursor, "(S (S Z))");
    Atom *answer = NULL;
    assert(cetta_prepared_pure_answer_cursor_next(cursor, &answer) ==
           CETTA_PREPARED_PURE_CURSOR_HANDOFF);
    assert(cetta_prepared_pure_answer_cursor_handoff_reason(cursor) ==
           CETTA_PREPARED_PURE_HANDOFF_LIMIT);
    assert(cetta_prepared_pure_answer_cursor_frame_count(cursor) == 1u);
    expect_frame(&fixture, cursor, 0u, "(grow (S (S Z)))", 1u);
    cetta_prepared_pure_answer_cursor_close(cursor);
    destroy(&fixture);
}

static CettaPreparedPureExpressionViewState zero_view(
    const Atom *expression, const CettaComputationPlan *computation,
    CettaPreparedPureExpressionView *view) {
    (void)computation;
    (void)view;
    return expression && expression->kind == ATOM_EXPR &&
           expression->expr.len == 1u &&
           atom_is_symbol_id(expression->expr.elems[0],
                             symbol_intern_cstr(g_symbols, "empty"))
        ? CETTA_PREPARED_PURE_EXPRESSION_ZERO
        : CETTA_PREPARED_PURE_EXPRESSION_DEFAULT;
}

static CettaPreparedPureExpressionViewState case_view(
    const Atom *expression, const CettaComputationPlan *computation,
    CettaPreparedPureExpressionView *view) {
    if (expression && expression->kind == ATOM_EXPR &&
        expression->expr.len == 3u &&
        atom_is_symbol_id(expression->expr.elems[0], g_builtin_syms.case_text))
        return CETTA_PREPARED_PURE_EXPRESSION_SELECT;
    return zero_view(expression, computation, view);
}

static unsigned pair_pattern_trials;

/* A dialect view may refuse a value without declaring a mismatch. The
 * successful view checks the constructor and exposes its two fields. */
static CettaPreparedPurePatternViewState pair_pattern_view(
        const Atom *pattern, const Atom *value,
        CettaPreparedPurePatternView *view) {
    SymbolId pair = symbol_intern_cstr(g_symbols, "Pair");
    if (pattern->kind != ATOM_EXPR || pattern->expr.len != 3u ||
        !atom_is_symbol_id(pattern->expr.elems[0], pair))
        return CETTA_PREPARED_PURE_PATTERN_VIEW_NOT_APPLICABLE;
    pair_pattern_trials++;
    if (value->kind != ATOM_EXPR || value->expr.len != 3u)
        return CETTA_PREPARED_PURE_PATTERN_VIEW_MISMATCH;
    if (atom_is_symbol_id(value->expr.elems[0],
                         symbol_intern_cstr(g_symbols, "Opaque")))
        return CETTA_PREPARED_PURE_PATTERN_VIEW_UNDECIDED;
    if (!atom_is_symbol_id(value->expr.elems[0], pair))
        return CETTA_PREPARED_PURE_PATTERN_VIEW_MISMATCH;
    view->pattern_children = pattern->expr.elems + 1u;
    view->value_children = value->expr.elems + 1u;
    view->child_count = 2u;
    return CETTA_PREPARED_PURE_PATTERN_VIEW_DECOMPOSE;
}

/* A ground source pattern can still require the dialect view. Its
 * refusal must reach the caller even below an ordinary constructor,
 * before a later case arm or equation can supply an answer. */
static void test_ground_pattern_view(void) {
    const char *equations[] = {
        "(= (ground-select $value) (case $value "
        "(((Outer (Pair a b)) Hit) ($_otherwise Miss))))",
        "(= (ground-equation (Outer (Pair a b))) Hit)",
        "(= (ground-equation $otherwise) Miss)",
    };
    const char *calls[] = {
        "(ground-select (Outer (Pair a b)))",
        "(ground-select (Outer (Pair b a)))",
        "(ground-select (Outer (Opaque a b)))",
        "(ground-equation (Outer (Opaque a b)))",
    };
    for (unsigned i = 0u; i < 4u; ++i) {
        Fixture fixture;
        init_with_views(&fixture, equations, 3u, calls[i],
                        case_view, pair_pattern_view, atom_bool);
        pair_pattern_trials = 0u;
        if (i < 2u)
            fixture.expected[0] = i ? "Miss" : "Hit";
        uint64_t tails = 0u;
        CettaPreparedPureAnswersResult result = run(&fixture, &tails);
        assert(result == (i < 2u ? CETTA_PREPARED_PURE_ANSWERS_COMPLETE
                                 : CETTA_PREPARED_PURE_ANSWERS_DECLINED));
        assert(fixture.answers == (i < 2u ? 1u : 0u));
        assert(pair_pattern_trials == 1u);
        destroy(&fixture);
    }
    puts("prepared ground patterns: nested views, matches, mismatch and refusal passed");
}

static void test_case_match_once(void) {
    const char *equations[] = {
        "(= (two $a $b) (First $a $b))",
        "(= (two $a $b) (Second $a $b))",
        "(= (trial $value) (case $value "
        "(((Pair $x $x) (two $x $x)) "
        "((Pair $left $right) (two $left $right)))))",
    };
    const char *calls[] = {
        "(trial (Pair a b))", "(trial (Pair a a))", "(trial (Opaque a b))",
    };
    for (unsigned mode = 0u; mode < 3u; mode++) {
        Fixture fixture;
        init_with_views(&fixture, equations, 3u, calls[mode],
                        case_view, pair_pattern_view, atom_bool);
        assert(cetta_prepared_pure_program_has_branches(fixture.program));
        pair_pattern_trials = 0u;
        if (mode < 2u) {
            fixture.expected[0] = mode ? "(First a a)" : "(First a b)";
            fixture.expected[1] = mode ? "(Second a a)" : "(Second a b)";
        }
        uint64_t tails = 0u;
        CettaPreparedPureAnswersResult result = run(&fixture, &tails);
        assert(result == (mode == 2u ? CETTA_PREPARED_PURE_ANSWERS_DECLINED
                                    : CETTA_PREPARED_PURE_ANSWERS_COMPLETE));
        assert(fixture.answers == (mode == 2u ? 0u : 2u));
        assert(pair_pattern_trials == (mode == 0u ? 2u : 1u));
        destroy(&fixture);
    }
    puts("prepared case: one match per tried arm, rollback, first success and refusal passed");
}

/* Each answer of a call resumes its caller's body from the same state. */
static void test_continuation_permutations(void) {
    const char *equations[] = {
        "(= (select (Cons $x $xs)) (Pair $x $xs))",
        "(= (select (Cons $x $xs)) (let (Pair $y $ys) (select $xs) "
        "(Pair $y (Cons $x $ys))))",
        "(= (perm Nil) Nil)",
        "(= (perm (Cons $h $t)) (let (Pair $y $ys) (select (Cons $h $t)) "
        "(Cons $y (perm $ys))))",
    };
    Fixture fixture;
    init(&fixture, equations, 4u, "(perm (Cons a (Cons b (Cons c Nil))))");
    /* Selecting from Nil matches no equation and fails. */
    fixture.unmatched_call = CETTA_PREPARED_PURE_UNMATCHED_FAILS;
    fixture.expected[0] = "(Cons a (Cons b (Cons c Nil)))";
    fixture.expected[1] = "(Cons a (Cons c (Cons b Nil)))";
    fixture.expected[2] = "(Cons b (Cons a (Cons c Nil)))";
    fixture.expected[3] = "(Cons b (Cons c (Cons a Nil)))";
    uint64_t tails = 0u;
    assert(run(&fixture, &tails) == CETTA_PREPARED_PURE_ANSWERS_COMPLETE);
    assert(fixture.answers == 6u);
    /* Continuations have no equation-choice reading: a consumer that hands
     * a frontier to equation search cannot open this program. */
    CettaPreparedPureAnswerCursorOptions lazy = {
        .limits = fixture.limits,
    };
    assert(!cetta_prepared_pure_answer_cursor_open(fixture.program, &lazy));
    destroy(&fixture);
}

/* Saved locals, not just pending call arguments, must survive detachment.
 * Equal inputs still produce separate ordered occurrences after the caller
 * arena has been freed.  Exercise fresh and partially consumed frontiers. */
static void test_continuation_detach(void) {
    const char *equations[] = {
        "(= (select (Cons $x $xs)) (Pair $x $xs))",
        "(= (select (Cons $x $xs)) (let (Pair $y $ys) (select $xs) "
        "(Pair $y (Cons $x $ys))))",
        "(= (perm Nil) Nil)",
        "(= (perm (Cons $h $t)) (let (Pair $y $ys) (select (Cons $h $t)) "
        "(Cons $y (perm $ys))))",
    };
    const char *expected[] = {
        "(Cons a (Cons a (Cons b Nil)))",
        "(Cons a (Cons b (Cons a Nil)))",
        "(Cons a (Cons a (Cons b Nil)))",
        "(Cons a (Cons b (Cons a Nil)))",
        "(Cons b (Cons a (Cons a Nil)))",
        "(Cons b (Cons a (Cons a Nil)))",
    };
    const size_t detach_after[] = {0u, 1u, 3u};
    for (size_t run = 0u; run < 3u; run++) {
        Fixture fixture;
        init(&fixture, equations, 4u, "(perm (Cons a Nil))");
        Arena call_arena;
        arena_init(&call_arena);
        arena_set_hashcons(&call_arena, NULL);
        Atom *call = parse(&call_arena, "(perm (Cons a (Cons a (Cons b Nil))))");
        assert(cetta_prepared_pure_program_rebind_closed_entry_call(
            fixture.program, call));
        CettaPreparedPureAnswerCursor *cursor = open_cursor(&fixture, false);
        cetta_prepared_pure_program_clear_closed_entry_call(fixture.program);
        for (size_t index = 0u; index < 6u; index++) {
            if (index == detach_after[run]) {
                assert(cetta_prepared_pure_answer_cursor_detach(cursor));
                assert(cetta_prepared_pure_answer_cursor_detach(cursor));
                arena_free(&call_arena);
                arena_init(&call_arena);
                arena_set_hashcons(&call_arena, NULL);
                for (size_t noise = 0u; noise < 64u; noise++)
                    (void)parse(&call_arena, "(noise (noise (noise noise)))");
            }
            expect_answer(&fixture, cursor, expected[index]);
        }
        Atom *answer = NULL;
        assert(cetta_prepared_pure_answer_cursor_next(cursor, &answer) ==
               CETTA_PREPARED_PURE_CURSOR_EXHAUSTED);
        cetta_prepared_pure_answer_cursor_close(cursor);
        arena_free(&call_arena);
        destroy(&fixture);
    }
}

/* A call that matches no equation answers by dialect: nothing, a decline,
 * or itself as data. */
static void test_continuation_unmatched_call_rules(void) {
    const char *equations[] = {
        "(= (f a) b)", "(= (f a) c)",
        "(= (g $x) (Box (f $x)))",
    };
    Fixture fixture;
    init(&fixture, equations, 3u, "(g z)");
    uint64_t tails = 0u;
    fixture.unmatched_call = CETTA_PREPARED_PURE_UNMATCHED_FAILS;
    assert(run(&fixture, &tails) == CETTA_PREPARED_PURE_ANSWERS_COMPLETE);
    assert(fixture.answers == 0u);
    fixture.unmatched_call = CETTA_PREPARED_PURE_UNMATCHED_DECLINES;
    assert(run(&fixture, &tails) == CETTA_PREPARED_PURE_ANSWERS_DECLINED);
    assert(fixture.answers == 0u);
    fixture.unmatched_call = CETTA_PREPARED_PURE_UNMATCHED_REDUCES_TO_ITSELF;
    fixture.expected[0] = "(Box (f z))";
    assert(run(&fixture, &tails) == CETTA_PREPARED_PURE_ANSWERS_COMPLETE);
    assert(fixture.answers == 1u);
    destroy(&fixture);
}

/* A guard selects a branch; choice zero leaves no answer on its path. */
static void test_continuation_guard_and_zero(void) {
    const char *equations[] = {
        "(= (letter) a)", "(= (letter) b)", "(= (letter) c)",
        "(= (keep a) True)", "(= (keep b) False)", "(= (keep c) True)",
        "(= (kept) (let $x (letter) (if (keep $x) (Kept $x) (empty))))",
    };
    Fixture fixture;
    init_with_view(&fixture, equations, 7u, "(kept)", zero_view, atom_bool);
    fixture.expected[0] = "(Kept a)";
    fixture.expected[1] = "(Kept c)";
    uint64_t tails = 0u;
    assert(run(&fixture, &tails) == CETTA_PREPARED_PURE_ANSWERS_COMPLETE);
    assert(fixture.answers == 2u);
    destroy(&fixture);
}

/* Operands run left to right, so every combination appears in order. */
static void test_continuation_operand_order(void) {
    const char *equations[] = {
        "(= (coin) h)", "(= (coin) t)",
        "(= (toss) (Toss (coin) (coin)))",
    };
    Fixture fixture;
    init(&fixture, equations, 3u, "(toss)");
    fixture.expected[0] = "(Toss h h)";
    fixture.expected[1] = "(Toss h t)";
    fixture.expected[2] = "(Toss t h)";
    fixture.expected[3] = "(Toss t t)";
    uint64_t tails = 0u;
    assert(run(&fixture, &tails) == CETTA_PREPARED_PURE_ANSWERS_COMPLETE);
    assert(fixture.answers == 4u);
    destroy(&fixture);
}

/* A value the let pattern refuses leaves no answer; the others remain, with
 * their multiplicity. */
static void test_continuation_let_mismatch(void) {
    const char *equations[] = {
        "(= (perhaps) (Some 1))", "(= (perhaps) None)",
        "(= (perhaps) (Some 2))", "(= (perhaps) (Some 1))",
        "(= (somes) (let (Some $x) (perhaps) (Got $x)))",
    };
    Fixture fixture;
    init(&fixture, equations, 5u, "(somes)");
    fixture.expected[0] = "(Got 1)";
    fixture.expected[1] = "(Got 2)";
    fixture.expected[2] = "(Got 1)";
    uint64_t tails = 0u;
    assert(run(&fixture, &tails) == CETTA_PREPARED_PURE_ANSWERS_COMPLETE);
    assert(fixture.answers == 3u);
    destroy(&fixture);
}

/* Choice zero as an operand empties the whole value. */
static void test_continuation_zero_operand(void) {
    const char *equations[] = {
        "(= (gen) one)", "(= (gen) two)",
        "(= (bad) (Pair (gen) (empty)))",
    };
    Fixture fixture;
    init_with_view(&fixture, equations, 3u, "(bad)", zero_view, atom_bool);
    uint64_t tails = 0u;
    assert(run(&fixture, &tails) == CETTA_PREPARED_PURE_ANSWERS_COMPLETE);
    assert(fixture.answers == 0u);
    destroy(&fixture);
}

/* A single-equation head whose body chooses is not deterministic: its calls
 * are entered, not evaluated inline. */
static void test_continuation_choice_under_determinate_head(void) {
    const char *equations[] = {
        "(= (coin) h)", "(= (coin) t)",
        "(= (wrap $x) (Box $x (coin)))",
        "(= (both) (Pair (wrap 1) (wrap 2)))",
    };
    Fixture fixture;
    init(&fixture, equations, 4u, "(both)");
    fixture.expected[0] = "(Pair (Box 1 h) (Box 2 h))";
    fixture.expected[1] = "(Pair (Box 1 h) (Box 2 t))";
    fixture.expected[2] = "(Pair (Box 1 t) (Box 2 h))";
    fixture.expected[3] = "(Pair (Box 1 t) (Box 2 t))";
    uint64_t tails = 0u;
    assert(run(&fixture, &tails) == CETTA_PREPARED_PURE_ANSWERS_COMPLETE);
    assert(fixture.answers == 4u);
    destroy(&fixture);
}

/* A step the machine cannot take after earlier answers declines the whole
 * enumeration; it is never read as completion. */
static void test_continuation_late_decline(void) {
    const char *equations[] = {
        "(= (val) True)", "(= (val) False)", "(= (val) neither)",
        "(= (test) (let $v (val) (if $v yes no)))",
    };
    Fixture fixture;
    init(&fixture, equations, 4u, "(test)");
    fixture.expected[0] = "yes";
    fixture.expected[1] = "no";
    uint64_t tails = 0u;
    assert(run(&fixture, &tails) == CETTA_PREPARED_PURE_ANSWERS_DECLINED);
    assert(fixture.answers == 2u);
    destroy(&fixture);
}

/* Both alternatives borrow the argument made by the retired caller. Once
 * exhausted, the callee reclaims that argument with the caller's storage. */
static void test_cursor_reclaims_retired_arguments(void) {
    const char *equations[] = {
        "(= (retire-start $x) (retire-finish (Box $x)))",
        "(= (retire-finish (Box $x)) $x)",
        "(= (retire-finish (Box $x)) (Again $x))",
    };
    Fixture fixture;
    init(&fixture, equations, 3u, "(retire-start seed)");
    CettaPreparedPureAnswerCursor *cursor = open_cursor(&fixture, true);
    size_t entry_live = cetta_prepared_pure_answer_cursor_storage(cursor).live_bytes;
    expect_answer(&fixture, cursor, "seed");
    expect_answer(&fixture, cursor, "(Again seed)");
    Atom *answer = NULL;
    assert(cetta_prepared_pure_answer_cursor_next(cursor, &answer) ==
           CETTA_PREPARED_PURE_CURSOR_EXHAUSTED);
    assert(cetta_prepared_pure_answer_cursor_frame_count(cursor) == 0u);
    assert(cetta_prepared_pure_answer_cursor_storage(cursor).live_bytes == entry_live);
    cetta_prepared_pure_answer_cursor_close(cursor);
    destroy(&fixture);
}

/* A last call from a step program replaces its caller, so a recursion
 * keeps the frontier one call deep. */
static void test_continuation_last_call_depth(void) {
    const char *equations[] = {
        "(= (walk Z) done)", "(= (walk Z) also)",
        "(= (walk (S $n)) (let $m $n (walk $m)))",
    };
    Fixture fixture;
    init(&fixture, equations, 3u, "(walk (S (S (S (S Z)))))");
    CettaPreparedPureAnswerCursor *cursor = open_cursor(&fixture, true);
    expect_answer(&fixture, cursor, "done");
    assert(cetta_prepared_pure_answer_cursor_frame_count(cursor) == 1u);
    expect_answer(&fixture, cursor, "also");
    Atom *answer = NULL;
    assert(cetta_prepared_pure_answer_cursor_next(cursor, &answer) ==
           CETTA_PREPARED_PURE_CURSOR_EXHAUSTED);
    assert(cetta_prepared_pure_answer_cursor_tail_call_count(cursor) == 4u);
    cetta_prepared_pure_answer_cursor_close(cursor);
    destroy(&fixture);
}

/* An unbounded generator with a continuation stops at the transition limit,
 * never at completion. */
static void test_continuation_unbounded_generator_limit(void) {
    const char *equations[] = {
        "(= (nat) Z)", "(= (nat) (S (nat)))",
    };
    Fixture fixture;
    init(&fixture, equations, 2u, "(nat)");
    fixture.expected[0] = "Z";
    fixture.expected[1] = "(S Z)";
    fixture.expected[2] = "(S (S Z))";
    fixture.limits.max_transitions = 64u;
    uint64_t tails = 0u;
    assert(run(&fixture, &tails) == CETTA_PREPARED_PURE_ANSWERS_LIMIT);
    assert(fixture.answers >= 3u);
    destroy(&fixture);
}

/* A call whose equation builds its value around a further call records the
 * constructor as a context, and builds the value into its contexts one per
 * executor step.  An interrupt requested while the value is being built is
 * therefore observed within one poll interval, as between frames, and the
 * execution reports the interruption rather than success. */
static SymbolId context_out_symbol;
static bool context_stop_on_out;
static bool context_stop_requested;
static size_t context_out_constructions;

static Atom *construct_counting_out(Arena *arena, Atom **elements,
                                    CettaExprLen length) {
    if (length == 2u && elements[0]->kind == ATOM_SYMBOL &&
        elements[0]->sym_id == context_out_symbol) {
        context_out_constructions++;
        if (context_stop_on_out)
            context_stop_requested = true;
    }
    return atom_expr(arena, elements, length);
}

static bool poll_context_stop(void *context) {
    size_t *observed = context;
    if (!context_stop_requested)
        return false;
    (*observed)++;
    return true;
}

static void test_context_reconstruction_observes_interrupt(void) {
    const char *equations[] = {
        "(= (f Nil) Nil)",
        "(= (f (Cons $x $xs)) (Out (f $xs)))",
        "(= (upto $n $a) (if (== $n 0) $a (upto (- $n 1) (Cons $n $a))))",
    };
    const char *call_text = "(f (upto 10000 Nil))";
    Fixture fixture;
    init(&fixture, equations, 3u, call_text);
    context_out_symbol = symbol_intern_cstr(g_symbols, "Out");
    Atom *call = parse(&fixture.source, call_text);
    for (int interrupted = 0; interrupted <= 1; interrupted++) {
        CettaPreparedPureProgram *program =
            cetta_prepared_pure_program_compile_closed(
                &fixture.space, call, CETTA_GSLT_PURE_CALL_EAGER,
                atom_bool, construct_counting_out, NULL, NULL, NULL, NULL,
                NULL, NULL, false, true,
                (CettaMatchDecisionSemanticIdentity){
                    .compiler_identity =
                        cetta_match_decision_compiler_identity(),
                }, NULL);
        assert(program);
        context_stop_on_out = interrupted;
        context_stop_requested = false;
        context_out_constructions = 0u;
        size_t observed = 0u;
        CettaCallOutcome returned;
        bool completed = cetta_prepared_pure_program_execute_closed_controlled(
            program, &fixture.scratch, 65536u, poll_context_stop, &observed,
            &returned);
        if (!interrupted) {
            assert(completed && returned.kind == CETTA_CALL_VALUE);
            Atom *answer = returned.term;
            assert(answer);
            assert(context_out_constructions == 10000u);
            size_t depth = 0u;
            for (Atom *cursor = answer;
                 cursor->kind == ATOM_EXPR && cursor->expr.len == 2u;
                 cursor = cursor->expr.elems[1])
                depth++;
            assert(depth == 10000u);
        } else {
            assert(completed && returned.kind == CETTA_CALL_INTERRUPTED);
            assert(observed == 1u);
            /* The executor polls every 256 steps and builds at most 8
             * contexts per step. */
            assert(context_out_constructions >= 1u &&
                   context_out_constructions <= 257u * 8u);
        }
        cetta_prepared_pure_program_free(program);
    }
    destroy(&fixture);
}

typedef struct {
    CettaOwnedReturn values[4];
    unsigned next, releases, accepted, attempts, calls;
    unsigned length;
    CettaEvalCompletion completion;
    bool reject;
} OwnedSequenceFixture;

static CettaOwnedExecutionStep owned_sequence_next(void *context,
    CettaOwnedReturn *returned, CettaEvalCompletion *completion) {
    OwnedSequenceFixture *fixture = context;
    assert(fixture->releases == 0u);
    fixture->calls++;
    *completion = fixture->completion;
    if (fixture->next == (fixture->length ? fixture->length : 4u))
        return CETTA_OWNED_EXECUTION_COMPLETE;
    *returned = fixture->values[fixture->next++];
    return CETTA_OWNED_EXECUTION_RETURN;
}

static void owned_sequence_release(void *context) {
    OwnedSequenceFixture *fixture = context;
    fixture->releases++;
}

static bool owned_sequence_accept(void *context, const CettaOwnedReturn *returned) {
    OwnedSequenceFixture *fixture = context;
    fixture->attempts++;
    assert(fixture->releases == 0u && fixture->accepted < 4u);
    CettaOwnedReturn expected = fixture->values[fixture->accepted];
    assert(returned->outcome.kind == expected.outcome.kind);
    assert(returned->outcome.result_form == expected.outcome.result_form);
    assert(returned->outcome.term == expected.outcome.term);
    assert(returned->outcome.delayed == expected.outcome.delayed);
    assert(returned->environment == expected.environment);
    if (fixture->reject)
        return false;
    fixture->accepted++;
    return true;
}

static void test_owned_return_sequencing(void) {
    Arena arena;
    arena_init_detached(&arena);
    Bindings environment;
    bindings_init(&environment);
    Atom *held = parse(&arena, "(println! held-data)");
    Atom *delay = parse(&arena, "(pending-goal $x)");
    OwnedSequenceFixture fixture = {
        .values = {
            {.outcome = cetta_call_completed_value(held), .environment = &environment},
            {.outcome = cetta_call_completed_value(held), .environment = &environment},
            {.outcome = cetta_call_value(held), .environment = &environment},
            {.outcome = cetta_call_suspended(held, delay), .environment = &environment},
        },
    };
    CettaOwnedExecution execution;
    cetta_owned_execution_init(&execution, &fixture, owned_sequence_next,
                              owned_sequence_release);
    assert(cetta_owned_execution_sequence(&execution, 0u,
        owned_sequence_accept, &fixture) == CETTA_OWNED_EXECUTION_PAUSED);
    assert(fixture.next == 0u && execution.accepted == 0u);
    assert(cetta_owned_execution_sequence(&execution, 1u,
        owned_sequence_accept, &fixture) == CETTA_OWNED_EXECUTION_PAUSED);
    assert(fixture.next == 1u && fixture.accepted == 1u);
    fixture.reject = true;
    assert(cetta_owned_execution_sequence(&execution, 8u,
        owned_sequence_accept, &fixture) == CETTA_OWNED_EXECUTION_PAUSED);
    assert(execution.has_pending && fixture.next == 2u && fixture.accepted == 1u);
    fixture.reject = false;
    assert(cetta_owned_execution_sequence(&execution, 2u,
        owned_sequence_accept, &fixture) == CETTA_OWNED_EXECUTION_PAUSED);
    assert(!execution.has_pending && fixture.next == 3u && fixture.accepted == 3u);
    /* Consuming the last answer is not itself a proof of exhaustion. */
    assert(cetta_owned_execution_sequence(&execution, 1u,
        owned_sequence_accept, &fixture) == CETTA_OWNED_EXECUTION_PAUSED);
    assert(fixture.next == 4u && fixture.accepted == 4u && !execution.terminal);
    assert(cetta_owned_execution_sequence(&execution, 1u,
        owned_sequence_accept, &fixture) == CETTA_OWNED_EXECUTION_COMPLETE);
    assert(execution.accepted == 4u && fixture.attempts == 5u);
    cetta_owned_execution_cancel(&execution);
    cetta_owned_execution_cancel(&execution);
    assert(fixture.releases == 1u && fixture.accepted == 4u);
    /* A sibling is independent, and cancelling a pending return commits
     * neither that occurrence nor a rollback of the accepted prefix. */
    OwnedSequenceFixture sibling = {.values = {fixture.values[0]}, .reject = true};
    cetta_owned_execution_init(&execution, &sibling, owned_sequence_next,
                              owned_sequence_release);
    assert(cetta_owned_execution_sequence(&execution, 1u,
        owned_sequence_accept, &sibling) == CETTA_OWNED_EXECUTION_PAUSED);
    assert(execution.has_pending && sibling.accepted == 0u && fixture.accepted == 4u);
    cetta_owned_execution_cancel(&execution);
    assert(sibling.releases == 1u && sibling.accepted == 0u && fixture.releases == 1u);
    bindings_free(&environment);
    arena_free(&arena);
}


static bool owned_integer_accept(void *context, const CettaOwnedReturn *returned) {
    unsigned *count = context;
    assert(returned->outcome.kind == CETTA_CALL_VALUE);
    assert(returned->outcome.result_form == CETTA_CALL_RESULT_COMPLETED_VALUE);
    assert(returned->environment == NULL && returned->outcome.delayed == NULL);
    assert(returned->outcome.term->ground.ival == *count);
    (*count)++;
    return true;
}

static void test_owned_final_delivery(void) {
    Arena arena;
    arena_init_detached(&arena);
    Atom *value = parse(&arena, "same");
    OwnedSequenceFixture fixture = {
        .length = 2u,
        .values = {
            {.outcome = cetta_call_completed_value(value)},
            {.outcome = cetta_call_completed_value(value), .final = true},
        },
    };
    CettaOwnedExecution execution;
    cetta_owned_execution_init(&execution, &fixture, owned_sequence_next,
                              owned_sequence_release);
    assert(cetta_owned_execution_sequence(&execution, 1u,
        owned_sequence_accept, &fixture) == CETTA_OWNED_EXECUTION_PAUSED);
    assert(fixture.next == 1u && fixture.accepted == 1u && !execution.terminal);
    fixture.reject = true;
    assert(cetta_owned_execution_sequence(&execution, 1u,
        owned_sequence_accept, &fixture) == CETTA_OWNED_EXECUTION_PAUSED);
    assert(fixture.next == 2u && fixture.calls == 2u && fixture.accepted == 1u &&
           execution.has_pending && execution.pending.final);
    unsigned attempts = fixture.attempts;
    assert(cetta_owned_execution_sequence(&execution, 0u,
        owned_sequence_accept, &fixture) == CETTA_OWNED_EXECUTION_PAUSED);
    assert(fixture.next == 2u && fixture.attempts == attempts && execution.has_pending);
    fixture.reject = false;
    assert(cetta_owned_execution_sequence(&execution, 1u,
        owned_sequence_accept, &fixture) == CETTA_OWNED_EXECUTION_COMPLETE);
    assert(fixture.next == 2u && fixture.calls == 2u && fixture.accepted == 2u && execution.accepted == 2u &&
           execution.terminal && !execution.has_pending);
    assert(cetta_owned_execution_sequence(&execution, 1u,
        owned_sequence_accept, &fixture) == CETTA_OWNED_EXECUTION_COMPLETE);
    assert(fixture.next == 2u && fixture.calls == 2u && fixture.attempts == attempts + 1u);
    cetta_owned_execution_cancel(&execution);
    cetta_owned_execution_cancel(&execution);
    assert(fixture.releases == 1u);

    /* A final-return proposal cannot erase an incomplete operation account. */
    OwnedSequenceFixture incomplete = {
        .length = 1u, .completion = CETTA_EVAL_INCOMPLETE_FUEL,
        .values = {{.outcome = cetta_call_completed_value(value), .final = true}},
    };
    cetta_owned_execution_init(&execution, &incomplete, owned_sequence_next,
                              owned_sequence_release);
    assert(cetta_owned_execution_sequence(&execution, 1u,
        owned_sequence_accept, &incomplete) == CETTA_OWNED_EXECUTION_PAUSED);
    assert(incomplete.next == 1u && incomplete.accepted == 1u &&
           !execution.terminal && execution.completion == CETTA_EVAL_INCOMPLETE_FUEL);
    cetta_owned_execution_cancel(&execution);
    assert(incomplete.releases == 1u);
    arena_free(&arena);
}

static void test_cursor_final_frontier(void) {
    const char *equal[] = {"(= (final-pick 0) 0)", "(= (final-pick 0) 0)"};
    Fixture fixture;
    init(&fixture, equal, 2u, "(final-pick 0)");
    CettaPreparedPureAnswerCursor *cursor = open_cursor(&fixture, true);
    assert(!cetta_prepared_pure_answer_cursor_frontier_is_complete(cursor));
    expect_answer(&fixture, cursor, "0");
    assert(!cetta_prepared_pure_answer_cursor_frontier_is_complete(cursor));
    expect_answer(&fixture, cursor, "0");
    size_t polls = fixture.polls;
    assert(cetta_prepared_pure_answer_cursor_frontier_is_complete(cursor));
    assert(cetta_prepared_pure_answer_cursor_frontier_is_complete(cursor));
    assert(fixture.polls == polls);
    cetta_prepared_pure_answer_cursor_close(cursor);
    destroy(&fixture);

    const char *pending[] = {"(= (final-pick 0) 0)", "(= (final-pick 0) (empty))"};
    init_with_view(&fixture, pending, 2u, "(final-pick 0)", zero_view, atom_bool);
    cursor = open_cursor(&fixture, true);
    expect_answer(&fixture, cursor, "0");
    /* It would fail, but establishing that requires executing the next body. */
    assert(!cetta_prepared_pure_answer_cursor_frontier_is_complete(cursor));
    Atom *answer = NULL;
    assert(cetta_prepared_pure_answer_cursor_next(cursor, &answer) ==
           CETTA_PREPARED_PURE_CURSOR_EXHAUSTED);
    cetta_prepared_pure_answer_cursor_close(cursor);
    destroy(&fixture);

    const char *continuations[] = {
        "(= (final-leaf $x) $x)", "(= (final-leaf $x) $x)",
        "(= (final-wrap $x) (+ (final-leaf $x) 1))",
    };
    init(&fixture, continuations, 3u, "(final-wrap 0)");
    cursor = open_cursor(&fixture, true);
    expect_answer(&fixture, cursor, "1");
    assert(!cetta_prepared_pure_answer_cursor_frontier_is_complete(cursor));
    expect_answer(&fixture, cursor, "1");
    assert(cetta_prepared_pure_answer_cursor_frontier_is_complete(cursor));
    assert(space_admit_atom(&fixture.space, &fixture.source,
                           parse(&fixture.source, "(= (final-leaf $x) 99)")));
    assert(cetta_prepared_pure_answer_cursor_frontier_is_complete(cursor));
    assert(cetta_prepared_pure_answer_cursor_next(cursor, &answer) == CETTA_PREPARED_PURE_CURSOR_EXHAUSTED);
    cetta_prepared_pure_answer_cursor_close(cursor);
    destroy(&fixture);

    const char *known[] = {"(= (final-pick 0) 0)"};
    init(&fixture, known, 1u, "(final-pick 1)");
    cursor = open_cursor(&fixture, true);
    assert(!cetta_prepared_pure_answer_cursor_frontier_is_complete(cursor));
    assert(cetta_prepared_pure_answer_cursor_next(cursor, &answer) ==
           CETTA_PREPARED_PURE_CURSOR_HANDOFF);
    assert(!cetta_prepared_pure_answer_cursor_frontier_is_complete(cursor));
    cetta_prepared_pure_answer_cursor_close(cursor);
    destroy(&fixture);
}

static void test_owned_cursor_final_answer(void) {
    const char *equations[] = {"(= (owned-final 0) 0)"};
    Fixture fixture;
    init(&fixture, equations, 1u, "(owned-final 0)");
    CettaPreparedPureAnswerCursor *cursor = open_cursor(&fixture, true);
    CettaOwnedExecution execution;
    cetta_prepared_pure_answer_cursor_own_execution(&execution, cursor);
    unsigned count = 0u;
    assert(cetta_owned_execution_sequence(&execution, 1u, owned_integer_accept, &count) ==
           CETTA_OWNED_EXECUTION_COMPLETE);
    assert(count == 1u && fixture.polls == 1u && execution.accepted == 1u && execution.terminal);
    size_t polls = fixture.polls;
    assert(cetta_owned_execution_sequence(&execution, 1u, owned_integer_accept, &count) ==
           CETTA_OWNED_EXECUTION_COMPLETE);
    assert(fixture.polls == polls && count == 1u);
    cetta_owned_execution_cancel(&execution);
    destroy(&fixture);
}

typedef struct {
    Fixture *fixture;
    unsigned attempts, effects;
    bool reject, change_on_accept;
} FinalReplyConsumer;

static bool final_reply_accept(void *context, const CettaOwnedReturn *returned) {
    FinalReplyConsumer *consumer = context;
    consumer->attempts++;
    assert(returned->outcome.kind == CETTA_CALL_VALUE &&
           returned->outcome.result_form == CETTA_CALL_RESULT_COMPLETED_VALUE &&
           returned->outcome.term->ground.ival == 0 &&
           returned->environment == NULL);
    if (consumer->reject)
        return false;
    if (consumer->change_on_accept) {
        Fixture *fixture = consumer->fixture;
        assert(space_admit_atom(&fixture->space, &fixture->source,
            parse(&fixture->source, "(= (owned-final 0) 1)")));
    }
    consumer->effects++;
    return true;
}

static void test_owned_final_reply_pause_and_effects(void) {
    const char *equations[] = {
        "(= (owned-final 0) 0)", "(= (owned-final 0) 0)",
    };
    Fixture fixture;
    init(&fixture, equations, 2u, "(owned-final 0)");
    CettaPreparedPureAnswerCursor *cursor = open_cursor(&fixture, true);
    CettaOwnedExecution execution;
    cetta_prepared_pure_answer_cursor_own_execution(&execution, cursor);
    FinalReplyConsumer consumer = {.fixture = &fixture};
    assert(cetta_owned_execution_sequence(&execution, 1u,
        final_reply_accept, &consumer) == CETTA_OWNED_EXECUTION_PAUSED);
    assert(consumer.effects == 1u && execution.accepted == 1u);
    consumer.reject = true;
    assert(cetta_owned_execution_sequence(&execution, 1u,
        final_reply_accept, &consumer) == CETTA_OWNED_EXECUTION_PAUSED);
    assert(execution.has_pending && execution.pending.final && consumer.effects == 1u);
    unsigned attempts = consumer.attempts;
    size_t polls = fixture.polls;
    assert(cetta_owned_execution_sequence(&execution, 0u,
        final_reply_accept, &consumer) == CETTA_OWNED_EXECUTION_PAUSED);
    assert(consumer.attempts == attempts && fixture.polls == polls);
    assert(space_admit_atom(&fixture.space, &fixture.source,
        parse(&fixture.source, "(unrelated fact)")));
    assert(cetta_prepared_pure_answer_cursor_frontier_is_complete(cursor));
    consumer.reject = false;
    assert(cetta_owned_execution_sequence(&execution, 1u,
        final_reply_accept, &consumer) == CETTA_OWNED_EXECUTION_COMPLETE);
    assert(consumer.effects == 2u && execution.accepted == 2u &&
           fixture.polls == polls && !execution.has_pending);
    cetta_owned_execution_cancel(&execution);
    cetta_owned_execution_cancel(&execution);
    assert(consumer.effects == 2u);
    destroy(&fixture);
}

static void test_owned_final_survives_authority_change(void) {
    const char *equations[] = {"(= (owned-final 0) 0)"};
    for (unsigned during_accept = 0u; during_accept < 2u; ++during_accept) {
        Fixture fixture;
        init(&fixture, equations, 1u, "(owned-final 0)");
        CettaPreparedPureAnswerCursor *cursor = open_cursor(&fixture, true);
        CettaOwnedExecution execution;
        cetta_prepared_pure_answer_cursor_own_execution(&execution, cursor);
        FinalReplyConsumer consumer = {
            .fixture = &fixture, .reject = !during_accept,
            .change_on_accept = during_accept,
        };
        if (!during_accept) {
            assert(cetta_owned_execution_sequence(&execution, 1u,
                final_reply_accept, &consumer) == CETTA_OWNED_EXECUTION_PAUSED);
            assert(execution.has_pending && execution.pending.final && consumer.effects == 0u);
            assert(space_admit_atom(&fixture.space, &fixture.source,
                parse(&fixture.source, "(= (owned-final 0) 1)")));
            assert(cetta_prepared_pure_answer_cursor_frontier_is_complete(cursor));
            consumer.reject = false;
        }
        assert(cetta_owned_execution_sequence(&execution, 1u,
            final_reply_accept, &consumer) == CETTA_OWNED_EXECUTION_COMPLETE);
        assert(consumer.effects == 1u && execution.accepted == 1u &&
               !execution.has_pending && execution.terminal);
        assert(cetta_owned_execution_sequence(&execution, 0u,
            final_reply_accept, &consumer) == CETTA_OWNED_EXECUTION_COMPLETE);
        assert(execution.completion == CETTA_EVAL_COMPLETE &&
               consumer.effects == 1u && execution.accepted == 1u);
        cetta_owned_execution_cancel(&execution);
        assert(consumer.effects == 1u);
        CettaPreparedPureProgram *old_program = fixture.program;
        fixture.program = cetta_prepared_pure_program_compile_closed_answers(
            &fixture.space, parse(&fixture.source, "(owned-final 0)"),
            CETTA_GSLT_PURE_CALL_EAGER, atom_bool, atom_expr,
            cetta_prepared_pure_constructs_expression_always,
            NULL, NULL, NULL, NULL, NULL, true, true,
            (CettaMatchDecisionSemanticIdentity){.compiler_identity = cetta_match_decision_compiler_identity()}, NULL);
        assert(fixture.program);
        CettaPreparedPureAnswerCursor *fresh = open_cursor(&fixture, true);
        expect_answer(&fixture, fresh, "0");
        expect_answer(&fixture, fresh, "1");
        Atom *extra = NULL;
        assert(cetta_prepared_pure_answer_cursor_next(fresh, &extra) == CETTA_PREPARED_PURE_CURSOR_EXHAUSTED);
        cetta_prepared_pure_answer_cursor_close(fresh);
        cetta_prepared_pure_program_free(fixture.program);
        fixture.program = old_program;
        destroy(&fixture);
    }
}

static void test_owned_cursor_authority(void) {
    const char *equations[] = {
        "(= (owned-ticks $n) $n)",
        "(= (owned-ticks $n) (owned-ticks (+ $n 1)))",
    };
    Fixture fixture;
    init(&fixture, equations, 2u, "(owned-ticks 0)");
    CettaPreparedPureAnswerCursor *cursor = open_cursor(&fixture, false);
    CettaOwnedExecution execution;
    cetta_prepared_pure_answer_cursor_own_execution(&execution, cursor);
    unsigned count = 0u;
    assert(cetta_owned_execution_sequence(&execution, 1u, owned_integer_accept, &count) ==
           CETTA_OWNED_EXECUTION_PAUSED);
    assert(count == 1u && execution.accepted == 1u);
    /* Retained code remains alive but has lost its source read authority. */
    cetta_prepared_pure_program_free(fixture.program);
    fixture.program = NULL;
    assert(space_admit_atom(&fixture.space, &fixture.source,
                           parse(&fixture.source, "(= (owned-ticks $n) 999)")));
    assert(cetta_owned_execution_sequence(&execution, 1u, owned_integer_accept, &count) ==
           CETTA_OWNED_EXECUTION_HANDOFF);
    assert(execution.completion == CETTA_EVAL_INCOMPLETE_INVALIDATED);
    assert(count == 1u && execution.accepted == 1u && execution.terminal);
    cetta_owned_execution_cancel(&execution);
    cetta_owned_execution_cancel(&execution);
    destroy(&fixture);
}

typedef struct {
    unsigned references, releases;
    unsigned char *bytes;
} OwnedBytes;

static void owned_bytes_retain(void *context) {
    OwnedBytes *bytes = context;
    assert(bytes->bytes && bytes->releases == 0u);
    bytes->references++;
}

static void owned_bytes_release(void *context) {
    OwnedBytes *bytes = context;
    assert(bytes->references > 0u);
    if (--bytes->references == 0u) {
        free(bytes->bytes);
        bytes->bytes = NULL;
        bytes->releases++;
    }
}

typedef struct {
    Arena arena;
    Atom *views[2];
    unsigned position, releases;
} OwnedViewProducer;

static CettaOwnedExecutionStep owned_view_next(void *context,
    CettaOwnedReturn *returned, CettaEvalCompletion *completion) {
    OwnedViewProducer *producer = context;
    assert(producer->releases == 0u);
    *completion = CETTA_EVAL_COMPLETE;
    if (producer->position == 2u)
        return CETTA_OWNED_EXECUTION_COMPLETE;
    *returned = (CettaOwnedReturn){
        .outcome = cetta_call_completed_value(producer->views[producer->position++]),
    };
    return CETTA_OWNED_EXECUTION_RETURN;
}

static void owned_view_release(void *context) {
    OwnedViewProducer *producer = context;
    assert(producer->releases++ == 0u);
    arena_free(&producer->arena);
}

static bool owned_view_pause(void *context, const CettaOwnedReturn *returned) {
    unsigned *attempts = context;
    assert(returned->outcome.result_form == CETTA_CALL_RESULT_COMPLETED_VALUE);
    assert(returned->outcome.term->expr.len == 4u);
    (*attempts)++;
    return false;
}

static Atom *owned_payload_map_leaf(Arena *destination, Atom *source, void *context) {
    (void)context;
    return atom_deep_copy(destination, source);
}

/* Large immutable storage is retained by its actual native owner. Distinct
 * capture spans share the handle; publishing a pending view precedes cancel.
 * No tensor mutation or implicit exclusivity is inferred from these views. */
static void test_owned_shared_payload(void) {
    Arena source, publication;
    arena_init_detached(&source);
    arena_init_detached(&publication);
    ArenaMark empty = arena_mark(&source);
    OwnedBytes bytes = {.bytes = malloc(65536u)};
    assert(bytes.bytes);
    memset(bytes.bytes, 'x', 65536u);
    const unsigned char expected[] = {'a', 0, 0xc3, 0xb1, 'z'};
    memcpy(bytes.bytes + 17u, expected, sizeof(expected));
    Atom *handle = atom_native_handle_identifier(&source, 42, &bytes,
                                                owned_bytes_retain, owned_bytes_release);
    Atom *view = atom_expr(&source, (Atom *[]){atom_symbol(&source, "ByteSpan"),
        handle, atom_int(&source, 17), atom_int(&source, 5)}, 4u);
    Atom *shifted = atom_expr(&source, (Atom *[]){view->expr.elems[0],
        handle, atom_int(&source, 18), atom_int(&source, 4)}, 4u);
    OwnedViewProducer producer = {0};
    arena_init_detached(&producer.arena);
    AtomDeepCopySession *copy = atom_deep_copy_session_new_mapped(
        &producer.arena, owned_payload_map_leaf, NULL);
    assert(copy);
    producer.views[0] = atom_deep_copy_session_copy(copy, view);
    producer.views[1] = atom_deep_copy_session_copy(copy, shifted);
    atom_deep_copy_session_free(copy);
    assert(producer.views[0]->expr.elems[1] == producer.views[1]->expr.elems[1]);
    CettaOwnedExecution execution;
    cetta_owned_execution_init(&execution, &producer, owned_view_next, owned_view_release);
    unsigned attempts = 0u;
    assert(cetta_owned_execution_sequence(&execution, 1u, owned_view_pause, &attempts) ==
           CETTA_OWNED_EXECUTION_PAUSED);
    assert(execution.has_pending && producer.position == 1u && attempts == 1u);
    arena_reset(&source, empty);
    assert(bytes.releases == 0u && memcmp(bytes.bytes + 17u, expected, sizeof(expected)) == 0);
    Atom *published = atom_deep_copy(&publication, execution.pending.outcome.term);
    assert(published && published->expr.elems[2]->ground.ival == 17);
    assert(cetta_owned_execution_sequence(&execution, 1u, owned_view_pause, &attempts) ==
           CETTA_OWNED_EXECUTION_PAUSED);
    assert(producer.position == 1u && attempts == 2u && execution.accepted == 0u);
    cetta_owned_execution_cancel(&execution);
    assert(producer.releases == 1u && bytes.releases == 0u && bytes.references > 0u);
    assert(memcmp(bytes.bytes + published->expr.elems[2]->ground.ival,
                  expected, sizeof(expected)) == 0);
    arena_free(&publication);
    assert(bytes.references == 0u && bytes.releases == 1u && bytes.bytes == NULL);
    arena_free(&source);
    printf("owned shared payload: 65536 bytes, aliased spans, paused return, source reset, "
           "publication and exactly one final release\n");
}


typedef struct {
    bool current;
    unsigned observations;
} CursorAuthorityProbe;

static bool cursor_authority_current(const void *context) {
    CursorAuthorityProbe *probe = (CursorAuthorityProbe *)context;
    probe->observations++;
    return probe->current;
}

/* Two numerically equal arguments need not carry the same resource.
 * Matching and returning one must keep exactly the one passed to it. */
static void test_owned_integer_arguments(void) {
    const char *equations[] = {
        "(= (carry $x) $x)",
        "(= (open-box (Box $x)) $x)",
    };
    Fixture f;
    init(&f, equations, 2u, "(carry 42)");
    OwnedBytes owner = {.bytes = malloc(16u)};
    assert(owner.bytes);
    Atom *id = atom_native_handle_identifier(&f.source, 42, &owner,
                                              owned_bytes_retain, owned_bytes_release);
    Atom *number = atom_int(&f.source, 42);
    assert(id && atom_eq(id, number));
    for (unsigned box = 0; box < 2; ++box) {
        Atom *head = atom_symbol(&f.source, box ? "open-box" : "carry");
        CettaPreparedPureProgram *program = cetta_prepared_pure_program_compile_closed(
            &f.space, parse(&f.source, box ? "(open-box (Box 42))" : "(carry 42)"),
            CETTA_GSLT_PURE_CALL_EAGER, atom_bool, atom_expr,
            cetta_prepared_pure_constructs_expression_always, NULL, NULL, NULL, NULL, NULL,
            true, true, (CettaMatchDecisionSemanticIdentity){
                .compiler_identity = cetta_match_decision_compiler_identity()}, NULL);
        assert(program);
        for (unsigned i = 0; i < 4; ++i) {
            Atom *value = i % 2 ? id : number;
            if (box)
                value = atom_expr2(&f.source, atom_symbol(&f.source, "Box"), value);
            Atom *call = atom_expr2(&f.source, head, value);
            assert(cetta_prepared_pure_program_rebind_closed_entry_call(program, call));
            Atom *answer = NULL;
            assert(cetta_prepared_pure_program_execute_closed(program, &f.scratch, 0, &answer));
            assert(atom_eq(answer, number));
            assert(atom_native_handle_identifier_matches(answer, &owner,
                owned_bytes_retain, owned_bytes_release) == (i % 2 != 0));
        }
        cetta_prepared_pure_program_free(program);
    }
    destroy(&f);
    assert(!owner.bytes);
}

static void test_lexical_native_identifier_return(void) {
    for (unsigned managed = 0u; managed < 2u; managed++) {
        const char *equations[] = {"(= (owned-source $x) $x)"};
        Fixture fixture;
        init(&fixture, equations, 1u, "(owned-source 0)");
        Arena literals;
        arena_init_detached(&literals);
        OwnedBytes owner = {0};
        if (managed) {
            owner.bytes = malloc(16u);
            assert(owner.bytes);
        }
        Atom *body = managed
            ? atom_native_handle_identifier(&literals, 42, &owner,
                owned_bytes_retain, owned_bytes_release)
            : atom_int(&literals, 42);
        Atom *parameter = parse(&literals, "$unused-owned-source");
        PettaProgram *plans = petta_program_new();
        const char *reason = NULL;
        CettaOpenEquationProgram *program = cetta_open_equation_program_compile_body(
            plans, &fixture.space, body, &parameter, 1u, NULL, &reason);
        if (!program || !cetta_open_equation_program_admitted(program))
            fprintf(stderr, "owned source declined: %s\n", reason ? reason : "unknown");
        assert(program && cetta_open_equation_program_admitted(program));
        arena_free(&literals);
        Atom *argument = atom_int(&fixture.source, 0);
        CettaOpenEquationRuntime runtime = {0};
        CettaOpenEquationCursor *cursor = cetta_open_equation_cursor_open(
            program, &fixture.scratch, &argument, 1u, NULL, NULL, 0u, &runtime);
        assert(cursor);
        CettaCallOutcome answer = {0};
        Atom **values = NULL;
        assert(cetta_open_equation_cursor_next(cursor, NULL, &answer, &values) ==
            CETTA_OPEN_EQUATION_ANSWER);
        assert(answer.kind == CETTA_CALL_VALUE && answer.term &&
            answer.term->kind == ATOM_GROUNDED && answer.term->ground.gkind == GV_INT &&
            answer.term->ground.ival == 42);
        assert(atom_native_handle_identifier_matches(answer.term, &owner,
            owned_bytes_retain, owned_bytes_release) == (managed != 0u));
        cetta_open_equation_cursor_close(cursor);
        cetta_open_equation_program_release(program);
        petta_program_free(plans);
        if (managed)
            assert(owner.references > 0u && owner.releases == 0u);
        destroy(&fixture);
        if (managed)
            assert(owner.references == 0u && owner.releases == 1u);
    }
    puts("PASS: lexical returns preserve managed identifier owners and plain integers");
}

static void test_callee_cursor_entry_admission(void) {
    const char *equations[] = {"(= (authority-entry $x) $x)"};
    Fixture fixture;
    init(&fixture, equations, 1u, "(authority-entry 37)");
    Atom *arguments[] = {atom_int(&fixture.source, 37)};
    CursorAuthorityProbe probe = {0};
    CettaPreparedPureAnswerCursorOptions options = {
        .limits = fixture.limits, .allow_continuations = true,
        .continuation_current = cursor_authority_current,
        .continuation_context = &probe,
    };
    {
        probe = (CursorAuthorityProbe){0};
        CettaPreparedPureAnswerCursor *cursor =
            cetta_prepared_pure_answer_cursor_open(fixture.program, &options);
        assert(cursor && probe.observations == 0u);
        Atom *answer = NULL;
        assert(cetta_prepared_pure_answer_cursor_next(cursor, &answer) ==
            CETTA_PREPARED_PURE_CURSOR_HANDOFF && !answer &&
            probe.observations == 1u &&
            !cetta_prepared_pure_answer_cursor_native_started(cursor) &&
            cetta_prepared_pure_answer_cursor_handoff_reason(cursor) ==
                CETTA_PREPARED_PURE_HANDOFF_STALE);
        cetta_prepared_pure_answer_cursor_close(cursor);
        probe = (CursorAuthorityProbe){.current = true};
        cursor = cetta_prepared_pure_answer_cursor_open(fixture.program, &options);
        assert(cursor && probe.observations == 0u);
        probe.current = false;
        answer = NULL;
        assert(cetta_prepared_pure_answer_cursor_next(cursor, &answer) ==
            CETTA_PREPARED_PURE_CURSOR_HANDOFF);
        assert(probe.observations == 1u && !answer &&
            !cetta_prepared_pure_answer_cursor_native_started(cursor) &&
            cetta_prepared_pure_answer_cursor_handoff_reason(cursor) ==
                CETTA_PREPARED_PURE_HANDOFF_STALE);
        cetta_prepared_pure_answer_cursor_close(cursor);
        probe = (CursorAuthorityProbe){.current = true};
        cursor = cetta_prepared_pure_answer_cursor_open(fixture.program, &options);
        assert(cursor && cetta_prepared_pure_answer_cursor_next(cursor, &answer) ==
            CETTA_PREPARED_PURE_CURSOR_ANSWER && atom_eq(answer, arguments[0]));
        assert(cetta_prepared_pure_answer_cursor_next(cursor, &answer) ==
            CETTA_PREPARED_PURE_CURSOR_EXHAUSTED);
        cetta_prepared_pure_answer_cursor_close(cursor);
    }
    destroy(&fixture);
    puts("PASS: prepared cursor entry owns authority admission before any execution");
}

static Space *make_temporary_space(Fixture *fixture, Arena *result_arena) {
    ResultSet results;
    result_set_init(&results);
    eval_top(&fixture->space, result_arena,
             parse(&fixture->source, "(new-space)"), &results);
    assert(results.len == 1u && results.items[0]->kind == ATOM_GROUNDED &&
           results.items[0]->ground.gkind == GV_SPACE);
    Space *space = results.items[0]->ground.ptr;
    assert(space && space->arena_hold && space->native.universe == &fixture->universe);
    result_set_free(&results);
    return space;
}

static void test_temporary_space_lifetime(void) {
    const char *equations[] = {"(= (root) root)"};
    Fixture fixture;
    init(&fixture, equations, 1u, "(root)");
    size_t providers = fixture.universe.root_provider_len;
    for (unsigned prepared = 0u; prepared < 2u; prepared++) {
        Arena result_arena;
        arena_init_detached(&result_arena);
        Space *space = make_temporary_space(&fixture, &result_arena);
        uint64_t identity = space_instance_id(space);
        void *pin = prepared ? NULL : space_lifetime_pin(space);
        CettaPreparedPureAnswerCursor *cursor = NULL;
        if (prepared) {
            assert(space_admit_atom(space, &fixture.source,
                                    parse(&fixture.source, "(= (f) ok)")));
            CettaPreparedPureProgram *program =
                cetta_prepared_pure_program_compile_closed_answers(
                    space, parse(&fixture.source, "(f)"),
                    CETTA_GSLT_PURE_CALL_EAGER, atom_bool, atom_expr,
                    cetta_prepared_pure_constructs_expression_always,
                    NULL, NULL, NULL, NULL, NULL, true, true,
                    (CettaMatchDecisionSemanticIdentity){0}, NULL);
            assert(program);
            CettaPreparedPureAnswerCursorOptions options = {
                .limits = fixture.limits,
                .unmatched_call = CETTA_PREPARED_PURE_UNMATCHED_FAILS,
            };
            cursor = cetta_prepared_pure_answer_cursor_open(program, &options);
            assert(cursor);
            cetta_prepared_pure_program_free(program);
        } else {
            assert(pin);
        }
        arena_free(&result_arena);
        assert(space_reclaim_unheld());
        /* The actual collector registration witnesses the source's life:
         * no Atom or caller arena now retains this Space. */
        assert(fixture.universe.root_provider_len > providers);
        assert(space_instance_id(space) == identity);
        if (prepared) {
            expect_answer(&fixture, cursor, "ok");
            cetta_prepared_pure_answer_cursor_close(cursor);
        } else {
            space_lifetime_unpin(pin);
        }
        assert(space_reclamation_due());
        assert(space_reclaim_unheld());
        assert(fixture.universe.root_provider_len == providers);
    }
    {
        Arena result_arena;
        arena_init_detached(&result_arena);
        Space *base = make_temporary_space(&fixture, &result_arena);
        Space *view = make_temporary_space(&fixture, &result_arena);
        void *pin = space_lifetime_pin(view);
        assert(pin);
        space_lifetime_rebase(view, base);
        view->overlay_base = base;
        arena_free(&result_arena);
        assert(space_reclaim_unheld());
        assert(fixture.universe.root_provider_len > providers);
        size_t roots_with_base = fixture.universe.root_provider_len;
        space_lifetime_rebase(view, NULL);
        view->overlay_base = NULL;
        assert(space_reclaim_unheld());
        assert(fixture.universe.root_provider_len > providers);
        assert(fixture.universe.root_provider_len < roots_with_base);
        space_lifetime_unpin(pin);
        assert(space_reclaim_unheld());
        assert(fixture.universe.root_provider_len == providers);
    }
    {
        Arena result_arena;
        arena_init_detached(&result_arena);
        Space *chain[3];
        for (unsigned i = 0u; i < 3u; i++) {
            chain[i] = make_temporary_space(&fixture, &result_arena);
            if (i != 0u) {
                space_lifetime_rebase(chain[i], chain[i - 1u]);
                chain[i]->overlay_base = chain[i - 1u];
            }
        }
        arena_free(&result_arena);
        eval_release_temporary_spaces();
        assert(fixture.universe.root_provider_len == providers);
    }
    destroy(&fixture);
    puts("PASS: native pins and prepared cursors retain temporary spaces and release their roots");
}

static void resource_cycle_root(const TermUniverse *universe,
        TermUniverseRootVisit visit, void *visit_context, void *context) {
    (void)universe;
    visit(visit_context, *(AtomId *)context);
}

static void test_temporary_space_cycles(void) {
    const char *equations[] = {"(= (root) root)"};
    Fixture fixture;
    init(&fixture, equations, 1u, "(root)");
    size_t providers = fixture.universe.root_provider_len;
    for (unsigned mode = 0u; mode < 9u; mode++) {
        Arena values, reader;
        arena_init_detached(&values);
        arena_init_detached(&reader);
        Space *left = make_temporary_space(&fixture, &values);
        Space *right = mode == 1u ? make_temporary_space(&fixture, &values) : left;
        Atom *atom = atom_expr(&values, (Atom *[]){
            atom_symbol(&values, "edge"), atom_space(&values, right)}, 2u);
        if (mode == 8u)
            atom = atom_expr(&values, (Atom *[]){atom_symbol(&values, "="),
                parse(&values, "(f)"), atom_space(&values, left)}, 3u);
        assert(space_admit_atom(left, &values, atom));
        if (mode == 8u)
            assert(space_equations_may_match_known_head(left,
                parse(&values, "f")->sym_id));
        if (right != left) {
            Atom *back = atom_expr(&values, (Atom *[]){
                atom_symbol(&values, "back"), atom_space(&values, left)}, 2u);
            assert(space_admit_atom(right, &values, back));
        }
        AtomId id = space_get_atom_id_at(left, 0u);
        if (mode == 2u)
            assert(space_admit_atom(left, &values, atom));
        Space *pin_space = left;
        if (mode == 7u) {
            pin_space = make_temporary_space(&fixture, &values);
            space_replace_contents(pin_space, left);
        }
        void *pin = mode == 3u || mode == 7u ? space_lifetime_pin(pin_space) : NULL;
        Atom *view = mode == 4u
            ? term_universe_view_atom(&fixture.universe, &reader, id) : NULL;
        if (mode == 4u)
            assert(view && atom_eq(view, atom));
        if (mode == 5u)
            assert(term_universe_add_root_provider(&fixture.universe,
                resource_cycle_root, &id));
        if (mode == 6u) {
            assert(term_universe_add_counted_root_provider(&fixture.universe,
                resource_cycle_root, &id));
            term_universe_hold(&fixture.universe, id);
        }
        arena_free(&values);
        assert(term_universe_collect(&fixture.universe, NULL));
        if (mode >= 3u && mode <= 7u) {
            assert(fixture.universe.root_provider_len > providers);
            assert(space_length64(pin_space) == 1u);
            assert(left->instance_id != 0u);
            if (view)
                assert(view->expr.elems[1]->ground.ptr == left);
            if (pin)
                space_lifetime_unpin(pin);
            if (mode == 6u)
                term_universe_release(&fixture.universe, id);
            if (mode == 5u || mode == 6u)
                term_universe_remove_root_provider(&fixture.universe,
                    resource_cycle_root, &id);
            arena_free(&reader);
            assert(term_universe_collect(&fixture.universe, NULL));
        } else {
            arena_free(&reader);
        }
        if (fixture.universe.root_provider_len != providers)
            fprintf(stderr, "cycle mode %u retains %zu providers, expected %zu\n",
                mode, fixture.universe.root_provider_len, providers);
        assert(fixture.universe.root_provider_len == providers);
        assert(space_reclaim_unheld());
    }
    {
        Arena values;
        arena_init_detached(&values);
        Space *left = make_temporary_space(&fixture, &values);
        Space *right = make_temporary_space(&fixture, &values);
        space_lifetime_rebase(left, right);
        left->overlay_base = right;
        space_lifetime_rebase(right, left);
        right->overlay_base = left;
        arena_free(&values);
        assert(term_universe_collect(&fixture.universe, NULL));
        assert(fixture.universe.root_provider_len == providers);
        assert(space_reclaim_unheld());
    }
    destroy(&fixture);
    puts("PASS: opaque self, mutual and base cycles retire; pins, image readers and provider roots survive");
}

int main(void) {
    SymbolTable symbols;
    VarInternTable variables;
    symbol_table_init(&symbols);
    symbol_table_init_builtins(&symbols, &g_builtin_syms);
    g_symbols = &symbols;
    g_hashcons = NULL;
    var_intern_init(&variables);
    g_var_intern = &variables;
    eval_set_library_context(NULL);
    test_temporary_space_lifetime();
    test_temporary_space_cycles();
    test_completed_occurrences();
    test_occurrence_bounds();
    test_numeric_occurrences();
    test_intrinsic_boolean_representation();
    test_intrinsic_result_roles();
    test_boolean_representation_admission();
    test_late_decline_is_not_completion();
    test_visitor_stop_and_reentry();
    test_interrupt_without_answers();
    test_transition_limit_without_answers();
    test_allocation_limit_before_construction();
    test_constructor_cost_adapters();
    test_entry_interpretation_precedes_equations();
    test_closed_failure_and_refusal();
    test_single_result_projection();
    test_cursor_frontier_between_answers();
    test_cursor_last_call_replaces_caller();
    test_cursor_unmatched_call();
    test_cursor_stale_program_and_retention();
    test_cursor_detach();
    test_cursor_detach_continuations();
    test_cursor_last_call_chain_is_bounded();
    test_cursor_scalar_frontier_reclamation();
    test_cursor_nested_frontier_reclamation();
    test_cursor_collection_preserves_shared_frontier();
    test_cursor_collection_keeps_transition_limit();
    test_cursor_limit_keeps_frontier();
    test_case_match_once();
    test_ground_pattern_view();
    test_continuation_permutations();
    test_continuation_detach();
    test_continuation_unmatched_call_rules();
    test_continuation_guard_and_zero();
    test_continuation_operand_order();
    test_continuation_let_mismatch();
    test_need_pattern_admission();
    test_continuation_zero_operand();
    test_continuation_choice_under_determinate_head();
    test_continuation_late_decline();
    test_cursor_reclaims_retired_arguments();
    test_continuation_last_call_depth();
    test_continuation_unbounded_generator_limit();
    test_context_reconstruction_observes_interrupt();
    test_owned_return_sequencing();
    test_owned_final_delivery();
    test_cursor_final_frontier();
    test_owned_cursor_final_answer();
    test_owned_final_reply_pause_and_effects();
    test_callee_cursor_entry_admission();
    test_owned_final_survives_authority_change();
    test_owned_cursor_authority();
    test_owned_shared_payload();
    test_lexical_native_identifier_return();
    test_owned_integer_arguments();
    symbol_table_free(&symbols);
    var_intern_free(&variables);
    g_symbols = NULL;
    g_var_intern = NULL;
    puts("prepared pure answer producer: boundary controls passed");
    return 0;
}
