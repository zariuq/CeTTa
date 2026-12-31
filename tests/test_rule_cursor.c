#include "space.h"
#include "space_type_evidence.h"

#include <assert.h>
#include <stdio.h>

static Atom *equation(Arena *arena, const char *marker, Atom *argument, int value) {
    return atom_expr3(arena, atom_symbol(arena, marker),
        atom_expr2(arena, atom_symbol(arena, "f"), argument), atom_int(arena, value));
}

static bool defer_materialization(Space *space, Arena *arena) {
    (void)space;
    (void)arena;
    return false;
}

typedef struct {
    Arena *arena;
    Atom *variable;
    int values[16];
    bool bound[16];
    unsigned length;
} Answers;

static bool observe(Atom *body, const Bindings *bindings, void *raw) {
    Answers *answers = raw;
    assert(answers->length < 16u && body->kind == ATOM_GROUNDED && body->ground.gkind == GV_INT);
    Atom *query = bindings_apply_if_vars(bindings, answers->arena, answers->variable);
    answers->values[answers->length] = (int)body->ground.ival;
    answers->bound[answers->length++] = query->kind != ATOM_VAR;
    return true;
}

static Answers run(Space *space, Arena *arena, Atom *argument, unsigned forms) {
    SpaceEquationCursor cursor;
    SymbolId head = atom_symbol_current_id(atom_symbol(arena, "f"));
    assert(space_rule_cursor_init(space, head, forms, &cursor));
    Answers answers = {.arena = arena, .variable = argument};
    Atom *query = atom_expr2(arena, atom_symbol(arena, "f"), argument);
    SpaceEquationOccurrenceId id;
    SpaceEquationCursorStep step;
    while ((step = space_equation_cursor_next(&cursor, &id)) == SPACE_EQUATION_CURSOR_ITEM) {
        SpaceEquationOccurrence occurrence;
        CettaRuleDescriptor rule;
        assert(space_rule_occurrence_resolve(id, forms, &occurrence));
        assert(cetta_rule_view(occurrence.equation, forms, &rule));
        if (rule.binding == CETTA_RULE_BIND_HEAD)
            assert(!space_equation_occurrence_resolve(id, &occurrence));
        unsigned before = answers.length;
        CettaCount emitted = 42u;
        CettaTermMatchStatus status = query_rule_visit(&rule, query, arena,
                                                       observe, &answers, &emitted);
        assert(status == CETTA_TERM_MATCH_OK || status == CETTA_TERM_MATCH_MISMATCH);
        assert(emitted == answers.length - before);
    }
    assert(step == SPACE_EQUATION_CURSOR_END);
    return answers;
}

/* A type lookup sees every local occurrence and each imported module's
 * own suffix. The result is borrowed from the current view. */
static void check_visible_declaration(Arena *arena, TermUniverse *universe) {
    Space root, left, right, overlay;
    space_init_with_universe(&root, universe);
    space_init_with_universe(&left, universe);
    space_init_with_universe(&right, universe);
    Atom *colon = atom_symbol(arena, ":");
    Atom *key = atom_symbol(arena, "admission-predicate");
    SymbolId id = atom_symbol_current_id(key);
    Atom *number = atom_symbol(arena, "Number");
    Atom *boolean = atom_symbol(arena, "Bool");
    Atom *arrow = atom_expr3(arena, atom_symbol(arena, "->"), number, boolean);
    Atom *decl = atom_expr3(arena, colon, key, arrow);
    Atom *hidden = atom_expr3(arena, colon, key, number);
    space_add(&left, hidden);
    assert(space_mark_imported_prefix(&left));
    assert(space_add_dependency(&root, &left));
    assert(space_add_dependency(&root, &right));
    assert(!space_single_symbol_declaration(&root, id));
    space_add(&left, decl);
    const Atom *visible = space_single_symbol_declaration(&root, id);
    assert(visible && atom_eq((Atom *)visible, arrow));
    assert(space_single_arrow_declaration(&root, id, 1) == visible);
    assert(!space_single_arrow_declaration(&root, id, 0));
    assert(!space_single_arrow_declaration(&root, id, 2));

    SpaceTheoryToken captured = space_theory_token(&root);
    space_add(&right, decl);
    assert(!space_theory_token_is_current(captured));
    assert(!space_single_symbol_declaration(&root, id));
    assert(!space_single_arrow_declaration(&root, id, 1));
    assert(space_remove(&right, decl));
    assert(space_single_symbol_declaration(&root, id));
    assert(space_single_arrow_declaration(&root, id, 1));
    space_add(&root, hidden);
    assert(!space_single_symbol_declaration(&root, id));
    assert(space_remove(&root, hidden));

    Atom *applied = atom_expr3(arena, colon, atom_expr2(arena, key, atom_int(arena, 7)), number);
    space_add(&right, applied);
    assert(!space_single_symbol_declaration(&root, id));
    assert(space_remove(&right, applied));
    Atom *wild = atom_expr3(arena, colon, atom_var(arena, "subject"), number);
    space_add(&right, wild);
    assert(!space_single_symbol_declaration(&root, id));
    assert(space_remove(&right, wild));
    assert(space_single_symbol_declaration(&root, id));
    space_init_overlay(&overlay, &root);
    assert(!space_single_symbol_declaration(&overlay, id));
    space_free(&overlay);
    assert(space_remove(&left, decl));
    assert(!space_single_symbol_declaration(&root, id));
    space_free(&root);
    space_free(&right);
    space_free(&left);
}

static void compare_rule_reads(Space *actual, Space *rebuilt, Arena *arena,
                               Atom *query) {
    SymbolId head = atom_head_symbol_id(query);
    SpaceEquationCursor left, right;
    assert(space_equation_cursor_init(actual, head, &left));
    assert(space_equation_cursor_init(rebuilt, head, &right));
    for (;;) {
        SpaceEquationOccurrence a, b;
        SpaceEquationCursorStep step = space_rule_cursor_read(&left, &a);
        assert(step == space_rule_cursor_read(&right, &b));
        if (step == SPACE_EQUATION_CURSOR_END)
            break;
        assert(step == SPACE_EQUATION_CURSOR_ITEM);
        assert(a.id.logical_index == b.id.logical_index);
        assert(atom_eq(a.equation, b.equation));
    }
    QueryResults a, b;
    query_results_init(&a);
    query_results_init(&b);
    query_equations(actual, query, arena, &a);
    query_equations(rebuilt, query, arena, &b);
    assert(a.len == b.len);
    for (CettaIndex i = 0u; i < a.len; ++i)
        assert(atom_eq(a.items[i].result, b.items[i].result));
    query_results_free(&a);
    query_results_free(&b);
}

static void check_few_rules(Arena *arena, TermUniverse *universe) {
    Space s;
    space_init_with_universe(&s, universe);
    const unsigned forms = CETTA_RULE_SYNTAX_ORDINARY;
    Atom *f = atom_symbol(arena, "f"), *g = atom_symbol(arena, "g");
    Atom *x = atom_var(arena, "x");
    Atom *key = atom_expr2(arena, g, atom_int(arena, 7));
    Atom *call = atom_expr2(arena, f, key);
    Atom *data = atom_symbol(arena, "padding");
    space_add(&s, data);
    for (int i = 0; i < 60; ++i)
        space_add(&s, equation(arena, "=", atom_int(arena, i), i));
    assert(space_equations_may_match_known_head(&s, atom_symbol_current_id(f)));
    CettaRuleDescriptor rules[16] = {0};
    size_t count = 99u;
    assert(space_rule_few_candidates(&s, call, forms, NULL, 0u, &count) && count == 0u);
    assert(!space_rule_few_candidates(&s, atom_expr2(arena, f, x), forms, rules, 16u, &count));
    Atom *nested = equation(arena, "=", atom_expr2(arena, g, x), 11);
    Atom *literal = equation(arena, "=", key, 22);
    space_add(&s, nested);
    space_add(&s, literal);
    space_add(&s, equation(arena, "=", x, 33));
    space_add(&s, literal);
    assert(space_rule_few_candidates(&s, call, forms, rules, 4u, &count));
    const int initial[] = {11, 22, 33, 22};
    assert(count == 4u);
    for (size_t i = 0u; i < count; ++i)
        assert(rules[i].body->ground.ival == initial[i]);
    assert(!space_rule_few_candidates(&s, call, forms, rules, 3u, &count));
    assert(count == 0u);
    assert(!space_rule_single_candidate(&s, call, forms, &rules[0]));

    /* The last literal takes the place of the data at the front. A
     * cursor opened before the postings refresh must keep its place. */
    assert(space_remove(&s, data));
    assert(!s.native.eq_idx_dirty);
    assert(space_rule_few_candidates(&s, call, forms, rules, 4u, &count));
    const int moved[] = {22, 11, 22, 33};
    assert(count == 4u);
    for (size_t i = 0u; i < count; ++i)
        assert(rules[i].body->ground.ival == moved[i]);
    SpaceEquationCursor cursor;
    SpaceEquationOccurrence row;
    assert(space_equation_cursor_init(&s, atom_symbol_current_id(f), &cursor));
    assert(space_rule_cursor_read(&cursor, &row) == SPACE_EQUATION_CURSOR_ITEM);
    assert(row.id.logical_index == 0u && atom_eq(row.equation, literal));
    Space reference;
    space_init_with_universe(&reference, universe);
    for (CettaIndex i = 0u; i < space_length64(&s); ++i)
        space_add_atom_id(&reference, space_get_atom_id_at64(&s, i));
    space_mark_derived_state_dirty(&reference);
    compare_rule_reads(&s, &reference, arena, atom_expr2(arena, f, x));
    assert(space_rule_cursor_read(&cursor, &row) == SPACE_EQUATION_CURSOR_ITEM);
    assert(row.id.logical_index == 1u);
    space_free(&reference);
    assert(space_mark_imported_prefix(&s));
    for (int i = 0; i < 10; ++i)
        space_add(&s, equation(arena, "=", key, 40 + i));
    assert(space_equations_may_match_known_head(&s, atom_symbol_current_id(f)));
    assert(space_rule_few_candidates(&s, call, forms, rules, 16u, &count));
    assert(count == 14u);
    for (size_t i = 0u; i < count; ++i)
        assert(rules[i].body->ground.ival == (i < 10u ? 40 + (int)i : moved[i - 10u]));
    space_free(&s);

    /* A list with a rest can fit more than one length. Its stored shape
     * alone can never justify an exact choice or a negative answer. */
    space_init_with_universe(&s, universe);
    for (int i = 0; i < 60; ++i)
        space_add(&s, equation(arena, "=", atom_int(arena, i), i));
    Atom *elements[] = {atom_int(arena, 1), atom_int(arena, 2), atom_int(arena, 3)};
    Atom *list = atom_list(arena, elements, 3u);
    Atom *rest = atom_list_with_rest(arena, &x, 1u, atom_var(arena, "tail"));
    space_add(&s, equation(arena, "=", list, 70));
    space_add(&s, equation(arena, "=", rest, 71));
    assert(space_equations_may_match_known_head(&s, atom_symbol_current_id(f)));
    call = atom_expr2(arena, f, list);
    assert(!space_rule_single_candidate(&s, call, forms, &rules[0]));
    assert(!space_rule_few_candidates(&s, call, forms, rules, 16u, &count));
    Answers answers = run(&s, arena, list, forms);
    assert(answers.length == 2u && answers.values[0] == 70 && answers.values[1] == 71);
    answers = run(&s, arena, atom_list(arena, elements, 2u), forms);
    assert(answers.length == 1u && answers.values[0] == 71);
    space_free(&s);
}

/* A write settles admission. A later complete inquiry must still read
 * the other dependency, including when it starts from the same head. */
static void check_effect_demand(Arena *arena, TermUniverse *universe) {
    Space s;
    space_init_with_universe(&s, universe);
    Atom *eq = atom_symbol(arena, "="), *self = atom_symbol(arena, "&self");
    Atom *item = atom_symbol(arena, "item");
    Atom *read = atom_expr2(arena, atom_symbol(arena, "read-one"), item);
    Atom *write = atom_expr2(arena, atom_symbol(arena, "write-one"), item);
    Atom *outer = atom_expr2(arena, atom_symbol(arena, "call-both"), item);
    Atom *query[] = {atom_symbol(arena, "match"), self, item, item};
    Atom *put = atom_expr3(arena, atom_symbol(arena, "add-atom"), self, item);
    Atom *body[] = {atom_symbol(arena, "let"), atom_var(arena, "ignore"), put, read};
    Atom *writer = atom_expr3(arena, eq, write, atom_expr(arena, body, 4u));
    space_add(&s, atom_expr3(arena, eq, read, atom_expr(arena, query, 4u)));
    space_add(&s, writer);
    space_add(&s, atom_expr3(arena, eq, outer, write));
    SymbolId head = atom_head_symbol_id(outer);
    unsigned forms = CETTA_RULE_SYNTAX_ORDINARY;
    bool defined, dynamic;
    assert(space_preparation_effect(&s, head, forms, &defined) ==
           CETTA_GSLT_QUERY_EFFECT_WORLD_WRITE && defined);
    assert(space_query_static_effect_for_head(&s, head, forms, &defined, &dynamic) ==
           (CETTA_GSLT_QUERY_EFFECT_WORLD_WRITE | CETTA_GSLT_QUERY_EFFECT_RELATIONAL_QUERY));
    assert(defined && !dynamic);
    assert(space_preparation_effect(&s, head, forms, &defined) ==
           CETTA_GSLT_QUERY_EFFECT_WORLD_WRITE && defined);
    assert(space_remove(&s, writer));
    space_add(&s, atom_expr3(arena, eq, write, read));
    assert(space_preparation_effect(&s, head, forms, &defined) ==
           CETTA_GSLT_QUERY_EFFECT_RELATIONAL_QUERY && defined);
    space_free(&s);
}

static void check_arity_reads(Arena *arena, TermUniverse *universe) {
    Space s;
    space_init_with_universe(&s, universe);
    Atom *f = atom_symbol(arena, "f");
    Atom *equal = atom_symbol(arena, "=");
    Atom *rhs = atom_int(arena, 10);
    for (int i = 1; i <= 12; ++i)
        space_add(&s, equation(arena, "=", atom_int(arena, i), i));
    CettaExprLen low, high;
    bool exact;
    assert(space_equation_head_arity_bounds(&s, atom_symbol_current_id(f), &low, &high, &exact, 1u));
    assert(low == 1u && high == 1u && exact);
    /* A bare symbol is no application. The range alone cannot tell
     * whether an intermediate arity is defined. */
    space_add(&s, atom_expr3(arena, equal, f, rhs));
    Atom *items[] = {f, rhs, rhs, rhs};
    Atom *three = atom_expr3(arena, equal, atom_expr(arena, items, 4u), rhs);
    space_add(&s, three);
    for (CettaExprLen n = 0u; n <= 4u; n++) {
        assert(space_equation_head_arity_bounds(&s, atom_symbol_current_id(f), &low, &high, &exact, n));
        assert(low == 1u && high == 3u && exact == (n == 1u || n == 3u));
    }
    assert(space_remove(&s, three));
    assert(!s.native.eq_idx_dirty);
    assert(space_equation_head_arity_bounds(&s, atom_symbol_current_id(f), &low, &high, &exact, 3u));
    assert(low == 1u && high == 1u && !exact);
    space_free(&s);
}

static void check_rigid_rules(Arena *arena, TermUniverse *universe,
                              SpaceKind kind, bool stable) {
    Space s;
    space_init_with_universe(&s, universe);
    s.kind = kind;
    Atom *padding = atom_int(arena, -1);
    if (space_occurrences_in_kind_order(&s))
        space_add(&s, padding);
    const unsigned ordinary = CETTA_RULE_SYNTAX_ORDINARY;
    Atom *f = atom_symbol(arena, "f");
    Atom *g = atom_symbol(arena, "carry");
    Atom *equal = atom_symbol(arena, "=");
    Atom *variable = atom_var(arena, "index");
    Atom *items[48];
    CettaRuleDescriptor chosen;
    for (int i = 0; i < 48; ++i) {
        items[i] = equation(arena, "=", atom_int(arena, i), i + 100);
        space_add(&s, items[i]);
    }
    for (int i = 0; i < 3; ++i)
        space_add(&s, atom_expr3(arena, equal,
            atom_expr2(arena, g, atom_int(arena, i)), atom_int(arena, 10 + i)));
    Atom *query = items[7]->expr.elems[1];
    assert(space_equations_may_match_known_head(&s, atom_symbol_current_id(f)));
    assert(space_rule_single_candidate(&s, query, ordinary, &chosen));
    assert(chosen.body->ground.ival == 107);
    SpaceEquationCursor saved;
    assert(space_equation_cursor_init(&s, atom_symbol_current_id(f), &saved));
    for (int i = 0; i < 11; ++i) {
        int erased = (i * 13 + 5) % 31;
        SpaceTheoryToken before = space_theory_token(&s);
        if (stable) {
            uint8_t mask[64] = {0};
            CettaCount size = space_length64(&s), removed;
            assert(size <= sizeof(mask));
            for (CettaIndex k = 0u; k < size; k++)
                mask[k] = atom_eq(space_get_at64(&s, k), items[erased]);
            assert(space_remove_occurrence_mask_stable(&s, mask, size, &removed));
            assert(removed == 1u);
        } else {
            assert(space_remove(&s, items[erased]));
        }
        assert(!s.native.eq_idx_dirty);
        assert(!space_theory_token_is_current(before));
        SpaceEquationOccurrenceId stale;
        assert(space_equation_cursor_next(&saved, &stale) == SPACE_EQUATION_CURSOR_INVALIDATED);
        assert(!space_rule_single_candidate(&s, items[erased]->expr.elems[1], ordinary, &chosen));

        if (space_occurrences_in_kind_order(&s) && i == 2) {
            /* Contracting a data occurrence moves every surviving rule
             * past the earlier holes without reviving an erased one. */
            assert(space_remove(&s, padding));
            space_settle_marks(&s);
            assert(!s.native.eq_idx_dirty);
        }
        Space rebuilt;
        space_init_with_universe(&rebuilt, universe);
        rebuilt.kind = kind;
        for (CettaIndex j = 0u; j < space_length64(&s); ++j)
            space_add_atom_id(&rebuilt, space_get_atom_id_at64(&s, j));
        space_mark_derived_state_dirty(&rebuilt);
        compare_rule_reads(&s, &rebuilt, arena, atom_expr2(arena, f, variable));
        compare_rule_reads(&s, &rebuilt, arena, atom_expr2(arena, g, variable));
        for (int j = 0; j < 48; j++) {
            Atom *call = items[j]->expr.elems[1];
            CettaRuleDescriptor expected;
            bool present = space_rule_single_candidate(&rebuilt, call, ordinary, &expected);
            assert(space_rule_single_candidate(&s, call, ordinary, &chosen) == present);
            if (present)
                assert(atom_eq(chosen.body, expected.body));
            QueryResults answers;
            query_results_init(&answers);
            query_equations(&s, call, arena, &answers);
            assert(answers.len == (present ? 1u : 0u));
            if (present) assert(atom_eq(answers.items[0].result, expected.body));
            query_results_free(&answers);
        }
        space_free(&rebuilt);
    }
    space_add(&s, items[5]);
    assert(space_rule_single_candidate(&s, items[5]->expr.elems[1], ordinary, &chosen));
    space_add(&s, items[5]);
    assert(!space_rule_single_candidate(&s, items[5]->expr.elems[1], ordinary, &chosen));
    assert(space_remove(&s, items[5]));
    assert(space_equations_may_match_known_head(&s, atom_symbol_current_id(f)));
    assert(space_rule_single_candidate(&s, items[5]->expr.elems[1], ordinary, &chosen));
    space_add(&s, equation(arena, "=%", variable, 2));
    assert(!space_rule_single_candidate(&s, items[5]->expr.elems[1],
        ordinary | CETTA_RULE_SYNTAX_DIRECTIONAL, &chosen));
    space_add(&s, equation(arena, "=", variable, 1));
    assert(!space_rule_single_candidate(&s, items[5]->expr.elems[1], ordinary, &chosen));
    space_free(&s);
}

int main(void) {
    SymbolTable symbols;
    symbol_table_init(&symbols);
    symbol_table_init_builtins(&symbols, &g_builtin_syms);
    g_symbols = &symbols;
    Arena arena;
    arena_init_detached(&arena);
    TermUniverse universe;
    term_universe_init(&universe);
    term_universe_set_persistent_arena(&universe, &arena);
    check_visible_declaration(&arena, &universe);
    check_few_rules(&arena, &universe);
    check_rigid_rules(&arena, &universe, SPACE_KIND_ATOM, false);
    check_rigid_rules(&arena, &universe, SPACE_KIND_ATOM, true);
    check_rigid_rules(&arena, &universe, SPACE_KIND_QUEUE, false);
    check_rigid_rules(&arena, &universe, SPACE_KIND_STACK, false);
    check_arity_reads(&arena, &universe);
    check_effect_demand(&arena, &universe);
    Space space, dependency;
    space_init_with_universe(&space, &universe);
    space_init_with_universe(&dependency, &universe);
    Atom *a = atom_symbol(&arena, "a"), *x = atom_var(&arena, "x");
    Atom *q = atom_var(&arena, "q");
    Atom *directional = equation(&arena, "=%", a, 2);
    SymbolId head = atom_symbol_current_id(atom_symbol(&arena, "f"));
    space_add(&space, equation(&arena, "=", a, 1));
    assert(space_length64(&space) == 1u);
    assert(!space_directional_rules_may_match_known_head(&space, head));
    assert(space_directional_index_proves_absent(&space));
    SpaceTheoryToken before = space_theory_token(&space);
    space_begin_secondary_index_deferral(&space);
    space_add(&space, directional);
    assert(!space_directional_index_proves_absent(&space));
    assert(space_directional_rules_may_match_known_head(&space, head));
    space_end_secondary_index_deferral(&space);
    assert(!space_theory_token_is_current(before));
    space_add(&space, directional); /* Separate, equal rule occurrences. */
    space_add(&space, equation(&arena, "=%", x, 3));
    space_add(&space, equation(&arena, "=", a, 4));
    space_add(&space, atom_expr2(&arena, atom_symbol(&arena, "quote"), directional));
    space_add(&dependency, equation(&arena, "=%", a, 5));
    assert(space_add_dependency(&space, &dependency));
    const unsigned both = CETTA_RULE_SYNTAX_ORDINARY | CETTA_RULE_SYNTAX_DIRECTIONAL;
    Answers ordinary = run(&space, &arena, q, CETTA_RULE_SYNTAX_ORDINARY);
    assert(ordinary.length == 2u && ordinary.values[0] == 1 && ordinary.values[1] == 4);
    assert(ordinary.bound[0] && ordinary.bound[1]);
    Answers open = run(&space, &arena, q, both);
    assert(open.length == 3u && open.values[0] == 1 && open.values[1] == 3 && open.values[2] == 4);
    assert(open.bound[0] && !open.bound[1] && open.bound[2]);
    Answers ground = run(&space, &arena, a, both);
    assert(ground.length == 6u);
    const int values[] = {1, 2, 2, 3, 4, 5};
    for (unsigned i = 0u; i < 6u; ++i) assert(ground.values[i] == values[i]);

    SpaceEquationCursor cursor;
    assert(space_rule_cursor_init(&space, head, both, &cursor));
    assert(!cursor.overlay); /* Mixed known-head rules have indexed postings. */
    SpaceEquationOccurrenceId id;
    assert(space_equation_cursor_next(&cursor, &id) == SPACE_EQUATION_CURSOR_ITEM);
    space_add(&space, equation(&arena, "=%", a, 6));
    unsigned remaining = 0u;
    while (space_equation_cursor_next(&cursor, &id) == SPACE_EQUATION_CURSOR_ITEM) ++remaining;
    assert(remaining == 5u); /* Append does not enter this captured prefix. */
    assert(space_rule_cursor_init(&space, head, both, &cursor));
    before = space_theory_token(&space);
    assert(space_remove(&space, directional));
    assert(!space_theory_token_is_current(before));
    assert(space_equation_cursor_next(&cursor, &id) == SPACE_EQUATION_CURSOR_INVALIDATED);

    Space overlay;
    space_init_overlay(&overlay, &space);
    space_add(&overlay, equation(&arena, "=%", a, 7));
    Answers over = run(&overlay, &arena, a, both);
    /* Removal preserves the base's documented swap order; overlay-local
     * occurrences precede separately imported dependency occurrences. */
    const int overlay_values[] = {1, 6, 2, 3, 4, 7, 5};
    assert(over.length == sizeof(overlay_values) / sizeof(overlay_values[0]));
    for (unsigned i = 0u; i < over.length; ++i)
        assert(over.values[i] == overlay_values[i]);
    space_free(&overlay);

    /* A clean absence result must not hide later local or imported rules. */
    Space local;
    space_init_with_universe(&local, &universe);
    assert(!space_directional_rules_may_match_known_head(&local, head));
    assert(space_directional_index_proves_absent(&local));
    space_add(&local, directional);
    assert(space_directional_rules_may_match_known_head(&local, head));
    assert(space_remove(&local, directional));
    assert(!space_directional_rules_may_match_known_head(&local, head));
    assert(space_directional_index_proves_absent(&local));
    assert(space_add_dependency(&local, &dependency));
    assert(!space_directional_index_proves_absent(&local));
    assert(space_directional_rules_may_match_known_head(&local, head));
    space_init_overlay(&overlay, &local);
    assert(!space_directional_index_proves_absent(&overlay));
    assert(space_directional_rules_may_match_known_head(&overlay, head));
    space_free(&overlay);
    space_free(&local);

    /* The named-head qualifier reads only rules whose left side applies a
     * symbol; a variable-headed or bare-symbol left side is a fact.  The
     * cursor yields nothing its own resolution would refuse (run asserts
     * it), and the may-match predicate agrees with the cursor. */
    const unsigned named = CETTA_RULE_SYNTAX_ORDINARY | CETTA_RULE_SYNTAX_NAMED_HEAD;
    SymbolId other = atom_symbol_current_id(atom_symbol(&arena, "g"));
    Atom *eq = atom_symbol(&arena, "=");
    Atom *variable_headed = atom_expr3(&arena, eq,
        atom_expr2(&arena, atom_var(&arena, "h"), a), atom_int(&arena, 2));
    Atom *symbol_headed = atom_expr3(&arena, eq, atom_symbol(&arena, "f"),
                                     atom_int(&arena, 3));
    Space facts;
    space_init_with_universe(&facts, &universe);
    space_add(&facts, symbol_headed);
    assert(space_rules_may_match_known_head(&facts, head, CETTA_RULE_SYNTAX_ORDINARY));
    assert(!space_rules_may_match_known_head(&facts, head, named));
    space_add(&facts, variable_headed);
    assert(space_rules_may_match_known_head(&facts, other, CETTA_RULE_SYNTAX_ORDINARY));
    assert(!space_rules_may_match_known_head(&facts, other, named));
    assert(!space_rules_may_match_known_head(&facts, head, named));
    assert(run(&facts, &arena, a, named).length == 0u);
    space_add(&facts, equation(&arena, "=", a, 1));
    assert(space_rules_may_match_known_head(&facts, head, named));
    Answers every = run(&facts, &arena, a, CETTA_RULE_SYNTAX_ORDINARY);
    assert(every.length == 2u && every.values[0] == 2 && every.values[1] == 1);
    Answers named_only = run(&facts, &arena, a, named);
    assert(named_only.length == 1u && named_only.values[0] == 1);
    space_init_overlay(&overlay, &facts);
    space_add(&overlay, atom_expr3(&arena, eq,
        atom_expr2(&arena, atom_var(&arena, "k"), a), atom_int(&arena, 4)));
    assert(run(&overlay, &arena, a, CETTA_RULE_SYNTAX_ORDINARY).length == 3u);
    Answers overlay_named = run(&overlay, &arena, a, named);
    assert(overlay_named.length == 1u && overlay_named.values[0] == 1);
    assert(!space_rules_may_match_known_head(&overlay, other, named));
    space_free(&overlay);
    Space importer;
    space_init_with_universe(&importer, &universe);
    assert(space_add_dependency(&importer, &facts));
    assert(space_rules_may_match_known_head(&importer, head, named));
    assert(!space_rules_may_match_known_head(&importer, other, named));
    assert(!cetta_rule_syntax_valid(CETTA_RULE_SYNTAX_NAMED_HEAD));
    assert(cetta_rule_syntax_valid(named) &&
           !space_rule_cursor_init(&facts, head, CETTA_RULE_SYNTAX_NAMED_HEAD, &cursor));
    space_free(&importer);
    space_free(&facts);

    Space mixed;
    space_init_with_universe(&mixed, &universe);
    space_add(&mixed, equation(&arena, "=%", a, 8));
    space_add(&mixed, equation(&arena, "=", a, 9));
    assert(space_mark_imported_prefix(&mixed));
    space_add(&mixed, atom_int(&arena, 90));
    space_add(&mixed, equation(&arena, "=", a, 10));
    Atom *percent = atom_symbol(&arena, "=%");
    space_add(&mixed, atom_expr3(&arena, percent,
        atom_expr2(&arena, atom_var(&arena, "h"), a), atom_int(&arena, 11)));
    space_add(&mixed, atom_expr3(&arena, percent,
        atom_symbol(&arena, "f"), atom_int(&arena, 12)));
    space_add(&mixed, equation(&arena, "=%", a, 13));
    assert(space_add_dependency(&mixed, &dependency));
    Answers with_imports = run(&mixed, &arena, a, both);
    const int import_values[] = {10, 11, 13, 8, 9, 5};
    assert(with_imports.length == sizeof(import_values) / sizeof(import_values[0]));
    for (unsigned i = 0u; i < with_imports.length; i++)
        assert(with_imports.values[i] == import_values[i]);

    const uint8_t remove_data[] = {0, 0, 1, 0, 0, 0, 0};
    CettaCount removed = 0u;
    assert(space_remove_occurrence_mask_stable(&mixed, remove_data, 7u, &removed));
    assert(removed == 1u);
    const unsigned named_directional = CETTA_RULE_SYNTAX_DIRECTIONAL |
                                       CETTA_RULE_SYNTAX_NAMED_HEAD;
    Answers remaining_named = run(&mixed, &arena, a, named_directional);
    assert(remaining_named.length == 3u && remaining_named.values[0] == 13 &&
           remaining_named.values[1] == 8 && remaining_named.values[2] == 5);
    Answers after_data = run(&mixed, &arena, a, both);
    assert(after_data.length == with_imports.length);
    for (unsigned i = 0u; i < after_data.length; i++)
        assert(after_data.values[i] == import_values[i]);
    space_free(&mixed);

    Space aliases;
    space_init_with_universe(&aliases, &universe);
    space_add(&aliases, equation(&arena, "=", a, 20));
    assert(space_mark_imported_prefix(&aliases));
    Atom *f = atom_symbol(&arena, "f"), *g = atom_symbol(&arena, "g");
    space_add(&aliases, atom_expr3(&arena, atom_symbol(&arena, "=e"), f, g));
    Atom *via_g = atom_expr3(&arena, percent, atom_expr2(&arena, g, a), atom_int(&arena, 21));
    space_add(&aliases, via_g);
    space_add(&aliases, variable_headed);
    space_add(&aliases, via_g);
    space_add(&aliases, symbol_headed);
    Atom **rules = NULL;
    size_t count = 0u;
    assert(space_alias_collect_head_rules(&aliases, head,
        both | CETTA_RULE_SYNTAX_EQUATIONAL_ALIAS, &rules, &count));
    const int aliased_values[] = {20, 21, 2, 21};
    assert(count == sizeof(aliased_values) / sizeof(aliased_values[0]));
    for (size_t i = 0u; i < count; i++) {
        CettaRuleDescriptor rule;
        assert(cetta_rule_view(rules[i], both, &rule));
        assert(atom_eq(rule.body, atom_int(&arena, aliased_values[i])));
    }
    free(rules);
    space_free(&aliases);

    Space partial;
    space_init_with_universe(&partial, &universe);
    space_begin_secondary_index_deferral(&partial);
    space_add(&partial, equation(&arena, "=", a, 30));
    space_add(&partial, equation(&arena, "=%", a, 31));
    space_end_secondary_index_deferral(&partial);
    const SpaceMatchBackendOps *native = partial.match_backend.ops;
    SpaceMatchBackendOps deferred = *native;
    deferred.materialize_native_storage = defer_materialization;
    partial.match_backend.ops = &deferred;
    assert(partial.native.eq_idx_dirty);
    assert(space_equations_may_match_known_head(&partial, head));
    Answers scan = run(&partial, &arena, a, CETTA_RULE_SYNTAX_ORDINARY);
    assert(scan.length == 1u && scan.values[0] == 30);
    Answers mixed_scan = run(&partial, &arena, a, both);
    assert(mixed_scan.length == 2u && mixed_scan.values[0] == 30 && mixed_scan.values[1] == 31);
    partial.match_backend.ops = native;
    space_free(&partial);

    space_free(&space);
    space_free(&dependency);
    term_universe_free(&universe);
    arena_free(&arena);
    symbol_table_free(&symbols);
    g_symbols = NULL;
    puts("PASS: mixed rule occurrences, admission, caller protection, imports, overlays and invalidation");
    return 0;
}
