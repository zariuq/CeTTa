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
