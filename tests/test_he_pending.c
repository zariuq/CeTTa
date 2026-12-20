/* A missing conversion witness cannot license a BadArgType. The CLI
 * exposes the resulting typings, but not the free indices of a postponed
 * comparison or its remaining work. Exercise those decisions directly. */
#include "../src/space.c"
#ifdef NDEBUG
#undef NDEBUG
#endif
#include <assert.h>

static void check_scope(Dtt *d) {
    Arena *a = d->arena;
    Atom *x = atom_var(a, "$x");
    Atom *y = atom_var(a, "$y");
    Atom *z = atom_var(a, "$z");
    Atom *number = atom_symbol(a, "Number");
    Atom *arrow = atom_symbol(a, "->");
    Atom *binder = atom_expr3(a, atom_symbol(a, ":"), x, number);
    Atom *closed = atom_expr3(a, arrow, binder, atom_expr2(a, y, x));
    Atom *family = atom_expr3(a, arrow, binder, atom_expr3(a, y, x, z));
    Bindings b;
    bindings_init(&b);
    assert(bindings_add_var_owned(&b, y, atom_symbol(a, "Vec")));
    assert(bindings_add_var_owned(&b, x, atom_int(a, 4)));
    HeEqualities eq = dtt_equalities(d);
    Atom *resolved = he_resolve_type(&eq, &b, closed);
    assert(atom_eq(resolved->expr.elems[1], binder));
    assert(atom_eq(resolved->expr.elems[2]->expr.elems[1], x));
    assert(!atom_has_vars(he_type_dependencies(&eq, &b, closed)));
    Atom *indices = he_type_dependencies(&eq, &b, family);
    assert(!he_types_share_var(indices, x));
    assert(!he_types_share_var(indices, y));
    assert(he_types_share_var(indices, z));
    bindings_free(&b);
    bindings_init(&b);
    HeLater later = {.parameters = &closed, .count = 1u};
    assert(!he_later_may_bind(&eq, number, x, &b, &later));
    assert(he_later_may_bind(&eq, number, y, &b, &later));
    bindings_free(&b);
}

static void check_decisions(Dtt *d) {
    HeEqualities eq = dtt_equalities(d);
    Atom *number = atom_symbol(d->arena, "Number");
    HePending row = {.position = 1, .formal = number, .actual = number};
    Bindings empty;
    bindings_init(&empty);
    HeWays answers = {0};
    CettaTypeInferenceBudget budget = {.complete = true};
    eq.budget = &budget;
    he_solve_pending(&eq, &row, &empty, HE_PENDING_ROUND_LIMIT, &answers);
    assert(!budget.complete && answers.len == 1u &&
           answers.pending[0] == HE_PENDING_UNFINISHED);
    he_ways_free(&answers);
    budget.complete = true;
    he_solve_pending(&eq, &row, &empty, HE_PENDING_ROUND_LIMIT - 1u, &answers);
    assert(budget.complete && answers.len == 1u && !answers.pending[0]);
    he_ways_free(&answers);
    /* Two comparisons of the same unknown must agree on one value.
     * Both can settle with a single search round still available. */
    Atom *index = atom_var(d->arena, "$index");
    HePending second = {.position = 2, .formal = index, .actual = number};
    HePending first = {.position = 1, .formal = index, .actual = number, .next = &second};
    he_solve_pending(&eq, &first, &empty, HE_PENDING_ROUND_LIMIT - 1u, &answers);
    assert(budget.complete && answers.len == 1u && !answers.pending[0]);
    assert(atom_eq(he_resolve_type(&eq, &answers.bindings[0], index), number));
    he_ways_free(&answers);
    second.actual = atom_symbol(d->arena, "String");
    he_solve_pending(&eq, &first, &empty, HE_PENDING_ROUND_LIMIT - 1u, &answers);
    assert(budget.complete && answers.len == 1u && answers.pending[0] &&
           answers.pending[0] != HE_PENDING_UNFINISHED);
    assert(answers.pending[0]->position == 2);
    he_ways_free(&answers);
    assert(atom_eq(he_resolve_type(&eq, &empty, index), index));

    row.actual = atom_symbol(d->arena, "String");
    he_solve_pending(&eq, &row, &empty, 0u, &answers);
    assert(budget.complete && answers.len == 1u && answers.pending[0] == &row);
    he_ways_free(&answers);
    CettaTypeInferenceBudget stopped = {.complete = false};
    eq.budget = &stopped;
    he_solve_pending(&eq, &row, &empty, 0u, &answers);
    assert(!stopped.complete && answers.len == 1u &&
           answers.pending[0] == HE_PENDING_UNFINISHED);
    he_ways_free(&answers);
    bindings_free(&empty);
}

static void check_suspensions(Dtt *d) {
    Atom *call = atom_expr2(d->arena, atom_symbol(d->arena, "choose"),
                            atom_var(d->arena, "$n"));
    DttConversion c = {.d = d};
    Atom *x = dtt_conv_unknown(&c, call);
    Atom *y = dtt_conv_unknown(&c, call);
    assert(!atom_eq(x, y));
    assert(!dtt_conv_restore(&c, x));
    assert(!dtt_conv_restore(&c, atom_expr3(d->arena, x, x, y)));
    Atom *restored = dtt_conv_restore(&c, atom_expr2(d->arena, x, y));
    assert(restored && atom_eq(restored, atom_expr2(d->arena, call, call)));
    dtt_atoms_free(&c.stuck_symbols);
    dtt_atoms_free(&c.stuck);
}

int main(void) {
    SymbolTable symbols;
    VarInternTable variables;
    symbol_table_init(&symbols);
    symbol_table_init_builtins(&symbols, &g_builtin_syms);
    var_intern_init(&variables);
    g_symbols = &symbols;
    g_var_intern = &variables;
    Arena arena;
    arena_init(&arena);
    Space space;
    space_init(&space);
    Dtt d = {.space = &space, .arena = &arena};
    check_scope(&d);
    check_decisions(&d);
    check_suspensions(&d);
    space_free(&space);
    arena_free(&arena);
    var_intern_free(&variables);
    symbol_table_free(&symbols);
    puts("PASS: HE dependent scopes, unfinished comparisons and independent suspended evaluations");
    return 0;
}
