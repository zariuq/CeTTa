#include <assert.h>
#include <stdint.h>
#include <stdio.h>

#include "atom.h"
#include "symbol.h"

/* Retaining the prefixes of one list must not expand their shared storage
 * when roots are copied, in either order, or on a subsequent collection. */
static void check_prefix_collection(bool reverse) {
    enum { COUNT = 2048 };
    Atom *roots[COUNT];
    Atom *copies[COUNT];
    Arena source, copied, collected;
    arena_init(&source);
    arena_init(&copied);
    arena_init(&collected);
    arena_set_hashcons(&source, NULL);
    arena_set_hashcons(&copied, NULL);
    arena_set_hashcons(&collected, NULL);
    Atom *list = atom_expr(&source, NULL, 0u);
    for (unsigned i = 0; i < COUNT; i++) {
        list = atom_expr_prepend(&source, atom_int(&source, i), list);
        roots[i] = list;
    }
    AtomDeepCopySession *session = atom_deep_copy_session_new(&copied);
    for (unsigned i = 0; i < COUNT; i++) {
        unsigned index = reverse ? COUNT - 1u - i : i;
        copies[index] = atom_deep_copy_session_copy(session, roots[index]);
        assert(atom_eq(copies[index], roots[index]));
    }
    atom_deep_copy_session_free(session);
    /* A linear storage budget, independent of collection order. A separate
     * flat array per prefix needs quadratic space and exceeds this bound. */
    size_t budget = 16u * COUNT * (sizeof(Atom) + sizeof(Atom *));
    assert(arena_accounted_live_bytes(&copied) < budget);
    arena_free(&source);
    session = atom_deep_copy_session_new(&collected);
    for (unsigned i = 0; i < COUNT; i++) {
        unsigned index = reverse ? i : COUNT - 1u - i;
        roots[index] = atom_deep_copy_session_copy(session, copies[index]);
        assert(atom_eq(roots[index], copies[index]));
    }
    atom_deep_copy_session_free(session);
    assert(arena_accounted_live_bytes(&collected) < budget);
    arena_free(&copied);
    for (unsigned i = 0; i < COUNT; i++) {
        assert(roots[i]->expr.len == i + 1u);
        assert(roots[i]->expr.elems[0]->ground.ival == (int64_t)i);
        assert(roots[i]->expr.elems[i]->ground.ival == 0);
    }
    /* Extending two aliases creates two distinct prefixes and preserves
     * both the old view and every surviving suffix. */
    Atom *left = atom_expr_prepend(&collected, atom_int(&collected, -1),
                                   roots[COUNT - 1u]);
    Atom *right = atom_expr_prepend(&collected, atom_int(&collected, -2),
                                    roots[COUNT - 1u]);
    assert(left->expr.elems[0]->ground.ival == -1);
    assert(right->expr.elems[0]->ground.ival == -2);
    assert(roots[COUNT - 1u]->expr.elems[0]->ground.ival == COUNT - 1);
    arena_free(&collected);
}

static bool exact_by_walk(const Atom *atom) {
    if (atom->kind != ATOM_EXPR)
        return atom->kind == ATOM_SYMBOL ||
               (atom->kind == ATOM_GROUNDED &&
                (atom->ground.gkind == GV_INT || atom->ground.gkind == GV_STRING ||
                 atom->ground.gkind == GV_BOOL));
    for (CettaExprIndex index = 0u; index < atom->expr.len; index++)
        if (!exact_by_walk(atom->expr.elems[index]))
            return false;
    return true;
}

static bool he_marker_by_walk(const Atom *atom, void *unused) {
    (void)unused;
    if (atom->kind != ATOM_SYMBOL) return false;
    const char *name = symbol_bytes(g_symbols, atom->sym_id);
    return strcmp(name, "Empty") == 0 || strcmp(name, "NotReducible") == 0;
}

/* Compare both summaries with the leaves they describe. */
static void assert_exactness(const Atom *atom) {
    assert(((atom->structural_facts & ATOM_STRUCTURAL_EXACT) != 0u) ==
           exact_by_walk(atom));
    assert(atom_may_hold_he_return_marker(atom) ==
           atom_graph_any(atom, he_marker_by_walk, NULL));
}

/* The summary a suffix carries is the one its own children fold to. */
static void assert_same_summary(const Atom *suffix, const Atom *folded) {
    assert_exactness(suffix);
    assert(atom_eq((Atom *)suffix, (Atom *)folded));
    assert(suffix->flags == folded->flags);
    assert(suffix->structural_facts == folded->structural_facts);
    assert(var_id_eq(suffix->var_id, folded->var_id));
}

/* Every suffix of `expression`, and every suffix of those, taken in `arena`:
 * each carries the summary of a copy of its children, and shares the
 * expression's storage exactly when `shares` says the storage outlives it. */
static void check_suffixes(Arena *arena, Atom *expression, bool shares) {
    CettaExprLen length = expression->expr.len;
    for (CettaExprLen offset = 0u; offset <= length; offset++) {
        Atom *suffix = atom_expr_suffix(arena, expression, offset);
        Atom *folded = atom_expr(
            arena, offset < length ? expression->expr.elems + offset : NULL,
            length - offset);
        assert(suffix != NULL && folded != NULL);
        assert_same_summary(suffix, folded);
        if (offset < length) {
            assert((suffix->expr.elems == expression->expr.elems + offset) ==
                   shares);
            Atom *next = atom_expr_suffix(arena, suffix, 1u);
            Atom *next_folded = atom_expr(
                arena, suffix->expr.len > 1u ? suffix->expr.elems + 1u : NULL,
                suffix->expr.len - 1u);
            assert(next != NULL && next_folded != NULL);
            assert_same_summary(next, next_folded);
        }
    }
}

/* A walk by suffixes over a long list: each suffix carries its fold's flags
 * and facts, and its fold's single variable or, where its list had several,
 * none, which says the support was not settled. */
static void assert_summary_or_unsettled(const Atom *suffix,
                                        const Atom *folded) {
    assert(atom_eq((Atom *)suffix, (Atom *)folded));
    assert(suffix->flags == folded->flags);
    assert(suffix->structural_facts == folded->structural_facts);
    assert(var_id_eq(suffix->var_id, folded->var_id) ||
           (var_id_is_none(suffix->var_id) &&
            (suffix->flags & ATOM_FLAG_HAS_VARS) != 0u));
}

static void check_walk(Arena *arena, Atom *expression) {
    Atom *walk = expression;
    while (walk->expr.len > 0u) {
        Atom *next = atom_expr_suffix(arena, walk, 1u);
        Atom *folded = atom_expr(
            arena, walk->expr.len > 1u ? walk->expr.elems + 1u : NULL,
            walk->expr.len - 1u);
        assert(next != NULL && folded != NULL);
        assert_summary_or_unsettled(next, folded);
        walk = next;
    }
}

static Atom *list(Arena *arena, Atom **items, CettaExprLen length) {
    return atom_expr(arena, items, length);
}

/* A list with a head prepended carries the summary its children fold to:
 * in particular it is symbolic only when the head and every element of the
 * list are. */
static void check_prepends(Arena *arena, Atom *tail, Atom **heads,
                           size_t count) {
    for (size_t i = 0u; i < count; i++) {
        Atom *prepended = atom_expr_prepend(arena, heads[i], tail);
        Atom *items[8];
        assert(tail->expr.len + 1u <= 8u);
        items[0] = heads[i];
        for (CettaExprLen index = 0u; index < tail->expr.len; index++)
            items[index + 1u] = tail->expr.elems[index];
        Atom *folded = atom_expr(arena, items, tail->expr.len + 1u);
        assert(prepended != NULL && folded != NULL);
        assert_exactness(prepended);
        assert(atom_eq(prepended, folded));
        assert(prepended->flags == folded->flags);
        /* Front slack says where the prepended list's storage has room, not
         * what the list holds. */
        assert((prepended->structural_facts & ~ATOM_STRUCTURAL_FRONT_SLACK) ==
               (folded->structural_facts & ~ATOM_STRUCTURAL_FRONT_SLACK));
        assert(var_id_eq(prepended->var_id, folded->var_id));
        assert(((prepended->structural_facts & ATOM_STRUCTURAL_SYMBOLIC) != 0u) ==
               ((heads[i]->structural_facts & tail->structural_facts &
                 ATOM_STRUCTURAL_SYMBOLIC) != 0u));
    }
}

int main(void) {
    SymbolTable symbols;
    Arena arena;
    Arena other;

    symbol_table_init(&symbols);
    BuiltinSyms builtins;
    symbol_table_init_builtins(&symbols, &builtins);
    g_symbols = &symbols;
    /* Before this thread has installed the builtin ids, neither an
     * ordinary symbol nor a marker can certify a marker-free input. */
    Atom early, early_marker;
    atom_init_symbol(&early, builtins.equals);
    atom_init_symbol(&early_marker, builtins.empty);
    g_builtin_syms = builtins;
    assert(atom_may_hold_he_return_marker(&early));
    assert(atom_may_hold_he_return_marker(&early_marker));
    assert(!he_marker_by_walk(&early, NULL) && he_marker_by_walk(&early_marker, NULL));
    g_hashcons = NULL;
    g_var_intern = NULL;
    arena_init(&arena);
    arena_init(&other);
    arena_set_runtime_kind(&arena, CETTA_ARENA_RUNTIME_KIND_EVAL);
    arena_set_runtime_kind(&other, CETTA_ARENA_RUNTIME_KIND_EVAL);

    Atom *a = atom_symbol(&arena, "a");
    Atom *b = atom_symbol(&arena, "b");
    Atom *f = atom_symbol(&arena, "f");
    Atom *x = atom_var_with_id(&arena, "x", fresh_var_id());
    Atom *y = atom_var_with_id(&arena, "y", fresh_var_id());
    Atom *resolve = atom_symbol(&arena, "resolve-name");
    Atom *handle = atom_symbol_id(&arena, g_builtin_syms.native_handle);

    /* Ground data: every departed child is neutral, so each suffix inherits
     * the summary and shares the storage. */
    Atom *fa = atom_expr2(&arena, f, a);
    Atom *ground[] = {
        atom_int(&arena, 1), a, fa, atom_float(&arena, 2.5),
        atom_string(&arena, "s"), b, atom_bool(&arena, true),
    };
    check_suffixes(&arena, list(&arena, ground, 7u), true);

    /* One variable throughout, then two: a departed child with variables
     * leaves the suffix's variables to its own fold. */
    Atom *fx = atom_expr2(&arena, f, x);
    Atom *one_variable[] = { x, fx, a, x };
    check_suffixes(&arena, list(&arena, one_variable, 4u), true);
    Atom *two_variables[] = { x, a, y, fx, b };
    check_suffixes(&arena, list(&arena, two_variables, 5u), true);
    Atom *late_variable[] = { a, b, fa, y };
    check_suffixes(&arena, list(&arena, late_variable, 4u), true);

    /* Adjusting heads: a departed one, and one a suffix begins with. */
    Atom *departed_resolve[] = { resolve, a, b };
    check_suffixes(&arena, list(&arena, departed_resolve, 3u), true);
    Atom *arriving_resolve[] = { a, resolve, b };
    check_suffixes(&arena, list(&arena, arriving_resolve, 3u), true);
    Atom *departed_handle[] = { handle, atom_int(&arena, 7), a };
    check_suffixes(&arena, list(&arena, departed_handle, 3u), true);
    Atom *arriving_handle[] = { a, handle, atom_int(&arena, 7) };
    check_suffixes(&arena, list(&arena, arriving_handle, 3u), true);

    /* A symbol can leave a retained suffix. A string with the same
     * bytes carries no control effect. */
    Atom *empty = atom_symbol(&arena, "Empty");
    Atom *stuck = atom_expr2(&arena, f, atom_symbol(&arena, "NotReducible"));
    Atom *text = atom_string(&arena, "Empty");
    Atom *controls[] = {empty, fa, stuck, text, b};
    Atom *terms = list(&arena, controls, 5u);
    check_suffixes(&arena, terms, true);
    check_suffixes(&other, terms, false);
    check_prepends(&arena, fa, controls, 5u);
    assert(atom_may_hold_he_return_marker(atom_he_evaluated_copy(&arena, stuck)));
    assert(atom_may_hold_he_return_marker(atom_deep_copy(&other, terms)));
    assert(!atom_may_hold_he_return_marker(atom_expr_suffix(&arena, terms, 3u)));
    Atom unknown = *fa;
    unknown.structural_facts = 0u;
    assert(atom_may_hold_he_return_marker(&unknown));
    assert(atom_may_hold_he_return_marker(atom_expr2(&arena, a, &unknown)));

    /* A list whose first element alone is not a symbol: every suffix that
     * leaves it behind is symbolic, as its fold is. */
    Atom *symbolic_tail[] = { atom_int(&arena, 1), a, fa, b };
    check_suffixes(&arena, list(&arena, symbolic_tail, 4u), true);

    /* Prepending to a symbolic list and to one that is not. */
    Atom *symbols_only[] = { a, b, fa };
    Atom *f1 = atom_expr2(&arena, f, atom_int(&arena, 1));
    Atom *heads[] = {
        b, atom_int(&arena, 5), x, atom_string(&arena, "s"), fa, f1,
    };
    check_prepends(&arena, list(&arena, symbols_only, 3u), heads, 6u);
    Atom *with_number[] = { atom_int(&arena, 1), b };
    check_prepends(&arena, list(&arena, with_number, 2u), heads, 6u);

    /* Children allocated in another arena are not closed for this one. */
    Atom *foreign = atom_expr2(&other, atom_symbol(&other, "g"),
                               atom_symbol(&other, "c"));
    Atom *mixed[] = { a, foreign, b, foreign };
    check_suffixes(&arena, list(&arena, mixed, 4u), true);

    /* An expression in another arena could be released first: its suffix
     * copies the children. */
    Atom *elsewhere_items[] = {
        atom_symbol(&other, "p"), atom_symbol(&other, "q"),
        atom_symbol(&other, "r"),
    };
    check_suffixes(&arena, list(&other, elsewhere_items, 3u), false);

    /* Long walks, past the single-variable scan: a list whose first element
     * alone has another variable, whose suffixes keep one variable; a list
     * of distinct variables, whose suffixes have several until the last; a
     * list whose one variable comes last; and one whose only element with a
     * variable departs first. */
    {
        enum { LONG = 48u };
        Atom *first_other[LONG];
        Atom *distinct[LONG];
        Atom *last_only[LONG];
        Atom *first_only[LONG];
        Atom *fy = atom_expr2(&arena, f, y);
        for (uint32_t index = 0u; index < LONG; index++) {
            first_other[index] = index == 0u ? x : fy;
            distinct[index] = atom_expr2(
                &arena, f, atom_var_with_id(&arena, "v", fresh_var_id()));
            last_only[index] = index + 1u == LONG ? fx : fa;
            first_only[index] = index == 0u ? fx : fa;
        }
        check_walk(&arena, list(&arena, first_other, LONG));
        check_walk(&arena, list(&arena, distinct, LONG));
        check_walk(&arena, list(&arena, last_only, LONG));
        check_walk(&arena, list(&arena, first_only, LONG));
        first_only[0] = empty;
        first_only[LONG / 2u] = stuck;
        check_walk(&arena, list(&arena, first_only, LONG));
    }

    /* A deep copy of a suffix is an ordinary expression equal to it. */
    Atom *source = list(&arena, ground, 6u);
    Atom *suffix = atom_expr_suffix(&arena, source, 2u);
    Atom *copied = atom_deep_copy(&other, suffix);
    assert(copied != NULL && atom_eq(copied, suffix));
    assert(copied->expr.elems != suffix->expr.elems);

    /* A suffix of a long list is taken in constant work per step: walking it
     * by repeated suffixes never copies the children. */
    enum { LONG_LENGTH = 50000 };
    Atom **items = arena_alloc(&arena, sizeof(Atom *) * LONG_LENGTH);
    for (uint32_t index = 0u; index < LONG_LENGTH; index++)
        items[index] = atom_int(&arena, (int64_t)index);
    Atom *walk = list(&arena, items, LONG_LENGTH);
    Atom **storage = walk->expr.elems;
    for (uint32_t step = 1u; step < LONG_LENGTH; step++) {
        walk = atom_expr_suffix(&arena, walk, 1u);
        assert(walk->expr.elems == storage + step);
        assert(walk->expr.elems[0] == items[step]);
    }
    assert(walk->expr.len == 1u);

    check_prefix_collection(false);
    check_prefix_collection(true);

    arena_free(&other);
    arena_free(&arena);
    symbol_table_free(&symbols);
    g_symbols = NULL;
    puts("PASS: expression suffixes share storage, and suffixes and prepended lists carry the folded summary");
    return 0;
}
