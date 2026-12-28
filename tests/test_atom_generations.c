#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#if CETTA_PROVENANCE_ASSERT
#include <signal.h>
#include <sys/wait.h>
#include <unistd.h>
#endif

#include "atom.h"
#include "symbol.h"

/* A nursery that names a tenured arena as its older generation.  A nursery
 * expression over tenured structure is closed across the two generations
 * without being closed in one arena, a copy into the nursery shares that
 * structure, and structure anywhere else is copied. */

static bool generation_closed(const Atom *atom) {
    return (atom->structural_facts & ATOM_STRUCTURAL_GENERATION_CLOSED) != 0u;
}

/* A view carries exactly the summary its own children fold to. */
static void assert_view_summary(Arena *arena, Atom *view) {
    Atom *folded = atom_expr(arena, view->expr.elems, view->expr.len);
    assert(folded != NULL && atom_eq(view, folded));
    assert(view->flags == folded->flags);
    assert(view->structural_facts == folded->structural_facts);
}

#if CETTA_PROVENANCE_ASSERT
static void assert_provenance_refusals(Arena *nursery, Atom *young,
                                       Atom *old, Atom *unrelated) {
    for (unsigned control = 0u; control < 3u; control++) {
        pid_t child = fork();
        assert(child >= 0);
        if (child == 0) {
            assert(freopen("/dev/null", "w", stderr));
            if (control == 0u) {
                /* Persistent publication must not inherit the copy-only
                 * licence to borrow either transient generation. */
                cetta_provenance_assert_not_transient(young, "test.persistent");
            } else if (control == 1u) {
                cetta_provenance_assert_not_transient_except(
                    old, "test.single-owner", nursery);
            } else {
                /* A forged generation bit still cannot hide an unrelated
                 * transient child from the copy diagnostic. */
                Atom *items[] = {unrelated};
                Atom *forged = atom_expr(nursery, items, 1u);
                forged->structural_facts |= ATOM_STRUCTURAL_GENERATION_CLOSED;
                (void)atom_deep_copy_single(nursery, forged);
            }
            _exit(0);
        }
        int status = 0;
        assert(waitpid(child, &status, 0) == child);
        assert(WIFSIGNALED(status) && WTERMSIG(status) == SIGABRT);
    }
    puts("PASS: generation borrowing does not weaken persistent provenance");
}
#endif

int main(void) {
    SymbolTable symbols;
    Arena nursery;
    Arena tenured;
    Arena scratch;
    Arena elsewhere;

    symbol_table_init(&symbols);
    symbol_table_init_builtins(&symbols, &g_builtin_syms);
    g_symbols = &symbols;
    g_hashcons = NULL;
    g_var_intern = NULL;
    arena_init(&nursery);
    arena_init(&tenured);
    arena_init(&scratch);
    arena_init(&elsewhere);
    arena_set_hashcons(&nursery, NULL);
    arena_set_hashcons(&tenured, NULL);
    arena_set_hashcons(&scratch, NULL);
    arena_set_hashcons(&elsewhere, NULL);
    arena_set_runtime_kind(&nursery, CETTA_ARENA_RUNTIME_KIND_SCRATCH);
    arena_set_runtime_kind(&tenured, CETTA_ARENA_RUNTIME_KIND_SURVIVOR);
    arena_set_runtime_kind(&elsewhere, CETTA_ARENA_RUNTIME_KIND_EVAL);
    arena_set_older_generation(&nursery, &tenured);
    assert(nursery.older_identity == tenured.identity);

    Atom *old_items[] = {
        atom_symbol(&tenured, "queue"), atom_int(&tenured, 1),
        atom_int(&tenured, 2), atom_int(&tenured, 3),
    };
    Atom *old_list = atom_expr(&tenured, old_items, 4u);
    assert(atom_graph_is_closed_for_arena(&tenured, old_list));
    assert(!generation_closed(old_list));

    /* A nursery expression over tenured structure: closed across the
     * generations, while the one-arena bit keeps its meaning. */
    Atom *young_items[] = { atom_int(&nursery, 0), old_list };
    Atom *young = atom_expr(&nursery, young_items, 2u);
    assert(!atom_graph_is_closed_for_arena(&nursery, young));
    assert(generation_closed(young));
    assert(atom_settled_for_arena(&nursery, young));
    assert(atom_settled_for_arena(&nursery, old_list));
    assert(!atom_settled_for_arena(&tenured, young));
    assert(!atom_settled_for_arena(&elsewhere, old_list));

#if CETTA_PROVENANCE_ASSERT
    assert_provenance_refusals(
        &nursery, young, old_list, atom_int(&elsewhere, 11));
#endif

    assert(atom_deep_copy_single(&nursery, young) == young);
    assert(atom_deep_copy_single(&nursery, old_list) == old_list);
    AtomDeepCopySession *session = atom_deep_copy_session_new(&nursery);
    assert(session);
    assert(atom_deep_copy_session_copy(session, young) == young);
    assert(atom_deep_copy_session_copy(session, old_list) == old_list);
    atom_deep_copy_session_free(session);

    /* A copy into the nursery shares what is settled there and copies the
     * rest; the source's arena can then be released. */
    Atom *result_items[] = { atom_int(&scratch, 7), old_list, young };
    Atom *result = atom_expr(&scratch, result_items, 3u);
    Atom *copy = atom_deep_copy(&nursery, result);
    assert(copy != NULL && copy->arena_id == nursery.identity);
    assert(copy->expr.elems[0] != result_items[0]);
    assert(copy->expr.elems[1] == old_list);
    assert(copy->expr.elems[2] == young);
    assert(atom_settled_for_arena(&nursery, copy));
    arena_free(&scratch);
    Atom *expected_items[] = { atom_int(&nursery, 7), old_list, young };
    assert(atom_eq(copy, atom_expr(&nursery, expected_items, 3u)));

    /* Without the link, the same structure is copied. */
    Atom *copy_elsewhere = atom_deep_copy(&elsewhere, copy);
    assert(copy_elsewhere != NULL && atom_eq(copy_elsewhere, copy));
    assert(copy_elsewhere->expr.elems[1] != old_list);

    /* A child from an arena the nursery does not reach leaves its parent
     * unsettled, and the copy takes that child. */
    Atom *mixed_items[] = { atom_int(&elsewhere, 3), old_list };
    Atom *mixed = atom_expr(&nursery, mixed_items, 2u);
    assert(!generation_closed(mixed));
    assert(!atom_settled_for_arena(&nursery, mixed));
    Atom *mixed_copy = atom_deep_copy(&nursery, mixed);
    assert(mixed_copy != mixed && mixed_copy->expr.elems[1] == old_list);
    assert(atom_settled_for_arena(&nursery, mixed_copy));

    /* One level: an arena that has an older generation cannot serve as
     * one. */
    Arena third;
    arena_init(&third);
    arena_set_older_generation(&third, &nursery);
    assert(third.older_identity == 0u);
    arena_free(&third);

    /* A view in the nursery over tenured storage shares it and is settled;
     * each view of a view too, with the summary of a fresh fold. */
    Atom *view = old_list;
    for (CettaExprLen step = 1u; step < old_list->expr.len; step++) {
        view = atom_expr_suffix(&nursery, view, 1u);
        assert(view->expr.elems == old_list->expr.elems + step);
        assert(generation_closed(view));
        assert(atom_settled_for_arena(&nursery, view));
        assert_view_summary(&nursery, view);
    }

    /* Elements that belong to no arena, below a plain head and below a tag,
     * whose departure folds the summary afresh.  A view of a tenured list of
     * them is settled as the list is, and not closed for the nursery alone:
     * the element vector it shares is tenured. */
    Atom global;
    atom_init_symbol(&global, g_builtin_syms.equals);
    assert(global.arena_id == 0u);
    Atom *global_items[][4] = {
        { &global, &global, &global, &global },
        { atom_internal_tag(&tenured, CETTA_INTERNAL_TAG_LIST),
          &global, &global, &global },
    };
    for (unsigned form = 0u; form < 2u; form++) {
        Atom *global_list = atom_expr(&tenured, global_items[form], 4u);
        view = global_list;
        for (CettaExprLen step = 1u; step < global_list->expr.len; step++) {
            view = atom_expr_suffix(&nursery, view, 1u);
            assert(view->expr.elems == global_list->expr.elems + step);
            assert(!atom_graph_is_closed_for_arena(&nursery, view));
            assert(generation_closed(view));
            assert(atom_settled_for_arena(&nursery, view));
        }
    }

    /* Views over a nursery list whose elements are closed across the
     * generations: those elements depart as neutral children. */
    Atom *atoms[] = { young, young, atom_int(&nursery, 5), young };
    Atom *table = atom_expr(&nursery, atoms, 4u);
    assert(generation_closed(table));
    for (CettaExprLen offset = 1u; offset < 4u; offset++) {
        Atom *suffix = atom_expr_suffix(&nursery, table, offset);
        assert(suffix->expr.elems == table->expr.elems + offset);
        assert_view_summary(&nursery, suffix);
    }

    /* A departed child the nursery does not admit: the view folds the bit
     * afresh, and admits what remains. */
    Atom *departing[] = { atom_int(&elsewhere, 9), old_list, young };
    Atom *head_foreign = atom_expr(&nursery, departing, 3u);
    assert(!generation_closed(head_foreign));
    Atom *rest = atom_expr_suffix(&nursery, head_foreign, 1u);
    assert(generation_closed(rest));
    assert_view_summary(&nursery, rest);

    /* A view over storage the nursery does not reach copies the children. */
    Atom *foreign_items[] = {
        atom_symbol(&elsewhere, "p"), atom_symbol(&elsewhere, "q"),
        atom_symbol(&elsewhere, "r"),
    };
    Atom *foreign = atom_expr(&elsewhere, foreign_items, 3u);
    Atom *foreign_view = atom_expr_suffix(&nursery, foreign, 1u);
    assert(foreign_view->expr.elems != foreign->expr.elems + 1u);
    assert_view_summary(&nursery, foreign_view);

    /* A caller that keeps the list may share it from any arena.  The view
     * holds storage the nursery does not reach, so it is neither closed nor
     * settled there, whatever its elements are, and a copy takes them. */
    Atom *kept_lists[] = {
        foreign, atom_expr(&elsewhere, global_items[0], 4u),
        atom_expr(&elsewhere, global_items[1], 4u),
    };
    for (unsigned form = 0u; form < 3u; form++) {
        Atom *list = kept_lists[form];
        view = list;
        for (CettaExprLen step = 1u; step < list->expr.len; step++) {
            view = atom_expr_suffix_kept(&nursery, view, 1u);
            assert(view->arena_id == nursery.identity);
            assert(view->expr.elems == list->expr.elems + step);
            assert(atom_eq(view, atom_expr(&nursery, list->expr.elems + step,
                                           list->expr.len - step)));
            assert(!atom_graph_is_closed_for_arena(&nursery, view));
            assert(!atom_settled_for_arena(&nursery, view));
            Atom *taken = atom_deep_copy(&nursery, view);
            assert(atom_eq(taken, view));
            assert(taken->expr.elems != view->expr.elems);
            assert(atom_settled_for_arena(&nursery, taken));
        }
        view = atom_expr_suffix_kept(&nursery, list, list->expr.len);
        assert(view->kind == ATOM_EXPR && view->expr.len == 0u);
    }
    /* From its own arenas it is the suffix every caller gets. */
    view = atom_expr_suffix_kept(&nursery, old_list, 1u);
    assert(view->expr.elems == old_list->expr.elems + 1u);
    assert(atom_settled_for_arena(&nursery, view));
    assert_view_summary(&nursery, view);

    arena_free(&elsewhere);
    arena_free(&nursery);
    arena_free(&tenured);
    symbol_table_free(&symbols);
    g_symbols = NULL;
    puts("PASS: a nursery shares its older generation's closed structure");
    return 0;
}
