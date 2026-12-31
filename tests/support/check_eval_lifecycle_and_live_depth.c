/* Direct C runtime witness for eval execution lifecycle pool reclamation,
 * unscoped EvalExecutionLease cleanup in eval_release_temporary_spaces,
 * and balanced petta_machine_live_begin/end depth tracking. */
#define _GNU_SOURCE
#include "atom.h"
#include "binding/frame_identity.h"
#include "eval.h"
#include "library.h"
#include "match.h"
#include "open_equation_machine.h"
#include "parser.h"
#include "petta_search_machine.h"
#include "session.h"
#include "space.h"
#include "symbol.h"
#include "term_universe.h"

#include <inttypes.h>
#include <malloc.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static Atom *parse_one(Arena *a, const char *src) {
    size_t pos = 0u;
    return parse_sexpr(a, src, &pos);
}

static size_t heap_in_use(void) {
    struct mallinfo2 mi = mallinfo2();
    return mi.uordblks;
}

int main(void) {
    Arena persistent, eval_arena;
    TermUniverse universe;
    Space space;
    Registry registry;
    SymbolTable symbols;
    VarInternTable var_intern;

    arena_init(&persistent);
    arena_set_runtime_kind(&persistent, CETTA_ARENA_RUNTIME_KIND_PERSISTENT);
    arena_init(&eval_arena);
    arena_set_runtime_kind(&eval_arena, CETTA_ARENA_RUNTIME_KIND_EVAL);
    ArenaMark eval_mark = arena_mark(&eval_arena);
    term_universe_init(&universe);
    space_init_with_universe(&space, &universe);
    registry_init(&registry);
    symbol_table_init(&symbols);
    symbol_table_init_builtins(&symbols, &g_builtin_syms);
    var_intern_init(&var_intern);
    g_symbols = &symbols;
    g_var_intern = &var_intern;

    /* 1. Scoped PeTTa eval_top_with_registry must drain bindings-frame and
     *    open-equation cursor pools upon leaving the outermost scope. */
    CettaLibraryContext *petta_ctx = calloc(1u, sizeof(*petta_ctx));
    cetta_library_context_init_for_language_profile(
        petta_ctx, CETTA_LANGUAGE_PETTA, cetta_profile_petta_extended());
    eval_set_library_context(petta_ctx);

    space_add(&space, parse_one(&persistent,
        "(= (u10 $a $b $c $d $e $f $g $h $i $j) (v10 $a $b $c $d $e $f $g $h $i $j))"));
    space_add(&space, parse_one(&persistent,
        "(= (v10 $a $b $c $d $e $f $g $h $i $j) (let $_ (add-atom &self (u-done $a)) (+ $a $j)))"));
    space_add(&space, parse_one(&persistent,
        "(= (bm-side $n $a $b $c $d $e) "
        "   (if (== $n 0) (let $_ (add-atom &self (done $a)) (+ $a $e)) "
        "       (superpose ((bm-side (- $n 1) $b $c $d $e $a) (+ $a $b)))))"));
    space_add(&space, parse_one(&persistent,
        "(= (bm $n $a $b $c $d $e) "
        "   (if (== $n 0) (+ $a $e) (superpose ((bm (- $n 1) $b $c $d $e $a) (+ $a $b)))))"));
    space_add(&space, parse_one(&persistent, "(row 1 2 3 4 5 6)"));
    space_add(&space, parse_one(&persistent, "(row 7 8 9 10 11 12)"));
    space_add(&space, parse_one(&persistent,
        "(= (inc-item $x) (+ $x 1))"));
    space_add(&space, parse_one(&persistent,
        "(= (m8 $a $b $c $d $e $f $g $h) "
        "   (superpose ((+ $a $h) (+ $b $g) (+ $c $f) (+ $d $e))))"));
    space_add(&space, parse_one(&persistent,
        "(= (sum6 $n $a $b $c $d $e) "
        "   (if (== $n 0) (+ $a $e) (+ 1 (sum6 (- $n 1) $b $c $d $e $a))))"));
    space_add(&space, parse_one(&persistent, "(= (app Nil $ys) $ys)"));
    space_add(&space, parse_one(&persistent,
        "(= (app (Cons $h $t) $ys) (Cons $h (app $t $ys)))"));
    space_add(&space, parse_one(&persistent, "(= (edge 1 2) ok)"));
    space_add(&space, parse_one(&persistent, "(= (edge 2 3) ok)"));
    space_add(&space, parse_one(&persistent, "(= (edge 3 4) ok)"));
    space_add(&space, parse_one(&persistent, "(= (reach $x $y) (edge $x $y))"));
    space_add(&space, parse_one(&persistent,
        "(= (reach $x $z) (let ok (edge $x $y) (reach $y $z)))"));
    space_add(&space, parse_one(&persistent,
        "(= (mk $n) (if (== $n 0) (D 0) (D (mk (- $n 1)))))"));

    Atom *q_u10 = parse_one(&persistent, "(u10 1 2 3 4 5 6 7 8 9 10)");
    Atom *q_bms = parse_one(&persistent, "(collapse (bm-side 4 1 2 3 4 5))");
    Atom *q_bm = parse_one(&persistent, "(collapse (bm 4 1 2 3 4 5))");
    Atom *q_map = parse_one(&persistent, "(map-atom (1 2 3 4 5) $x (inc-item $x))");
    Atom *q_row = parse_one(&persistent,
        "(collapse (match &self (, (row $a $b $c $d $e $f) (row $a $x $y $z $u $v)) (t $a $b $x $v)))");
    Atom *q_sum = parse_one(&persistent, "(sum6 6 1 2 3 4 5)");
    Atom *q_app = parse_one(&persistent,
        "(let (Cons 1 (Cons 2 (Cons 3 Nil))) (app $a $b) (pair $a $b))");
    Atom *q_reach = parse_one(&persistent, "(collapse (let ok (reach $u $v) (p $u $v)))");
    Atom *q_mk = parse_one(&persistent, "(mk 5)");
    for (int i = 0; i < 4; i++) {
        ResultSet rs;
        result_set_init(&rs);
        eval_top_with_registry(&space, &eval_arena, &persistent, &registry, q_u10, &rs);
        result_set_free(&rs);
        result_set_init(&rs);
        eval_top_with_registry(&space, &eval_arena, &persistent, &registry, q_bms, &rs);
        result_set_free(&rs);
        result_set_init(&rs);
        eval_top_with_registry(&space, &eval_arena, &persistent, &registry, q_bm, &rs);
        result_set_free(&rs);
        result_set_init(&rs);
        eval_top_with_registry(&space, &eval_arena, &persistent, &registry, q_map, &rs);
        result_set_free(&rs);
        result_set_init(&rs);
        eval_top_with_registry(&space, &eval_arena, &persistent, &registry, q_row, &rs);
        result_set_free(&rs);
        result_set_init(&rs);
        eval_top_with_registry(&space, &eval_arena, &persistent, &registry, q_sum, &rs);
        result_set_free(&rs);
        result_set_init(&rs);
        eval_top_with_registry(&space, &eval_arena, &persistent, &registry, q_app, &rs);
        result_set_free(&rs);
        result_set_init(&rs);
        eval_top_with_registry(&space, &eval_arena, &persistent, &registry, q_reach, &rs);
        result_set_free(&rs);
        arena_reset(&eval_arena, eval_mark);
    }
    /* Also run a multi-variable HE evaluation in a scoped top-level call to exercise
     * bindings-frame slab pooling. */
    CettaLibraryContext *he_scope_ctx = calloc(1u, sizeof(*he_scope_ctx));
    cetta_library_context_init_for_language_profile(
        he_scope_ctx, CETTA_LANGUAGE_HE, cetta_profile_he_formal());
    eval_set_library_context(he_scope_ctx);
    for (int i = 0; i < 4; i++) {
        ResultSet rs;
        result_set_init(&rs);
        eval_top_with_registry(&space, &eval_arena, &persistent, &registry, q_u10, &rs);
        result_set_free(&rs);
        result_set_init(&rs);
        eval_top_with_registry(&space, &eval_arena, &persistent, &registry, q_bms, &rs);
        result_set_free(&rs);
        result_set_init(&rs);
        eval_top_with_registry(&space, &eval_arena, &persistent, &registry, q_row, &rs);
        result_set_free(&rs);
        result_set_init(&rs);
        eval_top_with_registry(&space, &eval_arena, &persistent, &registry, q_sum, &rs);
        result_set_free(&rs);
        result_set_init(&rs);
        eval_top_with_registry(&space, &eval_arena, &persistent, &registry, q_map, &rs);
        result_set_free(&rs);
        arena_reset(&eval_arena, eval_mark);
    }
    eval_set_library_context(petta_ctx);
    cetta_library_context_free(he_scope_ctx);
    free(he_scope_ctx);
    /* At the end of a request a thread keeps a fixed amount for its next frames,
     * however many bindings were released before.  Under a leaked scope_depth no
     * request would come to that end, and all of these would stay. */
    enum { RELEASED = 2000, KEPT_BYTES = 40 * 1024 };
    {
        CETTA_FRAME_IDENTITY_SCOPE(fscope);
        Atom *pat10 = parse_one(&persistent, "(t $a $b $c $d $e $f $g $h $i $j)");
        Atom *val10 = parse_one(&persistent, "(t 1 2 3 4 5 6 7 8 9 10)");
        Bindings *bs = malloc(RELEASED * sizeof(*bs));
        for (int i = 0; bs && i < RELEASED; i++) {
            CettaFrameIdentity epoch = cetta_frame_identity_scope_fresh(&fscope);
            Atom *fpat = atom_freshen_epoch(&eval_arena, pat10, epoch);
            bindings_init(&bs[i]);
            for (CettaExprIndex k = 1u; k < fpat->expr.len; k++)
                (void)bindings_add_var(&bs[i], fpat->expr.elems[k], val10->expr.elems[k]);
        }
        for (int i = 0; bs && i < RELEASED; i++)
            bindings_free(&bs[i]);
        free(bs);
        arena_reset(&eval_arena, eval_mark);
        ResultSet rs;
        result_set_init(&rs);
        eval_top_with_registry(&space, &eval_arena, &persistent, &registry, q_sum, &rs);
        result_set_free(&rs);
        arena_reset(&eval_arena, eval_mark);
    }
    size_t before_bindings_drain = heap_in_use();
    cetta_bindings_frame_storage_pool_drain();
    size_t after_bindings_drain = heap_in_use();
    cetta_open_equation_cursor_pool_drain();
    size_t after_cursor_drain = heap_in_use();
    eval_release_temporary_spaces();
    size_t after_release = heap_in_use();
    ssize_t bindings_parked = (ssize_t)before_bindings_drain - (ssize_t)after_bindings_drain;
    ssize_t cursor_parked = (ssize_t)after_bindings_drain - (ssize_t)after_cursor_drain;
    ssize_t replay_parked = (ssize_t)after_cursor_drain - (ssize_t)after_release;
    printf("POOL_BINDINGS_PARKED_BYTES=%zd POOL_CURSOR_PARKED_BYTES=%zd PREPARED_REPLAY_PARKED_BYTES=%zd\n",
           bindings_parked, cursor_parked, replay_parked);

    /* 2. PeTTa top-level evaluations must balance petta_machine_live_begin/end
     *    and never saturate live depth at 63. */
    for (int i = 0; i < 66; i++) {
        ResultSet rs;
        result_set_init(&rs);
        eval_top_with_registry(&space, &eval_arena, &persistent, &registry, q_mk, &rs);
        result_set_free(&rs);
        arena_reset(&eval_arena, eval_mark);
    }
    uint64_t epoch_outside_after_66 = petta_machine_live_confirmed_epoch();
    space_add(&space, parse_one(&persistent, "(= (late_added) 1)"));
    {
        ResultSet rs;
        result_set_init(&rs);
        eval_top_with_registry(&space, &eval_arena, &persistent, &registry, q_mk, &rs);
        result_set_free(&rs);
        arena_reset(&eval_arena, eval_mark);
    }
    petta_machine_live_begin();
    uint64_t epoch_inside_68 = petta_machine_live_confirmed_epoch();
    petta_machine_live_end();
    printf("LIVE_OUTSIDE_AFTER_66=%" PRIu64 " LIVE_INSIDE_68=%" PRIu64 " SATURATED=%d\n",
           epoch_outside_after_66, epoch_inside_68,
           (epoch_outside_after_66 != UINT64_MAX || epoch_inside_68 == UINT64_MAX) ? 1 : 0);

    /* 3. Unscoped metta_eval + eval_release_temporary_spaces must destroy the
     *    execution context and free its EvalExecutionLease without leaking. */
    CettaLibraryContext *he_ctx = calloc(1u, sizeof(*he_ctx));
    cetta_library_context_init_for_language_profile(
        he_ctx, CETTA_LANGUAGE_HE, cetta_profile_he_extended());
    (void)cetta_eval_session_record_generic_setting(
        &he_ctx->session, "search-table-mode", CETTA_EVAL_OPTION_VALUE_SYMBOL, "variant", 0);
    eval_set_library_context(he_ctx);

    space_add(&space, parse_one(&persistent, "(= (he-var $x) (pair $x $y))"));
    Atom *q_he = parse_one(&persistent, "(collapse (he-var $z))");
    for (int i = 0; i < 8; i++) {
        ResultSet rs;
        result_set_init(&rs);
        metta_eval(&space, &eval_arena, NULL, q_he, -1, &rs);
        result_set_free(&rs);
        eval_release_temporary_spaces();
        arena_reset(&eval_arena, eval_mark);
    }
    size_t base_heap = heap_in_use();
    const int iters = 500;
    for (int i = 0; i < iters; i++) {
        ResultSet rs;
        result_set_init(&rs);
        metta_eval(&space, &eval_arena, NULL, q_he, -1, &rs);
        result_set_free(&rs);
        eval_release_temporary_spaces();
        arena_reset(&eval_arena, eval_mark);
    }
    size_t end_heap = heap_in_use();
    ssize_t lease_leaked_bytes = (ssize_t)end_heap - (ssize_t)base_heap;
    printf("LEASE_LEAKED_BYTES_500=%zd\n", lease_leaked_bytes);

    eval_set_library_context(NULL);
    cetta_library_context_free(he_ctx);
    free(he_ctx);
    cetta_library_context_free(petta_ctx);
    free(petta_ctx);
    registry_free(&registry);
    space_free(&space);
    term_universe_free(&universe);
    g_var_intern = NULL;
    g_symbols = NULL;
    var_intern_free(&var_intern);
    symbol_table_free(&symbols);
    arena_free(&eval_arena);
    arena_free(&persistent);

    bool ok = (bindings_parked <= KEPT_BYTES) &&
              (cursor_parked <= 0) &&
              (replay_parked <= 0) &&
              (lease_leaked_bytes <= 0) &&
              (epoch_outside_after_66 == UINT64_MAX) &&
              (epoch_inside_68 != UINT64_MAX);
    printf("HARNESS_VERDICT=%s\n", ok ? "PASS" : "FAIL");
    return ok ? 0 : 1;
}
