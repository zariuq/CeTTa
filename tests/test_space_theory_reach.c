#define _POSIX_C_SOURCE 200809L
#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "parser.h"
#include "space.h"
#include "space_theory.h"
#include "symbol.h"

typedef struct {
    Arena persistent;
    Arena scratch;
    TermUniverse universe;
    Space space;
} TestSpace;

static void test_space_init(TestSpace *ts) {
    arena_init(&ts->persistent);
    arena_init(&ts->scratch);
    term_universe_init(&ts->universe);
    term_universe_set_persistent_arena(&ts->universe, &ts->persistent);
    space_init_with_universe(&ts->space, &ts->universe);
}

static void test_space_free(TestSpace *ts) {
    space_free(&ts->space);
    term_universe_free(&ts->universe);
    arena_free(&ts->scratch);
    arena_free(&ts->persistent);
}

static Atom *parse_one(Arena *arena, const char *text) {
    Atom **forms = NULL;
    int n = parse_metta_text(text, arena, &forms);
    assert(n == 1 && forms && forms[0]);
    Atom *result = forms[0];
    free(forms);
    return result;
}

static void add_forms(TestSpace *ts, const char *text) {
    Atom **forms = NULL;
    int n = parse_metta_text(text, &ts->persistent, &forms);
    assert(n >= 1 && forms);
    for (int i = 0; i < n; i++)
        space_add(&ts->space, forms[i]);
    free(forms);
}

static void remove_form(TestSpace *ts, const char *text) {
    Atom *a = parse_one(&ts->scratch, text);
    bool removed = space_remove(&ts->space, a);
    assert(removed);
}

static const unsigned FORMS_PETTA_EXT =
    CETTA_RULE_SYNTAX_ORDINARY | CETTA_RULE_SYNTAX_DIRECTIONAL |
    CETTA_RULE_SYNTAX_NAMED_HEAD | CETTA_RULE_SYNTAX_EQUATIONAL_ALIAS;

static const unsigned FORMS_HE_EXT =
    CETTA_RULE_SYNTAX_ORDINARY | CETTA_RULE_SYNTAX_DIRECTIONAL |
    CETTA_RULE_SYNTAX_EQUATIONAL_ALIAS;

/* 1. Unrelated definitions, direct weights, transitive weights, and cycles. */
static void test_graded_direct_transitive_and_cycles(void) {
    TestSpace ts;
    test_space_init(&ts);
    add_forms(&ts,
        "(=w (heads $x) 1/2 H)\n"
        "(=w (heads $x) 1/2 T)\n"
        "(= (add $k $n) (if (> $k 0) (add (- $k 1) (+ $n 1)) $n))\n"
        "(= (cyc-a $x) (cyc-b $x))\n"
        "(= (cyc-b $x) (cyc-a $x))\n"
        "(= (mid $x) (heads $x))\n"
        "(= (outer $x) (mid $x))\n");

    assert(space_theory_head_has_graded_equation(
        &ts.space, symbol_intern_cstr(g_symbols, "heads")));
    assert(!space_theory_head_has_graded_equation(
        &ts.space, symbol_intern_cstr(g_symbols, "add")));
    assert(!space_theory_head_has_graded_equation(
        &ts.space, symbol_intern_cstr(g_symbols, "outer")));

    Atom *q_add = parse_one(&ts.scratch, "(add 300000 1)");
    Atom *q_cyc = parse_one(&ts.scratch, "(cyc-a 1)");
    Atom *q_heads = parse_one(&ts.scratch, "(heads 1)");
    Atom *q_mid = parse_one(&ts.scratch, "(mid 1)");
    Atom *q_outer = parse_one(&ts.scratch, "(outer 1)");

    assert(space_theory_term_reaches_graded(&ts.space, q_add, FORMS_PETTA_EXT) ==
           SPACE_THEORY_REACH_NO);
    assert(space_theory_term_reaches_graded(&ts.space, q_add, FORMS_HE_EXT) ==
           SPACE_THEORY_REACH_NO);
    assert(space_theory_term_reaches_graded(&ts.space, q_cyc, FORMS_PETTA_EXT) ==
           SPACE_THEORY_REACH_NO);
    assert(space_theory_term_reaches_graded(&ts.space, q_heads, FORMS_PETTA_EXT) ==
           SPACE_THEORY_REACH_YES);
    assert(space_theory_term_reaches_graded(&ts.space, q_mid, FORMS_PETTA_EXT) ==
           SPACE_THEORY_REACH_YES);
    assert(space_theory_term_reaches_graded(&ts.space, q_outer, FORMS_PETTA_EXT) ==
           SPACE_THEORY_REACH_YES);

    /* Cache invalidation: adding an equation that links `add` to `heads`. */
    add_forms(&ts, "(= (add 0 0) (heads 0))\n");
    assert(space_theory_term_reaches_graded(&ts.space, q_add, FORMS_PETTA_EXT) ==
           SPACE_THEORY_REACH_YES);

    test_space_free(&ts);
    puts("PASS: graded direct, transitive, cycle, and mutation invalidation");
}

/* 2. Names in data (arguments, quoted syntax, nested containers, helper refs). */
static void test_names_in_data(void) {
    TestSpace ts;
    test_space_init(&ts);
    add_forms(&ts,
        "(=w (heads $x) 1/2 H)\n"
        "(= (ok $x) (+ $x 1))\n"
        "(= (mid $x) (heads $x))\n"
        "(= (apply-it $f $x) ($f $x))\n"
        "(= (wrap (box $f)) ($f 1))\n"
        "(= (quoted-call) (apply-it (quote heads) 1))\n");

    Atom *q_ok = parse_one(&ts.scratch, "(apply-it ok 1)");
    Atom *q_direct = parse_one(&ts.scratch, "(apply-it heads 1)");
    Atom *q_via_mid = parse_one(&ts.scratch, "(apply-it mid 1)");
    Atom *q_nested = parse_one(&ts.scratch, "(wrap (box heads))");
    Atom *q_nested_mid = parse_one(&ts.scratch, "(wrap (box mid))");
    Atom *q_quoted = parse_one(&ts.scratch, "(quoted-call)");

    assert(space_theory_term_reaches_graded(&ts.space, q_ok, FORMS_PETTA_EXT) ==
           SPACE_THEORY_REACH_NO);
    assert(space_theory_term_reaches_graded(&ts.space, q_direct, FORMS_PETTA_EXT) ==
           SPACE_THEORY_REACH_YES);
    assert(space_theory_term_reaches_graded(&ts.space, q_via_mid, FORMS_PETTA_EXT) ==
           SPACE_THEORY_REACH_YES);
    assert(space_theory_term_reaches_graded(&ts.space, q_nested, FORMS_PETTA_EXT) ==
           SPACE_THEORY_REACH_YES);
    assert(space_theory_term_reaches_graded(&ts.space, q_nested_mid, FORMS_PETTA_EXT) ==
           SPACE_THEORY_REACH_YES);
    assert(space_theory_term_reaches_graded(&ts.space, q_quoted, FORMS_PETTA_EXT) ==
           SPACE_THEORY_REACH_YES);

    test_space_free(&ts);
    puts("PASS: names in data (operands, nested containers, quote, helper refs)");
}

/* 3. Open-head ordinary and open-head graded equations must yield UNKNOWN. */
static void test_open_heads(void) {
    /* Case A: open-head ordinary equation */
    {
        TestSpace ts;
        test_space_init(&ts);
        add_forms(&ts,
            "(=w (heads $x) 1/2 H)\n"
            "(= (ok $x) (+ $x 1))\n");
        Atom *q_ok = parse_one(&ts.scratch, "(ok 1)");
        assert(space_theory_term_reaches_graded(&ts.space, q_ok, FORMS_HE_EXT) ==
               SPACE_THEORY_REACH_NO);

        add_forms(&ts, "(= ($f $x) (heads $x))\n");
        assert(space_theory_term_reaches_graded(&ts.space, q_ok, FORMS_HE_EXT) ==
               SPACE_THEORY_REACH_UNKNOWN);
        assert(space_theory_term_reaches_graded(&ts.space, q_ok, FORMS_PETTA_EXT) ==
               SPACE_THEORY_REACH_UNKNOWN);
        test_space_free(&ts);
    }

    /* Case B: open-head graded equation */
    {
        TestSpace ts;
        test_space_init(&ts);
        add_forms(&ts,
            "(=w ($f $x) 1/2 H)\n"
            "(= (ok $x) (+ $x 1))\n");
        Atom *q_ok = parse_one(&ts.scratch, "(ok 1)");
        assert(space_theory_head_has_graded_equation(
            &ts.space, symbol_intern_cstr(g_symbols, "ok")));
        assert(space_theory_term_reaches_graded(&ts.space, q_ok, FORMS_PETTA_EXT) ==
               SPACE_THEORY_REACH_UNKNOWN);
        test_space_free(&ts);
    }
    puts("PASS: open ordinary and open graded heads return UNKNOWN");
}

/* 4. Computed head without match vs with match (data present/absent, open pattern,
 *    get-atoms, name-minting, and cache invalidation on data edits). */
static void test_computed_head_with_and_without_match(void) {
    TestSpace ts;
    test_space_init(&ts);
    add_forms(&ts,
        "(=w (heads $x) 1/2 H)\n"
        "(= (ok $x) (+ $x 1))\n"
        "(= (mid $x) (heads $x))\n"
        "(= (num) (superpose (1 2 3 4 5)))\n"
        "(= (pyth) (let* (($a (num)) ($b (num)) ($c (num)))"
        "            (if (== (+ (* $a $a) (* $b $b)) (* $c $c))"
        "                ($a $b $c) (empty))))\n"
        "(fn ok)\n"
        "(= (dispatch) (match &self (fn $f) ($f 1)))\n"
        "(= (raw-match) (match &self $x (eval $x)))\n"
        "(= (rule-match) (match &self (=w $lhs $w $rhs) (eval $lhs)))\n"
        "(= (all-atoms) (let $x (get-atoms &self) (eval $x)))\n"
        "(= (parsed-call $s) (eval (parse $s)))\n"
        "(= (walk $k) (if (== $k 0) 0"
        "              (let $y (match &self (road $k $z) $z) (walk (- $y 1)))))\n"
        "(road 1 1)\n"
        "(road 2 2)\n"
        "(= (graded-match) (match &self (road 1 $z) $z (where 1/2)))\n");

    Atom *q_pyth = parse_one(&ts.scratch, "(pyth)");
    Atom *q_dispatch = parse_one(&ts.scratch, "(dispatch)");
    Atom *q_raw = parse_one(&ts.scratch, "(raw-match)");
    Atom *q_rule = parse_one(&ts.scratch, "(rule-match)");
    Atom *q_all = parse_one(&ts.scratch, "(all-atoms)");
    Atom *q_parsed = parse_one(&ts.scratch, "(parsed-call \"(heads 1)\")");
    Atom *q_walk = parse_one(&ts.scratch, "(walk 2)");
    Atom *q_gmatch = parse_one(&ts.scratch, "(graded-match)");

    /* Computed head WITHOUT match (`($a $b $c)` in `pyth`): clean -> NO. */
    assert(space_theory_term_reaches_graded(&ts.space, q_pyth, FORMS_PETTA_EXT) ==
           SPACE_THEORY_REACH_NO);
    assert(space_theory_term_reaches_graded(&ts.space, q_pyth, FORMS_HE_EXT) ==
           SPACE_THEORY_REACH_NO);

    /* Concrete match with only unrelated data `(fn ok)` and `(road k k)`: NO. */
    assert(space_theory_term_reaches_graded(&ts.space, q_dispatch, FORMS_PETTA_EXT) ==
           SPACE_THEORY_REACH_NO);
    assert(space_theory_term_reaches_graded(&ts.space, q_walk, FORMS_PETTA_EXT) ==
           SPACE_THEORY_REACH_NO);

    /* Raw self reads and name-minting with computed heads: UNKNOWN. */
    assert(space_theory_term_reaches_graded(&ts.space, q_raw, FORMS_PETTA_EXT) ==
           SPACE_THEORY_REACH_UNKNOWN);
    assert(space_theory_term_reaches_graded(&ts.space, q_rule, FORMS_PETTA_EXT) ==
           SPACE_THEORY_REACH_UNKNOWN);
    assert(space_theory_term_reaches_graded(&ts.space, q_all, FORMS_PETTA_EXT) ==
           SPACE_THEORY_REACH_UNKNOWN);
    assert(space_theory_term_reaches_graded(&ts.space, q_parsed, FORMS_PETTA_EXT) ==
           SPACE_THEORY_REACH_UNKNOWN);

    /* Graded match `(where 1/2)` inside callee: YES. */
    assert(space_theory_term_reaches_graded(&ts.space, q_gmatch, FORMS_PETTA_EXT) ==
           SPACE_THEORY_REACH_YES);

    /* Adding `(fn heads)` invalidates incremental data cache -> UNKNOWN. */
    add_forms(&ts, "(fn heads)\n");
    assert(space_theory_term_reaches_graded(&ts.space, q_dispatch, FORMS_PETTA_EXT) ==
           SPACE_THEORY_REACH_UNKNOWN);

    /* Removing `(fn heads)` restores NO; adding `(fn mid)` where mid->heads
     * must ALSO be caught as UNKNOWN! */
    remove_form(&ts, "(fn heads)");
    assert(space_theory_term_reaches_graded(&ts.space, q_dispatch, FORMS_PETTA_EXT) ==
           SPACE_THEORY_REACH_NO);
    add_forms(&ts, "(fn mid)\n");
    assert(space_theory_term_reaches_graded(&ts.space, q_dispatch, FORMS_PETTA_EXT) ==
           SPACE_THEORY_REACH_UNKNOWN);
    remove_form(&ts, "(fn mid)");
    assert(space_theory_term_reaches_graded(&ts.space, q_dispatch, FORMS_PETTA_EXT) ==
           SPACE_THEORY_REACH_NO);

    /* Without a computed head (`walk` only matches `(road $k $z)`):
     * - PeTTa (`NAMED_HEAD`) does not evaluate matched data, so even data
     *   mentioning `heads` stays NO without scanning the data bag.
     * - HE evaluates matched templates, so `(road 9 (heads 1))` becomes UNKNOWN. */
    add_forms(&ts, "(road 9 (heads 1))\n");
    assert(space_theory_term_reaches_graded(&ts.space, q_walk, FORMS_PETTA_EXT) ==
           SPACE_THEORY_REACH_NO);
    assert(space_theory_term_reaches_graded(&ts.space, q_walk, FORMS_HE_EXT) ==
           SPACE_THEORY_REACH_UNKNOWN);
    remove_form(&ts, "(road 9 (heads 1))");
    assert(space_theory_term_reaches_graded(&ts.space, q_walk, FORMS_HE_EXT) ==
           SPACE_THEORY_REACH_NO);

    /* Quoted code re-opened by `eval` (direct, via helper, via quoted parse,
     * and open terms with computed head). */
    add_forms(&ts,
        "(pick heads)\n"
        "(= (run-box $x) (eval $x))\n"
        "(= (read-box) (quote (match &self (pick $k) ($k 2))))\n"
        "(= (indirect) (eval (read-box)))\n"
        "(= (lookup-box) (eval (quote (match &self (pick $k) ($k 2)))))\n"
        "(= (through $f) ($f 1))\n");
    Atom *q_lookup_box = parse_one(&ts.scratch, "(lookup-box)");
    Atom *q_indirect = parse_one(&ts.scratch, "(indirect)");
    Atom *q_eval_qmatch = parse_one(&ts.scratch, "(eval (quote (match &self (pick $k) ($k 2))))");
    Atom *q_run_qmatch = parse_one(&ts.scratch, "(run-box (quote (match &self (pick $k) ($k 2))))");
    Atom *q_eval_qparse = parse_one(&ts.scratch, "(eval (quote (eval (parse \"(heads 2)\"))))");
    Atom *q_open_call = parse_one(&ts.scratch, "($f 1)");
    Atom *q_open_through = parse_one(&ts.scratch, "(through $f)");
    Atom *q_closed_through = parse_one(&ts.scratch, "(through ok)");
    assert(space_theory_term_reaches_graded(&ts.space, q_lookup_box, FORMS_PETTA_EXT) ==
           SPACE_THEORY_REACH_UNKNOWN);
    assert(space_theory_term_reaches_graded(&ts.space, q_indirect, FORMS_PETTA_EXT) ==
           SPACE_THEORY_REACH_UNKNOWN);
    assert(space_theory_term_reaches_graded(&ts.space, q_eval_qmatch, FORMS_PETTA_EXT) ==
           SPACE_THEORY_REACH_UNKNOWN);
    assert(space_theory_term_reaches_graded(&ts.space, q_run_qmatch, FORMS_PETTA_EXT) ==
           SPACE_THEORY_REACH_UNKNOWN);
    assert(space_theory_term_reaches_graded(&ts.space, q_eval_qparse, FORMS_PETTA_EXT) ==
           SPACE_THEORY_REACH_UNKNOWN);
    assert(space_theory_term_reaches_graded(&ts.space, q_open_call, FORMS_PETTA_EXT) ==
           SPACE_THEORY_REACH_UNKNOWN);
    assert(space_theory_term_reaches_graded(&ts.space, q_open_through, FORMS_PETTA_EXT) ==
           SPACE_THEORY_REACH_UNKNOWN);
    assert(space_theory_term_reaches_graded(&ts.space, q_closed_through, FORMS_PETTA_EXT) ==
           SPACE_THEORY_REACH_NO);

    test_space_free(&ts);
    puts("PASS: computed head with and without match + incremental data invalidation");
}

/* 5. Equational aliases (=e): unused, LHS carrier, data carrier, nonlinear LHS,
 *    0-arity vs >0-arity computed heads, non-symbol grounded literals, =e+=w. */
static void test_equational_reachability(void) {
    TestSpace ts;
    test_space_init(&ts);
    add_forms(&ts,
        "(=e (aa) (bb))\n"
        "(=e Cold Warm)\n"
        "(= (measure Warm) ok)\n"
        "(= (report $x) (measure $x))\n"
        "(= (ok $x) (+ $x 1))\n"
        "(= (same $x $x) yes)\n"
        "(= (apply $f $x) ($f $x))\n"
        "(= (num) (superpose (1 2 3 4 5)))\n"
        "(= (pyth) (let* (($a (num)) ($b (num)) ($c (num)))"
        "            (if (== (+ (* $a $a) (* $b $b)) (* $c $c))"
        "                ($a $b $c) (empty))))\n"
        "(= (walk $k) (if (== $k 0) 0"
        "              (let $y (match &self (road $k $z) $z) (walk (- $y 1)))))\n");

    char row[64];
    for (int i = 1; i <= 200; i++) {
        snprintf(row, sizeof(row), "(road %d %d)", i, i);
        add_forms(&ts, row);
    }

    SymbolId sym_walk = symbol_intern_cstr(g_symbols, "walk");
    SymbolId sym_pyth = symbol_intern_cstr(g_symbols, "pyth");
    SymbolId sym_ok = symbol_intern_cstr(g_symbols, "ok");
    SymbolId sym_measure = symbol_intern_cstr(g_symbols, "measure");
    SymbolId sym_report = symbol_intern_cstr(g_symbols, "report");
    SymbolId sym_same = symbol_intern_cstr(g_symbols, "same");
    SymbolId sym_apply = symbol_intern_cstr(g_symbols, "apply");

    /* Unused =e does not affect walk, pyth (arity 0), or ok. */
    assert(space_theory_head_reaches_equational(&ts.space, sym_walk, FORMS_PETTA_EXT) ==
           SPACE_THEORY_REACH_NO);
    assert(space_theory_head_reaches_equational(&ts.space, sym_pyth, FORMS_PETTA_EXT) ==
           SPACE_THEORY_REACH_NO);
    assert(space_theory_head_reaches_equational(&ts.space, sym_ok, FORMS_PETTA_EXT) ==
           SPACE_THEORY_REACH_NO);

    /* LHS mentioning Warm makes measure and its caller report reachable. */
    assert(space_theory_head_reaches_equational(&ts.space, sym_measure, FORMS_PETTA_EXT) ==
           SPACE_THEORY_REACH_YES);
    assert(space_theory_head_reaches_equational(&ts.space, sym_report, FORMS_PETTA_EXT) ==
           SPACE_THEORY_REACH_YES);

    /* Nonlinear LHS `(= (same $x $x) yes)`: head-only is UNKNOWN, clean closed
     * call `(same 1 2)` is NO, open call `(same $x $y)` is UNKNOWN, carrier
     * call `(same (aa) (bb))` is YES. */
    assert(space_theory_head_reaches_equational(&ts.space, sym_same, FORMS_PETTA_EXT) ==
           SPACE_THEORY_REACH_UNKNOWN);
    Atom *q_same_clean = parse_one(&ts.scratch, "(same 1 2)");
    Atom *q_same_open = parse_one(&ts.scratch, "(same $x $y)");
    Atom *q_same_hit = parse_one(&ts.scratch, "(same (aa) (bb))");
    Atom *q_ok_open = parse_one(&ts.scratch, "(ok $x)");
    assert(space_theory_term_reaches_equational(&ts.space, q_same_clean, FORMS_PETTA_EXT) ==
           SPACE_THEORY_REACH_NO);
    assert(space_theory_term_reaches_equational(&ts.space, q_same_open, FORMS_PETTA_EXT) ==
           SPACE_THEORY_REACH_UNKNOWN);
    assert(space_theory_term_reaches_equational(&ts.space, q_same_hit, FORMS_PETTA_EXT) ==
           SPACE_THEORY_REACH_YES);
    assert(space_theory_term_reaches_equational(&ts.space, q_ok_open, FORMS_PETTA_EXT) ==
           SPACE_THEORY_REACH_NO);

    /* Computed head with arity > 0: head-only is UNKNOWN, clean call is NO,
     * carrier call is YES. */
    assert(space_theory_head_reaches_equational(&ts.space, sym_apply, FORMS_PETTA_EXT) ==
           SPACE_THEORY_REACH_UNKNOWN);
    Atom *q_apply_clean = parse_one(&ts.scratch, "(apply ok 1)");
    Atom *q_apply_hit = parse_one(&ts.scratch, "(apply aa 1)");
    assert(space_theory_term_reaches_equational(&ts.space, q_apply_clean, FORMS_PETTA_EXT) ==
           SPACE_THEORY_REACH_NO);
    assert(space_theory_term_reaches_equational(&ts.space, q_apply_hit, FORMS_PETTA_EXT) ==
           SPACE_THEORY_REACH_YES);

    /* Adding a data atom mentioning the =e carrier invalidates walk -> UNKNOWN. */
    add_forms(&ts, "(road 999 (aa))\n");
    assert(space_theory_head_reaches_equational(&ts.space, sym_walk, FORMS_PETTA_EXT) ==
           SPACE_THEORY_REACH_UNKNOWN);
    remove_form(&ts, "(road 999 (aa))");
    assert(space_theory_head_reaches_equational(&ts.space, sym_walk, FORMS_PETTA_EXT) ==
           SPACE_THEORY_REACH_NO);

    /* Non-symbol grounded literal carrier `(=e 1 99)` affects `(= (lit 99) hit)`
     * and `(ok 1)` (mentions 1); any arithmetic function (`pure2` using `+`)
     * can synthesize `1` or `99` and conservatively returns UNKNOWN, while a
     * pure symbolic wrapper (`wrap-sym`) with no primitives returns NO. */
    add_forms(&ts,
        "(=e 1 99)\n"
        "(= (lit 99) hit)\n"
        "(= (pure2 $x) (+ $x 2))\n"
        "(= (wrap-sym $x) (tag $x))\n");
    SymbolId sym_lit = symbol_intern_cstr(g_symbols, "lit");
    SymbolId sym_pure2 = symbol_intern_cstr(g_symbols, "pure2");
    SymbolId sym_wrap_sym = symbol_intern_cstr(g_symbols, "wrap-sym");
    assert(space_theory_head_reaches_equational(&ts.space, sym_lit, FORMS_PETTA_EXT) ==
           SPACE_THEORY_REACH_YES);
    assert(space_theory_head_reaches_equational(&ts.space, sym_ok, FORMS_PETTA_EXT) ==
           SPACE_THEORY_REACH_YES);
    assert(space_theory_head_reaches_equational(&ts.space, sym_pure2, FORMS_PETTA_EXT) ==
           SPACE_THEORY_REACH_UNKNOWN);
    assert(space_theory_head_reaches_equational(&ts.space, sym_wrap_sym, FORMS_PETTA_EXT) ==
           SPACE_THEORY_REACH_NO);

    test_space_free(&ts);

    /* =e + =w interaction: an aliased call head must not skip graded path. */
    {
        TestSpace ts2;
        test_space_init(&ts2);
        add_forms(&ts2,
            "(=e alias-fn real-fn)\n"
            "(= (real-fn $x) (heads $x))\n"
            "(=w (heads $x) 1/2 H)\n"
            "(= (other $x) (+ $x 1))\n");
        Atom *q_alias = parse_one(&ts2.scratch, "(alias-fn 1)");
        Atom *q_other = parse_one(&ts2.scratch, "(other 1)");
        assert(space_theory_term_reaches_graded(&ts2.space, q_alias, FORMS_PETTA_EXT) !=
               SPACE_THEORY_REACH_NO);
        assert(space_theory_term_reaches_graded(&ts2.space, q_other, FORMS_PETTA_EXT) ==
               SPACE_THEORY_REACH_NO);
        test_space_free(&ts2);
    }
    puts("PASS: equational reachability, nonlinear LHS, grounded literals, and =e+=w");
}

/* 6. General SpaceTheoryReachTarget explicit symbol-set API. */
static void test_custom_target_api(void) {
    TestSpace ts;
    test_space_init(&ts);
    add_forms(&ts,
        "(= (f $x) (g $x))\n"
        "(= (g $x) (secret $x))\n"
        "(= (safe $x) (+ $x 1))\n");
    SymbolId target_syms[1] = {symbol_intern_cstr(g_symbols, "secret")};
    SpaceTheoryReachTarget target = {
        .symbols = target_syms,
        .symbol_count = 1u,
        .admitted_rule_forms = FORMS_PETTA_EXT,
    };

    Atom *q_f = parse_one(&ts.scratch, "(f 1)");
    Atom *q_safe = parse_one(&ts.scratch, "(safe 1)");
    assert(space_theory_term_reaches(&ts.space, q_f, &target) ==
           SPACE_THEORY_REACH_YES);
    assert(space_theory_term_reaches(&ts.space, q_safe, &target) ==
           SPACE_THEORY_REACH_NO);
    assert(space_theory_head_reaches(
               &ts.space, symbol_intern_cstr(g_symbols, "f"), &target) ==
           SPACE_THEORY_REACH_YES);
    assert(space_theory_head_reaches(
               &ts.space, symbol_intern_cstr(g_symbols, "safe"), &target) ==
           SPACE_THEORY_REACH_NO);

    test_space_free(&ts);
    puts("PASS: custom SpaceTheoryReachTarget symbol-set API");
}

/* 7. Live dependency-module mutation invalidates graded/head/data caches. */
static void test_dependency_module_invalidation(void) {
    TestSpace dep;
    TestSpace importer;
    test_space_init(&dep);
    test_space_init(&importer);

    add_forms(&dep,
        "(=w (dep-coin $x) H 1/2)\n"
        "(fn ok)\n"
        "(= (ok $x) (+ $x 1))\n");
    add_forms(&importer,
        "(= (use-fn) (match &self (fn $f) ($f 1)))\n"
        "(= (plain $x) (+ $x 1))\n");
    assert(space_add_dependency(&importer.space, &dep.space));

    Atom *q_use = parse_one(&importer.scratch, "(use-fn)");
    Atom *q_plain = parse_one(&importer.scratch, "(plain 1)");

    assert(space_theory_term_reaches_graded(
               &importer.space, q_plain, FORMS_PETTA_EXT) ==
           SPACE_THEORY_REACH_NO);
    assert(space_theory_term_reaches_graded(
               &importer.space, q_use, FORMS_PETTA_EXT) ==
           SPACE_THEORY_REACH_NO);

    /* Mutate dependency's data only: `(fn dep-coin)` invalidates importer's
     * cached data scan even though importer's own revision did not move. */
    add_forms(&dep, "(fn dep-coin)\n");
    assert(space_theory_term_reaches_graded(
               &importer.space, q_use, FORMS_PETTA_EXT) ==
           SPACE_THEORY_REACH_UNKNOWN);

    /* Mutate dependency's equations: adding `=w` for `plain` invalidates
     * importer's graded-head and head-summary caches. */
    add_forms(&dep, "(=w (plain $x) $x 1/2)\n");
    assert(space_theory_head_has_graded_equation(
        &importer.space, symbol_intern_cstr(g_symbols, "plain")));
    assert(space_theory_term_reaches_graded(
               &importer.space, q_plain, FORMS_PETTA_EXT) ==
           SPACE_THEORY_REACH_YES);

    /* Unrelated `@doc` data atoms in an imported dependency containing `parse`,
     * `match`, and >300 distinct symbols must not disqualify a concrete
     * `(match &self (road $k $z) $z)` under unused `(=e (aa) (bb))`. */
    add_forms(&dep, "(@doc parse (match &self $x $x))\n");
    char doc_row[96];
    for (int i = 0; i < 320; i++) {
        snprintf(doc_row, sizeof(doc_row), "(@doc sym-%d \"desc\")", i);
        add_forms(&dep, doc_row);
    }
    add_forms(&importer,
        "(=e (aa) (bb))\n"
        "(road 1 1)\n"
        "(= (walk $k) (if (== $k 0) 0"
        "              (let $y (match &self (road $k $z) $z) (walk (- $y 1)))))\n");
    Atom *q_walk = parse_one(&importer.scratch, "(walk 1)");
    assert(space_theory_term_reaches_equational(
               &importer.space, q_walk, FORMS_HE_EXT) ==
           SPACE_THEORY_REACH_NO);

    test_space_free(&importer);
    test_space_free(&dep);
    puts("PASS: live dependency-module mutation invalidates caches");
}

/* 8. Chained / nested data lookups and data producers returning names to
 *    callers with computed heads (`go`, `fetch-go`, `direct-fetch-go`, and
 *    stored `unify` in data). */
static void test_nested_data_lookup(void) {
    TestSpace ts;
    test_space_init(&ts);
    add_forms(&ts,
        "(pick hop)\n"
        "(pick-fetch fetch)\n"
        "(next-hop heads)\n"
        "(= (hop $x) (match &self (next-hop $f) ($f $x)))\n"
        "(= (go $x) (match &self (pick $k) ($k $x)))\n"
        "(= (fetch) (match &self (next-hop $f) $f))\n"
        "(= (fetch-go $x) (match &self (pick-fetch $p) (($p) $x)))\n"
        "(= (direct-fetch-go $x) ((fetch) $x))\n"
        "(= (clean $x) (+ $x 1))\n"
        "(box-unify (unify &self (next-hop $f) ($f 1) ()))\n"
        "(= (run-box) (match &self (box-unify $e) (eval $e)))\n"
        "(=w (heads $x) H 2)\n");

    Atom *q_go = parse_one(&ts.scratch, "(go 1)");
    Atom *q_hop = parse_one(&ts.scratch, "(hop 1)");
    Atom *q_fetch_go = parse_one(&ts.scratch, "(fetch-go 1)");
    Atom *q_direct_fetch_go = parse_one(&ts.scratch, "(direct-fetch-go 1)");
    Atom *q_run_box = parse_one(&ts.scratch, "(run-box)");
    Atom *q_clean = parse_one(&ts.scratch, "(clean 1)");

    for (int i = 0; i < 2; i++) {
        unsigned forms = i == 0 ? FORMS_PETTA_EXT : FORMS_HE_EXT;
        assert(space_theory_term_reaches_graded(&ts.space, q_hop, forms) ==
               SPACE_THEORY_REACH_UNKNOWN);
        assert(space_theory_term_reaches_graded(&ts.space, q_go, forms) ==
               SPACE_THEORY_REACH_UNKNOWN);
        assert(space_theory_term_reaches_graded(&ts.space, q_fetch_go, forms) ==
               SPACE_THEORY_REACH_UNKNOWN);
        assert(space_theory_term_reaches_graded(&ts.space, q_direct_fetch_go, forms) ==
               SPACE_THEORY_REACH_UNKNOWN);
        assert(space_theory_term_reaches_graded(&ts.space, q_run_box, forms) ==
               SPACE_THEORY_REACH_UNKNOWN);
        assert(space_theory_term_reaches_graded(&ts.space, q_clean, forms) ==
               SPACE_THEORY_REACH_NO);
    }

    /* Nonlinear LHS helper stored in data and invoked through a match head
     * must return UNKNOWN for head-level equational admission. */
    add_forms(&ts,
        "(=e (aa) (bb))\n"
        "(nl-pick same)\n"
        "(= (same $x $x) yes)\n"
        "(= (nl-go $a $b) (match &self (nl-pick $f) ($f $a $b)))\n");
    SymbolId sym_nl_go = symbol_intern_cstr(g_symbols, "nl-go");
    assert(space_theory_head_reaches_equational(
               &ts.space, sym_nl_go, FORMS_PETTA_EXT) ==
           SPACE_THEORY_REACH_UNKNOWN);

    test_space_free(&ts);
    puts("PASS: nested data lookups, data producers, unify-in-data, and nonlinear data helpers");
}

/* 9. Exact filter identity in data-scan cache: 12 consecutive pairs of distinct
 *    pick relations alternating safe/weighted must never collide, in forward,
 *    reverse, or swapped-pair order. */
static void test_filtered_pairs_exact_cache(void) {
    TestSpace ts;
    test_space_init(&ts);
    add_forms(&ts,
        "(= (safe $x) V)\n"
        "(=w (heads $x) H 2)\n");

    char buf[512];
    for (int i = 0; i < 12; i++) {
        const char *target = (i % 2 == 0) ? "safe" : "heads";
        snprintf(buf, sizeof(buf),
            "(fp-a-%d safe)\n"
            "(fp-b-%d %s)\n"
            "(= (fp-call-%d $x) (let $_ (match &self (fp-a-%d $f) ($f $x))"
            "                   (match &self (fp-b-%d $g) ($g $x))))\n"
            "(= (fp-rev-%d $x)  (let $_ (match &self (fp-b-%d $g) ($g $x))"
            "                   (match &self (fp-a-%d $f) ($f $x))))\n",
            i, i, target, i, i, i, i, i, i);
        add_forms(&ts, buf);
    }

    for (int pass = 0; pass < 2; pass++) {
        unsigned forms = pass == 0 ? FORMS_PETTA_EXT : FORMS_HE_EXT;
        /* Forward order 0..11 */
        for (int i = 0; i < 12; i++) {
            snprintf(buf, sizeof(buf), "(fp-call-%d 1)", i);
            Atom *q = parse_one(&ts.scratch, buf);
            SpaceTheoryReachResult want = (i % 2 == 0)
                ? SPACE_THEORY_REACH_NO : SPACE_THEORY_REACH_UNKNOWN;
            assert(space_theory_term_reaches_graded(&ts.space, q, forms) == want);
        }
        /* Reverse order 11..0 */
        for (int i = 11; i >= 0; i--) {
            snprintf(buf, sizeof(buf), "(fp-call-%d 1)", i);
            Atom *q = parse_one(&ts.scratch, buf);
            SpaceTheoryReachResult want = (i % 2 == 0)
                ? SPACE_THEORY_REACH_NO : SPACE_THEORY_REACH_UNKNOWN;
            assert(space_theory_term_reaches_graded(&ts.space, q, forms) == want);
        }
        /* Swapped pair order (fp-b before fp-a) hits exact canonical sorted key */
        for (int i = 0; i < 12; i++) {
            snprintf(buf, sizeof(buf), "(fp-rev-%d 1)", i);
            Atom *q = parse_one(&ts.scratch, buf);
            SpaceTheoryReachResult want = (i % 2 == 0)
                ? SPACE_THEORY_REACH_NO : SPACE_THEORY_REACH_UNKNOWN;
            assert(space_theory_term_reaches_graded(&ts.space, q, forms) == want);
        }
    }

    test_space_free(&ts);
    puts("PASS: 12 consecutive filtered-pair relations (forward, reverse, swapped) exact cache");
}

/* 10. Positive allowlist (NamesFromTypes: get-type, get-type-space, helper,
 *     get-metatype, weighted True via ==) and non-symbol equational value
 *     synthesis (MadeValuesHE: arithmetic + nonlinear LHS under (=e 42 100)). */
static void test_names_from_types_and_made_values(void) {
    /* 10a. Reflection / type-query name sources */
    {
        TestSpace ts;
        test_space_init(&ts);
        add_forms(&ts,
            "(: box heads)\n"
            "(=w (heads $x) H 2)\n"
            "(= (apply-type $x) (let $f (get-type box) ($f $x)))\n"
            "(= (apply-type-space $x) (let $f (get-type-space &self box) ($f $x)))\n"
            "(= (ty-of $x) (get-type $x))\n"
            "(= (via-helper $x) ((ty-of box) $x))\n"
            "(= (clean $x) (if (== $x 0) 0 (clean (- $x 1))))\n");

        Atom *q_ty = parse_one(&ts.scratch, "(apply-type 1)");
        Atom *q_tysp = parse_one(&ts.scratch, "(apply-type-space 1)");
        Atom *q_help = parse_one(&ts.scratch, "(via-helper 1)");
        Atom *q_clean = parse_one(&ts.scratch, "(clean 5)");

        for (int pass = 0; pass < 2; pass++) {
            unsigned forms = pass == 0 ? FORMS_PETTA_EXT : FORMS_HE_EXT;
            assert(space_theory_term_reaches_graded(&ts.space, q_ty, forms) ==
                   SPACE_THEORY_REACH_UNKNOWN);
            assert(space_theory_term_reaches_graded(&ts.space, q_tysp, forms) ==
                   SPACE_THEORY_REACH_UNKNOWN);
            assert(space_theory_term_reaches_graded(&ts.space, q_help, forms) ==
                   SPACE_THEORY_REACH_UNKNOWN);
            assert(space_theory_term_reaches_graded(&ts.space, q_clean, forms) ==
                   SPACE_THEORY_REACH_NO);
        }
        test_space_free(&ts);
    }

    /* 10b. get-metatype producing Symbol with (=w (Symbol $x) ...) and
     *      bool-returning == with (=w (True $x) ...). */
    {
        TestSpace ts;
        test_space_init(&ts);
        add_forms(&ts,
            "(=w (Symbol $x) METATYPED 3)\n"
            "(= (apply-meta $x) (let $f (get-metatype box) ($f $x)))\n");
        Atom *q_meta = parse_one(&ts.scratch, "(apply-meta 1)");
        assert(space_theory_term_reaches_graded(&ts.space, q_meta, FORMS_PETTA_EXT) ==
               SPACE_THEORY_REACH_UNKNOWN);
        assert(space_theory_term_reaches_graded(&ts.space, q_meta, FORMS_HE_EXT) ==
               SPACE_THEORY_REACH_UNKNOWN);
        test_space_free(&ts);
    }
    {
        TestSpace ts;
        test_space_init(&ts);
        add_forms(&ts,
            "(=w (true $x) BOOLHIT 5)\n"
            "(= (apply-bool $x) (let $f (== 1 1) ($f $x)))\n");
        Atom *q_bool = parse_one(&ts.scratch, "(apply-bool 1)");
        assert(space_theory_term_reaches_graded(&ts.space, q_bool, FORMS_PETTA_EXT) ==
               SPACE_THEORY_REACH_YES);
        assert(space_theory_term_reaches_graded(&ts.space, q_bool, FORMS_HE_EXT) ==
               SPACE_THEORY_REACH_YES);
        test_space_free(&ts);
    }
    {
        TestSpace ts;
        test_space_init(&ts);
        add_forms(&ts,
            "(=w (True $x) BOOLHIT 5)\n"
            "(= (apply-bool $x) (let $f (== 1 1) ($f $x)))\n");
        Atom *q_bool = parse_one(&ts.scratch, "(apply-bool 1)");
        assert(space_theory_term_reaches_graded(&ts.space, q_bool, FORMS_PETTA_EXT) !=
               SPACE_THEORY_REACH_NO);
        assert(space_theory_term_reaches_graded(&ts.space, q_bool, FORMS_HE_EXT) !=
               SPACE_THEORY_REACH_NO);
        test_space_free(&ts);
    }

    /* 10c. MadeValuesHE: arithmetic synthesizing non-symbol =e carrier values
     *      for a nonlinear LHS, tested in both cold/warm query orders. */
    for (int rev = 0; rev < 2; rev++) {
        TestSpace ts;
        test_space_init(&ts);
        add_forms(&ts,
            "(=e 42 100)\n"
            "(= (same $x $x) yes)\n"
            "(= (wrap $x) (tag $x))\n");
        Atom *q_sum = parse_one(&ts.scratch, "(same (+ 40 2) (+ 97 3))");
        Atom *q_lit = parse_one(&ts.scratch, "(same 42 100)");
        Atom *q_wrap = parse_one(&ts.scratch, "(wrap foo)");

        for (int pass = 0; pass < 2; pass++) {
            unsigned forms = pass == 0 ? FORMS_PETTA_EXT : FORMS_HE_EXT;
            if (rev == 0) {
                assert(space_theory_term_reaches_equational(&ts.space, q_sum, forms) ==
                       SPACE_THEORY_REACH_UNKNOWN);
                assert(space_theory_term_reaches_equational(&ts.space, q_lit, forms) ==
                       SPACE_THEORY_REACH_YES);
            } else {
                assert(space_theory_term_reaches_equational(&ts.space, q_lit, forms) ==
                       SPACE_THEORY_REACH_YES);
                assert(space_theory_term_reaches_equational(&ts.space, q_sum, forms) ==
                       SPACE_THEORY_REACH_UNKNOWN);
            }
            assert(space_theory_term_reaches_equational(&ts.space, q_wrap, forms) ==
                   SPACE_THEORY_REACH_NO);
        }
        test_space_free(&ts);
    }

    puts("PASS: positive allowlist (get-type/get-type-space/get-metatype/bool) and MadeValuesHE");
}

/* 11. Extended SpaceTheoryReachTarget hooks (`match_expr` with `eval_pos`,
 *     `skip_expr`, `inspect_rule`, `on_defined_head`, `allow_dynamic_calls`). */
typedef struct {
    SymbolId forbidden_call;
    SymbolId barrier_head;
    SymbolId collected[16];
    uint32_t collected_len;
    uint32_t rules_seen;
    bool reject_non_ordinary;
} HookTestCtx;

static bool hook_match_expr(Space *space, const Atom *expr, bool eval_pos,
                            void *vctx) {
    (void)space;
    HookTestCtx *ctx = vctx;
    return eval_pos && atom_head_symbol_id(expr) == ctx->forbidden_call;
}

static bool hook_skip_expr(Space *space, const Atom *expr, void *vctx) {
    (void)space;
    HookTestCtx *ctx = vctx;
    return atom_head_symbol_id(expr) == ctx->barrier_head;
}

static bool hook_on_defined_head(Space *space, SymbolId head, void *vctx) {
    (void)space;
    HookTestCtx *ctx = vctx;
    if (ctx->collected_len < 16u)
        ctx->collected[ctx->collected_len++] = head;
    return true;
}

static bool hook_inspect_rule(Space *space, SymbolId head, const Atom *rule,
                              void *vctx) {
    (void)space;
    (void)head;
    HookTestCtx *ctx = vctx;
    ctx->rules_seen++;
    if (ctx->reject_non_ordinary) {
        return rule && rule->kind == ATOM_EXPR && rule->expr.len == 3u &&
               atom_is_symbol_id(rule->expr.elems[0], g_builtin_syms.equals);
    }
    return true;
}

static bool hook_match_any_head_expr(Space *space, const Atom *expr,
                                     bool eval_pos, void *opaque) {
    (void)space;
    (void)eval_pos;
    HookTestCtx *ctx = opaque;
    return expr && expr->kind == ATOM_EXPR && expr->expr.len > 0u &&
           atom_head_symbol_id(expr) == ctx->forbidden_call;
}

static void test_unified_target_hooks(void) {
    TestSpace ts;
    test_space_init(&ts);
    add_forms(&ts,
        "(= (leaf $x) (+ $x 1))\n"
        "(= (mid $x) (leaf $x))\n"
        "(= (entry $x) (mid $x))\n"
        "(= (in-quote $x) (quote (bad-op $x)))\n"
        "(= (in-eval $x) (bad-op $x))\n"
        "(= (behind-barrier $x) (barrier (bad-op $x)))\n"
        "(= (dyn-fn $f $x) ($f $x))\n");

    SymbolId sym_entry = symbol_intern_cstr(g_symbols, "entry");
    SymbolId sym_mid = symbol_intern_cstr(g_symbols, "mid");
    SymbolId sym_leaf = symbol_intern_cstr(g_symbols, "leaf");
    SymbolId sym_bad = symbol_intern_cstr(g_symbols, "bad-op");
    SymbolId sym_barrier = symbol_intern_cstr(g_symbols, "barrier");
    SymbolId sym_in_quote = symbol_intern_cstr(g_symbols, "in-quote");
    SymbolId sym_in_eval = symbol_intern_cstr(g_symbols, "in-eval");
    SymbolId sym_behind = symbol_intern_cstr(g_symbols, "behind-barrier");
    SymbolId sym_dyn = symbol_intern_cstr(g_symbols, "dyn-fn");

    /* on_defined_head + inspect_rule collect entry -> mid -> leaf in order. */
    HookTestCtx ctx = {
        .forbidden_call = sym_bad,
        .barrier_head = sym_barrier,
        .reject_non_ordinary = true,
    };
    SpaceTheoryReachTarget target = {
        .match_expr = hook_match_expr,
        .skip_expr = hook_skip_expr,
        .inspect_rule = hook_inspect_rule,
        .on_defined_head = hook_on_defined_head,
        .ctx = &ctx,
        .admitted_rule_forms = FORMS_PETTA_EXT,
    };
    assert(space_theory_head_reaches(&ts.space, sym_entry, &target) ==
           SPACE_THEORY_REACH_NO);
    assert(ctx.collected_len == 3u && ctx.collected[0] == sym_entry &&
           ctx.collected[1] == sym_mid && ctx.collected[2] == sym_leaf);
    assert(ctx.rules_seen == 3u);

    /* eval_pos distinguishes evaluated (bad-op x) from quoted (bad-op x). */
    assert(space_theory_head_reaches(&ts.space, sym_in_quote, &target) ==
           SPACE_THEORY_REACH_NO);
    assert(space_theory_head_reaches(&ts.space, sym_in_eval, &target) ==
           SPACE_THEORY_REACH_YES);

    /* skip_expr prevents descending past value barrier. */
    assert(space_theory_head_reaches(&ts.space, sym_behind, &target) ==
           SPACE_THEORY_REACH_NO);

    /* allow_dynamic_calls defaults to false (conservative UNKNOWN) and can be
     * opted into explicitly for callers with own dynamic-call guards. */
    assert(space_theory_head_reaches(&ts.space, sym_dyn, &target) ==
           SPACE_THEORY_REACH_UNKNOWN);
    target.allow_dynamic_calls = true;
    assert(space_theory_head_reaches(&ts.space, sym_dyn, &target) ==
           SPACE_THEORY_REACH_NO);

    test_space_free(&ts);

    /* check_data_on_match + allow_dynamic_calls together must still scan
     * reachable data matching the pattern while ignoring unrelated data. */
    for (int pass = 0; pass < 2; pass++) {
        unsigned forms = pass == 0 ? FORMS_PETTA_EXT : FORMS_HE_EXT;
        TestSpace data_hit;
        test_space_init(&data_hit);
        add_forms(&data_hit,
            "(request (typed 7))\n"
            "(= (via) (match &self (request $q) (eval $q)))\n");
        SymbolId sym_typed = symbol_intern_cstr(g_symbols, "typed");
        SymbolId sym_via = symbol_intern_cstr(g_symbols, "via");
        HookTestCtx data_ctx = {.forbidden_call = sym_typed};
        SpaceTheoryReachTarget data_target = {
            .match_expr = hook_match_any_head_expr,
            .ctx = &data_ctx,
            .admitted_rule_forms = forms,
            .check_data_on_match = true,
            .allow_dynamic_calls = true,
        };
        Atom *q_match = parse_one(&data_hit.scratch,
                                  "(match &self (request $q) $q)");
        Atom *q_via = parse_one(&data_hit.scratch, "(via)");
        assert(space_theory_term_reaches(&data_hit.space, q_match,
                                         &data_target) ==
               SPACE_THEORY_REACH_UNKNOWN);
        assert(space_theory_term_reaches(&data_hit.space, q_via,
                                         &data_target) ==
               SPACE_THEORY_REACH_UNKNOWN);
        assert(space_theory_head_reaches(&data_hit.space, sym_via,
                                         &data_target) ==
               SPACE_THEORY_REACH_UNKNOWN);
        test_space_free(&data_hit);

        TestSpace data_miss;
        test_space_init(&data_miss);
        add_forms(&data_miss,
            "(other (typed 7))\n"
            "(= (via) (match &self (request $q) (eval $q)))\n");
        Atom *q_miss_match = parse_one(&data_miss.scratch,
                                       "(match &self (request $q) $q)");
        Atom *q_miss_via = parse_one(&data_miss.scratch, "(via)");
        assert(space_theory_term_reaches(&data_miss.space, q_miss_match,
                                         &data_target) ==
               SPACE_THEORY_REACH_NO);
        assert(space_theory_term_reaches(&data_miss.space, q_miss_via,
                                         &data_target) ==
               SPACE_THEORY_REACH_NO);
        assert(space_theory_head_reaches(&data_miss.space, sym_via,
                                         &data_target) ==
               SPACE_THEORY_REACH_NO);
        test_space_free(&data_miss);
    }
    puts("PASS: unified target hooks (match_expr/eval_pos, skip_expr, inspect_rule, on_defined_head, allow_dynamic_calls)");
}

/* Group 12: Shared DAGs (depth 40 = 2^40 paths over 41 unique nodes) and
 * long linear lists (20,000 nodes) stay within budget and stay exact. */
static void test_shared_dag_and_long_list(void) {
    TestSpace ts;
    test_space_init(&ts);
    add_forms(&ts,
        "(=w (heads $x) 1/2 H)\n"
        "(=w (heads $x) 1/2 T)\n"
        "(= (size x) 1)\n"
        "(= (size (node $a $b)) (+ (size $a) (size $b)))\n"
        "(= (len Nil) 0)\n"
        "(= (len (Cons $h $t)) (+ 1 (len $t)))\n");

    Atom *sym_node = atom_symbol(&ts.scratch, "node");
    Atom *sym_size = atom_symbol(&ts.scratch, "size");
    Atom *sym_cons = atom_symbol(&ts.scratch, "Cons");
    Atom *sym_nil = atom_symbol(&ts.scratch, "Nil");
    Atom *sym_len = atom_symbol(&ts.scratch, "len");

    /* Depth-40 shared DAG (2^40 paths, 41 unique Atom* nodes) with clean leaf. */
    Atom *clean_dag = atom_symbol(&ts.scratch, "x");
    for (int i = 0; i < 40; i++) {
        Atom *elems[3] = {sym_node, clean_dag, clean_dag};
        clean_dag = atom_expr(&ts.scratch, elems, 3u);
    }
    Atom *clean_call_elems[2] = {sym_size, clean_dag};
    Atom *clean_call = atom_expr(&ts.scratch, clean_call_elems, 2u);
    assert(space_theory_term_reaches_graded(
               &ts.space, clean_call, FORMS_PETTA_EXT) ==
           SPACE_THEORY_REACH_NO);

    /* Same depth-40 DAG with a graded call at the bottom leaf -> YES. */
    Atom *graded_leaf_elems[2] = {
        atom_symbol(&ts.scratch, "heads"), atom_int(&ts.scratch, 1)
    };
    Atom *graded_dag = atom_expr(&ts.scratch, graded_leaf_elems, 2u);
    for (int i = 0; i < 40; i++) {
        Atom *elems[3] = {sym_node, graded_dag, graded_dag};
        graded_dag = atom_expr(&ts.scratch, elems, 3u);
    }
    Atom *graded_call_elems[2] = {sym_size, graded_dag};
    Atom *graded_call = atom_expr(&ts.scratch, graded_call_elems, 2u);
    assert(space_theory_term_reaches_graded(
               &ts.space, graded_call, FORMS_PETTA_EXT) ==
           SPACE_THEORY_REACH_YES);

    /* 20,000-node linear list: clean -> NO, graded tail -> YES. */
    Atom *clean_list = sym_nil;
    for (int i = 0; i < 20000; i++) {
        Atom *elems[3] = {sym_cons, atom_int(&ts.scratch, i), clean_list};
        clean_list = atom_expr(&ts.scratch, elems, 3u);
    }
    Atom *len_clean_elems[2] = {sym_len, clean_list};
    Atom *len_clean = atom_expr(&ts.scratch, len_clean_elems, 2u);
    assert(space_theory_term_reaches_graded(
               &ts.space, len_clean, FORMS_PETTA_EXT) ==
           SPACE_THEORY_REACH_NO);

    Atom *graded_list = atom_expr(&ts.scratch, graded_leaf_elems, 2u);
    for (int i = 0; i < 20000; i++) {
        Atom *elems[3] = {sym_cons, atom_int(&ts.scratch, i), graded_list};
        graded_list = atom_expr(&ts.scratch, elems, 3u);
    }
    Atom *len_graded_elems[2] = {sym_len, graded_list};
    Atom *len_graded = atom_expr(&ts.scratch, len_graded_elems, 2u);
    assert(space_theory_term_reaches_graded(
               &ts.space, len_graded, FORMS_PETTA_EXT) ==
           SPACE_THEORY_REACH_YES);

    test_space_free(&ts);
    puts("PASS: shared depth-40 DAG (2^40 paths) and 20,000-node linear list stay exact");
}

int main(void) {
    SymbolTable symbols;
    symbol_table_init(&symbols);
    symbol_table_init_builtins(&symbols, &g_builtin_syms);
    g_symbols = &symbols;
    g_hashcons = NULL;
    g_var_intern = NULL;

    test_graded_direct_transitive_and_cycles();
    test_names_in_data();
    test_open_heads();
    test_computed_head_with_and_without_match();
    test_equational_reachability();
    test_custom_target_api();
    test_dependency_module_invalidation();
    test_nested_data_lookup();
    test_filtered_pairs_exact_cache();
    test_names_from_types_and_made_values();
    test_unified_target_hooks();
    test_shared_dag_and_long_list();

    g_symbols = NULL;
    symbol_table_free(&symbols);
    puts("SPACE_THEORY_REACH_ALL_PASSED");
    return 0;
}
