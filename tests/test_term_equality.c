#define _POSIX_C_SOURCE 200809L

#include <assert.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "symbol.h"
#include "term_equality.h"
#include "tests/test_runtime_stats_stubs.h"

/* The dialects' equality on interned terms (term_equality.h), against its
 * laws over a corpus of leaves and the expressions over them:
 *   - the identity fact: yes exactly for terms of symbols, variables,
 *     booleans and strings; never for a number, a carrier or a term holding
 *     one; and the same term, interned by any route, is one id;
 *   - where identity decides a term, equality with it is sameness of id;
 *   - equal terms share a key, under each instance;
 *   - the operations on atoms answer what those on interned terms do;
 *   - each instance's own rule: HE relates numbers by value and no NaN,
 *     PeTTa keeps kinds apart and reads a float by its bits, tcalc is
 *     identity.
 * Positive and negative controls are named below each law. */

static TermUniverse universe;
static Arena persistent;

/* The identity operation, which HE and PeTTa share and tcalc answers yes to. */
static bool IDENTITY(AtomId t) {
    bool he = cetta_term_equality_he.identity(&universe, t);
    assert(he == cetta_term_equality_petta.identity(&universe, t));
    assert(cetta_term_equality_tcalc.identity(&universe, t));
    return he;
}

static AtomId sym(const char *name) {
    return tu_intern_symbol(&universe, symbol_intern_cstr(g_symbols, name));
}

static AtomId expr(size_t len, const AtomId *items) {
    AtomId id = tu_expr_from_ids(&universe, items, (CettaExprLen)len);
    assert(id != CETTA_ATOM_ID_NONE);
    return id;
}

static AtomId app1(const char *head, AtomId a) {
    AtomId items[2] = {sym(head), a};
    return expr(2, items);
}

static AtomId app2(const char *head, AtomId a, AtomId b) {
    AtomId items[3] = {sym(head), a, b};
    return expr(3, items);
}

typedef struct {
    AtomId *ids;
    size_t len, cap;
} Corpus;

static void push(Corpus *c, AtomId id) {
    assert(id != CETTA_ATOM_ID_NONE);
    if (c->len == c->cap) {
        c->cap = c->cap ? c->cap * 2u : 64u;
        c->ids = realloc(c->ids, c->cap * sizeof(*c->ids));
        assert(c->ids);
    }
    c->ids[c->len++] = id;
}

static void test_identity_fact(void) {
    AtomId a = sym("a"), s = tu_intern_string(&universe, "s");
    AtomId t = tu_intern_bool(&universe, true);
    AtomId x = tu_intern_var(&universe, symbol_intern_cstr(g_symbols, "x"),
                             var_id_from_base(7u));
    AtomId one = tu_intern_int(&universe, 1), one_f = tu_intern_float(&universe, 1.0);
    AtomId list_tag = tu_intern_stable_tag(&universe, CETTA_INTERNAL_TAG_LIST);
    AtomId empty = expr(0, NULL);

    /* Positive: symbols, strings, booleans, variables, () and terms of them. */
    assert(IDENTITY(a));
    assert(IDENTITY(s));
    assert(IDENTITY(t));
    assert(IDENTITY(x));
    assert(IDENTITY(empty));
    AtomId plain = app2("p", a, app2("q", s, app1("r", t)));
    assert(IDENTITY(plain));
    assert(IDENTITY(app1("p", x)));
    /* Negative: a number, a term holding one at any depth, a carrier. */
    assert(!IDENTITY(one));
    assert(!IDENTITY(one_f));
    assert(!IDENTITY(app1("p", one)));
    assert(!IDENTITY(app2("p", a, app2("q", s, app1("r", one_f)))));
    AtomId carrier_items[3] = {list_tag, a, s};
    assert(!IDENTITY(expr(3, carrier_items)));

    /* The same term interned again, looked up by its children, and stored
     * from its atom is the one id. */
    assert(app2("p", a, app2("q", s, app1("r", t))) == plain);
    AtomId children[3] = {sym("p"), a, app2("q", s, app1("r", t))};
    assert(tu_expr_lookup_ids(&universe, children, 3u) == plain);
    Atom *atom = term_universe_get_atom(&universe, plain);
    assert(atom);
    Arena scratch;
    arena_init(&scratch);
    Atom *copy = atom_deep_copy(&scratch, atom);
    assert(term_universe_store_atom_id(&universe, &persistent, copy) == plain);
    AtomId numeric = app2("p", one, one_f);
    Atom *numeric_copy = atom_deep_copy(&scratch, term_universe_get_atom(&universe, numeric));
    assert(term_universe_store_atom_id(&universe, &persistent, numeric_copy) == numeric);
    arena_free(&scratch);
    printf("PASS: the identity fact: set for symbols, strings, booleans and "
           "variables, unset under a number or a carrier; one id per term\n");
}

/* Interning keeps a float by its bits, as its hash reads it: one bit pattern
 * is one id, whatever IEEE comparison says of it.  Positive: a NaN, 1.0 and
 * -0.0 interned again, through the atom route, looked up, and inside a term,
 * are the ids first given.  Negative: 0.0 and -0.0, and two NaNs of other
 * bits, are two ids each. */
static void test_float_interning(void) {
    double negative_nan = -NAN;
    assert(isnan(negative_nan) && signbit(negative_nan) && !signbit(NAN));
    AtomId nan = tu_intern_float(&universe, NAN);
    assert(tu_intern_float(&universe, NAN) == nan);
    AtomId one = tu_intern_float(&universe, 1.0);
    assert(tu_intern_float(&universe, 1.0) == one);
    AtomId zero = tu_intern_float(&universe, 0.0), negzero = tu_intern_float(&universe, -0.0);
    assert(zero != negzero);
    assert(tu_intern_float(&universe, 0.0) == zero && tu_intern_float(&universe, -0.0) == negzero);
    AtomId other_nan = tu_intern_float(&universe, negative_nan);
    assert(other_nan != nan && tu_intern_float(&universe, negative_nan) == other_nan);

    Arena scratch;
    arena_init(&scratch);
    double values[] = {NAN, negative_nan, 1.0, 0.0, -0.0};
    AtomId ids[] = {nan, other_nan, one, zero, negzero};
    for (size_t i = 0u; i < sizeof(values) / sizeof(values[0]); i++) {
        Atom *atom = atom_float(&scratch, values[i]);
        assert(term_universe_lookup_atom_id(&universe, atom) == ids[i]);
        assert(term_universe_store_atom_id(&universe, &persistent, atom) == ids[i]);
        AtomId term = app1("p", ids[i]);
        Atom *copy = atom_deep_copy(&scratch, term_universe_get_atom(&universe, term));
        assert(term_universe_lookup_atom_id(&universe, copy) == term);
        assert(term_universe_store_atom_id(&universe, &persistent, copy) == term);
    }
    arena_free(&scratch);
    printf("PASS: a float interns by its bits: a NaN, 1.0 and -0.0 again are "
           "one id each; 0.0 and -0.0, and NaNs of other bits, are two\n");
}

static Corpus corpus_build(void) {
    Corpus c = {0};
    AtomId leaves[] = {
        sym("a"), sym("b"), sym("True"), sym("true"),
        tu_intern_bool(&universe, true), tu_intern_bool(&universe, false),
        tu_intern_string(&universe, "s"), tu_intern_string(&universe, ""),
        tu_intern_var(&universe, symbol_intern_cstr(g_symbols, "x"), var_id_from_base(7u)),
        tu_intern_var(&universe, symbol_intern_cstr(g_symbols, "y"), var_id_from_base(8u)),
        tu_intern_int(&universe, 0), tu_intern_int(&universe, 1), tu_intern_int(&universe, -1),
        tu_intern_int(&universe, 2), tu_intern_int(&universe, INT64_C(9007199254740993)),
        tu_intern_float(&universe, 0.0), tu_intern_float(&universe, -0.0),
        tu_intern_float(&universe, 1.0), tu_intern_float(&universe, 2.0),
        tu_intern_float(&universe, 0.5), tu_intern_float(&universe, NAN),
        tu_intern_float(&universe, NAN), tu_intern_float(&universe, INFINITY),
        tu_intern_float(&universe, 0x1p64), tu_intern_float(&universe, 9007199254740992.0),
        tu_intern_bigint(&universe, "18446744073709551616"),
        tu_intern_rational(&universe, "1/2"), tu_intern_rational(&universe, "1/3"),
    };
    size_t n = sizeof(leaves) / sizeof(leaves[0]);
    for (size_t i = 0u; i < n; i++)
        push(&c, leaves[i]);
    for (size_t i = 0u; i < n; i++) {
        push(&c, app1("p", leaves[i]));
        push(&c, app2("p", leaves[i], sym("a")));
        push(&c, app1("q", app1("p", leaves[i])));
    }
    for (size_t i = 10u; i < 22u; i++)
        for (size_t j = 10u; j < 22u; j++)
            push(&c, app2("p", leaves[i], leaves[j]));
    return c;
}

static void test_laws(const CettaTermEquality *eq, const Corpus *c) {
    size_t equal_pairs = 0u, shared_keys = 0u;
    for (size_t i = 0u; i < c->len; i++) {
        AtomId t = c->ids[i];
        uint64_t kt = 0u, kat = 0u;
        assert(eq->key(&universe, t, &kt));
        Atom *at = term_universe_get_atom(&universe, t);
        assert(at && eq->key_atom(at, &kat) && kat == kt);
        bool identity = eq->identity(&universe, t);
        for (size_t j = 0u; j < c->len; j++) {
            AtomId u = c->ids[j];
            bool equal = eq->equal(&universe, t, u);
            assert(equal == eq->equal(&universe, u, t));
            Atom *au = term_universe_get_atom(&universe, u);
            /* Every pair, a NaN with itself included: tcalc's form on atoms
             * compares a float by its bits, as interning does. */
            assert(eq->equal_atoms(at, au) == equal);
            uint64_t ku = 0u;
            assert(eq->key(&universe, u, &ku));
            if (equal) {
                assert(ku == kt);
                equal_pairs++;
            }
            if (ku == kt)
                shared_keys++;
            if (identity)
                assert(equal == (t == u));
        }
    }
    printf("PASS %s: %zu terms, %zu equal pairs share their keys (%zu pairs "
           "share a key), identity decides where it says so, atoms answer as "
           "their terms\n", eq->name, c->len, equal_pairs, shared_keys);
}

static void test_instance_rules(void) {
    const CettaTermEquality *he = &cetta_term_equality_he;
    const CettaTermEquality *petta = &cetta_term_equality_petta;
    const CettaTermEquality *tcalc = &cetta_term_equality_tcalc;
    AtomId one = tu_intern_int(&universe, 1), one_f = tu_intern_float(&universe, 1.0);
    AtomId zero = tu_intern_float(&universe, 0.0), negzero = tu_intern_float(&universe, -0.0);
    AtomId nan = tu_intern_float(&universe, NAN), nan2 = tu_intern_float(&universe, NAN);
    AtomId half = tu_intern_rational(&universe, "1/2"), half_f = tu_intern_float(&universe, 0.5);
    AtomId big = tu_intern_bigint(&universe, "18446744073709551616");
    AtomId big_f = tu_intern_float(&universe, 0x1p64);
    AtomId two = tu_intern_int(&universe, 2);

    /* HE: numbers by value, inside terms too; a NaN equals nothing. */
    assert(he->numbers_by_value && !petta->numbers_by_value && !tcalc->numbers_by_value);
    assert(he->equal(&universe, one, one_f));
    assert(he->equal(&universe, app1("p", one), app1("p", one_f)));
    assert(he->equal(&universe, app2("q", app1("r", one), one_f), app2("q", app1("r", one_f), one)));
    assert(he->equal(&universe, zero, negzero));
    assert(he->equal(&universe, big, big_f));
    assert(!he->equal(&universe, one, two));
    assert(!he->equal(&universe, nan, nan) && !he->equal(&universe, nan, nan2));
    assert(!he->equal(&universe, app1("p", nan), app1("p", nan)));
    (void)half;
    (void)half_f;
    /* PeTTa: kinds apart, a float by its bits. */
    assert(!petta->equal(&universe, one, one_f));
    assert(!petta->equal(&universe, app1("p", one), app1("p", one_f)));
    assert(!petta->equal(&universe, zero, negzero));
    assert(petta->equal(&universe, nan, nan) && petta->equal(&universe, nan, nan2));
    assert(petta->equal(&universe, app1("p", nan), app1("p", nan2)));
    assert(petta->equal(&universe, app1("p", one), app1("p", one)));
    /* tcalc: identity; a NaN interned twice is one term, and its form on
     * atoms agrees, a float compared by its bits.  Negative: a NaN of other
     * bits, and the two zeros, are two. */
    assert(!tcalc->equal(&universe, one, one_f) && tcalc->equal(&universe, nan, nan));
    assert(nan == nan2 && tcalc->equal(&universe, nan, nan2) && tcalc->identity(&universe, one_f));
    AtomId other_nan = tu_intern_float(&universe, -NAN);
    Atom *nan_atom = term_universe_get_atom(&universe, nan);
    Atom *other_nan_atom = term_universe_get_atom(&universe, other_nan);
    assert(nan_atom && other_nan_atom && other_nan != nan);
    assert(tcalc->equal_atoms(nan_atom, nan_atom));
    assert(tcalc->equal_atoms(nan_atom, term_universe_get_atom(&universe, nan2)));
    assert(!tcalc->equal_atoms(nan_atom, other_nan_atom) &&
           !tcalc->equal(&universe, nan, other_nan));
    assert(!tcalc->equal_atoms(term_universe_get_atom(&universe, zero),
                               term_universe_get_atom(&universe, negzero)));
    /* HE's and PeTTa's True and true: a boolean and a symbol, never one. */
    AtomId truth = tu_intern_bool(&universe, true), true_sym = sym("true");
    assert(!he->equal(&universe, truth, true_sym) && !petta->equal(&universe, truth, true_sym));
    printf("PASS: HE relates 1 and 1.0, 0.0 and -0.0, 2^64 and its float, and "
           "no NaN; PeTTa keeps kinds apart and a NaN is itself; tcalc is identity, "
           "its form on atoms comparing a float by its bits\n");
}

int main(void) {
    SymbolTable symbols;
    VarInternTable var_intern;
    symbol_table_init(&symbols);
    symbol_table_init_builtins(&symbols, &g_builtin_syms);
    g_symbols = &symbols;
    g_hashcons = NULL;
    var_intern_init(&var_intern);
    g_var_intern = &var_intern;
    arena_init(&persistent);
    term_universe_init(&universe);
    term_universe_set_persistent_arena(&universe, &persistent);

    test_identity_fact();
    test_float_interning();
    Corpus corpus = corpus_build();
    test_laws(&cetta_term_equality_he, &corpus);
    test_laws(&cetta_term_equality_petta, &corpus);
    test_laws(&cetta_term_equality_tcalc, &corpus);
    test_instance_rules();

    free(corpus.ids);
    term_universe_free(&universe);
    arena_free(&persistent);
    var_intern_free(&var_intern);
    symbol_table_free(&symbols);
    return 0;
}
