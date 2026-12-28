/* Capture on the native term store, with no external decision engine.
 * A contextual unknown applied to x and y has a unique rigid solution
 * on a closed body. The order of its arguments matters. */
#include "tcalc_derivation.h"
#include <assert.h>
#include <stdio.h>
#include <time.h>
#include <string.h>

static TcTerm index_at(TcTerms *terms, uint32_t i) {
    TcTerm n = tc_integer(terms, i);
    return tc_binding_form(terms, TC_BINDER_INDEX, &n, 1);
}

static TcTerm bind(TcTerms *terms, TcTerm term) {
    return tc_binding_form(terms, TC_BINDER_LAMBDA, &term, 1);
}

/* The first occurrence determines one body. The second can open it in a
 * different order, or below another binder, without sharing that opening. */
static void repeated(TcTerms *t) {
    TcTerm x = tc_unknown(t, 0), y = tc_unknown(t, 1), a = index_at(t, 0), b = index_at(t, 1);
    TcTerm pair = tc_symbol(t, "pair", 4);
    TcTerm ab = tc_binding_form(t, TC_BINDER_APPLY, (TcTerm[]){x, a, b}, 3);
    TcTerm ba = tc_binding_form(t, TC_BINDER_APPLY, (TcTerm[]){x, b, a}, 3);
    TcTerm other = tc_binding_form(t, TC_BINDER_APPLY, (TcTerm[]){y, b, a}, 3);
    TcTerm pattern = bind(t, bind(t, tc_expression(t, (TcTerm[]){pair, ab, ba, other}, 4)));
    TcTerm good = bind(t, bind(t, tc_expression(t, (TcTerm[]){pair, a, b, a}, 4)));
    TcTerm bad = bind(t, bind(t, tc_expression(t, (TcTerm[]){pair, a, a, a}, 4)));
    TcTerm values[2] = {pair, pair};
    uint64_t fuel = 100;
    assert(!tc_binder_solve_pattern(t, pattern, bad, 2, values, &fuel));
    assert(fuel == 100 && values[0] == pair && values[1] == pair);
    for (uint64_t cut = 0; cut <= 8; ++cut) {
        fuel = cut;
        bool success = tc_binder_solve_pattern(t, pattern, good, 2, values, &fuel);
        assert(success == (cut == 8));
        if (!success) assert(fuel == cut && values[0] == pair && values[1] == pair);
    }
    assert(!fuel && values[0] == bind(t, bind(t, b)) && values[1] == bind(t, bind(t, a)));

    TcTerm c = index_at(t, 2);
    TcTerm deep = tc_binding_form(t, TC_BINDER_APPLY, (TcTerm[]){x, c, a}, 3);
    pattern = bind(t, bind(t, tc_expression(t, (TcTerm[]){pair, ab, bind(t, deep)}, 3)));
    good = bind(t, bind(t, tc_expression(t, (TcTerm[]){pair, a, bind(t, c)}, 3)));
    fuel = 100;
    assert(tc_binder_solve_pattern(t, pattern, good, 2, values, &fuel));
    assert(values[0] == bind(t, bind(t, b)) && values[1] == y);
    /* A request pairs a scoped pattern with a separate reply channel. */
    TcTerm request = tc_expression(t, (TcTerm[]){pair, pattern, y}, 3);
    TcTerm observed = tc_expression(t, (TcTerm[]){pair, good, bind(t, a)}, 3);
    assert(tc_binder_solve_pattern(t, request, observed, 2, values, &fuel));
    assert(values[0] == bind(t, bind(t, b)) && values[1] == bind(t, a));
    assert(!tc_binder_solve_pattern(t, request, tc_expression(t, (TcTerm[]){pair, good, a}, 3), 2, values, &fuel));
    /* Project F(a,b) onto G(b). Choosing G(c) instead needs a new,
     * lower-scope representative and must leave this trial uncommitted. */
    TcTerm left = bind(t, bind(t, bind(t, ab)));
    TcTerm right = bind(t, bind(t, bind(t,
        tc_binding_form(t, TC_BINDER_APPLY, (TcTerm[]){y, b}, 2))));
    TcTerm outside = bind(t, bind(t, bind(t,
        tc_binding_form(t, TC_BINDER_APPLY, (TcTerm[]){y, c}, 2))));
    TcTerm image = bind(t, bind(t, tc_binding_form(t, TC_BINDER_APPLY, (TcTerm[]){y, a}, 2)));
    fuel = 4;
    values[0] = values[1] = pair;
    assert(!tc_binder_solve_pattern(t, left, outside, 2, values, &fuel));
    assert(fuel == 4 && values[0] == pair && values[1] == pair);
    assert(tc_binder_solve_pattern(t, left, right, 2, values, &fuel));
    assert(values[0] == image && values[1] == y && !fuel);
    fuel = 4;
    assert(tc_binder_solve_pattern(t, right, left, 2, values, &fuel));
    assert(values[0] == image && values[1] == y && !fuel);
}

/* Same projection and conflicting last use as ScopedPatternComparison. */
static void density(TcTerms *t, bool measure) {
    TcTerm x = tc_unknown(t, 0), a = index_at(t, 0), b = index_at(t, 1);
    TcTerm left[65], right[65];
    left[0] = right[0] = tc_symbol(t, "Tuple", 5);
    for (unsigned i = 1; i <= 64; ++i) {
        TcTerm args[] = {x, i % 2 ? a : b, i % 2 ? b : a};
        left[i] = tc_binding_form(t, TC_BINDER_APPLY, args, 3);
        right[i] = args[1];
    }
    TcTerm expected = bind(t, bind(t, b));
    for (unsigned n = 1; n <= 64; n *= 2) {
        TcTerm l = bind(t, bind(t, tc_expression(t, left, n + 1)));
        TcTerm r = bind(t, bind(t, tc_expression(t, right, n + 1)));
        unsigned runs = measure ? 100000 / n : 1;
        clock_t start = clock();
        for (unsigned i = 0; i < runs; ++i) {
            uint64_t fuel = 2 * n + 3;
            TcTerm value = 0;
            assert(tc_binder_solve_pattern(t, l, r, 1, &value, &fuel));
            assert(value == expected && !fuel);
        }
        if (measure) printf("%u applications, %.0f ns per native trial\n", n,
                            (double)(clock() - start) * 1e9 / CLOCKS_PER_SEC / runs);
        if (n > 1) {
            TcTerm saved = right[n];
            right[n] = right[n-1];
            TcTerm conflict = bind(t, bind(t, tc_expression(t, right, n + 1)));
            right[n] = saved;
            uint64_t fuel = 1000;
            TcTerm value = 0;
            assert(!tc_binder_solve_pattern(t, l, conflict, 1, &value, &fuel));
            assert(!value && fuel == 1000);
        }
    }
}

/* The argument is any closed term. Each of its occurrences becomes the
 * parameter: in a field, at the head of a tuple and below a binder. */
static void compound(TcTerms *t) {
    TcBinder *binder = tc_binder_new(t);
    TcTerm pair = tc_symbol(t, "pair", 4), f = tc_symbol(t, "f", 1), c = tc_symbol(t, "c", 1);
    TcTerm a = index_at(t, 0), b = index_at(t, 1), word = tc_string(t, "f", 1), one = tc_integer(t, 1);
    TcTerm fc = tc_expression(t, (TcTerm[]){f, c}, 2), identity = bind(t, a);
    TcTerm below = bind(t, tc_expression(t, (TcTerm[]){fc, a, c}, 3));
    TcTerm value = tc_expression(t, (TcTerm[]){pair, fc, below}, 3);
    TcTerm body = tc_expression(t, (TcTerm[]){pair, a, bind(t, tc_expression(t, (TcTerm[]){b, a, c}, 3))}, 3);
    TcTerm function = tc_binder_abstract(t, fc, value);
    assert(function == bind(t, body) && tc_binder_apply(binder, function, &fc, 1) == value);
    /* A function, a number and a text are terms like any other. */
    TcTerm use = tc_binding_form(t, TC_BINDER_APPLY, (TcTerm[]){identity, c}, 2);
    assert(tc_binder_abstract(t, identity, use) ==
           bind(t, tc_binding_form(t, TC_BINDER_APPLY, (TcTerm[]){a, c}, 2)));
    assert(tc_binder_abstract(t, one, tc_expression(t, (TcTerm[]){f, one, bind(t, b)}, 3)) == 0);
    assert(tc_binder_abstract(t, one, tc_expression(t, (TcTerm[]){f, one, bind(t, one)}, 3)) ==
           bind(t, tc_expression(t, (TcTerm[]){f, a, bind(t, b)}, 3)));
    /* The number of an index and the name of a symbol are not parts of a value. */
    assert(tc_binder_abstract(t, one, bind(t, bind(t, b))) == bind(t, bind(t, bind(t, b))));
    assert(tc_binder_abstract(t, word, tc_expression(t, (TcTerm[]){f, word}, 2)) ==
           bind(t, tc_expression(t, (TcTerm[]){f, a}, 2)));
    /* An absent argument gives a constant function. An open one gives none. */
    assert(tc_binder_abstract(t, fc, c) == bind(t, c));
    assert(!tc_binder_abstract(t, a, value) && !tc_binder_abstract(t, tc_unknown(t, 0), value));
    assert(!tc_binder_abstract(t, tc_expression(t, (TcTerm[]){f, a}, 2), value));
    assert(!tc_binder_abstract(t, fc, tc_expression(t, (TcTerm[]){f, tc_unknown(t, 0)}, 2)));
    tc_binder_free(binder);
}

int main(int argc, char **argv) {
    TcTerms *terms = tc_terms_new();
    repeated(terms);
    compound(terms);
    density(terms, argc == 2 && !strcmp(argv[1], "--measure"));
    TcBinder *binder = tc_binder_new(terms);
    TcTerm x = tc_private_name(terms), y = tc_private_name(terms);
    assert(x && y && x != y && binder);
    TcTerm pair = tc_symbol(terms, "pair", 4);
    TcTerm zero = index_at(terms, 0), one = index_at(terms, 1), two = index_at(terms, 2);
    TcTerm child = tc_expression(terms, (TcTerm[]){pair, x, y}, 3);
    TcTerm inner = tc_expression(terms, (TcTerm[]){pair, child, zero}, 3);
    TcTerm shared = tc_expression(terms, (TcTerm[]){pair, child, bind(terms, inner)}, 3);
    TcTerm names[] = {x, y};
    TcTerm capture = tc_binder_capture(terms, names, 2, shared);
    TcTerm outer_pair = tc_expression(terms, (TcTerm[]){pair, one, zero}, 3);
    TcTerm inner_pair = tc_expression(terms, (TcTerm[]){pair, two, one}, 3);
    TcTerm body = tc_expression(terms, (TcTerm[]){pair, inner_pair, zero}, 3);
    TcTerm expected = tc_expression(terms, (TcTerm[]){pair, outer_pair, bind(terms, body)}, 3);
    assert(capture && capture == bind(terms, bind(terms, expected)));
    assert(tc_binder_apply(binder, capture, names, 2) == shared);
    assert(tc_binder_capture(terms, (TcTerm[]){y,x}, 2, shared) != capture);
    assert(!tc_binder_capture(terms, (TcTerm[]){x,x}, 2, shared));
    assert(!tc_binder_capture(terms, names, 2, bind(terms, one)));
    assert(!tc_binder_capture(terms, names, 2, tc_unknown(terms, 0)));
    /* The head of a tuple can itself be the opened name. */
    TcTerm tuple = tc_expression(terms, names, 2);
    assert(tc_binder_apply(binder, tc_binder_capture(terms, names, 2, tuple), names, 2) == tuple);
    TcSortEntry ports[] = {{.name=x, .sort=pair}, {.name=y, .sort=pair}};
    TcTerm scope = tc_close_premise_scope(terms, shared, (TcOpenScope){ports, 2});
    assert(scope && tc_item(terms, scope, 2) == capture);
    /* F y x = pair x y, under x then y. The inverse swaps the
     * argument order. No assignments or fuel are committed on decline. */
    TcTerm flex = tc_unknown(terms, 0), solution = 0;
    TcTerm call = tc_binding_form(terms, TC_BINDER_APPLY, (TcTerm[]){flex, zero, one}, 3);
    TcTerm pattern = bind(terms, bind(terms, call));
    TcTerm subject = bind(terms, bind(terms, outer_pair));
    uint64_t fuel = 2;
    assert(!tc_binder_solve_pattern(terms, pattern, subject, 1, &solution, &fuel));
    assert(fuel == 2 && !solution);
    fuel = 3;
    assert(tc_binder_solve_pattern(terms, pattern, subject, 1, &solution, &fuel));
    TcTerm swapped = tc_expression(terms, (TcTerm[]){pair, zero, one}, 3);
    assert(solution == bind(terms, bind(terms, swapped)) && !fuel);
    assert(tc_binder_apply(binder, solution, (TcTerm[]){y,x}, 2) == child);
    call = tc_binding_form(terms, TC_BINDER_APPLY, (TcTerm[]){flex, zero, zero}, 3);
    fuel = 10;
    assert(!tc_binder_solve_pattern(terms, bind(terms, bind(terms, call)), subject, 1, &solution, &fuel));
    call = tc_binding_form(terms, TC_BINDER_APPLY, (TcTerm[]){flex, zero}, 2);
    assert(!tc_binder_solve_pattern(terms, bind(terms, bind(terms, call)), subject, 1, &solution, &fuel));
    assert(fuel == 10);
    TcTerm nested = x;
    for (unsigned i = 0; i < 8192; ++i) nested = bind(terms, nested);
    TcTerm closure = tc_binder_capture(terms, names, 1, nested);
    assert(closure && tc_binder_apply(binder, closure, names, 1) == nested);
    tc_binder_free(binder);
    tc_terms_free(terms);
    puts("Scoped capture, reopening, compound arguments, shadowing, repeated and escaping indices passed");
}
