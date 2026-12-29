/* Compare the indexed occurrence projection with independent ranks in
 * the source and in a listed state. Equal terms can carry distinct
 * surface names, no name at all, or a missing entry. */
#include "tcalc_binder.h"
#include "tcalc_pool.h"
#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { WIDTH = 137, ROWS = 1041 };

static int by_handle(const void *p, const void *q) {
    TcTerm x = *(const TcTerm *)p, y = *(const TcTerm *)q;
    return (x > y) - (x < y);
}

static void compare(const TcTerms *terms, const TcTerm *atoms, size_t count, TcSpelling list,
                    TcSpellingOrder order, bool indexed) {
    TcSpellingView view = tc_spelling_view(terms, list, atoms, count, order);
    assert(!!view.positions == indexed);
    TcSpellingView scan = view;
    scan.positions = NULL;
    for (size_t i = 0; i < count; ++i) {
        uint32_t rank = 0;
        if (order == TC_SPELL_SOURCE) {
            for (size_t j = i+1; j < count; ++j) rank += atoms[j] == atoms[i];
        } else {
            for (size_t j = i; j && atoms[j-1] == atoms[i]; --j) ++rank;
        }
        TcSpelling expected = tc_spell_get(terms, list, atoms[i], rank, tc_spelling(terms, atoms[i]));
        assert(tc_spelling_at(&view, i) == expected);
        assert(tc_spelling_at(&scan, i) == expected);
    }
    tc_spelling_close(&view);
    tc_spelling_close(&scan);
}

int main(void) {
    TcTerms *terms = tc_terms_new();
    assert(terms);
    TcTerm heads[WIDTH], slots[ROWS], sorted[ROWS];
    const TcSpelling none[2] = {0, 0};
    for (uint32_t j = 0; j < WIDTH; ++j) {
        TcTerm value = tc_integer(terms, j);
        heads[j] = tc_binding_form(terms, TC_BINDER_LAMBDA, &value, 1);
        assert(heads[j] && tc_has_binding(terms, heads[j]));
        assert(tc_spell(terms, heads[j], "default", 7, none, 2));
    }
    TcSpelling labels = 0;
    for (unsigned j = 0; j < ROWS; ++j) {
        sorted[j] = slots[j] = heads[(41*j + j/13) % WIDTH];
        if (j % 7 == 0) continue;
        char name[24];
        int chars = snprintf(name, sizeof name, "x%u", j);
        assert(chars > 0 && (size_t)chars < sizeof name);
        TcSpelling label = tc_spell(terms, slots[j], name, (size_t)chars, none, 2);
        assert(label);
        labels = tc_spell_cons(terms, labels, slots[j], j%5 ? label : 0);
        assert(labels);
    }
    qsort(sorted, ROWS, sizeof(*sorted), by_handle);
    compare(terms, slots, ROWS, labels, TC_SPELL_SOURCE, true);
    compare(terms, sorted, ROWS, labels, TC_SPELL_SOURCE, true);
    compare(terms, sorted, ROWS, labels, TC_SPELL_RUNS, true);
    compare(terms, slots, ROWS, labels, TC_SPELL_RUNS, false);
    compare(terms, slots, ROWS, 0, TC_SPELL_SOURCE, false);
    compare(terms, slots, 17, labels, TC_SPELL_SOURCE, false);
    compare(terms, NULL, 0, labels, TC_SPELL_RUNS, false);

    /* Each label is nonzero except the explicitly nameless last copy.
     * Its zero must survive even though a default label is present. */
    for (unsigned j = 0; j < ROWS; ++j) slots[j] = heads[0];
    TcSpelling first = tc_spell(terms, heads[0], "first", 5, none, 2);
    labels = tc_spell_cons(terms, 0, heads[0], first);
    labels = tc_spell_cons(terms, labels, heads[0], 0);
    TcSpellingView source = tc_spelling_view(terms, labels, slots, ROWS, TC_SPELL_SOURCE);
    TcSpellingView state = tc_spelling_view(terms, labels, slots, ROWS, TC_SPELL_RUNS);
    assert(source.positions && state.positions && tc_spelling(terms, heads[0]));
    assert(!tc_spelling_at(&source, ROWS-1) && !tc_spelling_at(&state, 0));
    assert(tc_spelling_at(&source, ROWS-2) == first && tc_spelling_at(&state, 1) == first);
    assert(tc_spelling_at(&source, 0) == tc_spelling(terms, heads[0]));
    tc_spelling_close(&source);
    tc_spelling_close(&state);
    tc_terms_free(terms);
    puts("PASS: ordered spelling lookup, repeated keys, missing labels and explicit zero");
    return 0;
}
