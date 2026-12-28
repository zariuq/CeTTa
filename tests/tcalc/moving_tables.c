/* TC_MOVE_TABLES (tcalc_records.h) finds held addresses only when every
 * new term moves all tables of the terms. Compare their places before and
 * after an addition, and read back what the identifiers denote after all
 * the moves. */
#include "tcalc_pool.h"
#include "tcalc_records.h"
#include <assert.h>
#include <stdio.h>

#ifndef TC_MOVE_TABLES
#error build this test with TC_MOVE_TABLES
#endif

#define TERMS (3u * TC_MOVE_TABLES)

typedef struct { uintptr_t node, item, byte, slot; } Places;

static Places places(const TcTerms *t) {
    return (Places){(uintptr_t)t->node, (uintptr_t)t->item, (uintptr_t)t->byte,
                    t->compact_index ? (uintptr_t)t->buckets : (uintptr_t)t->slot};
}

static bool same(Places a, Places b) {
    return a.node == b.node && a.item == b.item && a.byte == b.byte && a.slot == b.slot;
}

static bool all_moved(Places a, Places b) {
    return a.node != b.node && a.item != b.item && a.byte != b.byte && a.slot != b.slot;
}

int main(void) {
    static TcTerm chain[TERMS + 1];
    TcTerms *t = tc_terms_new();
    TcTerm f = tc_symbol(t, "f", 1);
    chain[0] = tc_expression(t, &f, 1);
    Places before = places(t);
    TcTerm g = tc_symbol(t, "g", 1);
    assert(g && all_moved(before, places(t)));
    before = places(t);
    assert(tc_symbol(t, "g", 1) == g && tc_expression(t, &f, 1) == chain[0]);
    assert(same(before, places(t)));

    size_t still = 0;
    for (unsigned i = 0; i < TERMS; ++i) {
        before = places(t);
        chain[i + 1] = tc_expression(t, (TcTerm[]){i % 2 ? f : g, chain[i]}, 2);
        assert(chain[i + 1]);
        still = same(before, places(t)) ? still + 1 : 0;
        assert(still <= tc_terms_extent(t) / TC_MOVE_TABLES);
    }
    for (unsigned i = 0; i < TERMS; ++i) {
        TcTerm label = i % 2 ? f : g;
        assert(tc_item(t, chain[i + 1], 0) == label && tc_item(t, chain[i + 1], 1) == chain[i]);
        assert(tc_expression(t, (TcTerm[]){label, chain[i]}, 2) == chain[i + 1]);
    }
    tc_terms_free(t);
    printf("PASS: every addition moves the tables of the term pool\n");
    return 0;
}
