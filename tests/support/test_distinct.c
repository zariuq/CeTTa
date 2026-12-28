#include "library_csp.h"
#include "symbol.h"

#include <assert.h>
#include <stdio.h>

/* Equal keys need not mean equal values. A key need not exist. */
static bool partial_key(const Atom *a, uint64_t *key) {
    *key = 42;
    return a->ground.ival != 101;
}

static void ordinals(Arena *a) {
    CettaTermEquality eq = cetta_term_equality_he;
    eq.key_atom = partial_key;
    CettaAtomOrdinals t = {.equality = &eq};
    for (int i = 0; i < 180; ++i) {
        assert(cetta_atom_find(&t, atom_int(a, i)) == -1);
        assert(cetta_atom_intern(&t, atom_int(a, i)) == i);
        assert(cetta_atom_intern(&t, atom_float(a, i)) == i);
    }
    for (int i = 179; i >= 0; --i)
        assert(cetta_atom_find(&t, atom_float(a, i)) == i);
    cetta_atom_ordinals_free(&t);
}

static void observations(Arena *a) {
    Atom *v[] = {atom_int(a, 1), atom_int(a, 2), atom_int(a, 3)};
    CettaDistinctRow rows[] = {{v, 2}, {v, 2}, {v, 3}};
    uint32_t groups[3];
    Atom *values[3];
    uint8_t kept[9];
    CettaDistinctProjection p = {.groups = groups, .values = values, .supported = kept};
    const CettaTermEquality *eq = &cetta_term_equality_he;

    assert(cetta_distinct_project(eq, rows, 3, NULL, &p) == CETTA_DISTINCT_DOMAINS);
    assert(kept[0] && kept[1] && kept[2] && kept[3] && !kept[4] && !kept[5] && kept[6]);

    CettaDistinctOffer ask = {2, atom_float(a, 1.0)};
    assert(cetta_distinct_project(eq, rows, 3, &ask, &p) == CETTA_DISTINCT_EXCLUDED);
    assert(p.ngroups == 2 && p.nvalues == 2);
    assert(groups[0] < 2 && groups[1] < 2 && groups[0] != groups[1]);
    assert(!eq->equal_atoms(values[0], values[1]));
    for (int i = 0; i < 2; ++i)
        assert(eq->equal_atoms(values[i], v[0]) || eq->equal_atoms(values[i], v[1]));
    assert(cetta_distinct_project(&cetta_term_equality_petta, rows, 3, &ask, &p) ==
           CETTA_DISTINCT_ABSENT);

    /* Adding a choice to a blocking row can release the requested one. */
    rows[0].count = 3;
    assert(cetta_distinct_project(eq, rows, 3, &ask, &p) == CETTA_DISTINCT_WITNESS);
    assert(p.nvalues == 3);
    for (int i = 0; i < 3; ++i)
        assert(eq->equal_atoms(values[i], v[2 - i]));

    /* A closed empty menu, an unknown menu and a refused request have
     * distinct meanings. Only the first is evidence of infeasibility. */
    rows[0] = (CettaDistinctRow){NULL, 0};
    assert(cetta_distinct_project(eq, rows, 3, NULL, &p) == CETTA_DISTINCT_SHORTAGE);
    assert(p.ngroups == 1 && groups[0] == 0 && p.nvalues == 0);
    for (int i = 0; i < 5; ++i)
        assert(!kept[i]);
    Atom *variable = atom_var(a, "slot");
    rows[0] = (CettaDistinctRow){&variable, 1};
    assert(cetta_distinct_project(eq, rows, 3, &ask, &p) == CETTA_DISTINCT_OPEN);
    assert(!p.ngroups && !p.nvalues);
    rows[0] = (CettaDistinctRow){NULL, UINT32_MAX};
    assert(cetta_distinct_project(eq, rows, 3, NULL, &p) == CETTA_DISTINCT_INTERRUPTED);
    assert(!p.ngroups && !p.nvalues);
}

int main(void) {
    SymbolTable symbols;
    symbol_table_init(&symbols);
    symbol_table_init_builtins(&symbols, &g_builtin_syms);
    g_symbols = &symbols;
    Arena a;
    arena_init_detached(&a);
    ordinals(&a);
    observations(&a);
    arena_free(&a);
    symbol_table_free(&symbols);
    puts("PASS: distinct subjects, edits, matching evidence, open questions and refusals");
    return 0;
}
