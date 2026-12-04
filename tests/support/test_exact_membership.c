/* Exact membership answers as the occurrences do.  space_holds_atom_id_exact
 * asks whether an occurrence is a stored term, by the term's id;
 * space_contains_exact and space_exact_match_indices64 ask it of an atom,
 * which an occurrence is when the two are equal, variables by name.  Each is
 * compared with a reading of every occurrence, for the terms the exact index
 * files and for those it does not: an open expression, a bare variable, the
 * variant of a held atom, a space value and an expression holding one.  The
 * controls are the fixed ones of the first case below, then a seeded run of
 * adds and removals in each kind of space, on each engine that carries it
 * (PathMap where the build has it), the exact index current, stale inside a
 * window that defers it, and kept by no strict space.
 *
 *   test_exact_membership */

#include "atom.h"
#include "parser.h"
#include "space.h"
#include "space_match_backend.h"
#include "symbol.h"
#include "term_universe.h"

#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static unsigned g_checks = 0u, g_disagreements = 0u;

static TermUniverse g_universe;
static Arena g_arena;

/* The terms asked about: their ids, and the atoms they are. */
enum { TERMS = 9 };
static const char *const g_names[TERMS] = {
    "ground (p a)", "ground (p b)", "open (p $x)", "variant (p $y)",
    "open (q $x a)", "bare $z", "bare $w", "space value",
    "(holder <space value>)",
};
static AtomId g_ids[TERMS];
static Atom *g_atoms[TERMS];

static void disagree(const char *where, const char *what, unsigned term,
                     unsigned long long got, unsigned long long want) {
    if (g_disagreements < 40u || getenv("EXACT_MEMBERSHIP_ALL"))
        fprintf(stderr, "FAIL %s: %s of %s: %llu where the occurrences say %llu\n",
                where, what, g_names[term], got, want);
    g_disagreements++;
}

/* Every check of the three readings against the occurrences, for each
 * term. */
static void check_space(Space *s, const char *where) {
    CettaCount length = space_length64(s);
    if (space_dense_facts(s) != 0u) {
        fprintf(stderr, "FAIL %s: a relation keeps facts this test cannot read\n", where);
        g_disagreements++;
        return;
    }
    for (unsigned t = 0u; t < TERMS; t++) {
        bool by_id = false;
        CettaCount equal = 0u;
        for (CettaIndex i = 0u; i < length; i++) {
            by_id |= space_get_atom_id_at64(s, i) == g_ids[t];
            Atom *occurrence = space_get_at64(s, i);
            if (occurrence && atom_eq(occurrence, g_atoms[t]))
                equal++;
        }
        bool holds = space_holds_atom_id_exact(s, g_ids[t]);
        g_checks++;
        if (holds != by_id)
            disagree(where, "space_holds_atom_id_exact", t, holds, by_id);
        bool contains = space_contains_exact(s, g_atoms[t]);
        g_checks++;
        if (contains != (equal != 0u))
            disagree(where, "space_contains_exact", t, contains, equal != 0u);
        CettaIndex *positions = NULL;
        CettaIndex count = space_exact_match_indices64(s, g_atoms[t], &positions);
        g_checks++;
        bool exact = count == equal;
        for (CettaIndex i = 0u; exact && i < count; i++) {
            Atom *occurrence = positions[i] < length ? space_get_at64(s, positions[i]) : NULL;
            exact = occurrence && atom_eq(occurrence, g_atoms[t]) &&
                (i == 0u || positions[i - 1u] < positions[i]);
        }
        if (!exact)
            disagree(where, "space_exact_match_indices64 count", t, count, equal);
        free(positions);
    }
}

static AtomId parse_id(const char *text) {
    size_t pos = 0u;
    AtomId id = parse_sexpr_to_id(&g_universe, text, &pos);
    if (id == CETTA_ATOM_ID_NONE) {
        fprintf(stderr, "cannot read %s\n", text);
        exit(2);
    }
    return id;
}

/* A space of KIND on ENGINE; false, nothing left to free, where the build
 * has no such engine. */
static bool space_on(Space *s, SpaceKind kind, SpaceEngine engine) {
    space_init_with_universe(s, &g_universe);
    s->kind = kind;
    space_set_strict(s, space_kind_plans[kind].strict);
    if (space_match_backend_try_set(s, engine))
        return true;
    space_free(s);
    return false;
}

static void space_of(Space *s, SpaceKind kind, SpaceEngine engine) {
    if (!space_on(s, kind, engine)) {
        fprintf(stderr, "engine %d refused kind %d\n", (int)engine, (int)kind);
        exit(2);
    }
}

/* The fixed controls: duplicates, a variant, a bare unknown, the last copy
 * removed; in a set, the represented open atom and its variant. */
static void fixed_case(void) {
    Space s;
    space_of(&s, SPACE_KIND_ATOM, SPACE_ENGINE_NATIVE);
    check_space(&s, "bag, empty");
    space_add_atom_id(&s, g_ids[0]);
    space_add_atom_id(&s, g_ids[2]);
    space_add_atom_id(&s, g_ids[2]);
    space_add_atom_id(&s, g_ids[5]);
    space_add_atom_id(&s, g_ids[7]);
    space_add_atom_id(&s, g_ids[8]);
    check_space(&s, "bag, two copies of the open atom");
    if (!space_remove_atom_id(&s, g_ids[2])) exit(2);
    check_space(&s, "bag, one copy of the open atom left");
    if (!space_remove_atom_id(&s, g_ids[2])) exit(2);
    check_space(&s, "bag, the last copy of the open atom removed");
    space_free(&s);

    space_of(&s, SPACE_KIND_SET, SPACE_ENGINE_NATIVE);
    space_add_atom_id(&s, g_ids[2]);
    space_add_atom_id(&s, g_ids[3]);
    space_add_atom_id(&s, g_ids[0]);
    space_add_atom_id(&s, g_ids[5]);
    space_add_atom_id(&s, g_ids[6]);
    check_space(&s, "set, an open atom and its variant added");
    if (!space_remove_atom_id(&s, g_ids[2])) exit(2);
    check_space(&s, "set, the open atom removed");
    space_free(&s);
}

static uint64_t g_seed;
static unsigned next_random(unsigned bound) {
    g_seed = g_seed * UINT64_C(6364136223846793005) + UINT64_C(1442695040888963407);
    return (unsigned)((g_seed >> 33) % bound);
}

/* Adds and removals of the terms, at random, each checked; a window that
 * defers the secondary indexes opens and closes along the way. */
static bool seeded_case(SpaceKind kind, SpaceEngine engine, uint64_t seed) {
    char where[96];
    Space s;
    if (!space_on(&s, kind, engine))
        return false;
    g_seed = seed;
    bool deferring = false;
    for (unsigned step = 0u; step < 120u; step++) {
        unsigned op = next_random(10u), t = next_random(TERMS);
        if (op < 6u)
            space_add_atom_id(&s, g_ids[t]);
        else if (op < 9u)
            (void)space_remove_atom_id(&s, g_ids[t]);
        else if (deferring) {
            space_end_secondary_index_deferral(&s);
            deferring = false;
        } else {
            space_begin_secondary_index_deferral(&s);
            deferring = true;
        }
        snprintf(where, sizeof(where), "%s space, engine %d, seed %" PRIu64 ", step %u%s",
                 space_kind_name(kind), (int)engine, seed, step,
                 deferring ? ", deferred" : "");
        check_space(&s, where);
    }
    if (deferring)
        space_end_secondary_index_deferral(&s);
    space_free(&s);
    return true;
}

int main(void) {
    SymbolTable symbols;
    symbol_table_init(&symbols);
    symbol_table_init_builtins(&symbols, &g_builtin_syms);
    g_symbols = &symbols;
    g_hashcons = NULL;
    g_var_intern = NULL;
    arena_init(&g_arena);
    term_universe_init(&g_universe);
    term_universe_set_persistent_arena(&g_universe, &g_arena);

    g_ids[0] = parse_id("(p a)");
    g_ids[1] = parse_id("(p b)");
    /* One reading: the open atoms share their variables' identities. */
    AtomId open = parse_id("((p $x) (p $y) (q $x a) $z $w)");
    g_ids[2] = tu_child(&g_universe, open, 0);
    g_ids[3] = tu_child(&g_universe, open, 1);
    g_ids[4] = tu_child(&g_universe, open, 2);
    g_ids[5] = tu_child(&g_universe, open, 3);
    g_ids[6] = tu_child(&g_universe, open, 4);
    Space value;
    space_init_with_universe(&value, &g_universe);
    Atom *value_atom = atom_space(&g_arena, &value);
    g_ids[7] = term_universe_store_atom_id(&g_universe, &g_arena, value_atom);
    Atom *holder[2] = {atom_symbol(&g_arena, "holder"), value_atom};
    g_ids[8] = term_universe_store_atom_id(&g_universe, &g_arena,
                                           atom_expr(&g_arena, holder, 2));
    for (unsigned t = 0u; t < TERMS; t++) {
        g_atoms[t] = term_universe_get_atom(&g_universe, g_ids[t]);
        if (g_ids[t] == CETTA_ATOM_ID_NONE || !g_atoms[t]) {
            fprintf(stderr, "cannot store %s\n", g_names[t]);
            return 2;
        }
    }
    if (g_ids[2] == g_ids[3] || g_ids[5] == g_ids[6] ||
        !tu_has_vars(&g_universe, g_ids[2])) {
        fprintf(stderr, "the open terms are not distinct\n");
        return 2;
    }

    fixed_case();
    static const SpaceKind kinds[] = {
        SPACE_KIND_ATOM, SPACE_KIND_HASH, SPACE_KIND_SET, SPACE_KIND_PRIORITY,
        SPACE_KIND_STACK, SPACE_KIND_QUEUE, SPACE_KIND_MAP,
    };
    static const SpaceEngine engines[] = {
        SPACE_ENGINE_NATIVE, SPACE_ENGINE_NATIVE_CANDIDATE_EXACT,
        SPACE_ENGINE_PATHMAP,
    };
    unsigned spaces = 0u;
    for (size_t k = 0u; k < sizeof(kinds) / sizeof(kinds[0]); k++)
        for (size_t e = 0u; e < sizeof(engines) / sizeof(engines[0]); e++) {
            if (!space_engine_carries(engines[e], kinds[k]))
                continue;
            bool built = true;
            for (uint64_t seed = 1u; built && seed <= 3u; seed++)
                built = seeded_case(kinds[k], engines[e],
                                    seed * UINT64_C(0x9e3779b97f4a7c15) + k * 7u + e);
            spaces += built;
        }

    space_free(&value);
    term_universe_free(&g_universe);
    arena_free(&g_arena);
    g_symbols = NULL;
    symbol_table_free(&symbols);
    if (g_disagreements != 0u) {
        fprintf(stderr, "FAIL: %u of %u exact membership answers disagree with the occurrences\n",
                g_disagreements, g_checks);
        return 1;
    }
    printf("PASS: exact membership answers as the occurrences do, by a stored term's id and by an atom, for terms the exact index files and for open atoms, bare variables, variants and space values: %u answers, %u kinds and engines of space, the index current, deferred and absent\n",
           g_checks, spaces);
    return 0;
}
