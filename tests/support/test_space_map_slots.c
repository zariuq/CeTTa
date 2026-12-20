/* The keyed engine of map spaces (src/space_map.h, the slots) and the
 * Python heap's containers over it (native/mutstore): the laws of a map
 * read by key and by position, the shapes the slots share, the holes a
 * table leaves and closes up, and the map observed as a space, whose atoms
 * every space read answers in the slots' order, before and after writes
 * made through the heap.  A snapshot written and read back keeps every
 * container's atoms in order.
 *
 *   test_space_map_slots SNAPSHOT-PATH */

#include "atom.h"
#include "parser.h"
#include "space.h"
#include "space_map.h"
#include "symbol.h"
#include "term_universe.h"
#include "native/mutstore/mutstore.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int failures = 0;

#define CHECK(cond)                                                           \
    do {                                                                      \
        if (!(cond)) {                                                        \
            fprintf(stderr, "FAIL %s:%d: %s\n", __FILE__, __LINE__, #cond);   \
            failures++;                                                       \
        }                                                                     \
    } while (0)

static Arena g_arena;

static Atom *read_one(const char *source) {
    Atom **forms = NULL;
    int count = parse_metta_text(source, &g_arena, &forms);
    Atom *value = count == 1 && forms ? forms[0] : NULL;
    free(forms);
    return value;
}

static bool same(Atom *a, Atom *b) { return a && b && atom_eq(a, b); }

static Atom *str(const char *s) { return atom_string(&g_arena, s); }
static Atom *num(int64_t v) { return atom_int(&g_arena, v); }

/* Part k of KEY's atom, or NULL. */
static Atom *slot_part(SpaceMapSlots *m, Atom *key, uint32_t k) {
    uint32_t pos = 0u;
    if (!space_map_slots_find(m, space_map_slots_lookup_key(m, key), &pos))
        return NULL;
    return space_map_slots_parts_at(m, pos)[k];
}

static void put(SpaceMapSlots *m, Atom *key, Atom *value) {
    uint32_t pos = 0u;
    if (space_map_slots_find(m, space_map_slots_lookup_key(m, key), &pos)) {
        space_map_slots_set_part(m, pos, 0u, value);
        return;
    }
    Atom *parts[1] = {value};
    CHECK(space_map_slots_append(m, space_map_slots_store_key(m, key), parts, NULL));
}

static bool del(SpaceMapSlots *m, Atom *key) {
    uint32_t pos = 0u;
    return space_map_slots_find(m, space_map_slots_lookup_key(m, key), &pos) &&
           space_map_slots_remove_at(m, pos);
}

/* The keys at the slots' positions, holes skipped, as one expression. */
static Atom *keys_in_order(SpaceMapSlots *m, TermUniverse *u) {
    Atom *items[64];
    uint32_t n = 0u;
    for (uint32_t pos = 0; pos < m->extent && n < 64u; pos++)
        if (space_map_slots_parts_at(m, pos))
            items[n++] = term_universe_get_atom(u, space_map_slots_key_at(m, pos));
    return atom_expr(&g_arena, items, n);
}

static void test_slots(void) {
    TermUniverse u;
    term_universe_init(&u);
    term_universe_set_persistent_arena(&u, &g_arena);

    /* Names added in order: a shape, shared by every map of those keys. */
    SpaceMapSlots a, b;
    space_map_slots_init(&a, &u, 1u);
    space_map_slots_init(&b, &u, 1u);
    put(&a, str("x"), num(1));
    put(&a, str("y"), num(2));
    put(&b, str("x"), num(10));
    put(&b, str("y"), num(20));
    CHECK(space_map_slots_shape_id(&a) != 0u);
    CHECK(space_map_slots_shape_id(&a) == space_map_slots_shape_id(&b));
    CHECK(same(slot_part(&a, str("y"), 0u), num(2)));
    CHECK(same(slot_part(&b, str("x"), 0u), num(10)));
    CHECK(slot_part(&a, str("z"), 0u) == NULL);
    /* Another order of the same keys is another shape. */
    SpaceMapSlots c;
    space_map_slots_init(&c, &u, 1u);
    put(&c, str("y"), num(0));
    put(&c, str("x"), num(0));
    CHECK(space_map_slots_shape_id(&c) != space_map_slots_shape_id(&a));

    /* A held key's atom is replaced in its place: the order stays. */
    put(&a, str("x"), num(100));
    CHECK(same(slot_part(&a, str("x"), 0u), num(100)));
    CHECK(same(keys_in_order(&a, &u), read_one("(\"x\" \"y\")")));
    CHECK(a.count == 2u);

    /* A key that is no name: the slots keep a table of their own, in the
     * same order. */
    put(&a, num(7), str("seven"));
    CHECK(space_map_slots_shape_id(&a) == 0u);
    CHECK(same(keys_in_order(&a, &u), read_one("(\"x\" \"y\" 7)")));
    CHECK(same(slot_part(&a, num(7), 0u), str("seven")));
    CHECK(same(slot_part(&a, str("x"), 0u), num(100)));

    /* A removal leaves a hole and keeps every other position; the key
     * added again stands last. */
    CHECK(del(&a, str("x")));
    CHECK(!del(&a, str("x")));
    CHECK(a.count == 2u && a.extent == 3u);
    CHECK(space_map_slots_parts_at(&a, 0u) == NULL);
    CHECK(slot_part(&a, str("x"), 0u) == NULL);
    put(&a, str("x"), num(1));
    CHECK(same(keys_in_order(&a, &u), read_one("(\"y\" 7 \"x\")")));

    /* A shape's first removal makes it a table; the last atom removed
     * leaves no hole after the atoms. */
    CHECK(del(&b, str("y")));
    CHECK(space_map_slots_shape_id(&b) == 0u);
    CHECK(b.count == 1u && b.extent == 1u);
    uint32_t last = 0u;
    CHECK(space_map_slots_last(&b, &last) && last == 0u);

    /* Many removals: the holes are closed up when the positions fill, and
     * the atoms keep their order. */
    SpaceMapSlots t;
    space_map_slots_init(&t, &u, 1u);
    for (int64_t i = 0; i < 40; i++)
        put(&t, num(i), num(i * i));
    for (int64_t i = 0; i < 40; i += 2)
        CHECK(del(&t, num(i)));
    for (int64_t i = 40; i < 100; i++)
        put(&t, num(i), num(i * i));
    CHECK(t.count == 80u);
    int64_t prev = -1;
    bool ascending = true;
    for (uint32_t pos = 0; pos < t.extent; pos++) {
        Atom *const *parts = space_map_slots_parts_at(&t, pos);
        if (!parts)
            continue;
        Atom *k = term_universe_get_atom(&u, space_map_slots_key_at(&t, pos));
        ascending = ascending && k->ground.ival > prev &&
                    (k->ground.ival % 2 != 0 || k->ground.ival >= 40);
        prev = k->ground.ival;
        CHECK(same(parts[0], num(k->ground.ival * k->ground.ival)));
    }
    CHECK(ascending);
    CHECK(slot_part(&t, num(38), 0u) == NULL);
    CHECK(same(slot_part(&t, num(39), 0u), num(39 * 39)));

    /* More names than a shape holds: a table, every key found. */
    SpaceMapSlots w;
    space_map_slots_init(&w, &u, 1u);
    char name[16];
    for (int i = 0; i < 40; i++) {
        snprintf(name, sizeof name, "k%d", i);
        put(&w, str(name), num(i));
    }
    CHECK(space_map_slots_shape_id(&w) == 0u);
    for (int i = 0; i < 40; i++) {
        snprintf(name, sizeof name, "k%d", i);
        CHECK(same(slot_part(&w, str(name), 0u), num(i)));
    }

    /* Keys equal up to the names of their variables are one key. */
    SpaceMapSlots v;
    space_map_slots_init(&v, &u, 1u);
    put(&v, read_one("(f $x)"), num(1));
    CHECK(same(slot_part(&v, read_one("(f $y)"), 0u), num(1)));
    put(&v, read_one("(f $z)"), num(2));
    CHECK(v.count == 1u);

    space_map_slots_free(&a);
    space_map_slots_free(&b);
    space_map_slots_free(&c);
    space_map_slots_free(&t);
    space_map_slots_free(&w);
    space_map_slots_free(&v);
    term_universe_free(&u);
}

/* The atom at place i of space S. */
static Atom *atom_at(Space *s, CettaIndex i) {
    return space_get_at64(s, i);
}

/* The atoms S answers a pattern with, as one expression in their order. */
static Atom *matches(Space *s, const char *pattern_text) {
    Atom *pattern = read_one(pattern_text);
    SubstMatchSet set;
    smset_init(&set);
    space_subst_query(s, &g_arena, pattern, &set);
    Atom *items[64];
    uint32_t n = 0u;
    for (CettaIndex i = 0; i < set.len && n < 64u; i++) {
        Bindings b;
        bindings_init(&b);
        if (space_subst_match_with_seed(s, pattern, &set.items[i], NULL, &g_arena, &b))
            items[n++] = atom_at(s, set.items[i].atom_idx);
        bindings_free(&b);
    }
    smset_free(&set);
    return atom_expr(&g_arena, items, n);
}

/* A cursor pins occurrences. A dictionary read always sees the current
 * holder, even when its alpha key was built from different variable names. */
static void test_relational_cursor(void) {
    TermUniverse u;
    term_universe_init(&u);
    term_universe_set_persistent_arena(&u, &g_arena);
    term_universe_set_collection_mode(&u, TERM_UNIVERSE_COLLECTION_RECLAIM);
    Space m;
    space_init_with_universe(&m, &u);
    m.kind = SPACE_KIND_MAP;
    space_set_map_policy(&m, SPACE_MAP_REPLACE);
    for (unsigned i = 0; i < 32u; ++i) {
        char text[32];
        snprintf(text, sizeof(text), "(name%u value)", i);
        space_add(&m, read_one(text));
    }
    CHECK(space_map_shape_id(&m) != 0u);
    Atom *general = read_one("((score $person) old)");
    Atom *exact = read_one("((score alice) exact)");
    Atom *other = read_one("((score $who) new)");
    Atom *key = read_one("(score $fresh)");
    Atom *query = read_one("((score alice) $v)");
    space_add(&m, general);
    space_add(&m, exact);
    CHECK(space_map_shape_id(&m) == 0u);
    CHECK(same(space_map_lookup(&m, key), general));
    CHECK(!space_map_lookup(&m, read_one("(score bob)")));
    SpaceOccurrenceCursor cursor;
    if (space_occurrence_cursor_init(&m, query, &cursor)) {
        space_add(&m, other);
        CHECK(space_remove(&m, exact));
        CHECK(term_universe_collect(&u, NULL));
        CHECK(same(space_map_lookup(&m, key), other));
        AtomId id;
        CettaIndex at;
        CHECK(space_occurrence_cursor_next_id(&cursor, &at, &id) == SPACE_OCCURRENCE_CURSOR_ITEM &&
              at == 32u && same(term_universe_get_atom(&u, id), general));
        CHECK(space_occurrence_cursor_next_id(&cursor, &at, &id) == SPACE_OCCURRENCE_CURSOR_ITEM &&
              at == 33u && same(term_universe_get_atom(&u, id), exact));
        CHECK(space_occurrence_cursor_next_id(&cursor, &at, &id) == SPACE_OCCURRENCE_CURSOR_END);
        space_occurrence_cursor_release(&cursor);
    } else {
        CHECK(false);
    }
    CHECK(term_universe_collect(&u, NULL));
    Atom *now = matches(&m, "((score alice) $v)");
    CHECK(now && now->kind == ATOM_EXPR && now->expr.len == 1u &&
          same(now->expr.elems[0], other));
    space_free(&m);
    term_universe_free(&u);
}

static void test_heap(const char *snapshot_path) {
    CettaMutStore *st = mutstore_new();
    CHECK(st != NULL);
    uint64_t d = 0u, r = 0u;
    CHECK(mutstore_omap_new(st, &d));
    CHECK(mutstore_rec_new(st, &r));
    CHECK(mutstore_omap_put(st, d, str("a"), str("a"), num(1)));
    CHECK(mutstore_omap_put(st, d, str("b"), str("b"), num(2)));
    CHECK(mutstore_omap_put_i64(st, d, 3, str("three")));
    /* A held key keeps its original key and its place. */
    CHECK(mutstore_omap_put(st, d, str("a"), read_one("(sub \"a\")"), num(11)));
    Atom *orig = NULL, *val = NULL;
    CHECK(mutstore_omap_get_orig(st, d, str("a"), &orig) && same(orig, str("a")));
    CHECK(mutstore_omap_get(st, d, str("a"), &val) && same(val, num(11)));
    CHECK(mutstore_omap_get_i64(st, d, 3, &val) && same(val, str("three")));
    CHECK(!mutstore_omap_get_i64(st, d, 4, &val));
    SymbolId f = atom_symbol_current_id(atom_symbol(&g_arena, "field"));
    CHECK(mutstore_rec_set_sym(st, r, f, num(5)));
    CHECK(mutstore_rec_get_sym(st, r, f, &val) && same(val, num(5)));

    /* A write site's cache: in place, and a step to a longer shape. */
    uint64_t e = 0u, e2 = 0u;
    CHECK(mutstore_omap_new(st, &e));
    CHECK(mutstore_omap_new(st, &e2));
    MutAddCache site = {0};
    MutReadCache rsite = {0};
    CHECK(mutstore_omap_put_cached(st, e, str("p"), num(1), &site));
    CHECK(mutstore_omap_put_cached(st, e2, str("p"), num(2), &site));
    CHECK(mutstore_omap_put_cached(st, e2, str("p"), num(3), &site));
    CHECK(mutstore_omap_get_cached(st, e, str("p"), &rsite, &val) && same(val, num(1)));
    CHECK(mutstore_omap_get_cached(st, e2, str("p"), &rsite, &val) && same(val, num(3)));
    MutReadCache qsite = {0};
    CHECK(!mutstore_omap_get_cached(st, e2, str("q"), &qsite, &val));
    CHECK(!mutstore_omap_get_cached(st, e, str("q"), &qsite, &val));

    /* A container of more names than a shape holds, to be read back. */
    uint64_t wide = 0u;
    char name[16];
    CHECK(mutstore_omap_new(st, &wide));
    for (int i = 0; i < 40; i++) {
        snprintf(name, sizeof name, "w%d", i);
        CHECK(mutstore_omap_put(st, wide, str(name), str(name), num(i)));
    }

    /* Saved and read back: the atoms in order, read by key again. */
    char err[256] = {0};
    CHECK(mutstore_save_file(st, snapshot_path, err, sizeof err));
    CettaMutStore *back = mutstore_load_file(snapshot_path, err, sizeof err);
    CHECK(back != NULL);
    if (back) {
        Atom *k0 = NULL, *v2 = NULL;
        CHECK(mutstore_omap_entry_at(back, d, 0u, &k0, NULL, NULL) && same(k0, str("a")));
        CHECK(mutstore_omap_entry_at(back, d, 2u, NULL, NULL, &v2) && same(v2, str("three")));
        CHECK(mutstore_omap_get(back, d, str("b"), &val) && same(val, num(2)));
        CHECK(mutstore_rec_get_sym(back, r, f, &val) && same(val, num(5)));
        for (int i = 0; i < 40; i++) {
            snprintf(name, sizeof name, "w%d", i);
            CHECK(mutstore_omap_get(back, wide, str(name), &val) && same(val, num(i)));
        }
        Atom *k39 = NULL;
        CHECK(mutstore_omap_entry_at(back, wide, 39u, &k39, NULL, NULL) && same(k39, str("w39")));
        CHECK(mutstore_omap_put(back, wide, str("w40"), str("w40"), num(40)));
        size_t wide_len = 0u;
        CHECK(mutstore_omap_len(back, wide, &wide_len) && wide_len == 41u);
        mutstore_free(back);
    }

    /* Observed as a space: its atoms, in the order the keys came. */
    Space *s = mutstore_container_space(st, d);
    CHECK(s != NULL && space_is_map(s));
    if (!s) {
        mutstore_free(st);
        return;
    }
    CHECK(mutstore_container_space(st, d) == s);
    CHECK(space_length64(s) == 3u);
    CHECK(same(atom_at(s, 0u), read_one("(\"a\" \"a\" 11)")));
    CHECK(same(atom_at(s, 2u), read_one("(3 3 \"three\")")));
    CHECK(same(matches(s, "(\"b\" $o $v)"), read_one("((\"b\" \"b\" 2))")));
    CHECK(same(matches(s, "($k $o $v)"),
                  read_one("((\"a\" \"a\" 11) (\"b\" \"b\" 2) (3 3 \"three\"))")));
    /* Writes through the heap after: the space answers them. */
    CHECK(mutstore_omap_put(st, d, str("b"), str("b"), num(22)));
    CHECK(mutstore_omap_put(st, d, str("c"), str("c"), num(3)));
    bool removed = false;
    CHECK(mutstore_omap_del(st, d, str("a"), &removed) && removed);
    CHECK(same(matches(s, "($k $o $v)"),
                  read_one("((\"b\" \"b\" 22) (3 3 \"three\") (\"c\" \"c\" 3))")));
    CHECK(mutstore_omap_get(st, d, str("b"), &val) && same(val, num(22)));
    size_t len = 0u;
    CHECK(mutstore_omap_len(st, d, &len) && len == 3u);
    /* A write through the space: the heap reads it by key. */
    space_add(s, read_one("(\"c\" \"c\" 33)"));
    CHECK(mutstore_omap_get(st, d, str("c"), &val) && same(val, num(33)));
    CHECK(mutstore_omap_clear(st, d) && space_length64(s) == 0u);

    /* A record observed as a space. */
    Space *rs = mutstore_container_space(st, r);
    CHECK(rs != NULL && rs && same(matches(rs, "(field $v)"), read_one("((field 5))")));
    CHECK(mutstore_rec_set_sym(st, r, f, num(6)));
    CHECK(rs && same(matches(rs, "(field $v)"), read_one("((field 6))")));
    mutstore_free(st);
}

int main(int argc, char **argv) {
    SymbolTable symbols;
    symbol_table_init(&symbols);
    symbol_table_init_builtins(&symbols, &g_builtin_syms);
    g_symbols = &symbols;
    g_hashcons = NULL;
    g_var_intern = NULL;
    arena_init(&g_arena);
    arena_set_runtime_kind(&g_arena, CETTA_ARENA_RUNTIME_KIND_PERSISTENT);
    test_slots();
    test_relational_cursor();
    test_heap(argc > 1 ? argv[1] : "runtime/test_space_map_slots.snapshot");
    arena_free(&g_arena);
    g_symbols = NULL;
    symbol_table_free(&symbols);
    if (failures) {
        fprintf(stderr, "test_space_map_slots: %d failures\n", failures);
        return 1;
    }
    printf("PASS: a map kept by key answers by key and by position, shares shapes, "
           "keeps its order through holes, and answers every space read alike once observed\n");
    return 0;
}
