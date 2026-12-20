/* Addresses in the store: a part of an atom is read and replaced at a path,
 * an edit builds a new version of the atom and shares the rest, a batch of
 * edits at paths that are apart is one result whatever its order, an
 * occurrence comes to hold its atom's new version where it stands while
 * every other occurrence keeps its atom and its position, the occurrences
 * that reach a term are found exactly, and the paths to a term are counted
 * without being enumerated (src/term_parts.h, src/space_parts.h,
 * space_replace_occurrence).  The controls are those of the addressed rule
 * language: sharing is not observable by value, positions of equal parts
 * are not interchangeable, paths that are apart commute and comparable ones
 * are refused, a diamond of depth d has 2^d paths, and containment is by a
 * real path.  Run with CETTA_SPACE_CONTAINMENT_REFERENCE=1 the containment
 * index is built again at every change of a space, and answers the same.
 *
 * Ports.  An expression's head is its constructor and its other elements
 * are its ports, numbered from 0: in (pair seed seed) the seeds are at [0]
 * and [1], and the head `pair` is no port.  This is the numbering of the
 * addressed rule language, which keeps a constructor's tag outside its
 * children, and of its conformance vectors, run here from a pinned copy
 * (tests/support/metagraph_transform_vectors.json) without translation.
 * Reading, editing, counting and containment all number ports so
 * (convention_trial).
 *
 * A part is replaced, never removed.  Every edit supplies a replacement,
 * and every version has, at each level of the path, the head and the
 * number of elements the term had: no operation here deletes an element
 * (convention_trial). */
#include "../../src/embedding.c"
#include "space_parts.h"
#ifdef NDEBUG
#undef NDEBUG
#endif
#include <assert.h>

#define PATH(...)                                                          \
    ((CettaPartPath){(const CettaExprIndex[]){__VA_ARGS__},                \
                     sizeof((const CettaExprIndex[]){__VA_ARGS__}) /       \
                         sizeof(CettaExprIndex)})
static const CettaPartPath ROOT = {NULL, 0u};

typedef struct {
    cetta_engine_t *engine;
    EmbeddingScope scope;
    Arena request;
    TermUniverse *universe;
    Space *spaces[64];
    size_t space_len;
} Trial;

static void trial_open(Trial *t, const char *language) {
    cetta_engine_config_t config = {sizeof(config), CETTA_EMBED_ABI_VERSION,
        language, NULL, NULL};
    *t = (Trial){0};
    assert(cetta_embed_engine_new(&config, &t->engine) == CETTA_OK);
    assert(engine_enter(t->engine, &t->scope) == CETTA_OK);
    arena_init_detached(&t->request);
    t->universe = t->engine->session.space.native.universe;
    assert(t->universe);
    /* The test keeps ids between calls and offers no safe point but its
     * own (collection_trial). */
    term_universe_collection_inhibit_enter(t->universe);
}

static void trial_close(Trial *t) {
    for (size_t i = 0u; i < t->space_len; i++) {
        space_free(t->spaces[i]);
        free(t->spaces[i]);
    }
    term_universe_collection_inhibit_leave(t->universe);
    arena_free(&t->request);
    engine_leave(t->engine, &t->scope);
    cetta_embed_engine_close(t->engine);
    cetta_embed_engine_release(t->engine);
}

static Space *trial_space(Trial *t, SpaceKind kind) {
    assert(t->space_len < sizeof(t->spaces) / sizeof(t->spaces[0]));
    Space *space = malloc(sizeof(*space));
    assert(space);
    space_init_with_universe(space, t->universe);
    space->kind = kind;
    space_set_strict(space, space_kind_plans[kind].strict);
    assert(space_match_backend_try_set(space, SPACE_ENGINE_NATIVE));
    t->spaces[t->space_len++] = space;
    return space;
}

static AtomId term(Trial *t, const char *text) {
    AtomId *ids = NULL;
    int count = parse_metta_text_ids(text, t->universe, &ids);
    assert(count == 1 && ids);
    AtomId id = ids[0];
    free(ids);
    assert(id != CETTA_ATOM_ID_NONE);
    return id;
}

static Atom *atom_of(Trial *t, const char *text) {
    Atom **forms = NULL;
    int count = parse_metta_text(text, &t->request, &forms);
    assert(count == 1 && forms);
    Atom *atom = forms[0];
    free(forms);
    return atom;
}

static void add(Trial *t, Space *space, const char *text) {
    space_add_atom_id(space, term(t, text));
}

static void check_visible_copies(Trial *t, SpaceEntry *entry, const char *expected) {
    Atom **candidates = NULL;
    CettaCount count = 0;
    assert(space_entry_candidates(entry, atom_of(t, "(seen $x)"), &candidates, &count));
    int copies[256] = {0};
    for (const char *v = expected; *v; ++v)
        ++copies[(unsigned char)*v];
    for (CettaIndex i = 0; i < count; ++i) {
        Atom *a = candidates[i];
        if (a->kind != ATOM_EXPR || a->expr.len != 2 || !atom_is_symbol(a->expr.elems[0], "seen"))
            continue;
        const char *name = atom_name_cstr(a->expr.elems[1]);
        assert(name && name[0] && !name[1]);
        if (!copies[(unsigned char)name[0]])
            fprintf(stderr, "expected %s, unexpected %s at %zu of %zu\n",
                    expected, name, (size_t)i, (size_t)count);
        assert(--copies[(unsigned char)name[0]] >= 0);
    }
    for (size_t i = 0; i < 256; ++i) {
        if (copies[i] != 0)
            fprintf(stderr, "expected %s, missing %d occurrences of %c\n",
                    expected, copies[i], (int)i);
        assert(!copies[i]);
    }
    free(candidates);
}

static void composed_read_trial(void) {
    Trial t;
    trial_open(&t, "petta");
    Space *root = trial_space(&t, SPACE_KIND_ATOM);
    Space *module = trial_space(&t, SPACE_KIND_ATOM);
    Space *extra = trial_space(&t, SPACE_KIND_ATOM);
    add(&t, root, "(seen a)");
    add(&t, module, "(seen z)");
    assert(space_mark_imported_prefix(module));
    add(&t, module, "(seen b)");
    add(&t, module, "(seen b)");
    add(&t, extra, "(seen c)");
    assert(space_add_dependency(root, module));
    SpaceEntry before, middle, after;
    assert(space_entry_open(root, &before));
    check_visible_copies(&t, &before, "abb");
    assert(space_remove(module, atom_of(&t, "(seen b)")));
    add(&t, module, "(seen x)");
    assert(space_entry_written(&before));
    assert(space_entry_open(root, &middle));
    assert(space_add_dependency(root, extra));
    add(&t, root, "(seen x)");
    assert(space_remove(module, atom_of(&t, "(seen x)")));
    assert(space_entry_open(root, &after));
    check_visible_copies(&t, &before, "abb");
    check_visible_copies(&t, &middle, "abx");
    check_visible_copies(&t, &after, "abxc");
    space_entry_close(&middle);
    space_entry_close(&before);
    space_entry_close(&after);

    /* An unheld point cannot be revived after a module write. */
    assert(space_entry_begin(root, &before));
    add(&t, extra, "(unrelated 0)");
    assert(!space_entry_reacquire(root, &before));
    assert(space_entry_open(root, &before));
    space_note_external_backend_mutation(module);
    assert(space_entry_written(&before) && space_entry_lost(&before));
    space_entry_close(&before);

    Space *own = malloc(sizeof(*own));
    assert(own && space_init_module_own_view(own, module));
    t.spaces[t.space_len++] = own;
    assert(space_entry_open(own, &before));
    assert(space_module_own_view_select(own, extra));
    assert(space_entry_open(own, &middle));
    add(&t, module, "(seen d)");
    space_module_own_view_release(own, extra);
    assert(space_entry_open(own, &after));
    check_visible_copies(&t, &before, "b");
    check_visible_copies(&t, &middle, "c");
    check_visible_copies(&t, &after, "bd");
    space_entry_close(&middle);
    space_entry_close(&before);
    space_entry_close(&after);

    Space *base = trial_space(&t, SPACE_KIND_ATOM);
    add(&t, base, "(seen a)");
    add(&t, base, "(seen b)");
    add(&t, base, "(seen c)");
    Space *overlay = malloc(sizeof(*overlay));
    assert(overlay);
    space_init_overlay(overlay, base);
    t.spaces[t.space_len++] = overlay;
    add(&t, overlay, "(seen d)");
    assert(space_entry_open(overlay, &before));
    assert(space_remove(overlay, atom_of(&t, "(seen b)")));
    assert(space_truncate64(overlay, 1));
    check_visible_copies(&t, &before, "abcd");
    /* An unreported change to the positional base must never be
     * mistaken for the original prefix. */
    assert(space_replace_occurrence(base, 0, term(&t, "(seen a)"), term(&t, "(seen e)"))
           == SPACE_REPLACE_IN_PLACE);
    assert(space_entry_written(&before) && space_entry_lost(&before));
    space_entry_close(&before);
    assert(space_entry_open(overlay, &after));
    check_visible_copies(&t, &after, "e");
    space_entry_close(&after);
    trial_close(&t);
}

static AtomId part(Trial *t, AtomId id, CettaPartPath path) {
    AtomId found = CETTA_ATOM_ID_NONE;
    assert(cetta_part_at(t->universe, id, path, &found) == CETTA_PART_OK);
    return found;
}

static AtomId edit(Trial *t, AtomId id, CettaPartPath path, AtomId replacement) {
    AtomId version = CETTA_ATOM_ID_NONE;
    assert(cetta_part_edit(t->universe, id, path, replacement, &version) ==
           CETTA_PART_OK);
    return version;
}

static uint64_t paths(Trial *t, AtomId id, AtomId needle) {
    CettaPartPathCount count = {0};
    assert(cetta_part_path_count(t->universe, id, needle, &count));
    assert(!count.overflow);
    return count.paths;
}

/* ── References the answers are compared with ────────────────────────────── */

/* Whether some path leads from TERM to NEEDLE, by following every port (the
 * elements after the head): written from the universe's own readers, for
 * terms small enough to walk as trees. */
static bool reaches(const TermUniverse *universe, AtomId from, AtomId needle) {
    if (from == needle)
        return true;
    const CettaTermHdr *header = tu_hdr(universe, from);
    if (!header || header->tag != ATOM_EXPR || tu_arity(universe, from) == 0u ||
        !tu_plain_expr(universe, from, header))
        return false;
    for (CettaExprIndex i = 1u; i < tu_arity(universe, from); i++)
        if (reaches(universe, tu_child(universe, from, i), needle))
            return true;
    return false;
}

/* The number of those paths, each walked. */
static uint64_t walked_paths(const TermUniverse *universe, AtomId from,
                             AtomId needle) {
    if (from == needle)
        return 1u;
    const CettaTermHdr *header = tu_hdr(universe, from);
    if (!header || header->tag != ATOM_EXPR || tu_arity(universe, from) == 0u ||
        !tu_plain_expr(universe, from, header))
        return 0u;
    uint64_t total = 0u;
    for (CettaExprIndex i = 1u; i < tu_arity(universe, from); i++)
        total += walked_paths(universe, tu_child(universe, from, i), needle);
    return total;
}

/* The space's containment answer for NEEDLE is exactly the positions of the
 * occurrences whose atom reaches it. */
static CettaCount check_containing(Trial *t, Space *space, AtomId needle) {
    CettaIndex *positions = NULL;
    CettaCount count = 0u;
    assert(space_containing(space, needle, &positions, &count));
    CettaCount expected = 0u;
    CettaCount length = space_length64(space);
    for (CettaIndex position = space_imported_length(space); position < length;
         position++) {
        AtomId held = space_get_atom_id_at64(space, position);
        if (!reaches(t->universe, held, needle))
            continue;
        assert(expected < count && positions[expected] == position);
        expected++;
    }
    assert(expected == count);
    free(positions);
    return count;
}

/* ── Parts and edits of terms ────────────────────────────────────────────── */

static void sharing_trial(void) {
    Trial t;
    trial_open(&t, "he");
    TermUniverse *u = t.universe;
    /* One atom with two links to one shared part ... */
    AtomId pair = tu_intern_symbol(u, symbol_intern_cstr(g_symbols, "pair"));
    AtomId shared = term(&t, "(q 1)");
    AtomId two_links[3] = {pair, shared, shared};
    AtomId linked = tu_expr_from_ids(u, two_links, 3u);
    /* ... and one with two equal parts, each built on its own. */
    AtomId q = tu_intern_symbol(u, symbol_intern_cstr(g_symbols, "q"));
    AtomId first[2] = {q, tu_intern_int(u, 1)};
    AtomId second[2] = {tu_intern_symbol(u, symbol_intern_cstr(g_symbols, "q")),
                        tu_intern_int(u, 1)};
    AtomId built[3] = {pair, tu_expr_from_ids(u, first, 2u),
                       tu_expr_from_ids(u, second, 2u)};
    AtomId apart = tu_expr_from_ids(u, built, 3u);
    /* Equal values are one term: nothing by value can tell the two. */
    assert(built[1] == shared && built[2] == shared && apart == linked);
    assert(part(&t, linked, PATH(0)) == part(&t, apart, PATH(0)));
    assert(part(&t, linked, PATH(1)) == part(&t, apart, PATH(1)));
    assert(part(&t, linked, PATH(0)) == part(&t, linked, PATH(1)));
    assert(part(&t, linked, ROOT) == linked);
    assert(paths(&t, linked, shared) == 2u && paths(&t, apart, shared) == 2u);
    assert(paths(&t, linked, tu_intern_int(u, 1)) == 2u);
    assert(paths(&t, linked, linked) == 1u && paths(&t, shared, linked) == 0u);
    /* An edit of one link leaves the other, and the term edited. */
    AtomId blue = term(&t, "blue");
    AtomId edited = edit(&t, linked, PATH(0), blue);
    assert(edited == term(&t, "(pair blue (q 1))"));
    assert(part(&t, linked, PATH(0)) == shared && part(&t, edited, PATH(1)) == shared);
    assert(edit(&t, apart, PATH(0), blue) == edited);
    /* Replacing a part by itself is the term itself; the root, the
     * replacement. */
    assert(edit(&t, linked, PATH(1), shared) == linked);
    assert(edit(&t, linked, ROOT, blue) == blue);
    /* One expression is interned for each level of the path, and no more. */
    AtomId deep = term(&t, "(a (b (c (d seed e) f) g) h)");
    size_t before = u->len;
    AtomId deep_edited = edit(&t, deep, PATH(0, 0, 0, 0), term(&t, "fresh-leaf"));
    assert(u->len - before == 1u + 4u); /* the leaf, and four ancestors */
    assert(deep_edited == term(&t, "(a (b (c (d fresh-leaf e) f) g) h)"));
    assert(part(&t, deep, PATH(0, 0, 0, 0)) == term(&t, "seed"));
    assert(part(&t, deep_edited, PATH(0, 0, 1)) == part(&t, deep, PATH(0, 0, 1)));
    /* A path that does not exist is refused, and nothing is made: a port
     * past the last, a step into a symbol, and any port of an expression
     * that is empty or its head alone. */
    AtomId empty = term(&t, "()"), lonely = term(&t, "(lonely)");
    before = u->len;
    AtomId none = shared;
    assert(cetta_part_at(u, deep, PATH(5), &none) == CETTA_PART_ABSENT);
    assert(none == CETTA_ATOM_ID_NONE);
    assert(cetta_part_at(u, deep, PATH(2), &none) == CETTA_PART_ABSENT);
    assert(cetta_part_edit(u, deep, PATH(0, 0, 9), blue, &none) == CETTA_PART_ABSENT);
    assert(cetta_part_edit(u, deep, PATH(1, 0), blue, &none) == CETTA_PART_ABSENT);
    assert(cetta_part_at(u, empty, PATH(0), &none) == CETTA_PART_ABSENT);
    assert(cetta_part_at(u, lonely, PATH(0), &none) == CETTA_PART_ABSENT);
    assert(u->len == before);
    trial_close(&t);
    puts("PASS: equal parts are one term however they were built, an edit shares everything off its path and interns one expression a level, and a path that does not exist is refused");
}

/* The path convention, and replacement without removal. */
static void convention_trial(void) {
    Trial t;
    trial_open(&t, "he");
    TermUniverse *u = t.universe;
    AtomId seeds = term(&t, "(pair seed seed)");
    AtomId pair = term(&t, "pair"), seed = term(&t, "seed");
    AtomId blue = term(&t, "blue");
    /* The head is the constructor; the ports are the elements after it,
     * from 0: tu_child's element k + 1 is port k. */
    assert(tu_arity(u, seeds) == 3u && tu_child(u, seeds, 0u) == pair);
    assert(part(&t, seeds, PATH(0)) == seed && part(&t, seeds, PATH(1)) == seed);
    assert(part(&t, seeds, PATH(0)) == tu_child(u, seeds, 1u));
    assert(part(&t, seeds, PATH(1)) == tu_child(u, seeds, 2u));
    AtomId none = seeds;
    assert(cetta_part_at(u, seeds, PATH(2), &none) == CETTA_PART_ABSENT);
    assert(edit(&t, seeds, PATH(0), blue) == term(&t, "(pair blue seed)"));
    assert(edit(&t, seeds, PATH(1), blue) == term(&t, "(pair seed blue)"));
    /* The head is no port: no path reads it, no edit replaces it, no count
     * reaches it and no containment finds it.  Every version of an
     * expression has the expression's head. */
    assert(paths(&t, seeds, seed) == 2u && paths(&t, seeds, pair) == 0u);
    assert(paths(&t, term(&t, "(seed seed (seed seed))"), seed) == 2u);
    for (CettaExprIndex port = 0u; port < 2u; port++) {
        AtomId version = edit(&t, seeds, (CettaPartPath){&port, 1u}, blue);
        assert(tu_child(u, version, 0u) == pair);
    }
    /* A head may be any atom, and is the constructor still: an expression
     * at the head is not entered, and a variable there is not replaced. */
    AtomId applied = term(&t, "((curry f a) b)");
    assert(part(&t, applied, PATH(0)) == term(&t, "b"));
    assert(cetta_part_at(u, applied, PATH(1), &none) == CETTA_PART_ABSENT);
    assert(paths(&t, applied, term(&t, "a")) == 0u);
    assert(paths(&t, applied, term(&t, "(curry f a)")) == 0u);
    assert(paths(&t, term(&t, "(h (curry f a) a)"), term(&t, "a")) == 2u);
    AtomId open = term(&t, "($head a)");
    assert(part(&t, open, PATH(0)) == term(&t, "a"));
    assert(tu_kind(u, tu_child(u, edit(&t, open, PATH(0), blue), 0u)) == ATOM_VAR);
    /* The same ports address an occurrence's atom, and decide containment. */
    Space *space = trial_space(&t, SPACE_KIND_ATOM);
    space_add_atom_id(space, seeds);
    add(&t, space, "(other seed)");
    add(&t, space, "(holds pair)");
    add(&t, space, "(seed pair)");
    space_add_atom_id(space, applied);
    CettaIndex *positions = NULL;
    CettaCount found = 0u;
    assert(space_containing(space, pair, &positions, &found));
    assert(found == 2u && positions[0] == 2u && positions[1] == 3u);
    free(positions);
    assert(space_containing(space, seed, &positions, &found));
    assert(found == 2u && positions[0] == 0u && positions[1] == 1u);
    free(positions);
    assert(check_containing(&t, space, term(&t, "curry")) == 0u);
    assert(check_containing(&t, space, term(&t, "b")) == 1u);
    CettaPartEdit first_port[1] = {{PATH(0), blue}};
    CettaPartStatus status = CETTA_PART_OK;
    AtomId version = CETTA_ATOM_ID_NONE;
    assert(space_edit_occurrence(space, 1u, CETTA_ATOM_ID_NONE, first_port, 1u, &status,
                                 &version, NULL) == SPACE_REPLACE_IN_PLACE);
    assert(version == term(&t, "(other blue)"));
    /* A part is replaced, never removed: an edit without a replacement is
     * refused, alone or in a batch, for a term and for an occurrence, and
     * nothing is made or changed. */
    size_t before = u->len;
    uint64_t revision = space_revision(space);
    assert(cetta_part_edit(u, seeds, PATH(0), CETTA_ATOM_ID_NONE, &none) == CETTA_PART_ABSENT);
    assert(none == CETTA_ATOM_ID_NONE);
    assert(cetta_part_edit(u, seeds, ROOT, CETTA_ATOM_ID_NONE, &none) == CETTA_PART_ABSENT);
    CettaPartEdit removal[2] = {{PATH(0), blue}, {PATH(1), CETTA_ATOM_ID_NONE}};
    assert(cetta_part_edit_batch(u, seeds, removal, 2u, &none) == CETTA_PART_ABSENT);
    assert(space_edit_occurrence(space, 0u, seeds, removal, 2u, &status, &version, NULL) ==
           SPACE_REPLACE_ERROR);
    assert(status == CETTA_PART_ABSENT && version == CETTA_ATOM_ID_NONE);
    assert(space_replace_occurrence(space, 0u, seeds, CETTA_ATOM_ID_NONE) == SPACE_REPLACE_ERROR);
    assert(u->len == before && space_revision(space) == revision);
    assert(space_get_atom_id_at64(space, 0u) == seeds && space_length64(space) == 5u);
    /* Every version keeps the head and the number of elements at each
     * level: replacing a part by the empty expression is a replacement,
     * not a removal. */
    AtomId deep = term(&t, "(a (b c d e) f)");
    AtomId emptied = edit(&t, deep, PATH(0, 1), term(&t, "()"));
    assert(emptied == term(&t, "(a (b c () e) f)"));
    assert(tu_arity(u, emptied) == tu_arity(u, deep));
    assert(tu_arity(u, part(&t, emptied, PATH(0))) == tu_arity(u, part(&t, deep, PATH(0))));
    CettaPartEdit several[2] = {{PATH(0, 0), blue}, {PATH(1), term(&t, "()")}};
    assert(cetta_part_edit_batch(u, deep, several, 2u, &version) == CETTA_PART_OK);
    assert(version == term(&t, "(a (b blue d e) ())"));
    assert(tu_arity(u, version) == 3u && tu_arity(u, part(&t, version, PATH(0))) == 4u);
    trial_close(&t);
    puts("PASS: an expression's head is its constructor and its other elements are its ports, from 0, for reading, editing, counting and containment; a part is replaced and never removed: an edit without a replacement is refused, and every version keeps its head and its number of elements");
}

static void batch_trial(void) {
    Trial t;
    trial_open(&t, "he");
    TermUniverse *u = t.universe;
    AtomId seeds = term(&t, "(pair seed seed)");
    AtomId blue = term(&t, "blue"), red = term(&t, "red");
    /* The positions of equal parts are not interchangeable. */
    CettaPartEdit both[2] = {{PATH(0), blue}, {PATH(1), red}};
    CettaPartEdit swapped[2] = {{PATH(1), red}, {PATH(0), blue}};
    AtomId version = CETTA_ATOM_ID_NONE, again = CETTA_ATOM_ID_NONE;
    assert(cetta_part_edit_batch(u, seeds, both, 2u, &version) == CETTA_PART_OK);
    assert(version == term(&t, "(pair blue red)"));
    assert(version != term(&t, "(pair red blue)"));
    /* The result does not depend on the order of the batch, and is the
     * result of the edits made one after another in either order. */
    assert(cetta_part_edit_batch(u, seeds, swapped, 2u, &again) == CETTA_PART_OK);
    assert(again == version);
    assert(edit(&t, edit(&t, seeds, PATH(0), blue), PATH(1), red) == version);
    assert(edit(&t, edit(&t, seeds, PATH(1), red), PATH(0), blue) == version);
    /* Paths that are apart commute, at any depth. */
    AtomId tree = term(&t, "(f (g a b) (h c (k d)) e)");
    AtomId x = term(&t, "x"), y = term(&t, "(y y)"), z = term(&t, "z");
    CettaPartEdit apart[3] = {{PATH(1, 1, 0), z}, {PATH(0, 0), x}, {PATH(0, 1), y}};
    assert(cetta_part_edit_batch(u, tree, apart, 3u, &version) == CETTA_PART_OK);
    assert(version == term(&t, "(f (g x (y y)) (h c (k z)) e)"));
    for (unsigned order = 0u; order < 6u; order++) {
        static const unsigned orders[6][3] = {{0, 1, 2}, {0, 2, 1}, {1, 0, 2},
                                              {1, 2, 0}, {2, 0, 1}, {2, 1, 0}};
        CettaPartEdit ordered[3];
        AtomId sequential = tree;
        for (unsigned i = 0u; i < 3u; i++) {
            ordered[i] = apart[orders[order][i]];
            sequential = edit(&t, sequential, ordered[i].path, ordered[i].replacement);
        }
        assert(cetta_part_edit_batch(u, tree, ordered, 3u, &again) == CETTA_PART_OK);
        assert(again == version && sequential == version);
    }
    assert(cetta_part_paths_apart(PATH(1, 1), PATH(1, 2)));
    assert(!cetta_part_paths_apart(PATH(1), PATH(1, 2)));
    assert(!cetta_part_paths_apart(PATH(1, 2), PATH(1, 2)));
    assert(!cetta_part_paths_apart(ROOT, PATH(0)));
    /* The batch interns each expression on a write path once: (g ..), (k ..),
     * (h ..) and the root. */
    AtomId tree2 = term(&t, "(f2 (g2 a b) (h2 c (k2 d)) e)");
    CettaPartEdit fresh[3] = {{PATH(1, 1, 0), z}, {PATH(0, 0), x}, {PATH(0, 1), y}};
    size_t before = u->len;
    assert(cetta_part_edit_batch(u, tree2, fresh, 3u, &version) == CETTA_PART_OK);
    assert(u->len - before == 4u);
    /* Comparable paths are refused, a path given twice among them, and a
     * batch holding a path that does not exist; nothing is made. */
    before = u->len;
    CettaPartEdit nested[2] = {{PATH(0), z}, {PATH(0, 0), x}};
    CettaPartEdit twice[2] = {{PATH(0, 0), x}, {PATH(0, 0), x}};
    CettaPartEdit rooted[2] = {{ROOT, z}, {PATH(0), x}};
    CettaPartEdit missing[2] = {{PATH(0, 0), x}, {PATH(6), z}};
    assert(cetta_part_edit_batch(u, tree, nested, 2u, &version) == CETTA_PART_COMPARABLE);
    assert(version == CETTA_ATOM_ID_NONE);
    assert(cetta_part_edit_batch(u, tree, twice, 2u, &version) == CETTA_PART_COMPARABLE);
    assert(cetta_part_edit_batch(u, tree, rooted, 2u, &version) == CETTA_PART_COMPARABLE);
    assert(cetta_part_edit_batch(u, tree, missing, 2u, &version) == CETTA_PART_ABSENT);
    assert(u->len == before);
    assert(cetta_part_edit_batch(u, tree, NULL, 0u, &version) == CETTA_PART_OK &&
           version == tree);
    trial_close(&t);
    puts("PASS: (pair seed seed) edited at both positions in one batch is (pair blue red) in either order of the batch; paths that are apart commute and are interned once a level; comparable paths are refused");
}

static void count_trial(void) {
    Trial t;
    trial_open(&t, "he");
    TermUniverse *u = t.universe;
    AtomId d = tu_intern_symbol(u, symbol_intern_cstr(g_symbols, "d"));
    AtomId leaf = term(&t, "diamond-leaf");
    AtomId level[71];
    level[0] = leaf;
    for (unsigned depth = 1u; depth <= 70u; depth++) {
        AtomId children[3] = {d, level[depth - 1u], level[depth - 1u]};
        level[depth] = tu_expr_from_ids(u, children, 3u);
        assert(level[depth] != CETTA_ATOM_ID_NONE);
    }
    /* Small diamonds agree with paths walked one by one. */
    for (unsigned depth = 0u; depth <= 12u; depth++) {
        assert(paths(&t, level[depth], leaf) == walked_paths(u, level[depth], leaf));
        assert(paths(&t, level[depth], leaf) == UINT64_C(1) << depth);
    }
    /* Depth 40 has 2^40 paths, counted by 40 sums; depth 63 is the last
     * that 64 bits count; depth 64 and depth 70 overflow. */
    CettaPartPathCount count = {0};
    assert(cetta_part_path_count(u, level[40], leaf, &count));
    assert(!count.overflow && count.paths == UINT64_C(1) << 40);
    assert(cetta_part_path_count(u, level[63], leaf, &count));
    assert(!count.overflow && count.paths == UINT64_C(1) << 63);
    assert(cetta_part_path_count(u, level[64], leaf, &count));
    assert(count.overflow && count.paths == UINT64_MAX);
    assert(cetta_part_path_count(u, level[70], leaf, &count));
    assert(count.overflow && count.paths == UINT64_MAX);
    /* Paths to an inner level; none to the head every level has, which is
     * no port; none upward. */
    assert(paths(&t, level[40], level[10]) == UINT64_C(1) << 30);
    assert(paths(&t, level[40], d) == 0u);
    assert(paths(&t, level[10], level[40]) == 0u);
    /* The space finds the diamond by its leaf without walking its paths. */
    Space *space = trial_space(&t, SPACE_KIND_ATOM);
    add(&t, space, "(other leaf)");
    space_add_atom_id(space, level[70]);
    space_add_atom_id(space, leaf);
    CettaIndex *positions = NULL;
    CettaCount found = 0u;
    assert(space_containing(space, leaf, &positions, &found));
    assert(found == 2u && positions[0] == 1u && positions[1] == 2u);
    free(positions);
    assert(space_containing(space, level[69], &positions, &found));
    assert(found == 1u && positions[0] == 1u);
    free(positions);
    /* An edit at the bottom of one side of the diamond: one of its 2^40
     * positions changes, by 40 new expressions, and the diamond is as it
     * was. */
    CettaExprIndex left[40];
    for (unsigned i = 0u; i < 40u; i++)
        left[i] = 0u;
    size_t before = u->len;
    AtomId other = term(&t, "other-leaf");
    AtomId edited = edit(&t, level[40], (CettaPartPath){left, 40u}, other);
    assert(u->len - before == 1u + 40u);
    assert(paths(&t, edited, other) == 1u);
    assert(paths(&t, edited, leaf) == (UINT64_C(1) << 40) - 1u);
    assert(paths(&t, level[40], leaf) == UINT64_C(1) << 40);
    trial_close(&t);
    puts("PASS: a diamond of depth 40 has 2^40 paths to its leaf, counted at once, depth 63 has 2^63, and depths 64 and 70 report overflow; an edit of one of them makes 40 expressions");
}

/* ── Values whose equality is not identity ───────────────────────────────── */

static Atom *evaluate_one(Trial *t, const char *text) {
    ResultSet results;
    result_set_init(&results);
    metta_eval(&t->engine->session.space, &t->request, NULL, atom_of(t, text),
               eval_get_default_fuel(), &results);
    assert(results.len == 1u);
    Atom *value = results.items[0];
    result_set_free(&results);
    return value;
}

static void equality_trial(void) {
    Trial t;
    trial_open(&t, "he");
    TermUniverse *u = t.universe;
    const CettaTermEquality *he = &cetta_term_equality_he;
    const CettaTermEquality *petta = &cetta_term_equality_petta;
    const CettaTermEquality *tcalc = &cetta_term_equality_tcalc;
    /* Numbers.  1 and 1.0 are two terms; HE holds them equal, PeTTa and
     * tcalc do not.  By identity each is itself alone. */
    AtomId numbers = term(&t, "(n 1 1.0 (m 1))");
    AtomId one = tu_intern_int(u, 1), one_float = tu_intern_float(u, 1.0);
    assert(one != one_float);
    assert(!he->identity(u, one) && he->identity(u, term(&t, "(k a \"s\")")));
    CettaPartPathCount count = {0};
    assert(paths(&t, numbers, one) == 2u && paths(&t, numbers, one_float) == 1u);
    assert(cetta_part_path_count_equal(u, he, numbers, one, &count) && count.paths == 3u);
    assert(cetta_part_path_count_equal(u, he, numbers, one_float, &count) && count.paths == 3u);
    assert(cetta_part_path_count_equal(u, petta, numbers, one, &count) && count.paths == 2u);
    assert(cetta_part_path_count_equal(u, tcalc, numbers, one_float, &count) && count.paths == 1u);
    /* A term holding a number: (m 1) is equal under HE to (m 1.0), which
     * the store does not hold. */
    assert(cetta_part_path_count_equal(u, he, numbers, term(&t, "(m 1.0)"), &count) &&
           count.paths == 1u);
    assert(paths(&t, numbers, term(&t, "(m 1.0)")) == 0u);
    /* An edit replaces what stands at its position, and nothing equal to
     * it elsewhere. */
    AtomId edited = edit(&t, numbers, PATH(1), term(&t, "two"));
    assert(edited == term(&t, "(n 1 two (m 1))"));
    /* A NaN is equal to nothing under HE, itself included; it is one term
     * each time it is stored. */
    AtomId nan = tu_intern_float(u, 0.0 / 0.0);
    AtomId holder[2] = {tu_intern_symbol(u, symbol_intern_cstr(g_symbols, "nan-holder")), nan};
    AtomId holds_nan = tu_expr_from_ids(u, holder, 2u);
    assert(paths(&t, holds_nan, nan) == 1u);
    assert(cetta_part_path_count_equal(u, he, holds_nan, nan, &count) && count.paths == 0u);
    /* The same questions of a space. */
    Space *space = trial_space(&t, SPACE_KIND_ATOM);
    space_add_atom_id(space, numbers);
    add(&t, space, "(only-float 1.0)");
    add(&t, space, "(no-number a)");
    space_add_atom_id(space, holds_nan);
    CettaIndex *positions = NULL;
    CettaCount found = 0u;
    assert(check_containing(&t, space, one) == 1u);
    assert(check_containing(&t, space, one_float) == 2u);
    assert(space_containing_equal(space, he, one, &positions, &found));
    assert(found == 2u && positions[0] == 0u && positions[1] == 1u);
    free(positions);
    assert(space_containing_equal(space, petta, one, &positions, &found));
    assert(found == 1u && positions[0] == 0u);
    free(positions);
    assert(space_containing_equal(space, he, term(&t, "(m 1.0)"), &positions, &found));
    assert(found == 1u && positions[0] == 0u);
    free(positions);
    assert(space_containing_equal(space, he, nan, &positions, &found) && found == 0u);
    assert(check_containing(&t, space, nan) == 1u);
    /* Where identity decides, the two forms are one. */
    assert(space_containing_equal(space, he, term(&t, "a"), &positions, &found));
    assert(found == 1u && positions[0] == 2u);
    free(positions);
    /* Opaque values: three states, two of them holding equal values.  Each
     * atom holding a state is kept whole, as its image: it has no record,
     * and no part of it has an id. */
    Atom *state_one = evaluate_one(&t, "(new-state 1)");
    Atom *state_two = evaluate_one(&t, "(new-state 1)");
    Atom *state_three = evaluate_one(&t, "(new-state 2)");
    assert(state_one->kind == ATOM_GROUNDED && state_one->ground.gkind == GV_STATE);
    assert(state_one->ground.ptr != state_two->ground.ptr);
    Atom *seed = atom_symbol(&t.request, "seed");
    Atom *holds = atom_symbol(&t.request, "holds");
    Space *states = trial_space(&t, SPACE_KIND_ATOM);
    space_add(states, atom_expr3(&t.request, holds, state_one, seed));
    space_add(states, atom_expr3(&t.request, holds, state_two, seed));
    space_add(states, atom_expr3(&t.request, holds, state_three, seed));
    add(&t, states, "(holds no-state seed)");
    AtomId first = space_get_atom_id_at64(states, 0u);
    AtomId second = space_get_atom_id_at64(states, 1u);
    AtomId third = space_get_atom_id_at64(states, 2u);
    /* Two states are two nodes, though they hold equal values and every
     * state shares one key. */
    assert(first != second && second != third && first != third);
    assert(!tu_hdr(u, first) && !tu_hdr(u, second) && !tu_hdr(u, third));
    uint64_t first_key = 0u, second_key = 0u, third_key = 0u;
    assert(he->key(u, first, &first_key) && he->key(u, second, &second_key) &&
           he->key(u, third, &third_key));
    assert(first_key == second_key && second_key == third_key);
    assert(check_containing(&t, states, first) == 1u);
    assert(check_containing(&t, states, second) == 1u);
    assert(space_containing(states, first, &positions, &found) && found == 1u &&
           positions[0] == 0u);
    free(positions);
    assert(space_containing(states, second, &positions, &found) && found == 1u &&
           positions[0] == 1u);
    free(positions);
    /* Only a dialect's `equal` relates them.  HE holds a state equal to
     * nothing.  PeTTa's atom_eq compares the values two states hold: it
     * finds the two holders of 1 together, and the holder of 2 alone.  The
     * shared key invited each comparison and decided none. */
    assert(space_containing_equal(states, he, first, &positions, &found) && found == 0u);
    assert(space_containing_equal(states, petta, first, &positions, &found));
    assert(found == 2u && positions[0] == 0u && positions[1] == 1u);
    free(positions);
    assert(space_containing_equal(states, petta, third, &positions, &found));
    assert(found == 1u && positions[0] == 2u);
    free(positions);
    assert(cetta_part_path_count_equal(u, petta, second, first, &count) && count.paths == 1u);
    assert(cetta_part_path_count_equal(u, petta, third, first, &count) && count.paths == 0u);
    assert(cetta_part_path_count_equal(u, he, first, first, &count) && count.paths == 0u);
    assert(paths(&t, second, first) == 0u);
    /* A path into an atom holding an opaque value is refused, through the
     * value or beside it; the atom is read and replaced whole. */
    AtomId none = first;
    assert(cetta_part_at(u, first, PATH(1), &none) == CETTA_PART_WHOLE);
    assert(none == CETTA_ATOM_ID_NONE);
    assert(cetta_part_at(u, first, PATH(1, 0), &none) == CETTA_PART_WHOLE);
    assert(cetta_part_at(u, first, PATH(2), &none) == CETTA_PART_WHOLE);
    assert(cetta_part_edit(u, first, PATH(2), term(&t, "blue"), &none) == CETTA_PART_WHOLE);
    assert(part(&t, first, ROOT) == first);
    assert(paths(&t, first, term(&t, "seed")) == 0u && paths(&t, first, first) == 1u);
    /* It cannot stand below the root of a recorded term either. */
    assert(cetta_part_edit(u, numbers, PATH(1), first, &none) == CETTA_PART_WHOLE);
    assert(edit(&t, numbers, ROOT, first) == first);
    /* Its occurrence is replaced whole, and the occurrence of the state
     * equal to it by value is untouched. */
    AtomId plain = term(&t, "(holds no-state blue)");
    assert(space_replace_occurrence(states, 0u, first, plain) == SPACE_REPLACE_IN_PLACE);
    assert(space_get_atom_id_at64(states, 0u) == plain);
    assert(space_get_atom_id_at64(states, 1u) == second);
    assert(space_get_atom_id_at64(states, 2u) == third);
    assert(check_containing(&t, states, second) == 1u);
    assert(check_containing(&t, states, term(&t, "no-state")) == 2u);
    assert(space_containing_equal(states, petta, second, &positions, &found));
    assert(found == 1u && positions[0] == 1u);
    free(positions);
    /* A carrier is recorded, and kept whole too: a list is read and
     * replaced as one part. */
    AtomId elements[2] = {term(&t, "a"), term(&t, "b")};
    AtomId list = tu_list_from_ids(u, elements, 2u, CETTA_ATOM_ID_NONE);
    assert(list != CETTA_ATOM_ID_NONE && tu_hdr(u, list) && tu_is_carrier(u, list));
    AtomId wrap[2] = {tu_intern_symbol(u, symbol_intern_cstr(g_symbols, "wrap")), list};
    AtomId wrapped = tu_expr_from_ids(u, wrap, 2u);
    assert(part(&t, wrapped, PATH(0)) == list);
    assert(cetta_part_at(u, wrapped, PATH(0, 0), &none) == CETTA_PART_WHOLE);
    assert(cetta_part_at(u, list, PATH(0), &none) == CETTA_PART_WHOLE);
    assert(edit(&t, wrapped, PATH(0), term(&t, "c")) == term(&t, "(wrap c)"));
    assert(paths(&t, wrapped, term(&t, "a")) == 0u && paths(&t, wrapped, list) == 1u);
    trial_close(&t);
    puts("PASS: by identity each term is itself; by HE's equality 1 and 1.0 are found together and a NaN or a state by nothing; two states are two nodes; a path into an atom holding an opaque value, or into a carrier, is refused");
}

/* ── The addressed rule language's conformance vectors ───────────────────── */

/* The vectors are a small JSON document: a root term, moves and swaps.  A
 * reader of just that: the value of KEY in the object [BEGIN, END), which
 * holds no nested object. */
static const char *json_value(const char *begin, const char *end, const char *key) {
    size_t length = strlen(key);
    for (const char *at = begin; at + length + 2u < end; at++) {
        if (at[0] != '"' || strncmp(at + 1, key, length) != 0 || at[length + 1u] != '"')
            continue;
        at += length + 2u;
        while (at < end && (*at == ' ' || *at == ':'))
            at++;
        return at;
    }
    return NULL;
}

/* A string value copied out (NULL for JSON null); the vectors' strings hold
 * no escapes. */
static char *json_string(const char *value) {
    assert(value);
    if (strncmp(value, "null", 4u) == 0)
        return NULL;
    assert(*value == '"');
    const char *close = strchr(value + 1, '"');
    assert(close && !memchr(value + 1, '\\', (size_t)(close - value - 1)));
    char *text = malloc((size_t)(close - value));
    assert(text);
    memcpy(text, value + 1, (size_t)(close - value - 1));
    text[close - value - 1] = '\0';
    return text;
}

static size_t json_ports(const char *value, CettaExprIndex *ports, size_t cap) {
    assert(value && *value == '[');
    size_t count = 0u;
    for (const char *at = value + 1; *at != ']';) {
        while (*at == ' ' || *at == ',')
            at++;
        if (*at == ']')
            break;
        assert(*at >= '0' && *at <= '9' && count < cap);
        char *after = NULL;
        ports[count++] = (CettaExprIndex)strtoull(at, &after, 10);
        at = after;
    }
    return count;
}

/* The next object of the array at *CURSOR: its braces in *BEGIN and *END;
 * false at the array's end. */
static bool json_next_object(const char **cursor, const char **begin, const char **end) {
    const char *at = *cursor;
    while (*at && *at != '{' && *at != ']')
        at++;
    if (*at != '{')
        return false;
    const char *close = strchr(at, '}');
    assert(close);
    *begin = at;
    *end = close;
    *cursor = close + 1;
    return true;
}

/* The vectors number ports as term_parts.h does, so their paths are followed
 * as written.  What these primitives cover of them:
 *  - swaps: two actions on (pair seed seed) beside a marker, action 0 making
 *    blue at port 0 and action 1 red at port 1.  Two different actions are
 *    one batch at ports that are apart, in either order (pair blue red),
 *    the marker untouched and found once; an action given twice is two
 *    writes of one port, and refused;
 *  - moves: the paths.  A result is the root with the part at the target
 *    path replaced and everything else shared, the source read and left as
 *    it was; an absent source port is a refusal.
 * Not covered: what a move captures at its source and supplies at its
 * target under the binders above each, which decides the part it makes and
 * the refusals of capture and of scope.  Those vectors are read, and only
 * counted. */
static void vectors_trial(const char *path) {
    FILE *file = fopen(path, "rb");
    if (!file) {
        fprintf(stderr, "cannot read the conformance vectors at %s\n", path);
        exit(2);
    }
    char *json = NULL;
    size_t length = 0u, cap = 0u;
    for (;;) {
        if (length + 4096u > cap) {
            cap = cap ? cap * 2u : 8192u;
            json = realloc(json, cap);
            assert(json);
        }
        size_t got = fread(json + length, 1u, 4096u, file);
        length += got;
        if (got < 4096u)
            break;
    }
    fclose(file);
    json[length] = '\0';
    Trial t;
    trial_open(&t, "he");
    TermUniverse *u = t.universe;
    char *root_text = json_string(json_value(json, json + length, "root"));
    assert(root_text);
    AtomId root = term(&t, root_text);
    free(root_text);
    /* The root holds one interned term at its two ports. */
    assert(part(&t, root, PATH(0)) == part(&t, root, PATH(1)));
    unsigned edits = 0u, absent = 0u, uncovered = 0u, moves = 0u;
    const char *cursor = strstr(json, "\"moves\"");
    const char *swaps_at = strstr(json, "\"swaps\"");
    assert(cursor && swaps_at && cursor < swaps_at);
    const char *begin = NULL, *end = NULL;
    while (json_next_object(&cursor, &begin, &end) && begin < swaps_at) {
        moves++;
        CettaExprIndex source[16], target[16];
        size_t source_len = json_ports(json_value(begin, end, "sourcePath"), source, 16u);
        size_t target_len = json_ports(json_value(begin, end, "targetPath"), target, 16u);
        char *expected_text = json_string(json_value(begin, end, "expected"));
        CettaPartPath source_path = {source, source_len};
        CettaPartPath target_path = {target, target_len};
        AtomId read = CETTA_ATOM_ID_NONE, written = CETTA_ATOM_ID_NONE;
        CettaPartStatus source_status = cetta_part_at(u, root, source_path, &read);
        assert(cetta_part_at(u, root, target_path, &written) == CETTA_PART_OK);
        if (source_status != CETTA_PART_OK) {
            /* A move from a port its root does not have. */
            assert(source_status == CETTA_PART_ABSENT && !expected_text);
            absent++;
        } else if (!expected_text) {
            uncovered++;
        } else {
            /* The result is the root edited at the target path alone. */
            AtomId expected = term(&t, expected_text);
            AtomId made = part(&t, expected, target_path);
            assert(edit(&t, root, target_path, made) == expected);
            assert(part(&t, expected, source_path) == read);
            assert(part(&t, expected, PATH(1)) == part(&t, root, PATH(1)));
            assert(part(&t, root, target_path) == written);
            edits++;
        }
        free(expected_text);
    }
    assert(moves == 9u && edits == 4u && absent == 1u && uncovered == 4u);
    /* Swaps. */
    AtomId seeds = term(&t, "(pair seed seed)"), marker = term(&t, "marker");
    CettaPartEdit actions[2] = {{PATH(0), term(&t, "blue")}, {PATH(1), term(&t, "red")}};
    unsigned allowed = 0u, refused = 0u;
    cursor = swaps_at;
    while (json_next_object(&cursor, &begin, &end)) {
        unsigned first = (unsigned)strtoul(json_value(begin, end, "first"), NULL, 10);
        unsigned second = (unsigned)strtoul(json_value(begin, end, "second"), NULL, 10);
        bool allow = strncmp(json_value(begin, end, "allowed"), "true", 4u) == 0;
        assert(first < 2u && second < 2u);
        Space *space = trial_space(&t, SPACE_KIND_ATOM);
        space_add_atom_id(space, seeds);
        space_add_atom_id(space, marker);
        uint64_t revision = space_revision(space);
        CettaPartEdit batch[2] = {actions[first], actions[second]};
        CettaPartStatus status = CETTA_PART_OK;
        AtomId version = CETTA_ATOM_ID_NONE;
        SpaceReplaceResult result =
            space_edit_occurrence(space, 0u, seeds, batch, 2u, &status, &version, NULL);
        if (allow) {
            assert(result == SPACE_REPLACE_IN_PLACE && status == CETTA_PART_OK);
            assert(version == term(&t, "(pair blue red)"));
            assert(space_revision(space) == revision + 1u);
            /* The same store by the two actions one after the other. */
            Space *stepwise = trial_space(&t, SPACE_KIND_ATOM);
            space_add_atom_id(stepwise, seeds);
            space_add_atom_id(stepwise, marker);
            assert(space_edit_occurrence(stepwise, 0u, seeds, &actions[first], 1u, &status,
                                         NULL, NULL) == SPACE_REPLACE_IN_PLACE);
            assert(space_edit_occurrence(stepwise, 0u, CETTA_ATOM_ID_NONE, &actions[second],
                                         1u, &status, NULL, NULL) == SPACE_REPLACE_IN_PLACE);
            assert(space_get_atom_id_at64(stepwise, 0u) == version);
            assert(space_get_atom_id_at64(stepwise, 1u) == marker);
            allowed++;
        } else {
            assert(result == SPACE_REPLACE_ERROR && status == CETTA_PART_COMPARABLE);
            assert(space_revision(space) == revision);
            assert(space_get_atom_id_at64(space, 0u) == seeds);
            refused++;
        }
        /* The marker is read, found once, and untouched. */
        assert(space_length64(space) == 2u && space_get_atom_id_at64(space, 1u) == marker);
        CettaIndex *positions = NULL;
        CettaCount found = 0u;
        assert(space_containing(space, marker, &positions, &found));
        assert(found == 1u && positions[0] == 1u);
        free(positions);
    }
    assert(allowed == 2u && refused == 2u);
    trial_close(&t);
    free(json);
    printf("PASS: conformance vectors, their paths as written: %u swaps of different actions give (pair blue red) in either order with the marker untouched, and %u of one action twice are refused; of %u moves, %u results are the root edited at the target path alone and %u is refused for an absent port; not covered: the part each of those %u makes from what it captures and supplies under binders, and %u refusals of capture and scope\n",
           allowed, refused, moves, edits, absent, edits, uncovered);
}

/* ── Replacing an occurrence's atom ──────────────────────────────────────── */

/* Whether the occurrences S's match index offers for PATTERN, and its exact
 * index, are those a scan finds. */
static void check_indexes(Trial *t, Space *space, const char *pattern_text) {
    Atom *pattern = atom_of(t, pattern_text);
    CettaCount length = space_length64(space);
    CettaCount scanned = 0u;
    for (CettaIndex position = 0u; position < length; position++) {
        Bindings bindings;
        bindings_init(&bindings);
        if (match_atoms(pattern, space_get_at64(space, position), &bindings, &t->request))
            scanned++;
        bindings_free(&bindings);
    }
    CettaIndex *candidates = NULL;
    CettaIndex offered = space_match_candidates64(space, pattern, &candidates);
    CettaCount matched = 0u;
    for (CettaIndex i = 0u; i < offered; i++) {
        Atom *candidate = space_match_candidate_at64(space, candidates[i]);
        Bindings bindings;
        bindings_init(&bindings);
        if (candidate && match_atoms(pattern, candidate, &bindings, &t->request))
            matched++;
        bindings_free(&bindings);
    }
    free(candidates);
    assert(matched == scanned);
    if (!atom_has_vars(pattern)) {
        CettaIndex *exact = NULL;
        CettaIndex exact_len = space_exact_match_indices64(space, pattern, &exact);
        assert(exact_len == scanned);
        for (CettaIndex i = 0u; i < exact_len; i++)
            assert(atom_eq(space_get_at64(space, exact[i]), pattern));
        free(exact);
        assert(space_contains_exact(space, pattern) == (scanned != 0u));
    }
}

static void check_all_indexes(Trial *t, Space *space) {
    static const char *const patterns[] = {
        "(job a)", "(job b)", "(job c)", "(pair seed seed)", "(pair blue seed)",
        "(pair blue red)", "(job $x)", "(pair $x seed)", "(pair $x $y)", "$any",
        "(pair blue $y)", "(edge 1 2)", "(edge $x 2)", "(late 1)",
    };
    for (size_t i = 0u; i < sizeof(patterns) / sizeof(patterns[0]); i++)
        check_indexes(t, space, patterns[i]);
}

static void expect_sequence(Trial *t, Space *space, const char *const *atoms,
                            size_t count) {
    assert(space_length64(space) == count);
    for (size_t i = 0u; i < count; i++)
        assert(space_get_atom_id_at64(space, i) == term(t, atoms[i]));
}

static void replace_trial(SpaceKind kind) {
    Trial t;
    trial_open(&t, "he");
    Space *space = trial_space(&t, kind);
    bool set = kind == SPACE_KIND_SET;
    /* Two occurrences share one atom, among siblings (a set holds it
     * once). */
    const char *before[6] = {"(pair seed seed)", "(job a)",
                             set ? "(pair seed other)" : "(pair seed seed)",
                             "(job b)", "(job a b)", "(job c)"};
    for (size_t i = 0u; i < 6u; i++)
        add(&t, space, before[i]);
    assert(space->containment == NULL);
    /* Readers that began before the write: the indexes built, an entry
     * read, and a cursor pinned to the occurrences. */
    check_all_indexes(&t, space);
    SpaceEntry entry = {0};
    assert(space_entry_open(space, &entry));
    SpaceOccurrenceCursor cursor;
    assert(space_occurrence_cursor_init(space, atom_of(&t, "(pair $x $y)"), &cursor));
    uint64_t revision = space_revision(space);
    uint64_t prefix = space_prefix_epoch(space);
    uint64_t equations = space_equation_revision(space);
    AtomId old = term(&t, "(pair seed seed)");
    CettaPartEdit to_blue[1] = {{PATH(0), term(&t, "blue")}};
    /* A stale expectation changes nothing. */
    assert(space_replace_occurrence(space, 0u, term(&t, "(job a)"), old) == SPACE_REPLACE_STALE);
    assert(space_replace_occurrence(space, 0u, old, old) == SPACE_REPLACE_UNCHANGED);
    assert(space_replace_occurrence(space, 99u, CETTA_ATOM_ID_NONE, old) == SPACE_REPLACE_ABSENT);
    CettaPartStatus status = CETTA_PART_OK;
    CettaPartEdit bad[1] = {{PATH(0, 3), term(&t, "blue")}};
    assert(space_edit_occurrence(space, 0u, old, bad, 1u, &status, NULL, NULL) == SPACE_REPLACE_ERROR);
    assert(status == CETTA_PART_ABSENT);
    assert(space_revision(space) == revision && space_prefix_epoch(space) == prefix);
    expect_sequence(&t, space, before, 6u);
    /* The occurrence at 0 is edited where it stands. */
    AtomId version = CETTA_ATOM_ID_NONE;
    assert(space_edit_occurrence(space, 0u, old, to_blue, 1u, &status, &version, NULL) ==
           SPACE_REPLACE_IN_PLACE);
    assert(status == CETTA_PART_OK && version == term(&t, "(pair blue seed)"));
    const char *after[6] = {"(pair blue seed)", before[1], before[2], before[3],
                            before[4], before[5]};
    expect_sequence(&t, space, after, 6u);
    /* One publication: one revision, a new prefix epoch, and no rule or
     * declaration touched. */
    assert(space_revision(space) == revision + 1u);
    assert(space_prefix_epoch(space) != prefix);
    assert(space_equation_revision(space) == equations);
    check_all_indexes(&t, space);
    /* The reader that began before reads the space as it stood. */
    assert(space_entry_written(&entry));
    assert(space_entry_added(&entry, old) == -1 && space_entry_added(&entry, version) == 1);
    assert(space_entry_added(&entry, term(&t, "(job a)")) == 0);
    space_entry_close(&entry);
    /* The cursor lends the occurrences it captured (candidates: it does not
     * match): the replaced one as it was, and the new version nowhere. */
    CettaIndex logical = 0u;
    Atom *lent = NULL;
    size_t old_lent = 0u, new_lent = 0u;
    while (space_occurrence_cursor_next(&cursor, &logical, &lent) ==
           SPACE_OCCURRENCE_CURSOR_ITEM) {
        old_lent += atom_eq(lent, atom_of(&t, "(pair seed seed)")) ? 1u : 0u;
        new_lent += atom_eq(lent, atom_of(&t, "(pair blue seed)")) ? 1u : 0u;
    }
    assert(old_lent == (set ? 1u : 2u) && new_lent == 0u);
    space_occurrence_cursor_release(&cursor);
    /* Both positions of the other pair in one batch, then a whole atom. */
    CettaPartEdit both[2] = {{PATH(1), term(&t, "red")}, {PATH(0), term(&t, "blue")}};
    assert(space_edit_occurrence(space, 2u, CETTA_ATOM_ID_NONE, both, 2u, &status, &version,
                                 NULL) == SPACE_REPLACE_IN_PLACE);
    assert(version == term(&t, "(pair blue red)"));
    assert(space_replace_occurrence(space, 5u, term(&t, "(job c)"), term(&t, "(late 1)")) ==
           SPACE_REPLACE_IN_PLACE);
    const char *last[6] = {"(pair blue seed)", before[1], "(pair blue red)", before[3],
                           before[4], "(late 1)"};
    expect_sequence(&t, space, last, 6u);
    check_all_indexes(&t, space);
    /* A rule comes and goes in place: the equation projection follows. */
    AtomId rule = term(&t, "(= (answer) 42)");
    assert(space_replace_occurrence(space, 3u, term(&t, "(job b)"), rule) == SPACE_REPLACE_IN_PLACE);
    assert(space_equation_revision(space) != equations);
    QueryResults results;
    query_results_init(&results);
    query_equations(space, atom_of(&t, "(answer)"), &t.request, &results);
    assert(results.len == 1u);
    query_results_free(&results);
    assert(space_get_atom_id_at64(space, 3u) == rule);
    assert(space_replace_occurrence(space, 3u, rule, term(&t, "(job b)")) == SPACE_REPLACE_IN_PLACE);
    query_results_init(&results);
    query_equations(space, atom_of(&t, "(answer)"), &t.request, &results);
    assert(results.len == 0u);
    query_results_free(&results);
    const char *restored[6] = {"(pair blue seed)", before[1], "(pair blue red)", "(job b)",
                               before[4], "(late 1)"};
    expect_sequence(&t, space, restored, 6u);
    check_all_indexes(&t, space);
    /* After removals by position, which leave marks, the logical position
     * still names the occurrence. */
    CettaIndex gone = 1u;
    if (space_remove_logical_positions(space, &gone, 1u)) {
        assert(space_replace_occurrence(space, 1u, term(&t, "(pair blue red)"),
                                        term(&t, "(pair red blue)")) == SPACE_REPLACE_IN_PLACE);
        const char *marked[5] = {"(pair blue seed)", "(pair red blue)", "(job b)",
                                 before[4], "(late 1)"};
        expect_sequence(&t, space, marked, 5u);
        check_all_indexes(&t, space);
    }
    trial_close(&t);
}

/* The occurrences a substitution query of S offers for PATTERN are those a
 * scan finds unifiable. */
static void check_substitution(Trial *t, Space *space, const char *pattern_text) {
    Atom *pattern = atom_of(t, pattern_text);
    CettaCount length = space_length64(space);
    CettaCount scanned = 0u;
    for (CettaIndex position = 0u; position < length; position++) {
        Bindings bindings;
        bindings_init(&bindings);
        if (match_atoms(pattern, space_get_at64(space, position), &bindings, &t->request))
            scanned++;
        bindings_free(&bindings);
    }
    SubstMatchSet offered;
    smset_init(&offered);
    space_subst_query(space, &t->request, pattern, &offered);
    CettaCount matched = 0u;
    for (CettaIndex i = 0u; i < offered.len; i++) {
        Bindings bindings;
        bindings_init(&bindings);
        if (match_atoms(pattern, space_get_at64(space, offered.items[i].atom_idx),
                        &bindings, &t->request))
            matched++;
        bindings_free(&bindings);
    }
    smset_free(&offered);
    assert(matched == scanned);
}

/* The bags in which each index was built before the replacements, and so
 * followed them. */
static unsigned g_followed_trie, g_followed_exact, g_followed_tree,
    g_followed_heads, g_followed_positions;

/* A space large enough that its readers build their indexes: after an
 * occurrence is replaced in a bag, each index has followed the occurrence
 * where it stands, kept and not built again, and answers as a scan does. */
static void index_follow_trial(SpaceKind kind) {
    Trial t;
    trial_open(&t, "he");
    Space *space = trial_space(&t, kind);
    if (space->strict)
        space_set_strict(space, false);
    for (int i = 0; i < 40; i++) {
        char text[64];
        snprintf(text, sizeof(text), "(fill %d %d)", i % 10, i % 4);
        add(&t, space, text);
    }
    add(&t, space, "(pair seed seed)");
    add(&t, space, "(job a)");
    add(&t, space, "(pair seed seed)");
    add(&t, space, "(job b)");
    static const char *const patterns[] = {
        "(fill 5 1)", "(fill 5 9)", "(fill 5 $y)", "(fill $x 1)", "(fill $x 9)",
        "(fill $x $y)", "(pair $x seed)", "(pair blue seed)", "(job $x)", "$any",
        "(fill 7 3)", "(late $x)",
    };
    size_t pattern_count = sizeof(patterns) / sizeof(patterns[0]);
    SpaceMatchNativeState *native = &space->match_backend.native;
    /* Build: the match trie, the substitution tree, the exact index, a
     * position index of the first column, and the head index. */
    space_match_native_ensure_trie(space);
    for (size_t i = 0u; i < pattern_count; i++)
        check_indexes(&t, space, patterns[i]);
    /* The substitution tree is built once its queries have paid for it. */
    for (int round = 0; round < 16 && !native->stree; round++)
        for (size_t i = 0u; i < pattern_count; i++)
            check_substitution(&t, space, patterns[i]);
    CettaIndex *offered = NULL;
    CettaIndex offered_len = 0u;
    bool prefix_built = space_path_index_prefix_candidates(
        space, atom_of(&t, "(fill 5 $y)"), true, &offered, &offered_len);
    free(offered);
    offered = NULL;
    bool head_built = space_head_index_prepare(space) != NULL;
    bool bag = space_plan(space)->laws == SPACE_LAWS_BAG;
    assert(native->match_trie && !native->match_trie_dirty);
    bool tree_built = native->stree && !native->stree_dirty;
    bool exact_built = !space->native.exact_idx_dirty;
    DiscNode *trie = native->match_trie;
    SubstTree *tree = native->stree;
    CettaSpaceHeadIndex *heads = native->head_index;
    CettaSpacePathIndex *positions_index = native->path_indexes;
    /* Replace three occurrences where they stand: a part edited, a whole
     * atom, and one of two equal copies. */
    CettaPartEdit column[1] = {{PATH(1), tu_intern_int(t.universe, 9)}};
    CettaPartStatus status = CETTA_PART_OK;
    AtomId held = space_get_atom_id_at64(space, 5u);
    assert(held == term(&t, "(fill 5 1)"));
    assert(space_edit_occurrence(space, 5u, held, column, 1u, &status, NULL, NULL) ==
           SPACE_REPLACE_IN_PLACE);
    assert(space_replace_occurrence(space, 17u, term(&t, "(fill 7 1)"), term(&t, "(late 7)")) ==
           SPACE_REPLACE_IN_PLACE);
    assert(space_replace_occurrence(space, 42u, term(&t, "(pair seed seed)"),
                                    term(&t, "(pair blue seed)")) == SPACE_REPLACE_IN_PLACE);
    assert(space_length64(space) == 44u);
    assert(space_get_atom_id_at64(space, 5u) == term(&t, "(fill 5 9)"));
    assert(space_get_atom_id_at64(space, 17u) == term(&t, "(late 7)"));
    assert(space_get_atom_id_at64(space, 40u) == term(&t, "(pair seed seed)"));
    assert(space_get_atom_id_at64(space, 42u) == term(&t, "(pair blue seed)"));
    if (bag) {
        /* Followed, not built again: the same trie, tree and indexes. */
        assert(native->match_trie == trie && !native->match_trie_dirty);
        assert(!tree_built || (native->stree == tree && !native->stree_dirty));
        assert(!exact_built || !space->native.exact_idx_dirty);
        assert(!head_built || native->head_index == heads);
        assert(!prefix_built || native->path_indexes == positions_index);
        g_followed_trie++;
        g_followed_exact += exact_built ? 1u : 0u;
        g_followed_tree += tree_built ? 1u : 0u;
        g_followed_heads += head_built ? 1u : 0u;
        g_followed_positions += prefix_built ? 1u : 0u;
    }
    for (size_t i = 0u; i < pattern_count; i++) {
        check_indexes(&t, space, patterns[i]);
        check_substitution(&t, space, patterns[i]);
    }
    if (prefix_built) {
        /* The position index of the first column answers the edited
         * occurrence under its key still, among the fives. */
        offered_len = 0u;
        bool served = space_path_index_prefix_candidates(
            space, atom_of(&t, "(fill 5 $y)"), false, &offered, &offered_len);
        assert(served || !bag);
        bool found = false;
        for (CettaIndex i = 0u; served && i < offered_len; i++)
            found = found || offered[i] == 5u;
        assert(!served || found);
        free(offered);
    }
    if (head_built && native->head_index) {
        SymbolId late = symbol_intern_cstr(g_symbols, "late");
        CettaIndex *headed = NULL;
        CettaCount head_count = 0u;
        assert(space_head_index_select_heads(native->head_index, &late, 1u, 44u,
                                             &headed, &head_count));
        bool found = false;
        for (CettaCount i = 0u; i < head_count; i++)
            found = found || headed[i] == 17u;
        assert(found);
        free(headed);
    }
    assert(check_containing(&t, space, term(&t, "blue")) == 1u);
    assert(check_containing(&t, space, term(&t, "(late 7)")) == 1u);
    trial_close(&t);
}

static void replace_other_trial(void) {
    Trial t;
    trial_open(&t, "he");
    /* A set that holds the new version already: the make adds nothing, and
     * the occurrence only leaves. */
    Space *set = trial_space(&t, SPACE_KIND_SET);
    add(&t, set, "(pair seed seed)");
    add(&t, set, "(job a)");
    add(&t, set, "(pair blue seed)");
    assert(space_replace_occurrence(set, 0u, term(&t, "(pair seed seed)"),
                                    term(&t, "(pair blue seed)")) == SPACE_REPLACE_MOVED);
    const char *left[2] = {"(job a)", "(pair blue seed)"};
    expect_sequence(&t, set, left, 2u);
    /* An overlay takes and makes: its base is untouched. */
    Space *base = trial_space(&t, SPACE_KIND_ATOM);
    add(&t, base, "(pair seed seed)");
    add(&t, base, "(job a)");
    Space *overlay = malloc(sizeof(*overlay));
    assert(overlay);
    space_init_overlay(overlay, base);
    t.spaces[t.space_len++] = overlay;
    assert(space_replace_occurrence(overlay, 0u, term(&t, "(pair seed seed)"),
                                    term(&t, "(pair blue seed)")) == SPACE_REPLACE_MOVED);
    const char *seen[2] = {"(job a)", "(pair blue seed)"};
    const char *kept[2] = {"(pair seed seed)", "(job a)"};
    expect_sequence(&t, overlay, seen, 2u);
    expect_sequence(&t, base, kept, 2u);
    assert(check_containing(&t, overlay, term(&t, "blue")) == 1u);
    assert(check_containing(&t, base, term(&t, "blue")) == 0u);
    /* A PathMap engine, where the build has one, takes and makes too: its
     * trie lists what it holds in its own order. */
    Space *pathmap = trial_space(&t, SPACE_KIND_ATOM);
    bool has_pathmap = space_match_backend_try_set(pathmap, SPACE_ENGINE_PATHMAP);
    if (has_pathmap) {
        add(&t, pathmap, "(pair seed seed)");
        add(&t, pathmap, "(job a)");
        add(&t, pathmap, "(job b)");
        AtomId old = term(&t, "(pair seed seed)"), fresh = term(&t, "(pair blue seed)");
        CettaIndex at = 0u;
        while (at < space_length64(pathmap) && space_get_atom_id_at64(pathmap, at) != old)
            at++;
        assert(at < space_length64(pathmap));
        assert(space_replace_occurrence(pathmap, at, old, fresh) == SPACE_REPLACE_MOVED);
        assert(space_length64(pathmap) == 3u);
        size_t kept = 0u, made = 0u;
        for (CettaIndex i = 0u; i < 3u; i++) {
            AtomId held = space_get_atom_id_at64(pathmap, i);
            assert(held != old);
            made += held == fresh ? 1u : 0u;
            kept += held == term(&t, "(job a)") || held == term(&t, "(job b)") ? 1u : 0u;
        }
        assert(made == 1u && kept == 2u);
        assert(check_containing(&t, pathmap, term(&t, "blue")) == 1u);
    }
    /* Facts a relation keeps are occurrences like any other. */
    Space *dense = trial_space(&t, SPACE_KIND_ATOM);
    dense->dense_from_first = true;
    add(&t, dense, "(job a)");
    for (int i = 0; i < 40; i++) {
        char text[64];
        snprintf(text, sizeof(text), "(edge %d %d)", i, i + 1);
        add(&t, dense, text);
    }
    assert(space_length64(dense) == 41u);
    AtomId held = space_get_atom_id_at64(dense, 7u);
    assert(space_replace_occurrence(dense, 7u, held, term(&t, "(edge seven seven)")) ==
           SPACE_REPLACE_IN_PLACE);
    assert(space_length64(dense) == 41u);
    assert(space_get_atom_id_at64(dense, 7u) == term(&t, "(edge seven seven)"));
    assert(check_containing(&t, dense, term(&t, "seven")) == 1u);
    assert(check_containing(&t, dense, tu_intern_int(t.universe, 3)) == 2u);
    check_indexes(&t, dense, "(edge $x 2)");
    check_indexes(&t, dense, "(edge seven $y)");
    /* Taking one of two occurrences that share an atom leaves the other and
     * every sibling. */
    Space *bag = trial_space(&t, SPACE_KIND_ATOM);
    add(&t, bag, "(pair seed seed)");
    add(&t, bag, "(job a)");
    add(&t, bag, "(pair seed seed)");
    add(&t, bag, "(job b)");
    assert(space_remove_atom_id(bag, term(&t, "(pair seed seed)")));
    assert(space_length64(bag) == 3u);
    assert(check_containing(&t, bag, term(&t, "seed")) == 1u);
    assert(check_containing(&t, bag, term(&t, "(job a)")) == 1u);
    assert(check_containing(&t, bag, term(&t, "b")) == 1u);
    trial_close(&t);
    printf("PASS: a set that holds the new version only loses the occurrence, an overlay takes and makes over an untouched base%s, a relation's fact is replaced as any occurrence, and a take leaves the other copy and every sibling\n",
           has_pathmap ? ", a PathMap space takes and makes" : " (this build has no PathMap engine)");
}

/* A map holds one atom for each key, an expression's first element, in the
 * order the keys came (space.h, SPACE_KIND_MAP).  A version that keeps the
 * replaced atom's key stays where the atom stood, and the key index follows;
 * a version of another key is a take and a make, the make adding it as the
 * map adds an atom. */
static void replace_map_trial(void) {
    Trial t;
    trial_open(&t, "he");
    Space *map = trial_space(&t, SPACE_KIND_MAP);
    add(&t, map, "(k 1)");
    add(&t, map, "(j 2)");
    add(&t, map, "(m 3)");
    AtomId k = term(&t, "k"), j = term(&t, "j"), m = term(&t, "m"), n = term(&t, "n");
    assert(space_map_atom_of_key(map, k) == term(&t, "(k 1)"));
    /* The same key: in place, and the key finds the new version. */
    assert(space_replace_occurrence(map, 0u, term(&t, "(k 1)"), term(&t, "(k 9)")) ==
           SPACE_REPLACE_IN_PLACE);
    const char *kept[3] = {"(k 9)", "(j 2)", "(m 3)"};
    expect_sequence(&t, map, kept, 3u);
    assert(space_map_atom_of_key(map, k) == term(&t, "(k 9)"));
    check_indexes(&t, map, "(k $x)");
    check_indexes(&t, map, "(k 9)");
    check_indexes(&t, map, "(k 1)");
    /* Another atom's key, under refuse: refused before the take, nothing
     * changed. */
    space_match_backend_clear_error();
    assert(space_replace_occurrence(map, 1u, term(&t, "(j 2)"), term(&t, "(m 4)")) ==
           SPACE_REPLACE_ERROR);
    assert(space_match_backend_last_error_code() == SPACE_MATCH_BACKEND_ERROR_DUPLICATE_KEY);
    space_match_backend_clear_error();
    expect_sequence(&t, map, kept, 3u);
    assert(space_map_atom_of_key(map, j) == term(&t, "(j 2)"));
    assert(space_map_atom_of_key(map, m) == term(&t, "(m 3)"));
    /* A key no atom holds: the take and the make, the new key last. */
    assert(space_replace_occurrence(map, 1u, term(&t, "(j 2)"), term(&t, "(n 5)")) ==
           SPACE_REPLACE_MOVED);
    const char *moved[3] = {"(k 9)", "(m 3)", "(n 5)"};
    expect_sequence(&t, map, moved, 3u);
    assert(space_map_atom_of_key(map, j) == CETTA_ATOM_ID_NONE);
    assert(space_map_atom_of_key(map, n) == term(&t, "(n 5)"));
    /* The key held by the version itself: the make adds nothing, and the
     * occurrence only leaves. */
    assert(space_replace_occurrence(map, 0u, term(&t, "(k 9)"), term(&t, "(m 3)")) ==
           SPACE_REPLACE_MOVED);
    const char *left[2] = {"(m 3)", "(n 5)"};
    expect_sequence(&t, map, left, 2u);
    assert(space_map_atom_of_key(map, k) == CETTA_ATOM_ID_NONE);
    assert(check_containing(&t, map, tu_intern_int(t.universe, 5)) == 1u);
    /* Under replace, the make takes the place of the atom of its key. */
    Space *replacing = trial_space(&t, SPACE_KIND_MAP);
    space_set_map_policy(replacing, SPACE_MAP_REPLACE);
    add(&t, replacing, "(k 1)");
    add(&t, replacing, "(j 2)");
    add(&t, replacing, "(m 3)");
    assert(space_replace_occurrence(replacing, 1u, term(&t, "(j 2)"), term(&t, "(m 4)")) ==
           SPACE_REPLACE_MOVED);
    const char *replaced[2] = {"(k 1)", "(m 4)"};
    expect_sequence(&t, replacing, replaced, 2u);
    assert(space_map_atom_of_key(replacing, m) == term(&t, "(m 4)"));
    assert(space_map_atom_of_key(replacing, j) == CETTA_ATOM_ID_NONE);
    assert(check_containing(&t, replacing, tu_intern_int(t.universe, 4)) == 1u);
    trial_close(&t);
    puts("PASS: in a map a version of the replaced atom's key stays where the atom stood and the key finds it; a version of another atom's key is refused before anything is taken under refuse and takes that atom's place under replace; a new key comes last");
}

/* What an edit's write did with its version, as space_edit_occurrence
 * reports it for an undo: nothing to take back but the edit where the
 * occurrence stays (SPACE_MAKE_ADDS); where it moves, a set that holds the
 * version already adds nothing (SPACE_MAKE_HOLDS), and a map makes a
 * version of another key as it adds an atom: last where no atom holds the
 * key, nothing where the version holds it, and, under replace, in the place
 * of the atom that holds it (SPACE_MAKE_DISPLACES, naming that atom).  A
 * write the map refuses reports nothing. */
static void edit_make_trial(void) {
    Trial t;
    trial_open(&t, "he");
    CettaPartStatus status = CETTA_PART_OK;
    SpaceMake made = {SPACE_MAKE_DISPLACES, CETTA_ATOM_ID_NONE};
    CettaPartEdit to_blue[1] = {{PATH(0), term(&t, "blue")}};
    CettaPartEdit to_red[1] = {{PATH(0), term(&t, "red")}};
    Space *set = trial_space(&t, SPACE_KIND_SET);
    add(&t, set, "(pair seed seed)");
    add(&t, set, "(job a)");
    add(&t, set, "(pair red seed)");
    assert(space_edit_occurrence(set, 0u, term(&t, "(pair seed seed)"), to_blue, 1u,
                                 &status, NULL, &made) == SPACE_REPLACE_IN_PLACE);
    assert(made.effect == SPACE_MAKE_ADDS && made.displaced == CETTA_ATOM_ID_NONE);
    made = (SpaceMake){SPACE_MAKE_DISPLACES, CETTA_ATOM_ID_NONE};
    assert(space_edit_occurrence(set, 0u, term(&t, "(pair blue seed)"), to_red, 1u,
                                 &status, NULL, &made) == SPACE_REPLACE_MOVED);
    assert(made.effect == SPACE_MAKE_HOLDS);
    const char *set_left[2] = {"(job a)", "(pair red seed)"};
    expect_sequence(&t, set, set_left, 2u);

    Space *map = trial_space(&t, SPACE_KIND_MAP);
    add(&t, map, "(k 1)");
    add(&t, map, "(j 2)");
    add(&t, map, "(m 3)");
    CettaPartEdit to_n5[1] = {{ROOT, term(&t, "(n 5)")}};
    CettaPartEdit to_m3[1] = {{ROOT, term(&t, "(m 3)")}};
    CettaPartEdit to_n6[1] = {{ROOT, term(&t, "(n 6)")}};
    made = (SpaceMake){SPACE_MAKE_DISPLACES, CETTA_ATOM_ID_NONE};
    assert(space_edit_occurrence(map, 1u, term(&t, "(j 2)"), to_n5, 1u, &status, NULL,
                                 &made) == SPACE_REPLACE_MOVED);
    assert(made.effect == SPACE_MAKE_ADDS);
    assert(space_edit_occurrence(map, 0u, term(&t, "(k 1)"), to_m3, 1u, &status, NULL,
                                 &made) == SPACE_REPLACE_MOVED);
    assert(made.effect == SPACE_MAKE_HOLDS);
    made = (SpaceMake){SPACE_MAKE_DISPLACES, CETTA_ATOM_ID_NONE};
    space_match_backend_clear_error();
    assert(space_edit_occurrence(map, 0u, term(&t, "(m 3)"), to_n6, 1u, &status, NULL,
                                 &made) == SPACE_REPLACE_ERROR);
    space_match_backend_clear_error();
    assert(made.effect == SPACE_MAKE_ADDS);
    const char *map_left[2] = {"(m 3)", "(n 5)"};
    expect_sequence(&t, map, map_left, 2u);

    Space *replacing = trial_space(&t, SPACE_KIND_MAP);
    space_set_map_policy(replacing, SPACE_MAP_REPLACE);
    add(&t, replacing, "(k 1)");
    add(&t, replacing, "(j 2)");
    add(&t, replacing, "(m 3)");
    CettaPartEdit to_m4[1] = {{ROOT, term(&t, "(m 4)")}};
    assert(space_edit_occurrence(replacing, 1u, term(&t, "(j 2)"), to_m4, 1u, &status,
                                 NULL, &made) == SPACE_REPLACE_MOVED);
    assert(made.effect == SPACE_MAKE_DISPLACES && made.displaced == term(&t, "(m 3)"));
    const char *replaced[2] = {"(k 1)", "(m 4)"};
    expect_sequence(&t, replacing, replaced, 2u);
    trial_close(&t);
    puts("PASS: an edit reports what its write did with the version: nothing to take back where the occurrence stays; where it moves, a set that held the version added nothing, and a map added it, held it already, or put it in the place of the atom of its key, which it names");
}

/* ── Containment through adds, removes and edits ─────────────────────────── */

static uint64_t g_random = UINT64_C(0x2545f4914f6cdd1d);
static uint64_t random_next(void) {
    g_random ^= g_random << 13;
    g_random ^= g_random >> 7;
    g_random ^= g_random << 17;
    return g_random;
}

/* A small term over a small alphabet, so that parts are shared widely. */
static AtomId random_term(Trial *t, unsigned depth) {
    static const char *const leaves[] = {"a", "b", "c", "1", "2", "1.0", "\"s\"", "$x", "f", "g"};
    if (depth == 0u || random_next() % 4u == 0u)
        return term(t, leaves[random_next() % (sizeof(leaves) / sizeof(leaves[0]))]);
    AtomId children[4];
    CettaExprLen length = 1u + (CettaExprLen)(random_next() % 4u);
    for (CettaExprLen i = 0u; i < length; i++)
        children[i] = random_term(t, depth - 1u);
    AtomId made = tu_expr_from_ids(t->universe, children, length);
    assert(made != CETTA_ATOM_ID_NONE);
    return made;
}

static void check_needles(Trial *t, Space *space, const AtomId *needles, size_t count) {
    for (size_t i = 0u; i < count; i++)
        (void)check_containing(t, space, needles[i]);
}

static void containment_trial(SpaceKind kind, uint64_t seed) {
    Trial t;
    trial_open(&t, "he");
    g_random = seed;
    Space *space = trial_space(&t, kind);
    AtomId needles[24];
    for (size_t i = 0u; i < 24u; i++)
        needles[i] = random_term(&t, (unsigned)(i % 3u));
    /* Never asked, the space keeps no index and no write tends one. */
    for (int i = 0; i < 40; i++)
        space_add_atom_id(space, random_term(&t, 3u));
    assert(space->containment == NULL);
    SpaceContainmentInfo info;
    space_containment_info(space, &info);
    assert(info.nodes == 0u && info.bytes == 0u && info.builds == 0u);
    check_needles(&t, space, needles, 24u);
    space_containment_info(space, &info);
    assert(info.builds == 1u && info.nodes != 0u);
    for (int step = 0; step < 600; step++) {
        CettaCount length = space_length64(space);
        unsigned choice = (unsigned)(random_next() % 10u);
        if (choice < 4u || length < 4u) {
            space_add_atom_id(space, random_term(&t, 3u));
        } else if (choice < 6u) {
            AtomId held = space_get_atom_id_at64(space, random_next() % length);
            (void)space_remove_atom_id(space, held);
        } else if (choice < 7u) {
            CettaIndex position = random_next() % length;
            (void)space_remove_logical_positions(space, &position, 1u);
        } else if (choice < 9u) {
            /* An edit of a part where the atom has one, else of the whole. */
            CettaIndex position = random_next() % length;
            AtomId held = space_get_atom_id_at64(space, position);
            CettaExprIndex at = (CettaExprIndex)(random_next() % 4u);
            CettaPartEdit one[1] = {{{&at, 1u}, random_term(&t, 2u)}};
            CettaPartStatus status = CETTA_PART_OK;
            SpaceReplaceResult result =
                space_edit_occurrence(space, position, held, one, 1u, &status, NULL, NULL);
            if (status != CETTA_PART_OK) {
                assert(result == SPACE_REPLACE_ERROR);
                result = space_replace_occurrence(space, position, held,
                                                  random_term(&t, 2u));
            }
            assert(result != SPACE_REPLACE_ERROR && result != SPACE_REPLACE_STALE);
        } else {
            needles[random_next() % 24u] = random_term(&t, (unsigned)(random_next() % 3u));
        }
        if (step % 3 == 0)
            check_needles(&t, space, needles, 24u);
    }
    check_needles(&t, space, needles, 24u);
    /* The answers by equality hold the answers by identity, and are those
     * a comparison of every part gives. */
    for (size_t i = 0u; i < 24u; i++) {
        CettaIndex *by_identity = NULL, *by_equality = NULL;
        CettaCount identical = 0u, equal = 0u;
        assert(space_containing(space, needles[i], &by_identity, &identical));
        assert(space_containing_equal(space, &cetta_term_equality_he, needles[i],
                                      &by_equality, &equal));
        CettaCount length = space_length64(space), expected = 0u;
        for (CettaIndex position = 0u; position < length; position++) {
            CettaPartPathCount count = {0};
            assert(cetta_part_path_count_equal(
                t.universe, &cetta_term_equality_he,
                space_get_atom_id_at64(space, position), needles[i], &count));
            if (count.paths == 0u)
                continue;
            assert(expected < equal && by_equality[expected] == position);
            expected++;
        }
        assert(expected == equal && identical <= equal);
        free(by_identity);
        free(by_equality);
    }
    /* A collection of the universe may give an id to another term: the
     * index is built again, and answers as before. */
    space_containment_info(space, &info);
    uint64_t builds = info.builds;
    term_universe_collection_inhibit_leave(t.universe);
    bool collected = term_universe_collect(t.universe, NULL);
    term_universe_collection_inhibit_enter(t.universe);
    AtomId held_needles[8];
    CettaCount length = space_length64(space);
    for (size_t i = 0u; i < 8u; i++) {
        AtomId held = space_get_atom_id_at64(space, random_next() % length);
        AtomId child = CETTA_ATOM_ID_NONE;
        held_needles[i] = cetta_part_at(t.universe, held, PATH(0), &child) == CETTA_PART_OK
            ? child : held;
    }
    check_needles(&t, space, held_needles, 8u);
    space_containment_info(space, &info);
    assert(!collected || info.builds == builds + 1u);
    trial_close(&t);
}

static bool apply_operand_equation(Trial *t, SpaceEquationOccurrenceId id, Space *data,
                                   uint64_t occurrence, CettaPartPath path, AtomId *out) {
    SpaceEquationOccurrence equation;
    if (!space_equation_occurrence_resolve(id, &equation)) return false;
    AtomId before = space_get_atom_id_at64(data, occurrence);
    AtomId redex = part(t, before, path);
    Bindings bindings;
    bindings_init(&bindings);
    bool matched = simple_match(equation.lhs, term_universe_get_atom(t->universe, redex),
                                &bindings, &t->request);
    AtomId replacement = CETTA_ATOM_ID_NONE;
    if (matched) {
        Atom *answer = bindings_apply(&bindings, &t->request, equation.rhs);
        replacement = term_universe_store_atom_id(t->universe, &t->request, answer);
    }
    bindings_free(&bindings);
    if (!matched) return false;
    CettaPartEdit edit = {path, replacement};
    CettaPartStatus status;
    return space_edit_occurrence(data, occurrence, before, &edit, 1u, &status, out, NULL) == SPACE_REPLACE_IN_PLACE
        && status == CETTA_PART_OK;
}

/* The GSLT object encoder stores operands in the list of an ap form.
 * Select an actual stored equation by occurrence, match it on the nested
 * redex, instantiate the result, and publish at just the chosen root. */
static void gslt_operand_equation_trial(void) {
    Trial t;
    trial_open(&t, "he");
    Space *rules = trial_space(&t, SPACE_KIND_ATOM);
    Space *data = trial_space(&t, SPACE_KIND_ATOM);
    const char *eq = "(= (ap \"And\" (cell (ap \"True\" nil) (cell $y nil))) $y)";
    const char *root =
        "(ap \"And\" (cell (ap \"False\" nil) "
        "(cell (ap \"And\" (cell (ap \"True\" nil) (cell (ap \"Boom\" nil) nil))) nil)))";
    add(&t, rules, eq);
    add(&t, rules, eq);
    add(&t, data, root);
    add(&t, data, root);

    SpaceEquationCursor cursor;
    SpaceEquationOccurrenceId first, second, end;
    assert(space_equation_cursor_init(rules, atom_symbol_literal_id("ap"), &cursor));
    assert(space_equation_cursor_next(&cursor, &first) == SPACE_EQUATION_CURSOR_ITEM);
    assert(space_equation_cursor_next(&cursor, &second) == SPACE_EQUATION_CURSOR_ITEM);
    assert(space_equation_cursor_next(&cursor, &end) == SPACE_EQUATION_CURSOR_END);
    assert(first.logical_index != second.logical_index);
    SpaceEquationOccurrence equation;
    assert(space_equation_occurrence_resolve(second, &equation));

    AtomId before = part(&t, space_get_atom_id_at64(data, 0), ROOT);
    assert(space_get_atom_id_at64(data, 1) == before);
    CettaPartPath right = PATH(1, 1, 0);
    AtomId after = CETTA_ATOM_ID_NONE;
    assert(!apply_operand_equation(&t, second, data, 1, PATH(1), &after));
    assert(apply_operand_equation(&t, second, data, 1, right, &after));
    assert(after == term(&t, "(ap \"And\" (cell (ap \"False\" nil) (cell (ap \"Boom\" nil) nil)))"));
    assert(space_get_atom_id_at64(data, 0) == before && space_get_atom_id_at64(data, 1) == after);

    CettaPartEdit stale = {right, term(&t, "(ap \"Boom\" nil)")};
    CettaPartStatus status;
    assert(space_edit_occurrence(data, 1u, before, &stale, 1u, &status, NULL, NULL) == SPACE_REPLACE_STALE);

    Space *other_order = trial_space(&t, SPACE_KIND_ATOM);
    add(&t, other_order, root);
    add(&t, other_order, root);
    AtomId installed;
    assert(apply_operand_equation(&t, second, data, 0, right, &installed));
    assert(installed == after);
    assert(apply_operand_equation(&t, second, other_order, 0, right, &installed));
    assert(installed == after && space_get_atom_id_at64(other_order, 1) == before);
    assert(apply_operand_equation(&t, second, other_order, 1, right, &installed));
    assert(installed == after);
    for (uint64_t i = 0; i < 2; ++i) {
        assert(space_get_atom_id_at64(data, i) == space_get_atom_id_at64(other_order, i));
    }

    assert(first.has_equation_id);
    assert(space_remove_atom_id(rules, first.equation_id));
    assert(!space_equation_occurrence_resolve(first, &equation));
    assert(!space_equation_occurrence_resolve(second, &equation));
    assert(space_equation_cursor_init(rules, atom_symbol_literal_id("ap"), &cursor));
    SpaceEquationOccurrenceId survivor;
    assert(space_equation_cursor_next(&cursor, &survivor) == SPACE_EQUATION_CURSOR_ITEM);
    assert(space_equation_occurrence_resolve(survivor, &equation));
    assert(space_equation_cursor_next(&cursor, &end) == SPACE_EQUATION_CURSOR_END);
    Space *retry = trial_space(&t, SPACE_KIND_ATOM);
    add(&t, retry, root);
    assert(!apply_operand_equation(&t, first, retry, 0, right, &installed));
    assert(!apply_operand_equation(&t, second, retry, 0, right, &installed));
    assert(space_get_atom_id_at64(retry, 0) == before);
    assert(apply_operand_equation(&t, survivor, retry, 0, right, &installed));
    assert(installed == after);
    trial_close(&t);
}

int main(int argc, char **argv) {
    composed_read_trial();
    sharing_trial();
    convention_trial();
    gslt_operand_equation_trial();
    vectors_trial(argc > 1 ? argv[1] : "tests/support/metagraph_transform_vectors.json");
    batch_trial();
    count_trial();
    equality_trial();
    static const struct { SpaceKind kind; const char *name; } kinds[] = {
        {SPACE_KIND_ATOM, "atom"}, {SPACE_KIND_HASH, "hash"}, {SPACE_KIND_SET, "set"},
        {SPACE_KIND_PRIORITY, "priority"}, {SPACE_KIND_STACK, "stack"},
        {SPACE_KIND_QUEUE, "queue"},
    };
    for (size_t k = 0u; k < sizeof(kinds) / sizeof(kinds[0]); k++)
        replace_trial(kinds[k].kind);
    puts("PASS: an occurrence comes to hold its edited atom where it stands in each of 6 kinds of space: one publication, every other occurrence and position kept, the indexes following, an earlier reader reading what it began with, a rule coming and going in place");
    /* A set holds an atom once, so it is not given the equal copies this
     * trial replaces one of; its replacement is the atom kind's. */
    for (size_t k = 0u; k < sizeof(kinds) / sizeof(kinds[0]); k++)
        if (kinds[k].kind != SPACE_KIND_SET)
            index_follow_trial(kinds[k].kind);
    assert(g_followed_trie != 0u && g_followed_exact != 0u && g_followed_tree != 0u &&
           g_followed_heads != 0u && g_followed_positions != 0u);
    printf("PASS: in a space whose readers have built their indexes, each index follows a replaced occurrence where it stands in a bag, kept and not built again (bags followed: match trie %u, exact index %u, substitution tree %u, head index %u, position index %u), and answers as a scan in every kind\n",
           g_followed_trie, g_followed_exact, g_followed_tree, g_followed_heads,
           g_followed_positions);
    replace_other_trial();
    replace_map_trial();
    edit_make_trial();
    for (size_t k = 0u; k < sizeof(kinds) / sizeof(kinds[0]); k++)
        for (uint64_t seed = 1u; seed <= 4u; seed++)
            containment_trial(kinds[k].kind, seed * UINT64_C(0x9e3779b97f4a7c15) + k);
    printf("PASS: containment answers exactly the occurrences with a real path through 600 adds, removes and edits of each of 24 spaces, by identity and by HE's equality, and after a collection%s\n",
           getenv("CETTA_SPACE_CONTAINMENT_REFERENCE") ? " (index built again at every change)" : "");
    return 0;
}
