#include <assert.h>
#include <stdint.h>
#include <stdio.h>

#include "atom.h"
#include "symbol.h"
#include "tests/test_runtime_stats_stubs.h"

enum { COPY_DEPTH = 100000 };

#ifdef CETTA_TEST_COPY_PAGES
#include "u64_index.h"

static unsigned registrations;
static bool refuse_registration;
CettaGsltU32IndexInsertResultV1 __real_cetta_u64_index_insert(CettaU64Index *, uint64_t, uint32_t);
CettaGsltU32IndexInsertResultV1 __wrap_cetta_u64_index_insert(
        CettaU64Index *index, uint64_t key, uint32_t value) {
    ++registrations;
    if (refuse_registration && (registrations == 1 || registrations % 17 == 0))
        return CETTA_GSLT_U32_INDEX_RESOURCE_V1;
    return __real_cetta_u64_index_insert(index, key, value);
}
#endif

/* Carry a previously copied suffix into another root. Check the
 * identity of each cell and payload after growing the directory, and
 * again with intermittent refusals to register a group of addresses. */
static void check_forwarded_chain(bool refuse) {
    enum { length = 16384 };
    Arena src, dst;
    arena_init_detached(&src);
    arena_init_detached(&dst);
    Atom *op = atom_symbol(&src, "chain");
    Atom *end = atom_expr2(&src, atom_symbol(&src, "end"), atom_int(&src, -1));
    Atom *root = end, *shared = NULL;
    for (unsigned i = length; i; --i) {
        root = atom_expr3(&src, op, atom_int(&src, i), root);
        if (i == length / 2)
            shared = root;
    }
#ifdef CETTA_TEST_COPY_PAGES
    registrations = 0;
    refuse_registration = refuse;
    test_runtime_stats_reset_counters();
#else
    (void)refuse;
#endif
    AtomDeepCopySession *session = atom_deep_copy_session_new(&dst);
    assert(session);
    Atom *suffix = atom_deep_copy_session_copy(session, shared);
    Atom *copy = atom_deep_copy_session_copy(session, root);
    assert(copy && suffix);
    size_t before = dst.live_bytes;
    for (unsigned i = 1; i <= length; ++i) {
        assert(copy && copy != root && copy->kind == ATOM_EXPR && copy->expr.len == 3);
        assert(atom_deep_copy_session_forwarded(session, root) == copy);
        assert(atom_deep_copy_session_copy(session, root) == copy);
        assert(copy->expr.elems[0] == atom_deep_copy_session_forwarded(session, op));
        assert(copy->expr.elems[1] ==
               atom_deep_copy_session_forwarded(session, root->expr.elems[1]));
        assert(copy->expr.elems[1]->ground.ival == i);
        if (root == shared)
            assert(copy == suffix);
        root = root->expr.elems[2];
        copy = copy->expr.elems[2];
    }
    assert(atom_deep_copy_session_forwarded(session, end) == copy);
    assert(atom_eq(end, copy) && dst.live_bytes == before);
    atom_deep_copy_session_free(session);
#ifdef CETTA_TEST_COPY_PAGES
    refuse_registration = false;
    assert(registrations > 17);
    uint64_t allocated = test_runtime_stats_counter(CETTA_RUNTIME_COUNTER_ATOM_TRANSPORT_METADATA_ALLOC_BYTES);
    uint64_t released = test_runtime_stats_counter(CETTA_RUNTIME_COUNTER_ATOM_TRANSPORT_METADATA_FREE_BYTES);
    assert(allocated > 0 && allocated == released);
#endif
    arena_free(&dst);
    arena_free(&src);
}

typedef struct {
    Atom *from;
    Atom *to;
} TestCopyResolution;

static Atom *resolve_test_atom(void *context, Atom *src) {
    TestCopyResolution *resolution = context;
    return resolution && src == resolution->from
        ? resolution->to : src;
}

static Atom *make_deep_shared_list(Arena *arena, Atom *payload) {
    Atom *list = atom_symbol(arena, "Nil");

    for (uint32_t i = 0; i < COPY_DEPTH; i++)
        list = atom_expr3(arena, atom_symbol(arena, "Cons"), payload, list);
    return list;
}

static void check_deep_shared_list(Atom *list) {
    Atom *first_payload = NULL;
    uint32_t count = 0;

    while (!atom_is_symbol(list, "Nil")) {
        assert(list != NULL);
        assert(list->kind == ATOM_EXPR);
        assert(list->expr.len == 3);
        assert(atom_is_symbol(list->expr.elems[0], "Cons"));
        if (!first_payload)
            first_payload = list->expr.elems[1];
        else
            assert(list->expr.elems[1] == first_payload);
        list = list->expr.elems[2];
        count++;
    }
    assert(count == COPY_DEPTH);
}

static void check_deep_print(Atom *list, bool petta) {
    FILE *stream = tmpfile();
    assert(stream != NULL);
    if (petta)
        atom_print_petta(list, stream);
    else
        atom_print(list, stream);
    long length = ftell(stream);
    assert(length > (long)COPY_DEPTH);
    rewind(stream);
    assert(fgetc(stream) == '(');
    assert(fseek(stream, -1L, SEEK_END) == 0);
    assert(fgetc(stream) == ')');
    fclose(stream);
}

/* An ordinary multi-root copy preserves all suffixes. Its destination
 * has room for the cells, one payload and the few leaves, without
 * another three pointer slots for every cell. */
static void check_session_spine(Atom *list) {
    Arena arena;
    arena_init_detached(&arena);
    AtomDeepCopySession *session = atom_deep_copy_session_new(&arena);
    assert(session);
    size_t before = arena.live_bytes;
    Atom *copy = atom_deep_copy_session_copy(session, list);
    assert(copy && copy != list);
    check_deep_shared_list(copy);
    const size_t cells = COPY_DEPTH * (sizeof(Atom) + 3u * sizeof(Atom *));
    assert(arena.live_bytes - before <= cells + 16u * sizeof(Atom));
    size_t after = arena.live_bytes;
    for (unsigned i = 0; i < COPY_DEPTH; ++i) {
        assert(atom_deep_copy_session_forwarded(session, list) == copy);
        if (i % 997 == 0)
            assert(atom_deep_copy_session_copy(session, list) == copy);
        list = list->expr.elems[2];
        copy = copy->expr.elems[2];
    }
    assert(arena.live_bytes == after);
    atom_deep_copy_session_free(session);
    arena_free(&arena);
}

/* Switch between frame-local and destination storage across several
 * stack growths. The same marked leaf is also a separate session root. */
static void check_mixed_widths(Arena *source, Arena *destination) {
    Atom *tag = atom_symbol(source, "row");
    Atom *mark = atom_he_evaluated_copy(source, atom_expr2(source, tag, atom_int(source, 5)));
    Atom *leaf = atom_var(source, "open");
    Atom *at = leaf;
    for (unsigned i = 0; i < 2048; ++i) {
        Atom *parts[] = {tag, at, mark, at, leaf};
        at = atom_expr(source, parts, i % 2 ? 3 : 5);
        assert(at);
    }
    AtomDeepCopySession *session = atom_deep_copy_session_new(destination);
    assert(session);
    Atom *copy = atom_deep_copy_session_copy(session, at);
    Atom *marked = atom_deep_copy_session_copy(session, mark);
    Atom *open = atom_deep_copy_session_copy(session, leaf);
    assert(marked && atom_is_he_evaluated(marked));
    assert(open && open->kind == ATOM_VAR);
    for (unsigned i = 2048; i-- > 0;) {
        assert(copy && copy->kind == ATOM_EXPR && atom_has_vars(copy));
        assert(copy->expr.len == (i % 2 ? 3 : 5));
        assert(copy->expr.elems[2] == marked);
        if (!(i % 2)) {
            assert(copy->expr.elems[3] == copy->expr.elems[1]);
            assert(copy->expr.elems[4] == open);
        }
        copy = copy->expr.elems[1];
    }
    assert(copy == open);
    atom_deep_copy_session_free(session);
}

typedef struct {
    Atom *variable;
    unsigned visited;
} MapProbe;

static Atom *map_probe_leaf(Arena *arena, Atom *atom, void *context) {
    MapProbe *probe = context;
    probe->visited++;
    if (atom->kind == ATOM_VAR)
        return probe->variable;
    return atom_deep_copy(arena, atom);
}

static void check_map(Arena *source, Arena *destination) {
#if CETTA_BUILD_WITH_RUNTIME_STATS
    CettaRuntimeStats before, after;
    cetta_runtime_stats_snapshot(&before);
#endif
    Atom *node = atom_var(source, "source-name");
    Atom *head = atom_symbol(source, "Pair");
    for (unsigned depth = 0; depth < COPY_DEPTH; depth++)
        node = atom_expr3(source, head, node, node);
    MapProbe first = {atom_var(destination, "first-image"), 0};
    MapProbe second = {atom_var(destination, "second-image"), 0};
    Atom *one = atom_deep_copy_mapped(destination, node, map_probe_leaf, &first);
    Atom *two = atom_deep_copy_mapped(destination, node, map_probe_leaf, &second);
    assert(first.visited == 2u && second.visited == 2u);
    AtomDeepCopySession *session = atom_deep_copy_session_new_mapped(
        destination, map_probe_leaf, &first);
    assert(session != NULL);
    Atom *left = atom_expr2(source, head, node);
    Atom *right = atom_expr2(source, node, head);
    Atom *left_copy = atom_deep_copy_session_copy(session, left);
    Atom *right_copy = atom_deep_copy_session_copy(session, right);
    assert(left_copy->expr.elems[1] == right_copy->expr.elems[0]);
    assert(first.visited == 4u);
    atom_deep_copy_session_free(session);

    /* Storage already belonging to the destination still needs mapping. */
    Atom *resident = atom_expr2(destination, head, first.variable);
    session = atom_deep_copy_session_new_mapped(
        destination, map_probe_leaf, &second);
    assert(!atom_deep_copy_session_settled(session, resident));
    Atom *mapped_resident = atom_deep_copy_session_copy(session, resident);
    assert(mapped_resident != resident);
    assert(mapped_resident->expr.elems[1] == second.variable);
    atom_deep_copy_session_free(session);

    for (unsigned depth = 0; depth < COPY_DEPTH; depth++) {
        assert(one->expr.elems[1] == one->expr.elems[2]);
        assert(two->expr.elems[1] == two->expr.elems[2]);
        one = one->expr.elems[1];
        two = two->expr.elems[1];
    }
    assert(one == first.variable && two == second.variable && one != two);
    MapProbe failure = {NULL, 0};
    assert(atom_deep_copy_mapped(destination, node, map_probe_leaf, &failure) == NULL);
    session = atom_deep_copy_session_new_mapped(destination, map_probe_leaf, &failure);
    assert(atom_deep_copy_session_copy(session, node) == NULL);
    unsigned visits = failure.visited;
    assert(atom_deep_copy_session_copy(session, head) == NULL);
    assert(failure.visited == visits);
    atom_deep_copy_session_free(session);
#if CETTA_BUILD_WITH_RUNTIME_STATS
    cetta_runtime_stats_snapshot(&after);
    uint64_t allocated = after.counters[CETTA_RUNTIME_COUNTER_ATOM_TRANSPORT_METADATA_ALLOC_BYTES] -
        before.counters[CETTA_RUNTIME_COUNTER_ATOM_TRANSPORT_METADATA_ALLOC_BYTES];
    uint64_t released = after.counters[CETTA_RUNTIME_COUNTER_ATOM_TRANSPORT_METADATA_FREE_BYTES] -
        before.counters[CETTA_RUNTIME_COUNTER_ATOM_TRANSPORT_METADATA_FREE_BYTES];
    assert(allocated > 0u && allocated == released);
#endif
}

typedef struct {
    unsigned releases;
} SessionInventoryProbe;

static void release_session_inventory(void *value) {
    SessionInventoryProbe *probe = value;
    assert(probe->releases == 0u);
    probe->releases++;
}

static void check_session_companion_cleanup(Arena *destination) {
    static const int first_kind = 1, second_kind = 2;
    for (unsigned fail = 0u; fail < 2u; ++fail) {
        Arena nursery;
        arena_init(&nursery);
        Atom *retained = atom_int(&nursery, 11);
        ArenaMark mark = arena_mark(&nursery);
        Atom *young = atom_expr2(&nursery, retained, atom_int(&nursery, 23));
        SessionInventoryProbe first = {0}, second = {0}, rejected = {0};
        AtomDeepCopySession *session = atom_deep_copy_session_new(destination);
        assert(session != NULL);
        assert(atom_deep_copy_session_forward_region(session, &nursery, mark));
        assert(!atom_deep_copy_session_forward_region(session, &nursery, mark));
        assert(atom_deep_copy_session_install_inventory(session, &first_kind,
            &first, release_session_inventory));
        assert(atom_deep_copy_session_install_inventory(session, &second_kind,
            &second, release_session_inventory));
        assert(!atom_deep_copy_session_install_inventory(session, &first_kind,
            &rejected, release_session_inventory));
        assert(atom_deep_copy_session_inventory(session, &first_kind) == &first);
        if (fail) {
            assert(atom_deep_copy_session_copy(session, NULL) == NULL);
            assert(atom_deep_copy_session_failed(session));
        } else {
            Atom *copy = atom_deep_copy_session_copy(session, young);
            assert(copy && atom_eq(copy->expr.elems[0], retained));
            assert(copy->expr.elems[1]->kind == ATOM_GROUNDED);
            assert(copy->expr.elems[1]->ground.gkind == GV_INT);
            assert(copy->expr.elems[1]->ground.ival == 23);
        }
        atom_deep_copy_session_free(session);
        assert(first.releases == 1u && second.releases == 1u);
        assert(rejected.releases == 0u);
        arena_reset(&nursery, mark);
        assert(retained->kind == ATOM_GROUNDED &&
               retained->ground.gkind == GV_INT && retained->ground.ival == 11);
        arena_free(&nursery);
    }
    atom_deep_copy_session_free(NULL);
}

int main(void) {
    SymbolTable symbols;
    Arena source;
    Arena destination;
    Atom *payload;
    Atom *list;
    Atom *copy;

    symbol_table_init(&symbols);
    symbol_table_init_builtins(&symbols, &g_builtin_syms);
    g_symbols = &symbols;
    g_hashcons = NULL;
    g_var_intern = NULL;
    arena_init(&source);
    arena_init(&destination);
    arena_set_runtime_kind(&source, CETTA_ARENA_RUNTIME_KIND_EVAL);
    arena_set_runtime_kind(&destination, CETTA_ARENA_RUNTIME_KIND_EVAL);
    check_map(&source, &destination);
    check_session_companion_cleanup(&destination);
    check_mixed_widths(&source, &destination);
    check_forwarded_chain(false);
#ifdef CETTA_TEST_COPY_PAGES
    check_forwarded_chain(true);
#endif

    /* Names 64 bytes apart collide in the literal cache. Hits, evictions
       and fallback lookup must all preserve positive and negative tests. */
    static const char colliding_names[][64] = {
        "literal-cache-left", "literal-cache-right", "literal-cache-third"
    };
    Atom *colliding_symbols[3];
    for (unsigned i = 0u; i < 3u; i++)
        colliding_symbols[i] = atom_symbol(&source, colliding_names[i]);
    for (unsigned turn = 0u; turn < 30u; turn++) {
        for (unsigned i = 0u; i < 3u; i++) {
            assert(atom_eq(atom_symbol_literal(&source, colliding_names[i]),
                           colliding_symbols[i]));
            assert(atom_is_symbol(colliding_symbols[i], colliding_names[i]));
            assert(!atom_is_symbol(colliding_symbols[i],
                                   colliding_names[(i + 1u) % 3u]));
        }
    }
    /* A generic symbol predicate also accepts mutable names. Unlike a
       literal constructor, it must not cache the buffer's address. */
    char mutable_name[64];
    strcpy(mutable_name, colliding_names[0]);
    assert(atom_is_symbol(colliding_symbols[0], mutable_name));
    strcpy(mutable_name, colliding_names[1]);
    assert(atom_is_symbol(colliding_symbols[1], mutable_name));
    assert(!atom_is_symbol(colliding_symbols[0], mutable_name));
    assert(!atom_is_symbol(atom_int(&source, 1), mutable_name));
    SymbolTable other_symbols;
    symbol_table_init(&other_symbols);
    (void)symbol_intern_cstr(&other_symbols, "different-table-prefix");
    g_symbols = &other_symbols;
    Atom *other_literal = atom_symbol_literal(&destination, colliding_names[0]);
    assert(atom_eq(other_literal, atom_symbol(&destination, colliding_names[0])));
    assert(atom_is_symbol(other_literal, colliding_names[0]));
    assert(!atom_is_symbol(other_literal, colliding_names[1]));
    g_symbols = &symbols;
    assert(atom_is_symbol(colliding_symbols[0], colliding_names[0]));
    symbol_table_free(&other_symbols);
    /* Reusing a table's address does not reuse its literal-symbol identities. */
    symbol_table_init(&other_symbols);
    (void)symbol_intern_cstr(&other_symbols, "reused-table-prefix-one");
    (void)symbol_intern_cstr(&other_symbols, "reused-table-prefix-two");
    g_symbols = &other_symbols;
    Atom *reused_literal = atom_symbol_literal(&destination, colliding_names[0]);
    assert(reused_literal->sym_id != other_literal->sym_id);
    assert(atom_eq(reused_literal, atom_symbol(&destination, colliding_names[0])));
    assert(atom_is_symbol(reused_literal, colliding_names[0]));
    assert(!atom_is_symbol(reused_literal, colliding_names[1]));
    g_symbols = &symbols;
    symbol_table_free(&other_symbols);

    /* Immutable symbols are canonical only within their owning arena. */
    Atom *source_symbol_first = atom_symbol(&source, "arena-symbol-cache");
    Atom *source_symbol_second = atom_symbol(&source, "arena-symbol-cache");
    Atom *destination_symbol =
        atom_symbol(&destination, "arena-symbol-cache");
    assert(source_symbol_first == source_symbol_second);
    assert(source_symbol_first != destination_symbol);
    assert(atom_eq(source_symbol_first, destination_symbol));

    /* A reset invalidates cached atoms from the prior allocation epoch. */
    Arena reset_probe;
    arena_init(&reset_probe);
    arena_set_runtime_kind(&reset_probe, CETTA_ARENA_RUNTIME_KIND_EVAL);
    ArenaMark reset_origin = arena_mark(&reset_probe);
    Atom *before_reset = atom_symbol_literal(&reset_probe, "reset-symbol-cache");
    arena_reset(&reset_probe, reset_origin);
    (void)arena_alloc(&reset_probe, sizeof(Atom));
    Atom *after_reset = atom_symbol_literal(&reset_probe, "reset-symbol-cache");
    assert(after_reset != before_reset);
    assert(arena_owns_atom(&reset_probe, after_reset));
    assert(atom_is_symbol(after_reset, "reset-symbol-cache"));
    arena_free(&reset_probe);

    /* Incremental construction fills the final combined allocation directly;
       finishing under a different arena is rejected. */
    Atom *builder_draft = atom_expr_builder_begin(&source, 2u);
    assert(builder_draft != NULL);
    builder_draft->expr.elems[0] = atom_symbol(&source, "builder");
    builder_draft->expr.elems[1] = atom_var(&source, "builder-value");
    assert(atom_expr_builder_finish(&destination, builder_draft) == NULL);
    Atom *builder_result = atom_expr_builder_finish(&source, builder_draft);
    assert(builder_result == builder_draft);
    assert(builder_result->expr.elems == (Atom **)(builder_result + 1));
    assert(atom_has_vars(builder_result));
    assert(atom_is_symbol(builder_result->expr.elems[0], "builder"));

    payload = atom_expr2(&source, atom_symbol(&source, "payload"),
                         atom_int(&source, 7));
    list = make_deep_shared_list(&source, payload);
    check_session_spine(list);
    copy = atom_deep_copy(&destination, list);
    assert(copy != NULL);
    assert(copy != list);
    check_deep_shared_list(copy);
    check_deep_print(copy, false);
    check_deep_print(copy, true);

    Atom *shared = atom_expr2(
        &source, atom_symbol(&source, "shared"),
        atom_int(&source, 11));
    Atom *left = atom_expr2(
        &source, atom_symbol(&source, "left"), shared);
    Atom *right = atom_expr2(
        &source, atom_symbol(&source, "right"), shared);
    Atom *equal_left = atom_expr2(
        &source, atom_symbol(&source, "equal"),
        atom_int(&source, 12));
    Atom *equal_right = atom_expr2(
        &source, atom_symbol(&source, "equal"),
        atom_int(&source, 12));
    assert(equal_left != equal_right);

    AtomDeepCopySession *session =
        atom_deep_copy_session_new(&destination);
    assert(session != NULL);
    assert(atom_deep_copy_session_forwarded(session, left) == NULL);
    assert(atom_deep_copy_session_forwarded(session, shared) == NULL);
    Atom *left_copy = atom_deep_copy_session_copy(session, left);
    assert(atom_deep_copy_session_forwarded(session, left) == left_copy);
    assert(atom_deep_copy_session_forwarded(session, shared) ==
           left_copy->expr.elems[1]);
    Atom *right_copy = atom_deep_copy_session_copy(session, right);
    Atom *equal_left_copy =
        atom_deep_copy_session_copy(session, equal_left);
    Atom *equal_right_copy =
        atom_deep_copy_session_copy(session, equal_right);
    assert(left_copy != NULL && right_copy != NULL);
    assert(left_copy->expr.elems[1] == right_copy->expr.elems[1]);
    assert(equal_left_copy != equal_right_copy);
    assert(atom_deep_copy_session_copy(session, left_copy) == left_copy);
    atom_deep_copy_session_free(session);

    Atom *suspension = atom_expr2(
        &source, atom_symbol(&source, "suspended"),
        atom_int(&source, 13));
    Atom *resolved = atom_expr2(
        &source, atom_symbol(&source, "resolved"),
        atom_int(&source, 21));
    Atom *wrapped = atom_expr2(
        &source, atom_symbol(&source, "wrapped"), suspension);
    TestCopyResolution resolution = {
        .from = suspension,
        .to = resolved,
    };
    session = atom_deep_copy_session_new(&destination);
    assert(session != NULL);
    atom_deep_copy_session_set_resolver(
        session, resolve_test_atom, &resolution);
    Atom *wrapped_copy = atom_deep_copy_session_copy(session, wrapped);
    assert(wrapped_copy != NULL);
    assert(atom_eq(wrapped_copy->expr.elems[1], resolved));
    assert(atom_deep_copy_session_forwarded(session, suspension) == NULL);
    assert(atom_deep_copy_session_forwarded(session, resolved) ==
           wrapped_copy->expr.elems[1]);
    atom_deep_copy_session_free(session);

    /*
     * A young expression may point into an immutable older generation.
     * Promotion must copy the young parent while retaining the old child
     * exactly; structural equality alone would not catch repeated copying.
     */
    Arena nursery;
    arena_init(&nursery);
    Atom *old_child = atom_expr2(
        &destination, atom_symbol(&destination, "old"),
        atom_int(&destination, 17));
    Atom *young_parent = atom_expr2(
        &nursery, atom_symbol(&nursery, "young"), old_child);
    Atom *young_child = atom_expr2(
        &nursery, atom_symbol(&nursery, "temporary"),
        atom_int(&nursery, 23));
    Atom *mixed_parent = atom_expr2(
        &destination, atom_symbol(&destination, "mixed"), young_child);
    uint32_t mixed_min_id = 0u;
    uint32_t mixed_max_id = 0u;
    assert(atom_graph_arena_id_bounds(
        young_parent, &mixed_min_id, &mixed_max_id));
    assert(mixed_min_id ==
           (destination.identity < nursery.identity
                ? destination.identity : nursery.identity));
    assert(mixed_max_id ==
           (destination.identity > nursery.identity
                ? destination.identity : nursery.identity));
    int external_space_identity = 0;
    Atom *identity_resource = atom_space(
        &nursery, &external_space_identity);
    assert(!atom_graph_arena_id_bounds(
        identity_resource, &mixed_min_id, &mixed_max_id));
    assert(arena_owns_atom(&destination, old_child));
    assert(!arena_owns_atom(&nursery, old_child));
    assert(arena_owns_atom(&destination, mixed_parent));
    assert(!arena_owns_atom(&destination, young_child));
    session = atom_deep_copy_session_new(&destination);
    assert(session != NULL);
    Atom *promoted_parent =
        atom_deep_copy_session_copy(session, young_parent);
    Atom *closed_mixed_parent =
        atom_deep_copy_session_copy(session, mixed_parent);
    assert(promoted_parent != NULL);
    assert(promoted_parent != young_parent);
    assert(promoted_parent->expr.elems[1] == old_child);
    /*
     * Shallow ownership is not closure: a destination-owned wrapper around a
     * nursery child must be traversed and repaired before the nursery dies.
     */
    assert(closed_mixed_parent != NULL);
    assert(closed_mixed_parent != mixed_parent);
    assert(closed_mixed_parent->expr.elems[1] != young_child);
    assert(arena_owns_atom(
        &destination, closed_mixed_parent->expr.elems[1]));
    assert(atom_eq(closed_mixed_parent, mixed_parent));
    assert(atom_graph_arena_id_bounds(
        closed_mixed_parent, &mixed_min_id, &mixed_max_id));
    assert(mixed_min_id == destination.identity &&
           mixed_max_id == destination.identity);
    atom_deep_copy_session_free(session);

    /* A single publication uses the same full-graph ownership boundary.
     * An owned header with a nursery child must still be repaired. */
    assert(atom_deep_copy_single(NULL, old_child) == NULL);
    assert(atom_deep_copy_single(&destination, NULL) == NULL);
    assert(atom_deep_copy_single(&destination, old_child) == old_child);
    Atom *single_parent = atom_deep_copy_single(&destination, young_parent);
    Atom *single_mixed = atom_deep_copy_single(&destination, mixed_parent);
    assert(single_parent && single_parent != young_parent);
    assert(single_parent->expr.elems[1] == old_child);
    assert(single_mixed && single_mixed != mixed_parent);
    assert(single_mixed->expr.elems[1] != young_child);
    assert(atom_eq(single_mixed, closed_mixed_parent));
    assert(atom_graph_arena_id_bounds(single_mixed, &mixed_min_id, &mixed_max_id));
    assert(mixed_min_id == destination.identity &&
           mixed_max_id == destination.identity);
    Atom *single_shared = atom_deep_copy_single(&destination,
        atom_expr2(&nursery, young_child, young_child));
    assert(single_shared && single_shared->expr.elems[0] ==
                            single_shared->expr.elems[1]);
    Atom *owned_resource = atom_space(&destination, &external_space_identity);
    Atom *copied_resource = atom_deep_copy_single(&destination, owned_resource);
    assert(copied_resource && copied_resource != owned_resource);
    assert(copied_resource->ground.ptr == &external_space_identity);
    arena_free(&nursery);
    assert(atom_is_symbol(
        closed_mixed_parent->expr.elems[1]->expr.elems[0],
        "temporary"));
    assert(atom_is_symbol(single_mixed->expr.elems[1]->expr.elems[0], "temporary"));
    assert(atom_is_symbol(single_parent->expr.elems[1]->expr.elems[0], "old"));

    arena_free(&destination);
    arena_free(&source);
    symbol_table_free(&symbols);
    g_symbols = NULL;
    puts("PASS: iterative atom copy, printing, and multi-root closure");
    return 0;
}
