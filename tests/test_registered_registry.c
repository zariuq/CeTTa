#include "space.h"
#include "space_look.h"
#include <assert.h>
#include <stdio.h>
#include <string.h>

#if !CETTA_MANAGED_SYMBOLS
#error This test requires the managed-symbol engine.
#endif

static void registry_keys(Arena *arena) {
    Registry first, second;
    registry_init(&first);
    registry_init(&second);
    const char key_bytes[] = {'&', 'k', 0, (char)255, 'a'};
    Atom *name = atom_symbol_data_n(arena, key_bytes, sizeof(key_bytes));
    Atom *value = atom_int(arena, 71);
    assert(atom_symbol_current_id(name) == SYMBOL_ID_NONE);
    assert(registry_bind_symbol(&first, name, value));
    assert(first.len == 1 && first.entries[0].text_key.hold.token);
    assert(registry_lookup_symbol(&first, name) == value);
    RegisteredSymbolStats stats;
    registered_symbols_stats(first.text_keys, &stats);
    assert(stats.entries == 1 && stats.holds == 1);
    Atom *extracted = registry_entry_symbol(&first, 0, arena);
    assert(atom_eq(name, extracted));
    assert(registry_copy_entry(&second, &first, 0, value));
    assert(registry_unbind_symbol(&first, name));
    assert(!registry_lookup_symbol(&first, name));
    registered_symbols_stats(first.text_keys, &stats);
    assert(!stats.entries && !stats.payload_bytes);
    registry_free(&first);
    assert(registry_lookup_symbol(&second, name) == value);

    /* Numeric registration elsewhere must not hide an existing dynamic key,
       nor duplicate it on the next write. */
    SymbolId later = atom_symbol_register_id(name);
    assert(later != SYMBOL_ID_NONE);
    assert(registry_lookup_id(&second, later) == value);
    Atom *next = atom_int(arena, 72);
    registry_bind_id(&second, later, next);
    assert(second.len == 1 && registry_lookup_symbol(&second, name) == next);
    assert(registry_unbind_symbol(&second, atom_symbol_id(arena, later)));
    assert(!second.len);
    registry_free(&second);
    puts("PASS: registry binary keys, scope copies, last release and later numeric registration");
}

/* A spelling can acquire a symbol number between a read and a write. */
static void registry_watches(Arena *arena) {
    Registry table;
    registry_init(&table);
    CettaLook look = {0};
    Atom *read = atom_symbol_data(arena, "&computed-a");
    Atom *other = atom_symbol_data(arena, "&computed-b");
    Atom *value = atom_int(arena, 10);
    assert(registry_bind_symbol(&table, read, value));
    space_look_read(&look);
    assert(registry_lookup_symbol(&table, read) == value);
    space_look_rest(&look);

    SharedNames names = {.subject = &table};
    SharedName given = {.symbol = other};
    space_look_name_given(&names, &given);
    assert(!space_look_told(&look));
    assert(atom_symbol_current_id(read) == SYMBOL_ID_NONE);
    assert(atom_symbol_current_id(other) == SYMBOL_ID_NONE);
    SymbolId id = atom_symbol_register_id(read);
    assert(id != SYMBOL_ID_NONE);
    given.symbol = atom_symbol_id(arena, id);
    space_look_name_given(&names, &given);
    assert(space_look_told(&look));
    space_look_end(&look);

    space_look_read(&look);
    assert(registry_lookup_id(&table, id) == value);
    space_look_rest(&look);
    assert(registry_bind_symbol(&table, other, value));
    assert(!space_look_told(&look));
    assert(registry_unbind_symbol(&table, read));
    assert(space_look_told(&look));
    space_look_end(&look);
    registry_free(&table);
    puts("PASS: watches follow the same computed name across registration");
}

static void registry_churn(Arena *arena, SymbolTable *symbols) {
    Registry registry;
    registry_init(&registry);
    uint32_t initial = atomic_load(&symbols->entry_len);
    enum { ROUNDS = 128, WIDTH = 64, SIZE = 2048 };
    char bytes[SIZE];
    memset(bytes, 'x', sizeof(bytes));
    RegisteredSymbolStats stats = {0};
    uint64_t empty_metadata = 0;
    for (unsigned round = 0; round < ROUNDS; round++) {
        ArenaMark mark = arena_mark(arena);
        Atom *keys[WIDTH];
        for (unsigned n = 0; n < WIDTH; n++) {
            uint64_t serial = (uint64_t)round * WIDTH + n;
            memcpy(bytes, &serial, sizeof(serial));
            keys[n] = atom_symbol_data_n(arena, bytes, sizeof(bytes));
            assert(registry_bind_symbol(&registry, keys[n], atom_int(arena, serial)));
        }
        assert(registry.len == WIDTH);
        for (unsigned n = 0; n < WIDTH; n++) {
            Atom *value = registry_lookup_symbol(&registry, keys[n]);
            assert(value && value->ground.ival == (int64_t)round * WIDTH + n);
            assert(registry_unbind_symbol(&registry, keys[n]));
        }
        registered_symbols_stats(registry.text_keys, &stats);
        assert(!stats.entries && !stats.payload_bytes && !stats.holds);
        if (!round) empty_metadata = stats.metadata_bytes;
        assert(stats.metadata_bytes == empty_metadata);
        assert(registry.entries == registry.inline_entries);
        assert(registry.index_slots == registry.inline_index_slots);
        assert(atomic_load(&symbols->entry_len) == initial);
        arena_reset(arena, mark);
    }
    assert(stats.reclaimed_entries == ROUNDS * WIDTH);
    registry_free(&registry);
    printf("PASS: %u runtime registry keys collected without permanent interning\n", ROUNDS * WIDTH);
}

static void state_names(Arena *arena, SymbolTable *symbols) {
    uint32_t initial = atomic_load(&symbols->entry_len);
    for (unsigned turn = 0; turn < 128; turn++) {
        Registry worker;
        registry_init(&worker);
        ArenaMark mark = arena_mark(arena);
        char bytes[64];
        int len = snprintf(bytes, sizeof(bytes), "fresh-worker-state-%u", turn);
        Atom *name = atom_symbol_data_n(arena, bytes, len);
        Atom *value = atom_symbol_data(arena, "state payload kept through a read");
        assert(registry_state_set_symbol(&worker, name, value));
        assert(registry_state_count(&worker) == 1);
        assert(atom_eq(registry_state_lookup_symbol(&worker, name), value));
        Atom *key_copy, *stored;
        assert(registry_state_entry(&worker, 0, arena, &key_copy, &stored));
        assert(atom_eq(key_copy, name));
        Atom *escaped = atom_deep_copy(arena, stored);
        assert(registry_state_set_symbol(&worker, name, atom_int(arena, 12)));
        assert(atom_eq(escaped, value));
        registry_free(&worker);
        assert(atom_eq(escaped, value));
        assert(atomic_load(&symbols->entry_len) == initial);
        arena_reset(arena, mark);
    }
    puts("PASS: named-state ownership, value replacement and worker registry release");
}

static void state_numeric_interop(Arena *arena) {
    Registry registry;
    registry_init(&registry);
    const char bytes[] = {'s', 0, (char)255, 'k'};
    Atom *name = atom_symbol_data_n(arena, bytes, sizeof(bytes));
    assert(atom_symbol_current_id(name) == SYMBOL_ID_NONE);
    assert(registry_state_set_symbol(&registry, name, atom_int(arena, 1)));
    SymbolId key = atom_symbol_register_id(name);
    assert(key != SYMBOL_ID_NONE);
    assert(registry_state_lookup(&registry, key)->ground.ival == 1);
    assert(registry_state_set(&registry, key, atom_int(arena, 2)));
    assert(registry_state_lookup_symbol(&registry, name)->ground.ival == 2);
    assert(registry_state_count(&registry) == 1);
    assert(registry_state_set_symbol(&registry, atom_symbol_id(arena, key),
                                     atom_int(arena, 3)));
    assert(registry_state_lookup(&registry, key)->ground.ival == 3);
    assert(registry_state_count(&registry) == 1);
    assert(!registry_state_lookup(&registry, SYMBOL_ID_NONE));
    assert(!registry_state_set(&registry, SYMBOL_ID_NONE, atom_int(arena, 4)));
    assert(!registry_state_lookup(NULL, key));
    assert(!registry_state_set(NULL, key, atom_int(arena, 4)));
    registry_free(&registry);
    puts("PASS: numbered and spelled state keys share replacement and lookup");
}

static void state_empty_list(Arena *arena) {
    Registry registry;
    registry_init(&registry);
    Atom *list = atom_unit(arena);
    Atom *word = atom_symbol_data(arena, "()");
    Atom *other = atom_expr(arena, &word, 1u);
    assert(!registry_state_revision(&registry, list));
    assert(registry_state_set_symbol(&registry, list, atom_int(arena, 101)));
    assert(registry_state_set_symbol(&registry, word, atom_int(arena, 202)));
    assert(!registry_state_set_symbol(&registry, other, list));
    assert(registry_state_count(&registry) == 2);
    assert(!registry_state_lookup(&registry, SYMBOL_ID_NONE));
    assert(!registry_state_lookup_symbol(&registry, other));
    assert(registry_state_lookup_symbol(&registry, list)->ground.ival == 101);
    for (unsigned i = 0; i < 32; ++i) {
        char bytes[32];
        int n = snprintf(bytes, sizeof(bytes), "reallocate-state-%u", i);
        assert(registry_state_set_symbol(&registry, atom_symbol_data_n(arena, bytes, n), list));
    }
    assert(registry_state_set_symbol(&registry, atom_unit(arena), atom_int(arena, 303)));
    assert(registry_state_revision(&registry, list) == 2);
    assert(registry_state_revision(&registry, word) == 1);
    assert(registry_state_lookup_symbol(&registry, word)->ground.ival == 202);
    Atom *key = NULL, *value = NULL;
    assert(registry_state_entry(&registry, 0, arena, &key, &value));
    assert(atom_eq(key, list) && value->ground.ival == 303);
    assert(registry_state_count(&registry) == 34);
    registry_free(&registry);
    puts("PASS: empty list and same-spelled word keep separate state and revisions");
}

int main(void) {
    SymbolTable symbols;
    symbol_table_init(&symbols);
    g_symbols = &symbols;
    symbol_table_init_builtins(&symbols, &g_builtin_syms);
    g_hashcons = NULL;
    g_var_intern = NULL;
    Arena arena;
    arena_init(&arena);
    registry_keys(&arena);
    registry_watches(&arena);
    registry_churn(&arena, &symbols);
    state_names(&arena, &symbols);
    state_empty_list(&arena);
    state_numeric_interop(&arena);
    arena_free(&arena);
    symbol_table_free(&symbols);
    return 0;
}
