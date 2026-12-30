#define _POSIX_C_SOURCE 200809L

#include <assert.h>
#include <pthread.h>
#include <sched.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#include "shared_transition.h"
#include "space.h"
#include "space_match_backend.h"
#include "symbol.h"
#include "runtime_names.h"

enum {
    BASE_ATOM_COUNT = 64,
    READER_COUNT = 6,
    READER_ROUNDS = 240,
    WRITER_ROUNDS = 360,
};

static const VarId QUERY_VALUE_ID = {UINT64_C(900001)};
static const int64_t OPTIONAL_VALUE = INT64_C(10000);

typedef struct {
    Space *space;
    Atom *query;
    Atom *stable_exact_pattern;
    pthread_barrier_t *start;
    bool ok;
    CettaNameContext names;
} ReaderTask;

typedef struct {
    Space *space;
    AtomId optional_id;
    pthread_barrier_t *start;
    bool ok;
    CettaNameContext names;
} WriterTask;

static void init_symbols(SymbolTable *symbols) {
    symbol_table_init(symbols);
    symbol_table_init_builtins(symbols, &g_builtin_syms);
    g_symbols = symbols;
    g_hashcons = NULL;
    g_var_intern = NULL;
}

static Atom *atom(Arena *arena, SymbolId atom_symbol, int64_t value) {
    Atom *items[2] = {
        atom_symbol_id(arena, atom_symbol),
        atom_int(arena, value),
    };
    return atom_expr(arena, items, 2u);
}

static Atom *atom_query(Arena *arena, SymbolId atom_symbol,
                       SymbolId value_spelling) {
    Atom *items[2] = {
        atom_symbol_id(arena, atom_symbol),
        atom_var_with_spelling(arena, value_spelling, QUERY_VALUE_ID),
    };
    return atom_expr(arena, items, 2u);
}

static bool validate_snapshot(SubstMatchSet *matches,
                              bool *optional_present_out) {
    bool seen[BASE_ATOM_COUNT + 1u] = {false};
    bool optional_present = false;

    if (!matches ||
        (matches->len != BASE_ATOM_COUNT &&
         matches->len != BASE_ATOM_COUNT + 1u)) {
        return false;
    }

    for (CettaIndex i = 0u; i < matches->len; i++) {
        SubstMatch *match = &matches->items[i];
        Atom *value;
        size_t slot;

        if (!match->exact)
            return false;
        value = bindings_lookup_value_id(&match->bindings, QUERY_VALUE_ID).skeleton;
        if (!value || value->kind != ATOM_GROUNDED ||
            value->ground.gkind != GV_INT) {
            return false;
        }
        if (value->ground.ival == OPTIONAL_VALUE) {
            slot = BASE_ATOM_COUNT;
            optional_present = true;
        } else if (value->ground.ival >= 0 &&
                   value->ground.ival < BASE_ATOM_COUNT) {
            slot = (size_t)value->ground.ival;
        } else {
            return false;
        }
        if (seen[slot])
            return false;
        seen[slot] = true;
    }

    for (size_t i = 0u; i < BASE_ATOM_COUNT; i++) {
        if (!seen[i])
            return false;
    }
    if (seen[BASE_ATOM_COUNT] != optional_present)
        return false;
    if ((matches->len == BASE_ATOM_COUNT + 1u) != optional_present)
        return false;
    *optional_present_out = optional_present;
    return true;
}

/* Cursors belong to individual readers, but their pinned occurrence view is
 * shared.  Keep two independently owned cursors alive across writer updates,
 * then release them without an enclosing caller transition. */
static bool validate_occurrence_cursors(Space *space, Atom *pattern) {
    SpaceOccurrenceCursor cursor, clone;
    space_occurrence_cursor_init_empty(&cursor);
    space_occurrence_cursor_init_empty(&clone);
    bool ok = space_occurrence_cursor_init(space, pattern, &cursor);
    if (ok)
        ok = space_occurrence_cursor_clone(&cursor, &clone);
    sched_yield();
    for (unsigned pass = 0u; pass < 2u && ok; pass++) {
        SpaceOccurrenceCursor *current = pass ? &clone : &cursor;
        CettaIndex index;
        CettaCount count = 0u;
        bool seen[BASE_ATOM_COUNT + 1u] = {false};
        SpaceOccurrenceCursorStep step;
        Atom *atom = NULL;
        while ((step = space_occurrence_cursor_next(current, &index, &atom)) ==
               SPACE_OCCURRENCE_CURSOR_ITEM) {
            if (!atom || atom->kind != ATOM_EXPR || atom->expr.len != 2u) {
                ok = false;
                break;
            }
            Atom *value = atom->expr.elems[1];
            if (value->kind != ATOM_GROUNDED || value->ground.gkind != GV_INT) {
                ok = false;
                break;
            }
            int64_t number = value->ground.ival;
            size_t slot = number == OPTIONAL_VALUE ? BASE_ATOM_COUNT :
                number >= 0 && number < BASE_ATOM_COUNT ? (size_t)number :
                BASE_ATOM_COUNT + 1u;
            if (slot > BASE_ATOM_COUNT || seen[slot]) {
                ok = false;
                break;
            }
            seen[slot] = true;
            count++;
        }
        ok = ok && step == SPACE_OCCURRENCE_CURSOR_END &&
            count == current->ceiling;
        for (size_t i = 0u; i < BASE_ATOM_COUNT; i++)
            ok = ok && seen[i];
        space_occurrence_cursor_release(current);
        sched_yield();
    }
    space_occurrence_cursor_release(&clone);
    space_occurrence_cursor_release(&cursor);
    return ok;
}

static void *reader_main(void *opaque) {
    ReaderTask *task = opaque;
    CettaNameContext previous = cetta_name_context_current();
    cetta_name_context_install(&task->names);
    Arena scratch;
    int barrier_result;

    arena_init(&scratch);
    barrier_result = pthread_barrier_wait(task->start);
    task->ok = barrier_result == 0 ||
               barrier_result == PTHREAD_BARRIER_SERIAL_THREAD;
    if (!task->ok) {
        arena_free(&scratch);
        cetta_name_context_install(&previous);
        return NULL;
    }

    cetta_shared_transition_scope_enter();
    for (uint32_t round = 0u; round < READER_ROUNDS && task->ok; round++) {
        ArenaMark mark = arena_mark(&scratch);
        SubstMatchSet matches;
        bool optional_present = false;

        smset_init(&matches);
        space_subst_query(task->space, &scratch, task->query, &matches);
        task->ok = validate_snapshot(&matches, &optional_present);
        smset_free(&matches);
        if (task->ok) {
            bool found = false;
            task->ok = space_match_backend_ground_exact_exists_frontier(
                           task->space, task->stable_exact_pattern,
                           &found) &&
                       found;
        }
        if (task->ok)
            task->ok = validate_occurrence_cursors(
                task->space, (round & 1u) ? task->query :
                    task->query->expr.elems[1]);
        arena_reset(&scratch, mark);
        if ((round & 7u) == 0u)
            sched_yield();
    }
    cetta_shared_transition_scope_leave();
    arena_free(&scratch);
    bindings_thread_cache_free();
    cetta_name_context_install(&previous);
    return NULL;
}

static void *writer_main(void *opaque) {
    WriterTask *task = opaque;
    CettaNameContext previous = cetta_name_context_current();
    cetta_name_context_install(&task->names);
    int barrier_result = pthread_barrier_wait(task->start);

    task->ok = barrier_result == 0 ||
               barrier_result == PTHREAD_BARRIER_SERIAL_THREAD;
    if (!task->ok) {
        cetta_name_context_install(&previous);
        return NULL;
    }

    cetta_shared_transition_scope_enter();
    for (uint32_t round = 0u; round < WRITER_ROUNDS && task->ok; round++) {
        {
            CETTA_SCOPED_SPACE_WRITE(remove_transition, task->space);
            task->ok = space_remove_atom_id(task->space, task->optional_id) &&
                       space_length64(task->space) == BASE_ATOM_COUNT;
        }
        sched_yield();
        {
            CETTA_SCOPED_SPACE_WRITE(add_transition, task->space);
            space_add_atom_id(task->space, task->optional_id);
            task->ok = space_length64(task->space) == BASE_ATOM_COUNT + 1u;
        }
        if ((round & 3u) == 0u)
            sched_yield();
    }
    cetta_shared_transition_scope_leave();
    cetta_name_context_install(&previous);
    return NULL;
}

static void seed_space(Space *space, TermUniverse *universe,
                       const AtomId *base_ids,
                       AtomId optional_id) {
    space_init_with_universe(space, universe);
    assert(space_match_backend_try_set(space, SPACE_ENGINE_NATIVE));
    for (size_t i = 0u; i < BASE_ATOM_COUNT; i++)
        space_add_atom_id(space, base_ids[i]);
    space_add_atom_id(space, optional_id);
    assert(space_length64(space) == BASE_ATOM_COUNT + 1u);
    assert(space->match_backend.native.stree == NULL);
}

static void assert_deferred_outside_concurrent_scope(
        Space *space, Arena *scratch, Atom *query) {
    SubstMatchSet matches;
    bool saw_deferred = false;

    smset_init(&matches);
    space_subst_query(space, scratch, query, &matches);
    assert(matches.len == BASE_ATOM_COUNT + 1u);
    for (CettaIndex i = 0u; i < matches.len; i++)
        saw_deferred |= !matches.items[i].exact;
    assert(saw_deferred);
    smset_free(&matches);
}

static void assert_concurrent_snapshot(Space *space, Arena *scratch,
                                       Atom *query,
                                       bool expected_optional_present) {
    SubstMatchSet matches;
    bool optional_present = false;

    cetta_shared_transition_scope_enter();
    smset_init(&matches);
    space_subst_query(space, scratch, query, &matches);
    assert(validate_snapshot(&matches, &optional_present));
    assert(optional_present == expected_optional_present);
    smset_free(&matches);
    cetta_shared_transition_scope_leave();
}

/* The two publishers have disjoint write guards. Each contributes a
 * copy of the same value to the reader's view. */
static void check_composed_read(TermUniverse *universe, const AtomId *ids,
                                AtomId optional, Atom *pattern) {
    Space importer, members[2];
    space_init_with_universe(&importer, universe);
    pthread_t workers[2];
    WriterTask tasks[2];
    pthread_barrier_t start;
    assert(!pthread_barrier_init(&start, NULL, 3));
    for (size_t i = 0; i < 2; ++i) {
        seed_space(&members[i], universe, ids, optional);
        assert(space_add_dependency(&importer, &members[i]));
        tasks[i] = (WriterTask){.space = &members[i], .optional_id = optional,
                                 .start = &start, .names = cetta_name_context_current()};
    }
    SpaceEntry entry;
    assert(space_entry_open(&importer, &entry));
    for (size_t i = 0; i < 2; ++i)
        assert(!pthread_create(&workers[i], NULL, writer_main, &tasks[i]));
    cetta_shared_transition_scope_enter();
    int status = pthread_barrier_wait(&start);
    assert(!status || status == PTHREAD_BARRIER_SERIAL_THREAD);
    for (size_t n = 0; n < READER_ROUNDS; ++n) {
        Atom **items;
        CettaCount count;
        assert(space_entry_candidates(&entry, pattern, &items, &count));
        unsigned copies = 0;
        for (size_t i = 0; i < count; ++i)
            copies += atom_eq(pattern, items[i]);
        free(items);
        assert(copies == 2);
        sched_yield();
    }
    for (size_t i = 0; i < 2; ++i) {
        assert(!pthread_join(workers[i], NULL) && tasks[i].ok);
        CETTA_SCOPED_SPACE_WRITE(end, &members[i]);
        assert(space_remove_atom_id(&members[i], optional));
    }
    assert(space_entry_added(&entry, optional) == -2);
    space_entry_close(&entry);
    cetta_shared_transition_scope_leave();
    assert(!pthread_barrier_destroy(&start));
    space_free(&importer);
    for (size_t i = 0; i < 2; ++i)
        space_free(&members[i]);
}

static void check_guard_storage(void) {
    /* A small acquisition followed by a larger set in reverse order.
     * The old holds survive growth and a nested read shares its parent. */
    CettaGuard guards[41];
    CettaGuardRequest requests[41];
    for (unsigned i = 0; i < 41; ++i) {
        cetta_guard_init(&guards[i]);
        requests[40u - i] = (CettaGuardRequest){&guards[i], CETTA_GUARD_READ};
    }
    for (unsigned round = 0; round < 2; ++round) {
        CettaGuardSection outer = {0}, inner = {0};
        cetta_shared_transition_scope_enter();
        assert(cetta_guard_section_acquire(&outer, requests, 1) == CETTA_GUARD_ACQUIRED);
        assert(cetta_guard_section_acquire(&outer, requests, 41) == CETTA_GUARD_REACQUIRED);
        assert(cetta_guard_section_acquire(&inner, requests + 1, 2) == CETTA_GUARD_ACQUIRED);
        cetta_guard_section_end(&inner);
        for (unsigned i = 0; i < 41; ++i)
            assert(cetta_guard_held(&guards[i], CETTA_GUARD_READ));
        cetta_guard_section_end(&outer);
        assert(!cetta_guard_any_held());
        cetta_shared_transition_scope_leave();
    }
}

/* Every round starts with a rigid posting still available after a swap.
 * An enumeration asks the bucket to restore branch order while the other
 * readers select one key. No reader may see a partial replacement. */
enum { EQUATION_ROUNDS = 12 };

static void meet_equation_readers(pthread_barrier_t *barrier) {
    int result = pthread_barrier_wait(barrier);
    assert(result == 0 || result == PTHREAD_BARRIER_SERIAL_THREAD);
}

static void *equation_reader(void *opaque) {
    ReaderTask *task = opaque;
    CettaNameContext previous = cetta_name_context_current();
    cetta_name_context_install(&task->names);
    Arena scratch;
    arena_init(&scratch);
    cetta_shared_transition_scope_enter();
    for (unsigned round = 1u; round <= EQUATION_ROUNDS; round++) {
        meet_equation_readers(task->start);
        ArenaMark mark = arena_mark(&scratch);
        {
            CETTA_SCOPED_SPACE_OBSERVE(observe, task->space);
            CettaRuleDescriptor rule;
            Atom *key = task->stable_exact_pattern;
            SpaceEquationCursor cursor;
            assert(space_equation_cursor_init(task->space, atom_head_symbol_id(key), &cursor));
            SpaceEquationOccurrence row;
            assert(space_rule_cursor_read(&cursor, &row) == SPACE_EQUATION_CURSOR_ITEM);
            if (space_rule_single_candidate(task->space, key,
                    CETTA_RULE_SYNTAX_ORDINARY, &rule))
                assert(rule.body->kind == ATOM_GROUNDED && rule.body->ground.ival == 0);
            QueryResults answers;
            query_results_init(&answers);
            query_equations(task->space, task->query, &scratch, &answers);
            assert(answers.len == (key == task->query ? 1u : BASE_ATOM_COUNT - round));
            assert(space_rule_single_candidate(task->space, key,
                CETTA_RULE_SYNTAX_ORDINARY, &rule));
            assert(rule.body->ground.ival == 0);
            for (unsigned i = 1u; i < BASE_ATOM_COUNT - round; ++i) {
                CettaIndex previous = row.id.logical_index;
                assert(space_rule_cursor_read(&cursor, &row) == SPACE_EQUATION_CURSOR_ITEM);
                assert(row.id.logical_index > previous);
                assert(row.id.equation_id ==
                    space_get_atom_id_at64(task->space, row.id.logical_index));
            }
            assert(space_rule_cursor_read(&cursor, &row) == SPACE_EQUATION_CURSOR_END);
            query_results_free(&answers);
        }
        arena_reset(&scratch, mark);
        meet_equation_readers(task->start);
    }
    cetta_shared_transition_scope_leave();
    arena_free(&scratch);
    bindings_thread_cache_free();
    cetta_name_context_install(&previous);
    return NULL;
}

static void check_equation_readers(TermUniverse *universe, Arena *arena,
                                    SymbolId head, SymbolId variable) {
    Space s;
    space_init_with_universe(&s, universe);
    AtomId ids[BASE_ATOM_COUNT];
    AtomId data = term_universe_store_atom_id(universe, NULL, atom_int(arena, -1));
    assert(data != CETTA_ATOM_ID_NONE);
    for (unsigned i = 0u; i < EQUATION_ROUNDS; i++)
        space_add_atom_id(&s, data);
    Atom *equal = atom_symbol_id(arena, g_builtin_syms.equals);
    for (unsigned i = 0u; i < BASE_ATOM_COUNT; i++) {
        Atom *eq = atom_expr3(arena, equal, atom(arena, head, i), atom_int(arena, i));
        ids[i] = term_universe_store_atom_id(universe, NULL, eq);
        assert(ids[i] != CETTA_ATOM_ID_NONE);
        space_add_atom_id(&s, ids[i]);
    }
    assert(space_equations_may_match_known_head(&s, head));
    Atom *all = atom_query(arena, head, variable);
    Atom *key = atom(arena, head, 0);
    pthread_barrier_t start;
    assert(!pthread_barrier_init(&start, NULL, READER_COUNT + 1u));
    pthread_t workers[READER_COUNT];
    ReaderTask tasks[READER_COUNT];
    for (unsigned i = 0u; i < READER_COUNT; i++) {
        tasks[i] = (ReaderTask){.space = &s, .start = &start,
            .stable_exact_pattern = key, .query = (i & 1u) ? all : key,
            .names = cetta_name_context_current()};
        assert(!pthread_create(&workers[i], NULL, equation_reader, &tasks[i]));
    }
    cetta_shared_transition_scope_enter();
    for (unsigned i = 1u; i <= EQUATION_ROUNDS; i++) {
        {
            CETTA_SCOPED_SPACE_WRITE(edit, &s);
            assert(space_remove_atom_id(&s, data));
            assert(!s.native.eq_idx_dirty);
            assert(space_remove_atom_id(&s, ids[i]));
            assert(!s.native.eq_idx_dirty);
        }
        meet_equation_readers(&start);
        meet_equation_readers(&start);
    }
    cetta_shared_transition_scope_leave();
    for (unsigned i = 0u; i < READER_COUNT; i++)
        assert(!pthread_join(workers[i], NULL));
    assert(!pthread_barrier_destroy(&start));
    space_free(&s);
}

int main(void) {
    check_guard_storage();
    SymbolTable symbols;
    Arena persistent;
    Arena construction;
    TermUniverse universe;
    Space deferred_space;
    Space concurrent_space;
    AtomId base_ids[BASE_ATOM_COUNT];
    AtomId optional_id;
    pthread_barrier_t start;
    pthread_t readers[READER_COUNT];
    pthread_t writer;
    ReaderTask reader_tasks[READER_COUNT];
    WriterTask writer_task;
    SymbolId atom_symbol;
    SymbolId value_spelling;
    Atom *query;
    Atom *stable_exact_pattern;

    init_symbols(&symbols);
    arena_init(&persistent);
    arena_init(&construction);
    term_universe_init(&universe);
    term_universe_set_persistent_arena(&universe, &persistent);
    atom_symbol = symbol_intern_cstr(&symbols, "concurrent-index-atom");
    value_spelling = symbol_intern_cstr(&symbols, "concurrent-index-value");
    check_equation_readers(&universe, &construction, atom_symbol, value_spelling);

    for (size_t i = 0u; i < BASE_ATOM_COUNT; i++) {
        base_ids[i] = term_universe_store_atom_id(
            &universe, NULL, atom(&construction, atom_symbol, (int64_t)i));
        assert(base_ids[i] != CETTA_ATOM_ID_NONE);
        assert(term_universe_get_atom(&universe, base_ids[i]) != NULL);
    }
    optional_id = term_universe_store_atom_id(
        &universe, NULL, atom(&construction, atom_symbol, OPTIONAL_VALUE));
    assert(optional_id != CETTA_ATOM_ID_NONE);
    Atom *optional = term_universe_get_atom(&universe, optional_id);
    assert(optional);
    check_composed_read(&universe, base_ids, optional_id, optional);
    query = atom_query(&persistent, atom_symbol, value_spelling);
    stable_exact_pattern = term_universe_get_atom(&universe, base_ids[0]);
    assert(stable_exact_pattern != NULL);

    seed_space(&deferred_space, &universe, base_ids, optional_id);
    assert_deferred_outside_concurrent_scope(
        &deferred_space, &construction, query);
    space_free(&deferred_space);

    seed_space(&concurrent_space, &universe, base_ids, optional_id);
    assert_concurrent_snapshot(
        &concurrent_space, &construction, query, true);
    {
        CETTA_SCOPED_SPACE_WRITE(remove_transition, &concurrent_space);
        assert(space_remove_atom_id(&concurrent_space, optional_id));
    }
    assert_concurrent_snapshot(
        &concurrent_space, &construction, query, false);
    {
        CETTA_SCOPED_SPACE_WRITE(add_transition, &concurrent_space);
        space_add_atom_id(&concurrent_space, optional_id);
    }
    assert_concurrent_snapshot(
        &concurrent_space, &construction, query, true);

    assert(pthread_barrier_init(&start, NULL, READER_COUNT + 1u) == 0);
    for (size_t i = 0u; i < READER_COUNT; i++) {
        reader_tasks[i] = (ReaderTask){
            .space = &concurrent_space,
            .query = query,
            .stable_exact_pattern = stable_exact_pattern,
            .start = &start,
            .names = cetta_name_context_current(),
        };
        assert(pthread_create(&readers[i], NULL, reader_main,
                              &reader_tasks[i]) == 0);
    }
    writer_task = (WriterTask){
        .space = &concurrent_space,
        .optional_id = optional_id,
        .start = &start,
        .names = cetta_name_context_current(),
    };
    assert(pthread_create(&writer, NULL, writer_main, &writer_task) == 0);

    for (size_t i = 0u; i < READER_COUNT; i++) {
        assert(pthread_join(readers[i], NULL) == 0);
        assert(reader_tasks[i].ok);
    }
    assert(pthread_join(writer, NULL) == 0);
    assert(writer_task.ok);
    assert(pthread_barrier_destroy(&start) == 0);
    assert(concurrent_space.match_backend.native.pinned == NULL);
    assert(concurrent_space.match_backend.native.match_trie_pins == 0u);
    assert(space_length64(&concurrent_space) == BASE_ATOM_COUNT + 1u);
    assert_concurrent_snapshot(
        &concurrent_space, &construction, query, true);
    assert(concurrent_space.match_backend.native.stree != NULL);
    assert(!concurrent_space.match_backend.native.stree_dirty);

    space_free(&concurrent_space);
    term_universe_free(&universe);
    arena_free(&construction);
    arena_free(&persistent);
    bindings_thread_cache_free();
    g_symbols = NULL;
    symbol_table_free(&symbols);
    puts("PASS: shared Space concurrent index snapshots");
    return 0;
}
