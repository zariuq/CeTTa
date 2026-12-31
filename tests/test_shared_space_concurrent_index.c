#define _POSIX_C_SOURCE 200809L

#include <assert.h>
#include <errno.h>
#include <pthread.h>
#include <sched.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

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

/* Concurrent reads begin with dirty indices. Each worker owns its result
 * arena; the caller keeps the shared spaces, universe and symbols live.
 * Mutations occur only after joining the previous episode. */
typedef struct {
    SymbolTable *symbols;
    CettaNameContext names;
    Space *space;
    Atom *subject;
    const SymbolId *expected;
    uint32_t expected_count;
    uint32_t mode;
    pthread_barrier_t *start;
    uint64_t checks;
} TypeReaderTask;

static void check_type_result(TypeReaderTask *task, Atom **types,
                               uint32_t count, bool inferred) {
    if (inferred && task->expected_count == 0u) {
        assert(count == 1u);
        assert(atom_is_symbol_id(types[0], g_builtin_syms.undefined_type));
        task->checks += 2u;
        return;
    }
    assert(count == task->expected_count);
    task->checks++;
    for (uint32_t i = 0u; i < count; ++i) {
        assert(atom_is_symbol_id(types[i], task->expected[i]));
        task->checks++;
    }
}

static void *type_reader_main(void *raw) {
    TypeReaderTask *task = raw;
    CettaNameContext previous = cetta_name_context_current();
    cetta_name_context_install(&task->names);
    assert(g_symbols == task->symbols);
    g_hashcons = NULL;
    assert(g_var_intern == NULL);
    Arena results;
    arena_init(&results);
    int started = pthread_barrier_wait(task->start);
    assert(started == 0 || started == PTHREAD_BARRIER_SERIAL_THREAD);
    cetta_shared_transition_scope_enter();
    for (uint32_t round = 0u; round < 80u; ++round) {
        ArenaMark mark = arena_mark(&results);
        Atom **types = NULL;
        uint32_t count = 0u;
        bool inferred = task->mode == 0u;
        if (task->mode == 0u) {
            count = get_atom_types(task->space, &results, task->subject, &types);
        } else if (task->mode == 1u) {
            assert(space_get_declared_types_checked(task->space, &results,
                task->subject, &types, &count));
            task->checks++;
        } else {
            assert(space_head_declares_type(task->space, atom_symbol_current_id(task->subject))
                == (task->expected_count != 0u));
            count = space_get_declared_types(task->space, &results,
                task->subject, &types);
            task->checks++;
        }
        check_type_result(task, types, count, inferred);
        free(types);
        assert(!cetta_shared_transition_guard_held_by_current_thread());
        assert(cetta_shared_transition_scope_active());
        task->checks += 2u;
        if (round == 0u) {
            CETTA_SCOPED_SHARED_TRANSITION(outer_read);
            assert(cetta_shared_transition_guard_held_by_current_thread());
            types = NULL;
            assert(space_get_declared_types_checked(task->space, &results,
                task->subject, &types, &count));
            check_type_result(task, types, count, false);
            free(types);
            assert(cetta_shared_transition_guard_held_by_current_thread());
            task->checks += 3u;
        }
        assert(!cetta_shared_transition_guard_held_by_current_thread());
        task->checks++;
        arena_reset(&results, mark);
        if ((round & 7u) == 0u) sched_yield();
    }
    cetta_shared_transition_scope_leave();
    assert(!cetta_shared_transition_scope_active());
    assert(!cetta_shared_transition_guard_held_by_current_thread());
    task->checks += 2u;
    arena_free(&results);
    bindings_thread_cache_free();
    cetta_name_context_install(&previous);
    return NULL;
}

static uint64_t type_read_episode(SymbolTable *symbols, Space *space,
        Atom *subject, const SymbolId *expected, uint32_t count) {
    enum { READERS = 6 };
    pthread_barrier_t start;
    pthread_t threads[READERS];
    TypeReaderTask tasks[READERS];
    CettaNameContext names = cetta_name_context_current();
    assert(pthread_barrier_init(&start, NULL, READERS) == 0);
    for (uint32_t i = 0u; i < READERS; ++i) {
        tasks[i] = (TypeReaderTask){.symbols=symbols, .names=names,
            .space=space, .subject=subject, .expected=expected,
            .expected_count=count, .mode=i%3u, .start=&start};
        assert(pthread_create(&threads[i], NULL, type_reader_main, &tasks[i]) == 0);
    }
    uint64_t checks = 0u;
    for (uint32_t i = 0u; i < READERS; ++i) {
        assert(pthread_join(threads[i], NULL) == 0);
        checks += tasks[i].checks;
    }
    assert(pthread_barrier_destroy(&start) == 0);
    return checks;
}

static AtomId type_row(TermUniverse *universe, Arena *construction,
                       Atom *subject, SymbolId type) {
    Atom *items[] = {atom_symbol_id(construction, g_builtin_syms.colon),
        subject, atom_symbol_id(construction, type)};
    AtomId id = term_universe_store_atom_id(universe, NULL,
        atom_expr(construction, items, 3u));
    assert(id != CETTA_ATOM_ID_NONE);
    return id;
}

static void check_concurrent_declared_types(SymbolTable *symbols) {
    Arena persistent, construction;
    arena_init(&persistent); arena_init(&construction);
    TermUniverse universe;
    term_universe_init(&universe);
    term_universe_set_persistent_arena(&universe, &persistent);
    Space own, dependency, empty;
    space_init_with_universe(&own, &universe);
    space_init_with_universe(&dependency, &universe);
    space_init_with_universe(&empty, &universe);
    SymbolId name = symbol_intern_cstr(symbols, "cold-concurrent-subject");
    Atom *subject = atom_symbol_id(&construction, name);
    SymbolId types[5];
    const char *names[] = {"ColdT0", "ColdT1", "ColdT2", "ColdT3", "ColdT4"};
    AtomId rows[5];
    for (uint32_t i = 0u; i < 5u; ++i) {
        types[i] = symbol_intern_cstr(symbols, names[i]);
        rows[i] = type_row(&universe, &construction, subject, types[i]);
    }
    space_add_atom_id(&own, rows[0]); space_add_atom_id(&own, rows[0]);
    space_add_atom_id(&own, rows[1]); space_add_atom_id(&own, rows[4]);
    space_add_atom_id(&dependency, rows[2]);
    space_add_atom_id(&dependency, rows[2]);
    space_add_atom_id(&dependency, rows[4]);
    assert(space_remove_atom_id(&own, rows[4]));
    assert(space_remove_atom_id(&dependency, rows[4]));
    assert(space_add_dependency(&own, &dependency));
    assert(own.native.ty_idx_dirty && dependency.native.ty_idx_dirty);
    SpaceReadToken before = space_read_token(&own);
    SymbolId first[] = {types[0], types[0], types[1], types[2], types[2]};
    uint64_t checks = type_read_episode(symbols, &own, subject, first, 5u);
    assert(space_read_token_is_current(before));
    assert(!own.native.ty_idx_dirty && !dependency.native.ty_idx_dirty);
    assert(space_remove_atom_id(&own, rows[1]));
    space_add_atom_id(&own, rows[3]);
    assert(!space_read_token_is_current(before));
    SpaceReadToken after_own = space_read_token(&own);
    space_add_atom_id(&dependency, rows[4]);
    assert(!space_read_token_is_current(after_own));
    assert(own.native.ty_idx_dirty);
    /* Removing and restoring a dependency row makes its next read cold too. */
    assert(space_remove_atom_id(&dependency, rows[4]));
    space_add_atom_id(&dependency, rows[4]);
    assert(dependency.native.ty_idx_dirty);
    SymbolId second[] = {types[0], types[0], types[3], types[2], types[2], types[4]};
    checks += type_read_episode(symbols, &own, subject, second, 6u);
    checks += type_read_episode(symbols, &empty, subject, NULL, 0u);
    Atom **serial = NULL;
    uint32_t count = space_get_declared_types(&own, &construction, subject, &serial);
    assert(count == 6u && !cetta_shared_transition_scope_active());
    for (uint32_t i = 0u; i < count; ++i)
        assert(atom_is_symbol_id(serial[i], second[i]));
    free(serial);
    space_free(&empty); space_free(&own); space_free(&dependency);
    term_universe_free(&universe);
    arena_free(&construction); arena_free(&persistent);
    printf("PASS: cold concurrent type reads, revisions, nested guards (%llu checks)\n",
        (unsigned long long)checks);
}

typedef struct {
    CettaNameContext names;
    Space *space;
    Atom *present;
    Atom *absent;
    pthread_barrier_t *start;
    unsigned mode;
    uint64_t checks;
} MembershipReaderTask;

static bool membership_read(MembershipReaderTask *task, Atom *query) {
    bool applicable = false;
    bool found = false;
    switch (task->mode) {
    case 0u:
        return space_contains_exact(task->space, query);
    case 1u:
        found = space_contains_exact_symbol_application(task->space,
            atom_head_symbol_id(query), query->expr.elems + 1u,
            query->expr.len - 1u, &applicable);
        break;
    case 2u:
        found = space_match_exists_ground_exact_expression_coordinates(
            task->space, query->expr.elems, query->expr.len, &applicable);
        break;
    case 3u:
        found = space_contains_canonical(task->space, query, &applicable);
        break;
    default:
        found = space_match_exists_ground_exact(task->space, query, &applicable);
        break;
    }
    /* A ground match finds an identical row by identity; a miss of a row
     * holding a number is left to the matcher, which HE lets match another
     * spelling of that number (1 with 1.0). */
    assert(applicable || (task->mode == 4u && !found));
    task->checks++;
    return found;
}

static void *membership_reader_main(void *raw) {
    MembershipReaderTask *task = raw;
    CettaNameContext previous = cetta_name_context_current();
    cetta_name_context_install(&task->names);
    cetta_shared_transition_scope_enter();
    int started = pthread_barrier_wait(task->start);
    assert(started == 0 || started == PTHREAD_BARRIER_SERIAL_THREAD);
    for (unsigned round = 0u; round < 80u; round++) {
        assert(membership_read(task, task->present));
        assert(!membership_read(task, task->absent));
        assert(!cetta_shared_transition_guard_held_by_current_thread());
        task->checks += 3u;
        if (round == 0u) {
            CETTA_SCOPED_SHARED_TRANSITION(outer);
            assert(membership_read(task, task->present));
            assert(!membership_read(task, task->absent));
            assert(cetta_shared_transition_guard_held_by_current_thread());
            task->checks += 3u;
        }
        if ((round & 7u) == 0u) sched_yield();
    }
    assert(!cetta_shared_transition_guard_held_by_current_thread());
    cetta_shared_transition_scope_leave();
    assert(!cetta_shared_transition_scope_active());
    task->checks += 2u;
    cetta_name_context_install(&previous);
    return NULL;
}

static uint64_t membership_read_episode(Space *space, Atom *present, Atom *absent) {
    enum { READERS = 10 };
    pthread_barrier_t start;
    pthread_t threads[READERS];
    MembershipReaderTask tasks[READERS];
    CettaNameContext names = cetta_name_context_current();
    assert(pthread_barrier_init(&start, NULL, READERS) == 0);
    for (unsigned i = 0u; i < READERS; i++) {
        tasks[i] = (MembershipReaderTask){.names=names, .space=space,
            .present=present, .absent=absent, .start=&start, .mode=i%5u};
        assert(pthread_create(&threads[i], NULL, membership_reader_main, &tasks[i]) == 0);
    }
    uint64_t checks = 0u;
    for (unsigned i = 0u; i < READERS; i++) {
        assert(pthread_join(threads[i], NULL) == 0);
        checks += tasks[i].checks;
    }
    assert(pthread_barrier_destroy(&start) == 0);
    return checks;
}

static void check_concurrent_membership(SymbolTable *symbols) {
    Arena persistent, construction;
    arena_init(&persistent); arena_init(&construction);
    TermUniverse universe;
    term_universe_init(&universe);
    term_universe_set_persistent_arena(&universe, &persistent);
    Space space; space_init_with_universe(&space, &universe);
    SymbolId head = symbol_intern_cstr(symbols, "cold-membership-row");
    AtomId last = CETTA_ATOM_ID_NONE;
    for (unsigned i = 0u; i < 256u; i++) {
        last = term_universe_store_atom_id(&universe, NULL, atom(&construction, head, i));
        assert(last != CETTA_ATOM_ID_NONE);
        space_add_atom_id(&space, last);
    }
    assert(space.native.id_present_synced_len < space_length64(&space));
    Atom *present = atom(&construction, head, 255), *absent = atom(&construction, head, 999);
    SpaceReadToken before = space_read_token(&space);
    uint64_t checks = membership_read_episode(&space, present, absent);
    assert(space_read_token_is_current(before));
    assert(space_remove_atom_id(&space, last));
    space_add_atom_id(&space, term_universe_store_atom_id(&universe, NULL, absent));
    assert(!space_read_token_is_current(before));
    SpaceReadToken after = space_read_token(&space);
    checks += membership_read_episode(&space, absent, present);
    assert(space_read_token_is_current(after));
    assert(space_contains_exact(&space, absent) && !space_contains_exact(&space, present));
    assert(!cetta_shared_transition_scope_active());
    space_free(&space); term_universe_free(&universe);
    arena_free(&construction); arena_free(&persistent);
    printf("PASS: cold concurrent membership, misses, revisions, nested guards (%llu checks)\n",
        (unsigned long long)checks);
}

static void refresh_read_view(SpaceReadView *view,const Space *space) {
    space_read_view_release(view);
    assert(space_read_view_capture(space,view));
    assert(space_read_view_is_current(view));
}

static void check_read_view_lifetimes(TermUniverse *universe,AtomId token) {
    Space a,b,module,importer,outer,overlay,own,image;
    space_init_with_universe(&a,universe);space_init_with_universe(&b,universe);
    space_init_with_universe(&module,universe);space_init_with_universe(&importer,universe);
    space_init_with_universe(&outer,universe);
    space_init_with_universe(&image,universe);
    space_add_atom_id(&a,token);space_add_atom_id(&module,token);
    SpaceReadView view={0},copy={0},stale={0},dependent={0},outer_read={0};
    refresh_read_view(&view,&a);
    assert(!view.bases && !view.base_watches);
    assert(space_read_view_clone(&view,&copy));
    space_add_atom_id(&b,token);
    assert(space_read_view_is_current(&view) && space_read_view_is_current(&copy));
    space_add_atom_id(&a,token);
    assert(!space_read_view_is_current(&view) && !space_read_view_is_current(&copy));
    assert(space_read_view_clone(&view,&stale) && !space_read_view_is_current(&stale));
    space_read_view_release(&copy);space_read_view_release(&stale);

    space_init_overlay(&overlay,&a);refresh_read_view(&view,&overlay);
    assert(view.base_count==1u);
    space_add_atom_id(&b,token);assert(space_read_view_is_current(&view));
    space_add_atom_id(&a,token);assert(!space_read_view_is_current(&view));
    space_read_view_release(&view);space_free(&overlay);

    assert(space_add_dependency(&importer,&module));refresh_read_view(&dependent,&importer);
    assert(space_add_dependency(&outer,&importer));refresh_read_view(&outer_read,&outer);
    refresh_read_view(&view,&module);
    assert(space_match_backend_try_set(&module,SPACE_ENGINE_NATIVE_CANDIDATE_EXACT));
    assert(!space_read_view_is_current(&view) && !space_read_view_is_current(&dependent));
    assert(space_read_view_is_current(&outer_read));
    refresh_read_view(&dependent,&importer);
    space_add_atom_id(&module,token);assert(!space_read_view_is_current(&dependent));
    assert(space_read_view_is_current(&outer_read));
    refresh_read_view(&dependent,&importer);refresh_read_view(&view,&module);
    assert(space_mark_imported_prefix(&module));
    assert(!space_read_view_is_current(&view) && !space_read_view_is_current(&dependent));
    refresh_read_view(&dependent,&importer);refresh_read_view(&view,&a);
    assert(space_copy_module_view(&a,&module));
    assert(!space_read_view_is_current(&view) && space_read_view_is_current(&dependent));

    assert(space_init_module_own_view(&own,&module));refresh_read_view(&view,&own);
    assert(space_module_own_view_select(&own,&b));assert(!space_read_view_is_current(&view));
    refresh_read_view(&view,&own);space_module_own_view_release(&own,&b);
    assert(!space_read_view_is_current(&view));refresh_read_view(&view,&own);
    space_free(&module);
    assert(!space_read_view_is_current(&view) && !space_read_view_is_current(&dependent));
    space_read_view_release(&view);space_read_view_release(&dependent);
    space_read_view_release(&outer_read);
    space_free(&own);space_free(&outer);space_free(&importer);

    refresh_read_view(&view,&a);SpaceReadToken logical=view.root;
    assert(space_match_backend_try_set(&a,SPACE_ENGINE_NATIVE_CANDIDATE_EXACT));
    assert(!space_read_view_is_current(&view) && space_read_token_is_current(logical));
    refresh_read_view(&view,&a);
    assert(space_match_backend_try_set(&a,SPACE_ENGINE_NATIVE_CANDIDATE_EXACT));
    assert(space_read_view_is_current(&view));
    space_add_atom_id(&image,token);refresh_read_view(&copy,&image);
    space_replace_contents(&a,&image);
    assert(!space_read_view_is_current(&view) && !space_read_view_is_current(&copy));
    space_read_view_release(&view);space_read_view_release(&copy);

    /* The physical stack header remains held and all operations are
     * quiescent here. Concurrent atomic_init/destruction is not permitted. */
    space_free(&b);space_init_with_universe(&b,universe);refresh_read_view(&view,&b);
    uint64_t old=view.root_watch.expected;
    space_free(&b);space_init_with_universe(&b,universe);
    assert(view.root.revision==space_revision(&b));
    assert(atomic_load_explicit(&b.read_stamp,memory_order_acquire)!=old);
    assert(!space_read_view_is_current(&view));space_read_view_release(&view);
    space_free(&b);assert(space_read_view_capture(&b,&view));
    assert(!space_read_view_is_current(&view));space_read_view_release(&view);
    space_free(&image);space_free(&a);
    puts("PASS: read-view stamps cover dependencies, projections, backend changes, moves and retired lifetimes; unrelated Spaces and stale clones retain their meaning");
}

static void check_read_view_checkpoint_currency(TermUniverse *universe) {
    Space source;space_init_with_universe(&source,universe);
    SpaceCheckpointBudget complete={.work_limit=100000u,.byte_limit=SIZE_MAX};
    assert(space_checkpoint_native_admitted(&source,&complete));
    const uint64_t invalid[]={0u,UINT64_MAX};
    for(size_t i=0u;i<2u;i++) {
        atomic_store_explicit(&source.read_stamp,invalid[i],memory_order_release);
        SpaceReadView view={0};assert(space_read_view_capture(&source,&view));
        assert(!space_read_view_is_current(&view));
        Space image;bool ready=false;
        SpaceCheckpointBudget budget={.work_limit=100000u,.byte_limit=SIZE_MAX};
        assert(!space_checkpoint_native_copy(&source,&image,&ready,&budget));
        assert(!ready && budget.refusal && !strcmp(budget.refusal,"WorldNativeAuthority"));
        space_read_view_release(&view);space_read_view_invalidate(&source);
    }
    space_free(&source);
    puts("PASS: checkpoint copying cannot repair a poisoned zero or maximum read-view stamp");
}

typedef struct {
    const SpaceReadView *view;
    pthread_mutex_t mutex;
    pthread_cond_t ready;
    bool done,current;
} ReadViewCheck;

static void *read_view_check_thread(void *raw) {
    ReadViewCheck *check=raw;
    cetta_shared_transition_scope_enter();
    bool current=space_read_view_is_current(check->view);
    cetta_shared_transition_scope_leave();
    assert(pthread_mutex_lock(&check->mutex)==0);
    check->current=current;check->done=true;
    assert(pthread_cond_signal(&check->ready)==0);
    assert(pthread_mutex_unlock(&check->mutex)==0);
    return NULL;
}

static void check_read_view_without_transition_lock(TermUniverse *universe) {
    Space space,overlay;space_init_with_universe(&space,universe);
    space_init_overlay(&overlay,&space);
    for(unsigned path=0u;path<2u;path++) {
    SpaceReadView view={0};refresh_read_view(&view,path?&overlay:&space);
    ReadViewCheck check={.view=&view};
    pthread_condattr_t attr;assert(pthread_condattr_init(&attr)==0);
    assert(pthread_condattr_setclock(&attr,CLOCK_MONOTONIC)==0);
    assert(pthread_mutex_init(&check.mutex,NULL)==0);
    assert(pthread_cond_init(&check.ready,&attr)==0);
    assert(pthread_condattr_destroy(&attr)==0);
    cetta_shared_transition_scope_enter();
    CettaSharedTransitionGuard held={0};cetta_shared_transition_guard_enter(&held);
    assert(cetta_shared_transition_guard_held_by_current_thread());
    pthread_t reader;assert(pthread_create(&reader,NULL,read_view_check_thread,&check)==0);
    struct timespec deadline;assert(clock_gettime(CLOCK_MONOTONIC,&deadline)==0);
    deadline.tv_sec+=10;
    assert(pthread_mutex_lock(&check.mutex)==0);
    int waited=0;
    while(!check.done && !waited)waited=pthread_cond_timedwait(&check.ready,&check.mutex,&deadline);
    assert(!waited || waited==ETIMEDOUT);
    bool completed_while_held=check.done;
    assert(pthread_mutex_unlock(&check.mutex)==0);
    cetta_shared_transition_guard_leave(&held);cetta_shared_transition_scope_leave();
    assert(pthread_join(reader,NULL)==0);
    assert(completed_while_held && check.current);
    assert(pthread_cond_destroy(&check.ready)==0);
    assert(pthread_mutex_destroy(&check.mutex)==0);
    space_read_view_release(&view);
    }
    space_free(&overlay);space_free(&space);
    puts("PASS: a concurrent read-view check completes while another thread holds the representation mutex");
}

typedef struct {
    Space *own,*left,*right;
    pthread_barrier_t *start;
} ReadViewTopology;

static void *read_view_topology_writer(void *raw) {
    ReadViewTopology *task=raw;
    cetta_shared_transition_scope_enter();
    (void)pthread_barrier_wait(task->start);
    for(unsigned i=0u;i<512u;i++) {
        assert(space_module_own_view_select(task->own,i&1u?task->left:task->right));
        if(!(i&7u))sched_yield();
    }
    cetta_shared_transition_scope_leave();return NULL;
}

static void check_read_view_topology_race(TermUniverse *universe) {
    Space left,right,own;
    space_init_with_universe(&left,universe);space_init_with_universe(&right,universe);
    assert(space_init_module_own_view(&own,&left));
    pthread_barrier_t start;assert(pthread_barrier_init(&start,NULL,2u)==0);
    ReadViewTopology task={&own,&left,&right,&start};pthread_t writer;
    assert(pthread_create(&writer,NULL,read_view_topology_writer,&task)==0);
    cetta_shared_transition_scope_enter();(void)pthread_barrier_wait(&start);
    for(unsigned i=0u;i<512u;i++) {
        SpaceReadView view={0};assert(space_read_view_capture(&own,&view));
        assert(view.base_count==1u);
        assert(view.bases[0].space==&left || view.bases[0].space==&right);
        (void)space_read_view_is_current(&view);
        {
            /* Compare the two observations at one instant. The writer
             * selects storage under the view's guard, independently of
             * the world channel. Keep the validation above lock-free. */
            CETTA_SCOPED_SPACE_OBSERVE(inspection, &own);
            assert(space_guard_held(&own));
            bool same=space_read_token_is_current(view.root) &&
                own.overlay_base==view.bases[0].space &&
                space_read_token_is_current(view.bases[0]);
            assert(space_read_view_is_current(&view)==same);
        }
        space_read_view_release(&view);
    }
    cetta_shared_transition_scope_leave();assert(pthread_join(writer,NULL)==0);
    assert(pthread_barrier_destroy(&start)==0);
    space_free(&own);space_free(&right);space_free(&left);
    puts("PASS: guarded topology publication races coherent captures; fast validation reads captured watches only");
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

static unsigned settled;

static void settle(void *const *subjects, size_t count) {
    (void)subjects;
    settled += (unsigned)count;
}

static void *take_the_world(void *context) {
    (void)context;
    cetta_shared_transition_scope_enter();
    {
        CETTA_SCOPED_WORLD(world);
        assert(settled == 1u);
    }
    cetta_shared_transition_scope_leave();
    return NULL;
}

/* Who lets go of the world within its section has settled what has changed there, and
 * others have it meanwhile.  Who holds more than that keeps it. */
static void check_world_pause(void) {
    CettaGuard guard;
    cetta_guard_init(&guard);
    CettaGuardRequest request = {&guard, CETTA_GUARD_WRITE};
    cetta_shared_transition_scope_enter();
    assert(!cetta_world_pause());
    {
        CETTA_SCOPED_WORLD(world);
        {
            CETTA_SCOPED_WORLD(again);
            assert(!cetta_world_pause());
        }
        CettaGuardSection space = {0};
        assert(cetta_guard_section_acquire(&space, &request, 1) == CETTA_GUARD_ACQUIRED);
        assert(!cetta_world_pause());
        cetta_guard_section_end(&space);
        cetta_step_note_change(&guard, &request, settle);
        assert(!settled && cetta_world_pause());
        assert(settled == 1u && !cetta_world_held());
        pthread_t other;
        assert(pthread_create(&other, NULL, take_the_world, NULL) == 0);
        assert(pthread_join(other, NULL) == 0);
        cetta_shared_transition_resume(1u);
        assert(cetta_world_held());
    }
    cetta_shared_transition_scope_leave();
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
    check_world_pause();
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
    check_read_view_lifetimes(&universe, optional_id);
    check_read_view_checkpoint_currency(&universe);
    check_read_view_without_transition_lock(&universe);
    check_read_view_topology_race(&universe);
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

    /* A snapshot query can already have built the tree. Start with a
     * fresh space so the readers really race to initialize it, then
     * refresh it after a write. */
    space_free(&concurrent_space);
    seed_space(&concurrent_space, &universe, base_ids, optional_id);
    space_match_native_ensure_trie(&concurrent_space);
    assert(concurrent_space.match_backend.native.stree == NULL);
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
    check_concurrent_declared_types(&symbols);
    check_concurrent_membership(&symbols);
    g_symbols = NULL;
    symbol_table_free(&symbols);
    puts("PASS: shared Space concurrent index snapshots");
    return 0;
}
