#include "atom.h"
#include "library.h"
#include "native_handle.h"
#include "shared_transition.h"
#include "space.h"
#include "symbol.h"
#include "native/source_input_view_v1.h"
#include "native/source_occurrence_view_v1.h"
#include <assert.h>
#include <pthread.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* Observe entry to the real space guard, without replacing its lock.
 * The main thread changes the Space while the contracting thread waits for
 * that guard. Validation must happen after the wait, not before it. */
static pthread_mutex_t reached_mutex = PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t reached_condition = PTHREAD_COND_INITIALIZER;
static bool reached;
static _Thread_local bool observe_guard;
CettaGuardAcquire __real_cetta_guard_section_acquire(
    CettaGuardSection *section, const CettaGuardRequest *requests, size_t count);
CettaGuardAcquire __wrap_cetta_guard_section_acquire(
    CettaGuardSection *section, const CettaGuardRequest *requests, size_t count) {
    if (observe_guard) {
        observe_guard = false;
        assert(pthread_mutex_lock(&reached_mutex) == 0);
        reached = true;
        assert(pthread_cond_signal(&reached_condition) == 0);
        assert(pthread_mutex_unlock(&reached_mutex) == 0);
    }
    return __real_cetta_guard_section_acquire(section, requests, count);
}

typedef struct {
    Arena arena;
    Arena persistent;
    TermUniverse universe;
    Space space;
    CettaLibraryContext *context;
} Fixture;

static bool form(Atom *value, const char *name) {
    return value && value->kind == ATOM_EXPR && value->expr.len &&
        atom_is_symbol(value->expr.elems[0], name);
}
static Atom *atom(Arena *arena, const char *name, int64_t number) {
    Atom *parts[] = {atom_symbol(arena, name), atom_int(arena, number)};
    return atom_expr(arena, parts, 2u);
}
static void init(Fixture *test, bool stack) {
    arena_init_detached(&test->arena);
    arena_init_detached(&test->persistent);
    term_universe_init(&test->universe);
    term_universe_set_persistent_arena(&test->universe, &test->persistent);
    space_init_with_universe(&test->space, &test->universe);
    if (stack) test->space.kind = SPACE_KIND_STACK;
    test->context = calloc(1, sizeof(*test->context));
    assert(test->context);
    test->context->native_handle_next_id = 1u;
    space_add(&test->space, atom(&test->arena, "p", 1));
    space_add(&test->space, atom(&test->arena, "unrelated", 7));
    space_add(&test->space, atom(&test->arena, "p", 1));
    assert(space_length64(&test->space) == 3u);
}
static void finish(Fixture *test) {
    cetta_native_handle_cleanup_all(test->context);
    arena_free(&test->arena);
    free(test->context);
    space_free(&test->space);
    term_universe_free(&test->universe);
    arena_free(&test->persistent);
}
static Atom *invoke(Fixture *test, const char *name, Atom **arguments, uint32_t count) {
    Atom *result = cetta_source_occurrence_view_dispatch_v1(test->context, &test->arena,
        atom_symbol(&test->arena, name), arguments, count);
    assert(result);
    return result;
}
static Atom *capture(Fixture *test) {
    Atom *arguments[] = {atom_space(&test->arena, &test->space)};
    Atom *captured = invoke(test, "__cetta_lib_source_occurrence_capture_v1", arguments, 1u);
    assert(form(captured, "SourceOccurrenceViewV1") && captured->expr.len == 2u);
    return captured->expr.elems[1];
}
static void select_atoms(Fixture *test, Atom *view) {
    Atom *names[] = {atom_string(&test->arena, "p")};
    Atom *arguments[] = {view, atom_expr(&test->arena, names, 1u)};
    Atom *selected = invoke(test, "__cetta_lib_source_occurrence_select_v1", arguments, 2u);
    assert(form(selected, "SourceOccurrencesV1"));
    Atom *json = selected->expr.elems[1];
    assert(json->kind == ATOM_GROUNDED && json->ground.gkind == GV_STRING);
    if (!strstr(json->ground.sval, "\"integer\":\"1\""))
        fprintf(stderr, "selected records: %s; atoms=%llu\n", json->ground.sval,
            (unsigned long long)space_length64(&test->space));
    assert(strstr(json->ground.sval, "\"integer\":\"1\""));
    assert(!strstr(json->ground.sval, "\"integer\":\"9\""));
}
static Atom *contract(Fixture *test, Atom *view, const int64_t *indices, uint32_t count) {
    Atom **ordinals = count ? malloc(count * sizeof(*ordinals)) : NULL;
    assert(!count || ordinals);
    for (uint32_t i = 0u; i < count; i++) ordinals[i] = atom_int(&test->arena, indices[i]);
    Atom *arguments[] = {view, atom_space(&test->arena, &test->space),
        atom_expr(&test->arena, ordinals, count)};
    free(ordinals);
    return invoke(test, "__cetta_lib_source_occurrence_contract_v1", arguments, 3u);
}
static void assert_refused(Atom *result, const char *reason) {
    if (!form(result, "SourceOccurrenceRefusedV1"))
        fprintf(stderr, "expected refusal %s, got %s\n", reason,
            result && result->kind == ATOM_EXPR && result->expr.len
              ? atom_name_cstr(result->expr.elems[0]) : "non-expression");
    assert(form(result, "SourceOccurrenceRefusedV1"));
    assert(atom_is_symbol(result->expr.elems[1], reason));
}
static void basic(bool stack) {
    Fixture test; init(&test, stack);
    Atom *view = capture(&test); select_atoms(&test, view);
    int64_t duplicate[] = {0, 0}, outside[] = {2}, negative[] = {-1}, second[] = {1};
    Space other; space_init_with_universe(&other, &test.universe);
    Atom *ordinal[] = {atom_int(&test.arena, 0)};
    Atom *arguments[] = {view, atom_space(&test.arena, &other), atom_expr(&test.arena, ordinal, 1u)};
    Atom *distinct = invoke(&test, "__cetta_lib_source_occurrence_contract_v1", arguments, 3u);
    assert(atom_is_symbol(distinct, "SourceOccurrenceDistinctV1"));
    assert(space_length64(&test.space) == 3u && space_length64(&other) == 0u);
    space_free(&other);
    assert(form(contract(&test, view, duplicate, 2u), "Error"));
    assert(form(contract(&test, view, outside, 1u), "Error"));
    assert(form(contract(&test, view, negative, 1u), "Error"));
    assert(space_length64(&test.space) == 3u);
    assert(form(contract(&test, view, second, 1u), "SourceOccurrencesContractedV1"));
    assert(space_length64(&test.space) == 2u);
    assert(atom_eq(space_get_at64(&test.space, 0u), atom(&test.arena, "p", 1)));
    assert(atom_eq(space_get_at64(&test.space, 1u), atom(&test.arena, "unrelated", 7)));
    assert_refused(contract(&test, view, second, 1u), "AlreadyContracted");
    assert(space_length64(&test.space) == 2u);
    finish(&test);
}
static void snapshot(bool stack) {
    Fixture test; init(&test, stack);
    Atom *view = capture(&test);
    space_add(&test.space, atom(&test.arena, "p", 9));
    select_atoms(&test, view);
    int64_t first[] = {0};
    assert_refused(contract(&test, view, first, 1u), "StaleCapture");
    assert(space_length64(&test.space) == 4u);
    assert(form(contract(&test, view, NULL, 0u), "SourceOccurrencesContractedV1"));
    assert(space_length64(&test.space) == 4u);
    finish(&test);
}

typedef struct {
    Fixture *test;
    SymbolTable *symbols;
    BuiltinSyms builtins;
    Atom *head;
    Atom *arguments[3];
    Arena result_arena;
    Atom *result;
} Race;
static void *contract_worker(void *raw) {
    Race *race = raw;
    g_symbols = race->symbols; g_builtin_syms = race->builtins;
    g_hashcons = NULL; g_var_intern = NULL;
    cetta_shared_transition_scope_enter();
    observe_guard = true;
    race->result = cetta_source_occurrence_view_dispatch_v1(race->test->context,
        &race->result_arena, race->head, race->arguments, 3u);
    cetta_shared_transition_scope_leave();
    return NULL;
}
static void changed_while_waiting(SymbolTable *symbols, bool stack) {
    Fixture test; init(&test, stack);
    Atom *view = capture(&test); select_atoms(&test, view);
    Atom *ordinal[] = {atom_int(&test.arena, 0)};
    Race race = {.test = &test, .symbols = symbols, .builtins = g_builtin_syms,
        .head = atom_symbol(&test.arena, "__cetta_lib_source_occurrence_contract_v1"),
        .arguments = {view, atom_space(&test.arena, &test.space), atom_expr(&test.arena, ordinal, 1u)}};
    arena_init_detached(&race.result_arena);
    reached = false;
    cetta_shared_transition_scope_enter();
    CettaGuardSection held;
    space_guard_section_enter(&held, &test.space, CETTA_GUARD_WRITE);
    pthread_t worker;
    assert(pthread_mutex_lock(&reached_mutex) == 0);
    assert(pthread_create(&worker, NULL, contract_worker, &race) == 0);
    while (!reached) assert(pthread_cond_wait(&reached_condition, &reached_mutex) == 0);
    assert(pthread_mutex_unlock(&reached_mutex) == 0);
    uint8_t mask[] = {1u, 0u, 0u};
    CettaCount removed = 0u;
    assert(space_remove_occurrence_mask_stable(&test.space, mask, 3u, &removed) && removed == 1u);
    space_add(&test.space, atom(&test.arena, "p", 9));
    cetta_guard_section_end(&held);
    cetta_shared_transition_scope_leave();
    assert(pthread_join(worker, NULL) == 0);
    assert_refused(race.result, "StaleCapture");
    assert(space_length64(&test.space) == 3u);
    assert(atom_eq(space_get_at64(&test.space, 0u), atom(&test.arena, "unrelated", 7)));
    assert(atom_eq(space_get_at64(&test.space, 1u), atom(&test.arena, "p", 1)));
    assert(atom_eq(space_get_at64(&test.space, 2u), atom(&test.arena, "p", 9)));
    arena_free(&race.result_arena); finish(&test);
}
static void counted_head(bool stack) {
    Fixture test; init(&test, stack);
    Atom *counted = atom_string_n(&test.arena, "a\0b", 3u);
    Atom *parts[] = {counted, atom_int(&test.arena, 9)};
    space_add(&test.space, atom_expr(&test.arena, parts, 2u));
    Atom *symbol_parts[] = {atom_symbol_id(&test.arena,
        symbol_intern_bytes(g_symbols, (const uint8_t *)"a\0b", 3u)), atom_int(&test.arena, 10)};
    space_add(&test.space, atom_expr(&test.arena, symbol_parts, 2u));
    Atom *prefix[] = {atom_string(&test.arena, "a"), atom_int(&test.arena, 8)};
    space_add(&test.space, atom_expr(&test.arena, prefix, 2u));
    Atom *view = capture(&test);
    Atom *names[] = {counted};
    Atom *arguments[] = {view, atom_expr(&test.arena, names, 1u)};
    Atom *selected = invoke(&test, "__cetta_lib_source_occurrence_select_v1", arguments, 2u);
    assert(form(selected, "SourceOccurrencesV1"));
    const char *json = selected->expr.elems[1]->ground.sval;
    assert(strstr(json, "a\\u0000b") && strstr(json, "\"integer\":\"9\""));
    assert(strstr(json, "\"symbol\":\"a\\u0000b\""));
    assert(strstr(json, "\"integer\":\"10\""));
    assert(!strstr(json, "\"integer\":\"8\""));
    int64_t first[] = {0};
    assert(form(contract(&test, view, first, 1u), "SourceOccurrencesContractedV1"));
    assert(space_length64(&test.space) == 5u);
    assert(atom_eq(space_get_at64(&test.space, 3u), atom_expr(&test.arena, symbol_parts, 2u)));
    assert(atom_eq(space_get_at64(&test.space, 4u), atom_expr(&test.arena, prefix, 2u)));
    finish(&test);
}

static bool original_value(void *count, const CettaSourceScalarV1 *values, size_t width) {
    assert(width == 1u && values[0].kind == CETTA_SOURCE_INTEGER_V1 && values[0].integer == 1);
    ++*(size_t *)count;
    return true;
}

static void *hold_source_input(Fixture *test, Atom **owner) {
    Atom *arguments[] = {atom_space(&test->arena, &test->space)};
    Atom *captured = cetta_source_input_view_dispatch_v1(test->context, &test->arena,
        atom_symbol(&test->arena, "__cetta_lib_source_input_capture_v1"), arguments, 1u);
    assert(form(captured, "SourceInputViewV1"));
    *owner = captured->expr.elems[1];
    void *lease = cetta_source_input_view_retain_v1(test->context, *owner);
    assert(lease);
    return lease;
}

static void retained_input(bool sweep_registry) {
    Fixture test;
    init(&test, false);
    const char *kind = "cetta.source-input-view.v1";
    Atom *owner;
    void *lease = hold_source_input(&test, &owner);
    const CettaSourceFieldV1 field = {.variable = true, .slot = 0u};
    const CettaSourcePatternV1 pattern = {.head = "p", .fields = &field, .width = 1u};
    const uint32_t variable = 0u;
    const CettaSourceInputPortV1 *port = &cetta_source_input_port_v1;
    void *cursor = port->open(lease, &pattern, 1u, &variable, 1u);
    size_t answers = 0u;
    uint64_t used = 0u;
    assert(cursor && port->advance(cursor, 1u, original_value, &answers, &used) == CETTA_SOURCE_PAUSED_V1);
    assert(used == 1u);

    if (sweep_registry) cetta_native_handle_cleanup_all(test.context);
    else {
        uint64_t id;
        assert(cetta_native_handle_arg(owner, kind, &id));
        assert(cetta_native_handle_close(test.context, kind, id));
    }
    assert(!cetta_source_input_view_retain_v1(test.context, owner));
    Space replacement;
    space_init_with_universe(&replacement, &test.universe);
    space_add(&replacement, atom(&test.arena, "p", 9));
    space_replace_contents(&test.space, &replacement);
    space_free(&replacement);
    assert(port->advance(cursor, 100u, original_value, &answers, &used) == CETTA_SOURCE_DONE_V1);
    assert(answers == 2u);
    port->close(cursor);
    cetta_source_input_view_release_v1(lease);
    finish(&test);
}

typedef struct {
    uint64_t occurrences[4][2];
    size_t count, reads;
    bool stop;
} InputWitnesses;

static bool original_witness(void *raw, const CettaSourceScalarV1 *values,
    size_t width, const uint64_t *occurrences, size_t count) {
    InputWitnesses *seen = raw;
    assert(count == seen->reads && count <= 2u && seen->count < 4u);
    assert(width == 1u && values[0].kind == CETTA_SOURCE_INTEGER_V1 &&
           values[0].integer == 1);
    memcpy(seen->occurrences[seen->count++], occurrences, count * sizeof(*occurrences));
    return !seen->stop;
}

static bool unexpected_binding(void *raw, const CettaSourceScalarV1 *values,
                               size_t width) {
    (void)values;
    (void)width;
    ++*(size_t *)raw;
    return false;
}

static bool original_fact(void *raw, size_t relation,
                          const CettaSourceScalarV1 *values, size_t width) {
    size_t *count = raw;
    assert(width == 1u && values[0].kind == CETTA_SOURCE_INTEGER_V1);
    assert(relation == 0u ? values[0].integer == 1 : relation == 1u && values[0].integer == 7);
    ++count[relation];
    return true;
}

static void late_input(bool has_open_fact, bool replace) {
    Fixture test;
    init(&test, false);
    if (has_open_fact)
        space_add(&test.space, atom_var(&test.arena, "open-input"));
    Atom *owner;
    void *lease = hold_source_input(&test, &owner);
    SpaceReadToken original = space_read_token(&test.space);
    const CettaSourceInputPortV2 *port = &cetta_source_input_port_v2;
    CettaSourcePrefixV2 prefix;
    assert(port->prefix(lease, &prefix));

    Atom *inserted = atom(&test.arena, "p", 9);
    if (replace) {
        Space replacement;
        space_init_with_universe(&replacement, &test.universe);
        space_add(&replacement, inserted);
        space_replace_contents(&test.space, &replacement);
        space_free(&replacement);
    } else {
        space_add(&test.space, inserted);
    }
    assert(!space_read_token_matches_live_space(original, &test.space));
    assert(space_read_token_prefix_intact(original) == !replace);

    const CettaSourceFieldV1 field = {.variable = true, .slot = 0u};
    CettaSourcePatternV1 pattern = {.head = "p", .fields = &field, .width = 1u};
    const uint32_t variable = 0u;
    if (replace)
        assert(!port->open_delta(lease, prefix, &pattern, 1u, &variable, 1u));
    void *cursor = port->base->open(lease, &pattern, 1u, &variable, 1u);
    const char *heads[] = {"p", "unrelated", "missing"};
    size_t facts[3] = {0};
    if (has_open_fact) {
        assert(!cursor && !port->base->visit(lease, heads, 3u, original_fact, facts));
        cetta_source_input_view_release_v1(lease);
        finish(&test);
        return;
    }
    assert(cursor);
    assert(port->base->visit(lease, heads, 3u, original_fact, facts));
    assert(facts[0] == 2u && facts[1] == 1u && facts[2] == 0u);
    void *stopped = port->base->open(lease, &pattern, 1u, &variable, 1u);
    const CettaSourcePatternV1 pair[] = {pattern, pattern};
    void *joined = port->base->open(lease, pair, 2u, &variable, 1u);
    const CettaSourceFieldV1 live_only = {
        .literal = {.kind = CETTA_SOURCE_INTEGER_V1, .integer = 9}};
    pattern.fields = &live_only;
    void *empty = port->base->open(lease, &pattern, 1u, NULL, 0u);
    assert(stopped && joined && empty);
    cetta_native_handle_cleanup_all(test.context);
    assert(!cetta_source_input_view_retain_v1(test.context, owner));
    cetta_source_input_view_release_v1(lease);

    uint64_t used = 0u;
    InputWitnesses seen = {.reads = 1u};
    assert(port->advance_witnesses(cursor, 0u, original_witness, &seen, &used) ==
           CETTA_SOURCE_PAUSED_V1);
    assert(used == 0u && seen.count == 0u);
    for (unsigned slices = 0u;; ++slices) {
        assert(slices < 32u);
        CettaSourceExecutionStatusV1 status = port->advance_witnesses(
            cursor, 1u, original_witness, &seen, &used);
        if (status == CETTA_SOURCE_DONE_V1) {
            assert(used <= 1u);
            break;
        }
        assert(status == CETTA_SOURCE_PAUSED_V1 && used == 1u);
    }
    assert(seen.count == 2u && seen.occurrences[0][0] == 0u &&
           seen.occurrences[1][0] == 2u);
    port->base->close(cursor);

    seen = (InputWitnesses){.reads = 2u};
    assert(port->advance_witnesses(joined, 100u, original_witness, &seen, &used) ==
           CETTA_SOURCE_DONE_V1);
    const uint64_t expected[4][2] = {{0u, 0u}, {0u, 2u}, {2u, 0u}, {2u, 2u}};
    assert(seen.count == 4u && !memcmp(seen.occurrences, expected, sizeof(expected)));
    port->base->close(joined);

    seen = (InputWitnesses){.reads = 1u, .stop = true};
    assert(port->advance_witnesses(stopped, 100u, original_witness, &seen, &used) ==
           CETTA_SOURCE_UNAVAILABLE_V1);
    assert(used > 0u && seen.count == 1u);
    assert(port->advance_witnesses(stopped, 100u, original_witness, &seen, &used) ==
           CETTA_SOURCE_UNAVAILABLE_V1);
    assert(used == 0u && seen.count == 1u);
    port->base->close(stopped);

    size_t unexpected = 0u;
    assert(port->base->advance(empty, 100u, unexpected_binding, &unexpected, &used) ==
           CETTA_SOURCE_DONE_V1);
    assert(unexpected == 0u);
    port->base->close(empty);
    finish(&test);
}

static void partial_input_declines(bool boolean) {
    Fixture test;
    init(&test, false);
    Atom *value = boolean ? atom_bool(&test.arena, true) : atom_float(&test.arena, 0.5);
    space_add(&test.space, atom_expr2(&test.arena, atom_symbol(&test.arena, "p"), value));
    Atom *owner;
    void *lease = hold_source_input(&test, &owner);
    const CettaSourceInputPortV1 *port = &cetta_source_input_port_v1;
    const CettaSourceFieldV1 field = {.variable = true, .slot = 0u};
    const CettaSourcePatternV1 pattern = {.head = "p", .fields = &field, .width = 1u};
    const uint32_t variable = 0u;
    void *cursor = port->open(lease, &pattern, 1u, &variable, 1u);
    assert(cursor);
    size_t provisional = 0u;
    uint64_t used = 0u;
    assert(port->advance(cursor, 100u, original_value, &provisional, &used) ==
           CETTA_SOURCE_DECLINED_V1);
    assert(provisional == 2u && used > 0u);
    assert(port->advance(cursor, 100u, original_value, &provisional, &used) ==
           CETTA_SOURCE_DECLINED_V1);
    assert(provisional == 2u && used == 0u);
    port->close(cursor);
    cetta_source_input_view_release_v1(lease);
    finish(&test);
}

static void empty_delta(void) {
    Fixture test;
    init(&test, false);
    Atom *owner;
    void *lease = hold_source_input(&test, &owner);
    const CettaSourceInputPortV2 *port = &cetta_source_input_port_v2;
    CettaSourcePrefixV2 prefix;
    assert(port->prefix(lease, &prefix));
    const CettaSourceFieldV1 field = {.variable = true, .slot = 0u};
    const CettaSourcePatternV1 pattern = {.head = "p", .fields = &field, .width = 1u};
    const uint32_t variable = 0u;
    void *cursor = port->open_delta(lease, prefix, &pattern, 1u, &variable, 1u);
    assert(cursor);
    InputWitnesses seen = {.reads = 1u};
    uint64_t used = 1u;
    assert(port->advance_witnesses(cursor, 0u, original_witness, &seen, &used) ==
           CETTA_SOURCE_DONE_V1);
    assert(seen.count == 0u && used == 0u);
    port->base->close(cursor);
    cetta_source_input_view_release_v1(lease);
    finish(&test);
}

static bool borrow_string(void *raw, const CettaSourceScalarV1 *values,
                          size_t width) {
    CettaSourceScalarV1 *value = raw;
    assert(width == 1u && values[0].kind == CETTA_SOURCE_STRING_V1 && !value->bytes);
    *value = values[0];
    return true;
}

static void string_after_completion(void) {
    Fixture test;
    init(&test, false);
    char content[4096];
    memset(content, 'x', sizeof(content));
    content[sizeof(content) - 1u] = 'z';
    space_add(&test.space, atom_expr2(&test.arena, atom_symbol(&test.arena, "text"),
        atom_string_n(&test.arena, content, sizeof(content))));
    Atom *owner;
    void *lease = hold_source_input(&test, &owner);
    const CettaSourceInputPortV1 *port = &cetta_source_input_port_v1;
    const CettaSourceFieldV1 field = {.variable = true, .slot = 0u};
    const CettaSourcePatternV1 pattern = {.head = "text", .fields = &field, .width = 1u};
    const uint32_t variable = 0u;
    void *cursor = port->open(lease, &pattern, 1u, &variable, 1u);
    assert(cursor);
    cetta_native_handle_cleanup_all(test.context);
    cetta_source_input_view_release_v1(lease);
    CettaSourceScalarV1 value = {0};
    assert(port->advance(cursor, 100u, borrow_string, &value, NULL) == CETTA_SOURCE_DONE_V1);

    Space replacement;
    space_init_with_universe(&replacement, &test.universe);
    space_replace_contents(&test.space, &replacement);
    space_free(&replacement);
    assert(value.length == sizeof(content) && !memcmp(value.bytes, content, sizeof(content)));
    port->close(cursor);
    finish(&test);
}

int main(void) {
    SymbolTable symbols;
    symbol_table_init(&symbols); symbol_table_init_builtins(&symbols, &g_builtin_syms);
    g_symbols = &symbols; g_hashcons = NULL; g_var_intern = NULL;
    counted_head(false); counted_head(true);
    basic(false); snapshot(false); changed_while_waiting(&symbols, false);
    basic(true); snapshot(true); changed_while_waiting(&symbols, true);
    retained_input(false); retained_input(true);
    late_input(false, true); late_input(true, true); late_input(false, false);
    partial_input_declines(false); partial_input_declines(true);
    empty_delta();
    string_after_completion();
    symbol_table_free(&symbols);
    puts("source views: exact contraction, guarded revisions, retained projections and closed witness slices pass");
    return 0;
}
