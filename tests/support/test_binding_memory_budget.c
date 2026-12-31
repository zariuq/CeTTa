/* A limited request must pay for its own storage even when the thread has
 * a matching block in its cache. A released block must return its charge
 * even if its owner is no longer the engine active on that thread. */
#include "match.h"
#include "native_memory.h"
#include "open_equation_machine.h"
#include "petta_program.h"

#include <assert.h>
#include <inttypes.h>
#include <pthread.h>
#include <stdio.h>

typedef enum { FRAME, ENTRY, EQUATION, CURSOR, SCRATCH } Kind;
typedef struct {
    Kind kind;
    BindingsFrameSchema *schema;
    CettaFrameIdentity epoch;
    Atom *lhs, *rhs;
    CettaOpenEquationProgram *program;
    Arena *answers;
} Request;

typedef struct {
    CettaNativeMemory *owner;
    Kind kind;
    union {
        Bindings bindings;
        CettaOpenEquationCursor *cursor;
        Arena scratch;
    };
} Retained;

static bool allocate(Retained *held, const Request *request) {
    switch (held->kind) {
    case FRAME:
        bindings_init(&held->bindings);
        return bindings_register_complete_frame_schema(
            &held->bindings, request->schema, request->epoch);
    case ENTRY:
        bindings_init(&held->bindings);
        return bindings_add_id(&held->bindings, var_id_from_base(1u),
                               SYMBOL_ID_NONE, request->rhs);
    case EQUATION:
        bindings_init(&held->bindings);
        return bindings_add_constraint(&held->bindings, request->lhs, request->rhs);
    case CURSOR:
        held->cursor = cetta_open_equation_cursor_open(
            request->program, request->answers, &request->rhs, 1u, NULL, NULL, 0u, NULL);
        return held->cursor != NULL;
    case SCRATCH:
        arena_init_detached(&held->scratch);
        arena_set_block_recycling(&held->scratch, true);
        return arena_try_alloc(&held->scratch, 16u) != NULL;
    }
    return false;
}

static void enter(void) {
    cetta_bindings_frame_storage_pool_enter();
    cetta_open_equation_cursor_pool_enter();
}

static void leave(void) {
    cetta_open_equation_cursor_pool_leave();
    cetta_bindings_frame_storage_pool_leave();
}

static void release(Retained *held) {
    switch (held->kind) {
    case FRAME: case ENTRY: case EQUATION:
        bindings_free(&held->bindings);
        break;
    case CURSOR:
        if (held->cursor) cetta_open_equation_cursor_close(held->cursor);
        break;
    case SCRATCH:
        arena_free(&held->scratch);
        break;
    }
    /* Check before the pool drains or the worker exits. */
    assert(cetta_native_memory_used(held->owner) == 0u);
}

static void *release_elsewhere(void *arg) {
    enter();
    assert(!cetta_native_memory_limited());
    release(arg);
    leave();
    return NULL;
}

typedef enum { HERE, LATER, WORKER, REFUSED } Outcome;

static uint64_t run(const Request *request, uint64_t limit, Outcome outcome) {
    Retained held = {.owner = cetta_native_memory_new(limit), .kind = request->kind};
    CettaNativeMemoryScope scope;
    assert(held.owner);
    cetta_native_memory_enter(&scope, held.owner);
    enter();
    bool ok = allocate(&held, request);
    uint64_t bytes = cetta_native_memory_used(held.owner);
    assert(ok == (outcome != REFUSED));
    assert(cetta_native_memory_failed() == (outcome == REFUSED));
    if (outcome == HERE || outcome == REFUSED) release(&held);
    leave();
    cetta_native_memory_leave(&scope);
    if (outcome == LATER) {
        release_elsewhere(&held);
    } else if (outcome == WORKER) {
        pthread_t thread;
        assert(!pthread_create(&thread, NULL, release_elsewhere, &held));
        assert(!pthread_join(thread, NULL));
    }
    cetta_native_memory_release(held.owner);
    return bytes;
}

static void check_request(const Request *request) {
    bindings_thread_cache_free();
    cetta_bindings_frame_storage_pool_drain();
    uint64_t cold = run(request, UINT64_MAX - 1u, HERE);
    assert(cold);
    for (unsigned nested = 0; nested <= 1; ++nested) {
        if (nested) enter();
        run(request, UINT64_MAX, HERE);
        uint64_t warm = run(request, cold, HERE);
        if (warm != cold)
            fprintf(stderr, "storage kind %d, nested=%u, cold=%" PRIu64
                    ", after reuse=%" PRIu64 "\n", request->kind, nested, cold, warm);
        assert(warm == cold);
        run(request, UINT64_MAX, HERE);
        run(request, cold - 1u, REFUSED);
        if (nested) leave();
    }
    assert(run(request, cold, LATER) == cold);
    if (request->kind == FRAME || request->kind == ENTRY || request->kind == EQUATION)
        assert(run(request, cold, WORKER) == cold);
    bindings_thread_cache_free();
    cetta_bindings_frame_storage_pool_drain();
}

static void check_frame(uint32_t count) {
    VarId ids[64];
    assert(count <= sizeof ids / sizeof *ids);
    for (uint32_t i = 0; i < count; ++i)
        ids[i] = var_id_from_base(i + 1u);
    CettaFrameIdentity epoch;
    assert(cetta_frame_identity_acquire(&epoch));
    BindingsFrameSchema *schema = bindings_frame_schema_new(ids, count);
    assert(schema);
    check_request(&(Request){.kind = FRAME, .schema = schema, .epoch = epoch});
    bindings_frame_schema_release(schema);
    cetta_frame_identity_release(epoch);
}

int main(void) {
    SymbolTable symbols;
    symbol_table_init(&symbols);
    symbol_table_init_builtins(&symbols, &g_builtin_syms);
    g_symbols = &symbols;
    Arena arena;
    arena_init_detached(&arena);
    Atom *x = atom_var_with_id(&arena, "x", var_id_from_base(1u));
    Atom *k = atom_int(&arena, 42);
    check_request(&(Request){.kind = ENTRY, .rhs = k});
    check_request(&(Request){.kind = EQUATION, .lhs = atom_expr2(&arena, k, x),
                             .rhs = atom_expr2(&arena, k, k)});
    check_frame(1);
    check_frame(17);
    check_frame(64);
    check_request(&(Request){.kind = SCRATCH});

    Space space;
    space_init(&space);
    PettaProgram *plans = petta_program_new();
    CettaOpenEquationProgram *program = cetta_open_equation_program_compile_body(
        plans, &space, k, &x, 1u, NULL, NULL);
    assert(program);
    check_request(&(Request){.kind = CURSOR, .program = program, .answers = &arena, .rhs = k});
    cetta_open_equation_program_release(program);
    petta_program_free(plans);
    space_free(&space);
    arena_free(&arena);
    symbol_table_free(&symbols);
    g_symbols = NULL;
    puts("PASS: binding, arena and cursor pools preserve charges across requests and threads");
    return 0;
}
