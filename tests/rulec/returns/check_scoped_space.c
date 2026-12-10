#include "scoped_space.h"
#include "src/space.h"
#include "src/space_match_backend.h"

#include <assert.h>

typedef struct {
    TbStore *store;
    Space *space;
    SpaceHeadSnapshot snapshot;
    SymbolId head;
    Arena query;
    VarId result;
    Atom *pattern;
    SpaceMatchProjectionCursor *cursor;
    TbTerm key, value;
    uint64_t projection_work;
    unsigned replies, pauses;
    TbTerm read_keys[3];
} ScopedInput;

static Atom *relation_atom(Arena *arena, SymbolId head, TbTerm from, Atom *to) {
    assert(TB_IS_INT(from));
    return atom_expr3(arena, atom_symbol_id(arena, head), atom_int(arena, TB_INT_VAL(from)), to);
}

static bool source_stamp(void *opaque, uint64_t *version) {
    ScopedInput *owner = opaque;
    *version = space_read_token(owner->space).revision;
    return true;
}

static bool one_value(Atom *const *values, size_t width, void *opaque) {
    ScopedInput *owner = opaque;
    assert(width == 1u && owner->value == TB_NONE);
    Atom *out = values[0];
    assert(out->kind == ATOM_GROUNDED && out->ground.gkind == GV_INT);
    owner->value = TB_INT(out->ground.ival);
    assert(TB_INT_VAL(owner->value) == out->ground.ival);
    return true;
}

static TbTerm resident_read(void *opaque, TbTerm key) {
    ScopedInput *owner = opaque;
    if (!owner->cursor) {
        assert(owner->replies < 3u);
        owner->key = key;
        owner->value = TB_NONE;
        Atom *value = atom_var(&owner->query, "value");
        owner->result = value->var_id;
        owner->pattern = relation_atom(&owner->query, owner->head, key, value);
        owner->cursor = space_match_projection_open(&owner->snapshot,
            &owner->pattern, 1u, &owner->result, 1u);
        assert(owner->cursor);
    }
    assert(owner->key == key);
    TbStore *store = owner->store;
    assert(store->work_used <= store->work_limit);
    uint64_t left = store->work_limit - store->work_used;
    uint64_t used = 0u;
    SpaceMatchProjectionStatus status = space_match_projection_advance(
        owner->cursor, left, one_value, owner, &used);
    assert(used <= left);
    store->work_used += used;
    owner->projection_work += used;
    if (status == SPACE_MATCH_PROJECTION_PAUSED) {
        assert(store->work_used == store->work_limit && !tb_work_tick(store));
        owner->pauses++;
        return TB_NONE;
    }
    assert(status == SPACE_MATCH_PROJECTION_DONE && owner->value != TB_NONE);
    space_match_projection_free(owner->cursor);
    owner->cursor = NULL;
    owner->read_keys[owner->replies++] = key;
    return owner->value;
}

static TbTerm lookup(ScopedInput *owner, TbTerm key) {
    Atom *variable = atom_var(&owner->query, "reference-value");
    Atom *query = relation_atom(&owner->query, owner->head, key, variable);
    BindingSet bindings;
    space_query_conjunction(owner->space, &owner->query, &query, 1u, NULL, &bindings);
    assert(bindings.len == 1u);
    Atom *value = bindings_apply(&bindings.items[0], &owner->query, variable);
    assert(value->kind == ATOM_GROUNDED && value->ground.gkind == GV_INT);
    TbTerm result = TB_INT(value->ground.ival);
    binding_set_free(&bindings);
    return result;
}

static void offer(TbStore *store, uint64_t budget) {
    store->work_limit = budget;
    store->work_used = 0u;
    store->exhausted = false;
}

static uint64_t exercise(Space *space, SymbolId head, uint64_t quantum, bool revise) {
    scoped_space_Ctx ctx;
    scoped_space_init(&ctx, 64u);
    ScopedInput owner = {.store = &ctx.S, .space = space, .head = head, .value = TB_NONE};
    arena_init(&owner.query);
    assert(space_head_snapshot_init(space, &owner.snapshot));
    const TbTerm first = TB_INT(7);
    const TbTerm root = TB_INT(1);
    TbTerm expected_key = lookup(&owner, first);
    TbTerm expected_value = lookup(&owner, expected_key);
    ctx.host_ud = &owner;
    ctx.rel_resident_value = resident_read;
    scoped_space_bind_read_resident_value(&ctx, source_stamp);

    TbCallRun run = {0};
    assert(scoped_space_start_ask_handoff(&ctx, &run, root));
    const TbTerm outer = TB_INT(42u);
    ctx.context = outer;
    uint64_t spent = 0u;
    for (unsigned attempt = 0;; ++attempt) {
        assert(attempt < 1024u);
        offer(&ctx.S, quantum);
        TbCallRunStatus status = scoped_space_advance(&ctx, &run);
        spent += ctx.S.work_used > quantum ? quantum : ctx.S.work_used;
        assert(ctx.context == outer && !ctx.calls);
        if (status == TB_CALL_RUN_DONE) {
            assert(!revise && owner.replies == 3u);
            assert(owner.read_keys[0] == first && owner.read_keys[1] == expected_key &&
                   owner.read_keys[2] == first);
            TbList answers = {0};
            assert(tb_call_run_readback(&run, &answers) == TB_CALL_RUN_DONE);
            assert(answers.len == 1u &&
                   answers.items[0] == tb_pack_results(&ctx.S, 2u,
                       (const TbTerm[]){expected_key, expected_value}));
            assert(quantum > 1u || owner.pauses > 0u);
            tb_list_free(&answers);
            break;
        }
        assert(status == TB_CALL_RUN_PENDING);
        TbList incomplete = {0};
        assert(tb_call_run_readback(&run, &incomplete) == TB_CALL_RUN_PENDING);
        assert(incomplete.len == 0u);
        tb_list_free(&incomplete);
        if (revise && owner.replies == 1u) {
            Atom *same = relation_atom(&owner.query, head, first, atom_int(&owner.query, TB_INT_VAL(expected_key)));
            assert(space_remove(space, same));
            space_add(space, same);
            offer(&ctx.S, quantum);
            assert(scoped_space_advance(&ctx, &run) == TB_CALL_RUN_STALE);
            assert(ctx.S.work_used == 0u && owner.replies == 1u);
            assert(tb_call_run_readback(&run, &incomplete) == TB_CALL_RUN_STALE);
            assert(incomplete.len == 0u);
            tb_list_free(&incomplete);
            break;
        }
    }
    printf("scoped retained read quantum=%llu work=%llu projection=%llu provider-pauses=%u replies=%u stale=%d\n",
           (unsigned long long)quantum, (unsigned long long)spent,
           (unsigned long long)owner.projection_work, owner.pauses, owner.replies, revise);
    tb_call_run_free(&run);
    space_match_projection_free(owner.cursor);
    space_head_snapshot_release(&owner.snapshot);
    arena_free(&owner.query);
    scoped_space_free(&ctx);
    return spent;
}

int main(void) {
    SymbolTable symbols;
    symbol_table_init(&symbols);
    symbol_table_init_builtins(&symbols, &g_builtin_syms);
    g_symbols = &symbols;

    Arena persistent, scratch;
    arena_init(&persistent);
    arena_init(&scratch);
    TermUniverse universe;
    term_universe_init(&universe);
    term_universe_set_persistent_arena(&universe, &persistent);
    Space space;
    space_init_with_universe(&space, &universe);
    SymbolId head = symbol_intern_cstr(g_symbols, "authored-scope-edge");
    space_add(&space, relation_atom(&scratch, head, TB_INT(7),
                                   atom_int(&scratch, 11)));
    space_add(&space, relation_atom(&scratch, head, TB_INT(11),
                                   atom_int(&scratch, 19)));

    uint64_t whole = exercise(&space, head, UINT64_MAX, false);
    assert(exercise(&space, head, 1u, false) == whole);
    assert(exercise(&space, head, 2u, false) == whole);
    assert(exercise(&space, head, 7u, false) == whole);
    (void)exercise(&space, head, 1u, true);
    space_free(&space);
    term_universe_free(&universe);
    arena_free(&scratch);
    arena_free(&persistent);
    symbol_table_free(&symbols);
}
