#include "scoped_space.h"
#include "src/space.h"
#include "src/space_match_backend.h"
#include "tcalc_calls.h"
#include "tcalc_engine.h"

#include <assert.h>

extern tc_call_rule *scoped_space_reference(tr_ctx *, size_t *);
extern int scoped_space_reference_judgment(const char *);
extern void scoped_space_reference_free(tc_call_rule *, size_t);

typedef enum {
    EDIT_NONE,
    EDIT_UNRELATED_TYPE,
    EDIT_FIRST_TYPE,
    EDIT_SECOND_TYPE,
    EDIT_REPLACE_FIRST_FACT,
    EDIT_REPLACE_SECOND_FACT,
} SourceEdit;

typedef struct {
    TbStore *store;
    Space *space;
    SpaceHeadSnapshot snapshot;
    SpaceHeadClockStamp stamp;
    SymbolId head;
    Arena query;
    VarId result;
    Atom *pattern;
    SpaceMatchProjectionCursor *cursor;
    TbTerm key, value;
    uint64_t projection_work;
    unsigned replies, pauses;
    TbTerm read_keys[2];
} ScopedInput;

static Atom *relation_atom(Arena *arena, SymbolId head, TbTerm from, Atom *to) {
    assert(TB_IS_INT(from));
    return atom_expr3(arena, atom_symbol_id(arena, head), atom_int(arena, TB_INT_VAL(from)), to);
}

static bool source_stamp(void *opaque, uint64_t *version) {
    const ScopedInput *owner = opaque;
    /* This provider has one captured input. A changed input is stale;
     * the provider itself is still available. */
    *version = space_theory_head_clock_current(owner->space, &owner->stamp) ? 1u : 2u;
    return true;
}

static bool source_typed(const ScopedInput *owner) {
    return space_head_has_declared_arrow_result(
        owner->space, owner->head, 1u, atom_symbol_literal_id("Number"));
}

static Atom *declare_relation(Arena *arena, SymbolId head) {
    Atom *number = atom_symbol_id(arena, atom_symbol_literal_id("Number"));
    return atom_expr3(arena, atom_symbol_id(arena, g_builtin_syms.colon),
        atom_symbol_id(arena, head),
        atom_expr3(arena, atom_symbol_id(arena, g_builtin_syms.arrow), number, number));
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
    if (!source_typed(owner))
        return TB_NONE;
    if (!owner->cursor) {
        assert(owner->replies < 2u);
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

static bool second_stamp(void *opaque, uint64_t *version) {
    return source_stamp((ScopedInput *)opaque + 1, version);
}

static TbTerm second_read(void *opaque, TbTerm key) {
    return resident_read((ScopedInput *)opaque + 1, key);
}

static void open_input(ScopedInput *input) {
    assert(space_head_snapshot_init(input->space, &input->snapshot));
    assert(space_theory_head_clock_capture(input->space, input->head,
        SPACE_THEORY_ROLE_DATA | SPACE_THEORY_ROLE_DECLS, &input->stamp));
}

static void drop_cursor(ScopedInput *input) {
    space_match_projection_free(input->cursor);
    input->cursor = NULL;
    input->replies = 0u;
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

static tr_verdict reference_read(const tr_state *state, tr_term input,
                                  tr_term *output, tr_term *receipt,
                                  size_t *work, const tr_firing_ext *authority,
                                  void *opaque) {
    (void)authority;
    if (!*work)
        return TR_BUDGET_EXHAUSTED;
    --*work;
    ScopedInput *owner = opaque;
    if (!source_typed(owner))
        return TR_REFUSED;
    tr_ctx *ctx = tr_state_ctx(state);
    assert(tr_term_arity(ctx, input) == 1u);
    tr_term key = tr_term_arg(ctx, input, 0u);
    assert(tr_term_kind(ctx, key) == TR_CODE);
    TbTerm value = lookup(owner, TB_INT(tr_term_code(ctx, key)));
    tr_term result = tr_code(ctx, TB_INT_VAL(value));
    *output = tr_app(ctx, tr_symbol(ctx, "arguments", 1u), &result);
    *receipt = tr_const(ctx, "resident-read");
    return TR_ADMITTED;
}

static void check_reference(ScopedInput *inputs, bool typed) {
    tr_ctx *ctx = tr_ctx_new();
    tr_state *state = tr_state_new(ctx);
    size_t count;
    tc_call_rule *rules = scoped_space_reference(ctx, &count);
    const tc_call_provider providers[] = {
        {"resident-value", reference_read, &inputs[0]},
        {"resident-result", reference_read, &inputs[1]},
    };
    tr_term input = tc_parse_sexpr(ctx, "(arguments 1)");
    int query = scoped_space_reference_judgment("handoff");
    int publish = scoped_space_reference_judgment("publish");
    assert(query >= 0 && publish >= 0);

    tc_call_report result = tc_run_calls_with(state, rules, count, (uint32_t)query,
        input, NULL, 0u, 1024u, providers, 2u);
    assert(result.verdict == (typed ? TR_ADMITTED : TR_REFUSED));
    assert(result.nanswers == (typed ? 1u : 0u));
    if (typed)
        assert(result.evidence[result.answers[0] - 1u].output ==
            tc_parse_sexpr(ctx, "(arguments (lam (Box ^0)) 11 19)"));
    tc_call_report_free(&result);

    uint64_t revision = tr_state_revision(state);
    result = tc_run_admission_with(state, rules, count, (uint32_t)publish,
        input, 1u, NULL, providers, 2u);
    assert(result.verdict == TR_BUDGET_EXHAUSTED &&
           tr_state_revision(state) == revision);
    tc_call_report_free(&result);
    result = tc_run_admission_with(state, rules, count, (uint32_t)publish,
        input, 1024u, NULL, providers, 2u);
    assert(result.verdict == (typed ? TR_ADMITTED : TR_REFUSED));
    if (typed) {
        assert(result.nanswers == 1u && result.commit.nmade == 1u);
        assert(result.evidence[result.answers[0] - 1u].output ==
            tc_parse_sexpr(ctx, "(arguments (published 1 (Result (lam (Box ^0)) 11 19)))"));
    } else {
        assert(tr_state_revision(state) == revision && result.commit.nmade == 0u);
    }
    tc_call_report_free(&result);
    scoped_space_reference_free(rules, count);
    tr_state_free(state);
    tr_ctx_free(ctx);
}

static void offer(TbStore *store, uint64_t budget) {
    store->work_limit = budget;
    store->work_used = 0u;
    store->exhausted = false;
}

static uint64_t exercise(Space *first, Space *second, SymbolId head,
                         uint64_t quantum, SourceEdit edit) {
    scoped_space_Ctx ctx;
    scoped_space_init(&ctx, 64u);
    ScopedInput inputs[] = {
        {.store = &ctx.S, .space = first, .head = head, .value = TB_NONE},
        {.store = &ctx.S, .space = second, .head = head, .value = TB_NONE},
    };
    for (size_t i = 0u; i < 2u; ++i) {
        arena_init(&inputs[i].query);
        open_input(&inputs[i]);
    }
    const TbTerm marker = TB_INT(7);
    const TbTerm root = TB_INT(1);
    TbTerm closure = tb_mk_lam(&ctx.S,
        tb_mk1(&ctx.S, scoped_space_TAG_Box_1, TB_BVAR(0u)));
    TbTerm expected_key = lookup(&inputs[0], marker);
    TbTerm expected_value = lookup(&inputs[1], expected_key);
    ctx.host_ud = inputs;
    ctx.rel_resident_value = resident_read;
    ctx.rel_resident_result = second_read;
    scoped_space_bind_read_resident_value(&ctx, source_stamp);
    scoped_space_bind_read_resident_result(&ctx, second_stamp);

    TbCallRun run = {0};
    assert(scoped_space_start_ask_handoff(&ctx, &run, TB_INT(0u), root));
    const TbTerm outer = TB_INT(42u);
    ctx.context = outer;
    uint64_t spent = 0u;
    bool edited = false;
    bool stale = edit != EDIT_NONE && edit != EDIT_UNRELATED_TYPE;
    size_t edit_at = edit == EDIT_SECOND_TYPE || edit == EDIT_REPLACE_SECOND_FACT ? 1u : 0u;
    ScopedInput *changed = &inputs[edit_at];
    for (unsigned attempt = 0;; ++attempt) {
        assert(attempt < 1024u);
        offer(&ctx.S, quantum);
        TbCallRunStatus status = scoped_space_advance(&ctx, &run);
        spent += ctx.S.work_used > quantum ? quantum : ctx.S.work_used;
        assert(ctx.context == outer && !ctx.calls);
        if (status == TB_CALL_RUN_DONE) {
            assert(!stale && inputs[0].replies == 2u && inputs[1].replies == 1u);
            assert(inputs[0].read_keys[0] == marker && inputs[0].read_keys[1] == marker);
            assert(inputs[1].read_keys[0] == expected_key);
            TbList answers = {0};
            assert(tb_call_run_readback(&run, &answers) == TB_CALL_RUN_DONE);
            assert(answers.len == 1u &&
                   answers.items[0] == tb_pack_results(&ctx.S, 3u,
                       (const TbTerm[]){closure, expected_key, expected_value}));
            assert(quantum > 1u || inputs[0].pauses + inputs[1].pauses > 0u);
            tb_list_free(&answers);
            break;
        }
        assert(status == TB_CALL_RUN_PENDING);
        TbList incomplete = {0};
        assert(tb_call_run_readback(&run, &incomplete) == TB_CALL_RUN_PENDING);
        assert(incomplete.len == 0u);
        tb_list_free(&incomplete);
        assert(tb_map_get(&ctx.map_published, root) == TB_NONE);
        if (edited || edit == EDIT_NONE || changed->replies != 1u)
            continue;
        edited = true;
        if (edit == EDIT_UNRELATED_TYPE) {
            SymbolId unrelated = symbol_intern_cstr(g_symbols, "unrelated");
            for (size_t i = 0u; i < 2u; ++i) {
                ScopedInput *input = &inputs[i];
                space_add(input->space, declare_relation(&input->query, unrelated));
                assert(space_theory_head_clock_current(input->space, &input->stamp));
            }
        } else if (edit == EDIT_FIRST_TYPE || edit == EDIT_SECOND_TYPE) {
            assert(space_remove(changed->space, declare_relation(&changed->query, head)));
        } else {
            TbTerm input = edit_at == 0u ? marker : expected_key;
            TbTerm output = edit_at == 0u ? expected_key : expected_value;
            Atom *same = relation_atom(&changed->query, head, input,
                atom_int(&changed->query, TB_INT_VAL(output)));
            assert(space_remove(changed->space, same));
            space_add(changed->space, same);
        }
        if (stale) {
            unsigned before = inputs[0].replies + inputs[1].replies;
            assert(space_theory_head_clock_current(
                inputs[1u - edit_at].space, &inputs[1u - edit_at].stamp));
            offer(&ctx.S, quantum);
            assert(scoped_space_advance(&ctx, &run) == TB_CALL_RUN_STALE);
            assert(ctx.S.work_used == 0u && inputs[0].replies + inputs[1].replies == before);
            assert(tb_call_run_readback(&run, &incomplete) == TB_CALL_RUN_STALE);
            assert(incomplete.len == 0u);
            tb_list_free(&incomplete);
            break;
        }
    }
    assert(edited == (edit != EDIT_NONE));
    printf("scoped retained read quantum=%llu work=%llu replies=%u+%u edit=%d stale=%d\n",
           (unsigned long long)quantum, (unsigned long long)spent,
           inputs[0].replies, inputs[1].replies, edit, stale);
    tb_call_run_free(&run);
    assert(tb_map_get(&ctx.map_published, root) == TB_NONE);
    for (size_t i = 0u; i < 2u; ++i) {
        drop_cursor(&inputs[i]);
        space_head_snapshot_release(&inputs[i].snapshot);
        open_input(&inputs[i]);
    }

    /* Start a new firing under the edited theory and compare publication. */
    bool typed = edit != EDIT_FIRST_TYPE && edit != EDIT_SECOND_TYPE;
    ctx.context = TB_NONE;
    offer(&ctx.S, 1u);
    assert(!scoped_space_act_publish(&ctx, root));
    assert(tb_map_get(&ctx.map_published, root) == TB_NONE);
    for (size_t i = 0u; i < 2u; ++i)
        drop_cursor(&inputs[i]);
    offer(&ctx.S, UINT64_MAX);
    assert(scoped_space_act_publish(&ctx, root) == typed);
    TbTerm published = typed ? tb_mk3(&ctx.S, scoped_space_TAG_Result_3,
        closure, expected_key, expected_value) : TB_NONE;
    assert(tb_map_get(&ctx.map_published, root) == published);
    check_reference(inputs, typed);
    for (size_t i = 0u; i < 2u; ++i) {
        drop_cursor(&inputs[i]);
        space_head_snapshot_release(&inputs[i].snapshot);
        arena_free(&inputs[i].query);
    }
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
    Space first, second;
    space_init_with_universe(&first, &universe);
    space_init_with_universe(&second, &universe);
    SymbolId head = symbol_intern_cstr(g_symbols, "authored-scope-edge");
    space_add(&first, relation_atom(&scratch, head, TB_INT(7), atom_int(&scratch, 11)));
    space_add(&second, relation_atom(&scratch, head, TB_INT(11), atom_int(&scratch, 19)));
    space_add(&first, declare_relation(&scratch, head));
    space_add(&second, declare_relation(&scratch, head));

    uint64_t whole = exercise(&first, &second, head, UINT64_MAX, EDIT_NONE);
    assert(exercise(&first, &second, head, 1u, EDIT_NONE) == whole);
    assert(exercise(&first, &second, head, 2u, EDIT_NONE) == whole);
    assert(exercise(&first, &second, head, 7u, EDIT_NONE) == whole);
    assert(exercise(&first, &second, head, 1u, EDIT_UNRELATED_TYPE) == whole);
    (void)exercise(&first, &second, head, 1u, EDIT_REPLACE_FIRST_FACT);
    (void)exercise(&first, &second, head, 1u, EDIT_REPLACE_SECOND_FACT);
    (void)exercise(&first, &second, head, 1u, EDIT_FIRST_TYPE);
    space_add(&first, declare_relation(&scratch, head));
    (void)exercise(&first, &second, head, 1u, EDIT_SECOND_TYPE);
    puts("Scoped binding and publication over two Spaces agree with the Transform interpreter.");
    space_free(&second);
    space_free(&first);
    term_universe_free(&universe);
    arena_free(&scratch);
    arena_free(&persistent);
    symbol_table_free(&symbols);
}
