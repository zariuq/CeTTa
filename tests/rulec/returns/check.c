#include "contexts.h"
#include "ordered.h"
#include "relational.h"
#include "scoped.h"
#include <assert.h>

static void check_relational(void) {
    relational_Ctx ctx;
    relational_init(&ctx, 64);
    TbTerm a = tb_sym_intern(&ctx.S, "A");
    TbTerm right = tb_sym_intern(&ctx.S, "Right");
    TbTerm wrong = tb_sym_intern(&ctx.S, "Wrong");
    TbTerm first = tb_sym_intern(&ctx.S, "First");
    TbTerm second = tb_sym_intern(&ctx.S, "Second");
    TbTerm initial = tb_sym_intern(&ctx.S, "Initial");
    TbList choices = relational_fn_ask_choose(&ctx, a);
    assert(!ctx.S.exhausted && choices.len == 3);
    assert(choices.items[0] == tb_pack_results(&ctx.S, 2, (TbTerm[]){wrong, initial}));
    assert(choices.items[1] == tb_pack_results(&ctx.S, 2, (TbTerm[]){right, first}));
    assert(choices.items[2] == tb_pack_results(&ctx.S, 2, (TbTerm[]){right, second}));
    tb_list_free(&choices);

    TbList paired = relational_fn_ask_checked(&ctx, a);
    assert(!ctx.S.exhausted && paired.len == 4);
    TbTerm witnesses[] = {first, second};
    for (unsigned i = 0; i < 2; ++i) {
        for (unsigned j = 0; j < 2; ++j) {
            TbTerm result = tb_pack_results(&ctx.S, 3, (TbTerm[]){right, witnesses[i], witnesses[j]});
            bool found = false;
            for (unsigned k = 0; k < paired.len; ++k) if (paired.items[k] == result) found = true;
            assert(found);
        }
    }
    tb_list_free(&paired);
    assert(relational_fn_ask_verify(&ctx, a, first));
    assert(relational_fn_ask_verify(&ctx, a, second));
    assert(!relational_fn_ask_verify(&ctx, a, initial));
    assert(!relational_act_save(&ctx, a, TB_INT(0), initial));
    assert(tb_map_get(&ctx.map_published, TB_INT(0)) == TB_NONE);
    assert(relational_act_save(&ctx, a, TB_INT(0), second));
    assert(tb_map_get(&ctx.map_published, TB_INT(0)) == second);

    TbList absent = relational_fn_ask_unproductive(&ctx, a);
    assert(!ctx.S.exhausted && !absent.len && !ctx.calls);
    tb_list_free(&absent);

    ctx.S.work_limit = 24;
    TbList partial = relational_fn_ask_grow(&ctx, a);
    assert(ctx.S.exhausted && partial.len && !ctx.calls);
    assert(!relational_act_save(&ctx, a, TB_INT(1), first));
    assert(tb_map_get(&ctx.map_published, TB_INT(1)) == TB_NONE);
    tb_list_free(&partial);
    relational_free(&ctx);
}

static void check_take_commit(void) {
    relational_Ctx ctx;
    relational_init(&ctx, 64);
    TbTerm left = TB_INT(0), right = TB_INT(1);
    TbTerm old = tb_sym_intern(&ctx.S, "First"), next = tb_sym_intern(&ctx.S, "Second");
    TbTerm yes = tb_sym_intern(&ctx.S, "yes");
    tb_map_put(&ctx.map_slot, left, old);
    tb_map_put(&ctx.map_slot, right, old);
    uint32_t epoch = ctx.S.store_epoch;
    assert(!relational_act_cmd_replace(&ctx, left, next));
    assert(tb_map_get(&ctx.map_slot, left) == old && ctx.S.store_epoch == epoch);
    tb_map_put(&ctx.map_permit, left, yes);
    tb_map_put(&ctx.map_published, left, old);
    assert(!relational_act_cmd_replace(&ctx, left, next));
    assert(tb_map_get(&ctx.map_slot, left) == old && ctx.S.store_epoch == epoch);
    tb_map_del(&ctx.map_published, left);
    assert(relational_act_cmd_replace(&ctx, left, next));
    assert(tb_map_get(&ctx.map_slot, left) == next && ctx.S.store_epoch == epoch + 1);
    epoch = ctx.S.store_epoch;
    assert(!relational_act_cmd_merge(&ctx, left, left, old));
    assert(tb_map_get(&ctx.map_slot, left) == next && ctx.S.store_epoch == epoch);
    assert(relational_act_cmd_merge(&ctx, left, right, old));
    assert(tb_map_get(&ctx.map_slot, left) == old);
    assert(tb_map_get(&ctx.map_slot, right) == TB_NONE);
    assert(ctx.S.store_epoch == epoch + 2);
    relational_free(&ctx);
}

static TbTerm next_number(void *data, TbTerm n) {
    (void)data;
    return TB_IS_INT(n) && TB_INT_VAL(n) < TB_IMM_PAY ? TB_INT(TB_INT_VAL(n) + 1) : TB_NONE;
}

static TbTerm paired_step(void *data, TbTerm n) {
    TbTerm next = next_number(data, n);
    return next ? tb_pack_results(data, 2, (TbTerm[]){next, n}) : TB_NONE;
}

static void check_contexts(void) {
    contexts_Ctx ctx;
    contexts_init(&ctx, 64);
    TbTerm alpha = tb_sym_intern(&ctx.S, "Alpha"), beta = tb_sym_intern(&ctx.S, "Beta");
    TbTerm pair = tb_mk2(&ctx.S, contexts_TAG_pair_2, alpha, beta);
    TbTerm closure = tb_mk_lam(&ctx.S, TB_BVAR(0));
    const struct { const char *q; TbTerm a, b; } examples[] = {
        {"Two", alpha, beta}, {"Both", pair, TB_NONE}, {"Reset", alpha, TB_NONE},
        {"Blocked", TB_NONE, TB_NONE}, {"AddAfterReset", beta, TB_NONE},
        {"Leak", TB_NONE, TB_NONE}, {"Duplicate", alpha, TB_NONE}, {"EarlierReturn", alpha, TB_NONE},
        {"Abstracted", closure, TB_NONE}, {"Escape", TB_NONE, TB_NONE},
    };
    for (size_t i = 0; i < sizeof examples / sizeof *examples; ++i) {
        TbList replies = contexts_fn_ask_find(&ctx, TB_INT(0), tb_sym_intern(&ctx.S, examples[i].q));
        assert(!ctx.S.exhausted && !ctx.calls && ctx.context == TB_NONE);
        if (examples[i].b) {
            assert(replies.len == 2);
            assert((replies.items[0] == examples[i].a && replies.items[1] == examples[i].b) ||
                   (replies.items[0] == examples[i].b && replies.items[1] == examples[i].a));
        } else if (examples[i].a) {
            assert(replies.len == 1 && replies.items[0] == examples[i].a);
        } else assert(!replies.len);
        tb_list_free(&replies);
    }

    TbTerm key = tb_sym_intern(&ctx.S, "Key"), first = TB_NONE, second = TB_NONE;
    assert(tb_context_with(&ctx.S, &first, 0, 0, 1, &key, alpha));
    assert(tb_context_with(&ctx.S, &first, 1, 0, 1, &key, beta));
    assert(tb_context_with(&ctx.S, &second, 1, 0, 1, &key, beta));
    assert(tb_context_with(&ctx.S, &second, 0, 0, 1, &key, alpha));
    assert(first == second);
    TbTerm reset = tb_sym_intern(&ctx.S, "Reset"), leak = tb_sym_intern(&ctx.S, "Leak");
    assert(!contexts_act_check_scoped(&ctx, key, leak, alpha));
    assert(!contexts_act_escape_name(&ctx, key));
    assert(tb_map_get(&ctx.map_published, key) == TB_NONE);
    assert(contexts_act_check_scoped(&ctx, key, reset, alpha));
    assert(tb_map_get(&ctx.map_published, key) == alpha);

    TbTerm cite = tb_sym_intern(&ctx.S, "Given");
    TbTerm left = tb_mk1(&ctx.S, contexts_TAG_box_1, tb_mk_lam(&ctx.S, alpha));
    TbTerm right = tb_mk1(&ctx.S, contexts_TAG_box_1, tb_mk_lam(&ctx.S, beta));
    TbList under = contexts_fn_ask_focus(&ctx, TB_INT(0), cite, left, right);
    TbTerm receipt = tb_mk3(&ctx.S, contexts_TAG_congruence_3,
        tb_sym_intern(&ctx.S, "box"), TB_INT(0), tb_mk_lam(&ctx.S, tb_sym_intern(&ctx.S, "Cited")));
    assert(!ctx.S.exhausted && under.len == 1 && under.items[0] == receipt);
    tb_list_free(&under);
    TbTerm captured = tb_mk1(&ctx.S, contexts_TAG_box_1, closure);
    under = contexts_fn_ask_focus(&ctx, TB_INT(0), cite, left, captured);
    assert(!ctx.S.exhausted && !under.len);
    tb_list_free(&under);

    assert(contexts_fn_ask_observed_step(&ctx, TB_INT(0), TB_INT(2)) == TB_NONE);
    ctx.host_ud = &ctx.S;
    ctx.rel_next = next_number;
    ctx.rel_pair_step = paired_step;
    assert(contexts_fn_ask_observed_step(&ctx, TB_INT(0), TB_INT(2)) == TB_INT(1));
    assert(contexts_fn_ask_observed_step(&ctx, TB_INT(0), TB_INT(1)) == TB_NONE);
    contexts_free(&ctx);
}

static void check_work_limit_boundary(void) {
    TbStore clock = {.work_limit = UINT64_MAX, .work_used = UINT64_MAX - 1u};
    assert(tb_work_tick(&clock));
    assert(clock.work_used == UINT64_MAX && !clock.exhausted);
    assert(!tb_work_tick(&clock));
    assert(!tb_work_tick(&clock));
    assert(clock.work_used == UINT64_MAX && clock.exhausted);
}

int main(void) {
    check_work_limit_boundary();
    check_relational();
    check_take_commit();
    check_contexts();
    ports_Ctx ctx;
    ports_init(&ctx, 64);
    TbTerm zero = tb_sym_intern(&ctx.S, "Z");
    TbTerm base = tb_sym_intern(&ctx.S, "Base");
    TbTerm flag = tb_sym_intern(&ctx.S, "Flag");
    TbTerm n = tb_mk1(&ctx.S, ports_TAG_S_1, zero);
    TbTerm step = tb_mk1(&ctx.S, ports_TAG_Step_1, base);
    TbTerm result = ports_fn_ask_evaluates(&ctx, n);
    assert(tb_has_results(&ctx.S, result, 2));
    assert(tb_result_field(&ctx.S, result, 2, 0) == n);
    assert(tb_result_field(&ctx.S, result, 2, 1) == step);
    assert(ports_fn_ask_evaluates(&ctx, n) == result);
    assert(ports_fn_ask_validates(&ctx, n, n, step));
    assert(!ports_fn_ask_validates(&ctx, n, step, n));
    assert(!ports_fn_ask_validates(&ctx, n, n, base));
    assert(!ports_fn_ask_validates(&ctx, n, zero, step));
    TbTerm many = ports_fn_ask_returns_five(&ctx, n);
    assert(tb_has_results(&ctx.S, many, 5));
    const TbTerm want[] = {n, step, n, flag, step};
    for (unsigned i = 0; i < 5; i++) assert(tb_result_field(&ctx.S, many, 5, i) == want[i]);
    assert(ports_fn_ask_expose(&ctx, n) == step);
    assert(ports_fn_ask_inspect(&ctx, zero, tb_mk1(&ctx.S, ports_TAG_Box_1, zero)));
    assert(!ports_fn_ask_inspect(&ctx, zero, n));
    ports_free(&ctx);

    scoped_Ctx binders;
    scoped_init(&binders, 64);
    TbTerm same = tb_sym_intern(&binders.S, "Same");
    TbTerm different = tb_sym_intern(&binders.S, "Different");
    TbTerm body = tb_mk1(&binders.S, scoped_TAG_Box_1, TB_BVAR(0));
    TbTerm closure = tb_mk_lam(&binders.S, body);
    assert(scoped_fn_ask_closes(&binders, TB_INT(0), same) == closure);
    assert(scoped_fn_ask_closes(&binders, TB_INT(0), different) == TB_NONE);
    assert(!scoped_act_receive(&binders, TB_INT(0), TB_INT(0), same, different, closure));
    assert(!scoped_act_receive(&binders, TB_INT(0), TB_INT(0), same, same, same));
    assert(tb_map_get(&binders.map_published, TB_INT(0)) == TB_NONE);
    assert(scoped_act_rotate(&binders, TB_INT(0), TB_INT(1)));
    assert(!scoped_act_receive(&binders, TB_INT(0), TB_INT(0), same, same, closure));
    assert(scoped_act_receive(&binders, TB_INT(1), TB_INT(0), same, same, closure));
    assert(tb_map_get(&binders.map_published, TB_INT(0)) == closure);
    assert(!scoped_act_receive(&binders, TB_INT(1), TB_INT(0), same, same, closure));
    scoped_free(&binders);
    puts("ordered returns, relational calls, atomic takes, memo, match and scope controls passed");
}
