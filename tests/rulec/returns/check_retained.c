#include "retained.h"

#include <assert.h>

static void offer(relational_Ctx *ctx, uint64_t allowance) {
    ctx->S.work_limit = allowance;
    ctx->S.work_used = 0u;
    ctx->S.exhausted = false;
}

static TbTerm next_number(void *unused, TbTerm current) {
    (void)unused;
    return TB_IS_INT(current) && TB_INT_VAL(current) < 32u ? TB_INT(TB_INT_VAL(current) + 1u) : TB_NONE;
}

static void check_growing_reply_prefix(relational_Ctx *ctx) {
    ctx->rel_next_number = next_number;
    offer(ctx, UINT64_MAX);
    TbList expected = relational_fn_ask_count_up(ctx);
    const uint64_t expected_work = ctx->S.work_used;
    assert(expected.len == 33u);
    assert(expected.items[0] == TB_INT(0u));
    assert(expected.items[1] == TB_INT(26u));
    assert(expected.items[7] == TB_INT(32u));
    assert(expected.items[8] == TB_INT(1u));

    TbCallRun run = {0};
    assert(relational_start_ask_count_up(ctx, &run));
    bool grew_while_reading = false;
    uint64_t spent = 0u;
    for (;;) {
        offer(ctx, 1u);
        TbCallRunStatus status = relational_advance(ctx, &run);
        spent += ctx->S.work_used != 0u;
        if (status == TB_CALL_RUN_DONE) break;
        assert(status == TB_CALL_RUN_PENDING && spent <= expected_work);
        if (run.frame.stage && run.frame.iterator_count) {
            const TbCallIterator *reader = &run.frame.iterators[0];
            grew_while_reading |= reader->ceiling == 8u && reader->source->answers.cap > 8u;
        }
    }
    assert(grew_while_reading && spent == expected_work);
    TbList observed = tb_call_run_answers(&run);
    assert(observed.len == expected.len &&
           !memcmp(observed.items, expected.items, expected.len * sizeof *expected.items));
    tb_list_free(&observed);
    tb_list_free(&expected);
    tb_call_run_free(&run);
}

int main(void) {
    relational_Ctx ctx, other;
    relational_init(&ctx, 64u);
    relational_init(&other, 64u);
    TbTerm a = tb_sym_intern(&ctx.S, "A");
    TbList expected = relational_fn_ask_checked(&ctx, a);
    assert(expected.len == 4u);

    TbCallRun run = {0};
    assert(relational_start_ask_checked(&ctx, &run, a));
    assert(relational_advance(&other, &run) == TB_CALL_RUN_INVALID);
    size_t cuts = 0u;
    bool cut_in_rule = false;
    for (;;) {
        offer(&ctx, 1u);
        TbCallRunStatus status = relational_advance(&ctx, &run);
        assert(!ctx.calls);
        if (status == TB_CALL_RUN_DONE) break;
        assert(status == TB_CALL_RUN_PENDING && ctx.S.exhausted && ++cuts < 1000u);
        assert(!tb_call_run_answers(&run).len);
        assert(!relational_start_ask_empty(&ctx, &run, a));
        cut_in_rule |= run.frame.stage != 0u;
    }
    assert(cut_in_rule);
    TbList observed = tb_call_run_answers(&run);
    assert(observed.len == expected.len &&
           !memcmp(observed.items, expected.items, expected.len * sizeof *expected.items));
    tb_list_free(&observed);
    tb_list_free(&expected);

    assert(relational_start_ask_scoped_pair(&ctx, &run, a));
    TbTerm outside = TB_INT(7u);
    ctx.context = outside;
    TbCallRunStatus status;
    size_t passes = 0u;
    do {
        assert(++passes < 1000u);
        offer(&ctx, 1u);
        status = relational_advance(&ctx, &run);
        assert(ctx.context == outside);
    } while (status == TB_CALL_RUN_PENDING);
    assert(status == TB_CALL_RUN_DONE);
    TbList scoped = tb_call_run_answers(&run);
    TbTerm first = tb_sym_intern(&ctx.S, "First"), second = tb_sym_intern(&ctx.S, "Second");
    const TbTerm pair[] = {first, second};
    assert(scoped.len == 1u && scoped.items[0] == tb_pack_results(&ctx.S, 2u, pair));
    tb_list_free(&scoped);
    ctx.context = TB_NONE;

    const size_t reached = run.table.count;
    assert(relational_start_ask_empty(&ctx, &run, a));
    do {
        assert(++passes < 1000u);
        offer(&ctx, 1u);
        status = relational_advance(&ctx, &run);
    } while (status == TB_CALL_RUN_PENDING);
    assert(status == TB_CALL_RUN_DONE);
    assert(run.table.count == reached + 1u && !tb_call_run_answers(&run).len);

    assert(relational_start_ask_grow(&ctx, &run, a));
    offer(&ctx, 12u);
    assert(relational_advance(&ctx, &run) == TB_CALL_RUN_PENDING);
    tb_call_run_free(&run);
    check_growing_reply_prefix(&ctx);
    relational_free(&ctx);
    relational_free(&other);
    puts("Retained calls preserve ordered answers and release a suspended recursive table");
}
