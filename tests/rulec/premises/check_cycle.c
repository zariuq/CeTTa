#include "cyclic-each.h"
#include <assert.h>
#include <stdio.h>

int main(void) {
    shared_premises_Ctx ctx;
    shared_premises_init(&ctx, 64u);
    TbTerm nil = shared_premises_SYM_nil_5;
    TbTerm members = tb_mk2(&ctx.S, shared_premises_TAG_cons_2, shared_premises_SYM_a_1, nil);
    TbCallRun run = {0};
    assert(shared_premises_start_ask_scan_cyclic(&ctx, &run, members));
    for (uint32_t cut = 0u; cut < 64u; ++cut) {
        ctx.S.work_limit = 1u;
        ctx.S.work_used = 0u;
        ctx.S.exhausted = false;
        assert(shared_premises_advance(&ctx, &run) == TB_CALL_RUN_PENDING);
        assert(ctx.S.exhausted && run.root && run.root->answers.len == 0u);
    }
    tb_call_run_free(&run);

    ctx.S.work_limit = 8u;
    ctx.S.work_used = 0u;
    ctx.S.exhausted = false;
    assert(shared_premises_start_ask_scan_cyclic(&ctx, &run, nil));
    assert(shared_premises_advance(&ctx, &run) == TB_CALL_RUN_DONE);
    TbList replies;
    assert(tb_call_run_take_answers(&run, &replies) == TB_CALL_RUN_DONE);
    assert(replies.len == 1u);
    tb_list_free(&replies);
    tb_call_run_free(&run);
    shared_premises_free(&ctx);
    puts("A cyclic each stays pending, and an empty collection settles");
}
