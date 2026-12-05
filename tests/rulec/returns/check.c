#include "ordered.h"
#include "scoped.h"
#include <assert.h>

int main(void) {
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
    puts("ordered result, memo, match and scope controls passed");
}
