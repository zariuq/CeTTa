#include "miller.h"
#include "native/rule_components/rc_tcalc_miller.h"

#include <assert.h>
#include <stdio.h>

static TbTerm pair(TbStore *store, TbTerm first, TbTerm second) {
    return tb_mk2(store, miller_TAG_Pair_2, first, second);
}

static TbTerm two_lambdas(TbStore *store, TbTerm body) {
    return tb_mk_lam(store, tb_mk_lam(store, body));
}

int main(void) {
    miller_Ctx ctx;
    miller_init(&ctx, 64);
    TbStore *store = &ctx.S;
    TbTerm inner = TB_BVAR(0u);
    TbTerm outer = TB_BVAR(1u);
    TbTerm constant = tb_sym_intern(store, "constant");
    TbTerm forward = pair(store, outer, inner);
    TbTerm reverse = pair(store, inner, outer);
    TbTerm request = two_lambdas(store, pair(store, forward, reverse));
    TbTerm rotated = two_lambdas(store, pair(store, reverse, forward));
    assert(miller_fn_ask_rotate(&ctx, request) == rotated);
    assert(miller_fn_ask_rotate(&ctx, two_lambdas(store, pair(store, forward, forward))) == TB_NONE);

    TbTerm allowed = tb_mk_lam(store, pair(store, TB_BVAR(2u), inner));
    TbTerm rejected = tb_mk_lam(store, pair(store, outer, inner));
    assert(miller_fn_ask_capture_outer(&ctx, two_lambdas(store, tb_mk1(store, miller_TAG_Select_1, allowed))) ==
           two_lambdas(store, forward));
    assert(miller_fn_ask_capture_outer(&ctx, two_lambdas(store, tb_mk1(store, miller_TAG_Select_1, rejected))) ==
           TB_NONE);
    assert(miller_fn_ask_closed_pair(&ctx, tb_mk_lam(store, pair(store, constant, inner))) == constant);
    assert(miller_fn_ask_closed_pair(&ctx, tb_mk_lam(store, pair(store, inner, inner))) == TB_NONE);

    TbTerm first = two_lambdas(store, forward);
    TbTerm second = tb_mk_lam(store, two_lambdas(store, pair(store, inner, TB_BVAR(2u))));
    TbTerm escaping = tb_mk_lam(store, two_lambdas(store, pair(store, inner, outer)));
    assert(miller_fn_ask_compare_depths(&ctx, pair(store, first, second)) ==
           tb_mk_lam(store, pair(store, inner, inner)));
    assert(miller_fn_ask_compare_depths(&ctx, pair(store, first, escaping)) == TB_NONE);
    assert(miller_fn_ask_scope_return(&ctx, tb_sym_intern(store, "Ordered")) == two_lambdas(store, forward));
    assert(miller_fn_ask_scope_return(&ctx, tb_sym_intern(store, "Reversed")) == TB_NONE);
    assert(miller_fn_ask_scope_return(&ctx, tb_sym_intern(store, "Escaping")) == TB_NONE);

    /* A large unfolded term can occupy a small graph. Distinct scopes
     * must be checked, and identical subgraphs must retain sharing. */
    TbTerm shared = outer;
    TbTerm expected = inner;
    for (unsigned i = 0u; i < 30u; ++i) {
        shared = pair(store, shared, shared);
        expected = pair(store, expected, expected);
    }
    assert(tb_miller_substitute(store, shared, 2u, (TbTerm[]){TB_NONE, inner}) == expected);
    assert(tb_miller_substitute(store, shared, 2u, (TbTerm[]){inner, TB_NONE}) == TB_NONE);
    printf("Structured Miller patterns preserve order, scope, repeated captures and sharing.\n");
    miller_free(&ctx);
    return 0;
}
