#include "tcalc_calls.h"
#include "tcalc_engine.h"

#include <assert.h>
#include <string.h>

extern tc_call_rule *contexts_reference(tr_ctx *, size_t *);
extern int contexts_reference_judgment(const char *);
extern void contexts_reference_free(tc_call_rule *, size_t);

static tr_verdict compute(const tr_state *state, tr_term input, tr_term *out, tr_term *receipt,
                           size_t *work, const tr_firing_ext *authority, void *data) {
    (void)authority;
    tr_ctx *ctx = tr_state_ctx(state);
    if (!*work) return TR_BUDGET_EXHAUSTED;
    --*work;
    if (tr_term_arity(ctx, input) != 1) return TR_REFUSED;
    tr_term n = tr_term_arg(ctx, input, 0);
    if (tr_term_kind(ctx, n) != TR_CODE || tr_term_code(ctx, n) == INT64_MAX) return TR_REFUSED;
    const tr_term fields[] = {tr_code(ctx, tr_term_code(ctx, n) + 1), n};
    uint32_t arity = data ? 2 : 1;
    *out = tr_app(ctx, tr_symbol(ctx, "arguments", arity), fields);
    *receipt = tr_const(ctx, data ? "pair-step" : "next");
    return TR_ADMITTED;
}

int main(void) {
    tr_ctx *ctx = tr_ctx_new();
    tr_state *state = tr_state_new(ctx);
    size_t count;
    tc_call_rule *rules = contexts_reference(ctx, &count);
    int step = contexts_reference_judgment("find");
    const char *tests[] = {
        "Both", "Reset", "Blocked", "Leak", "Duplicate", "Abstracted", "Escape",
        "NestedEscape", "Distinct"
    };
    const char *witness[] = {"(arguments (pair Alpha Beta))", "(arguments Alpha)", NULL,
        NULL, "(arguments Alpha)", "(arguments (lam ^0))", NULL, NULL, "(arguments Alpha)"};
    for (size_t i = 0; i < sizeof tests / sizeof *tests; ++i) {
        tr_term key = tr_const(ctx, tests[i]);
        tr_term input = tr_app(ctx, tr_symbol(ctx, "arguments", 1), &key);
        tc_call_report result = tc_run_calls(state, rules, count, (uint32_t)step, input, 400);
        if (witness[i]) {
            assert(result.verdict == TR_ADMITTED && result.nanswers == 1);
            assert(result.evidence[result.answers[0] - 1].output == tc_parse_sexpr(ctx, witness[i]));
        } else assert(result.verdict == TR_REFUSED && !result.nanswers);
        tc_call_report_free(&result);
    }
    tc_call_report nested = tc_run_calls(state, rules, count, (uint32_t)step,
        tc_parse_sexpr(ctx, "(arguments Nested)"), 400);
    tr_term identity_pair = tc_parse_sexpr(ctx, "(arguments (pair (lam ^0) (lam ^0)))");
    tr_term constant_pair = tc_parse_sexpr(ctx, "(arguments (pair (lam Alpha) (lam ^0)))");
    assert(nested.verdict == TR_ADMITTED && nested.nanswers == 2);
    tr_term first = nested.evidence[nested.answers[0] - 1].output;
    tr_term second = nested.evidence[nested.answers[1] - 1].output;
    assert((first == identity_pair && second == constant_pair) ||
           (first == constant_pair && second == identity_pair));
    tc_call_report_free(&nested);

    int paired = 1;
    const tc_call_provider providers[] = {{"next", compute, NULL}, {"pair-step", compute, &paired}};
    int host = contexts_reference_judgment("check-host");
    tc_call_report result = tc_run_admission_with(state, rules, count, (uint32_t)host,
        tc_parse_sexpr(ctx, "(arguments first 0 2)"), 400, NULL, providers, 2);
    assert(result.verdict == TR_ADMITTED && result.nanswers == 1);
    const tc_call_evidence *root = &result.evidence[result.answers[0] - 1];
    assert(root->output == tc_parse_sexpr(ctx, "(arguments (published first 1))"));
    assert(root->nparents == 1);
    const tc_call_evidence *computed = &result.evidence[root->parents[0] - 1];
    assert(computed->ncomputations == 2);
    assert(computed->computations[0] == tr_const(ctx, "next"));
    assert(computed->computations[1] == tr_const(ctx, "pair-step"));
    tc_call_report_free(&result);
    uint64_t revision = tr_state_revision(state);
    result = tc_run_admission_with(state, rules, count, (uint32_t)host,
        tc_parse_sexpr(ctx, "(arguments second 0 1)"), 400, NULL, providers, 2);
    assert(result.verdict == TR_REFUSED && tr_state_revision(state) == revision);
    tc_call_report_free(&result);
    contexts_reference_free(rules, count);
    tr_state_free(state);
    tr_ctx_free(ctx);
    puts("Scoped returns and ordered host receipts checked on the reference path.");
}
