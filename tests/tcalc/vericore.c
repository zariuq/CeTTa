/* A missing item licenses one publication. A second attempt must leave
 * the first occurrence intact. A host predicate has no native verdict. */
#include "tcalc_solver.h"

#include <stdio.h>
#include <stdlib.h>

#define REQUIRE(x) do { if (!(x)) { fprintf(stderr, "failed: %s\n", #x); exit(1); } } while (0)

static tr_member everything(tr_view *view, tr_term label, void *env) {
    (void)view;
    (void)label;
    (void)env;
    return TR_IN;
}

int main(void) {
    tr_ctx *ctx = tr_ctx_new();
    tr_state *state = tr_state_new(ctx);
    REQUIRE(tr_state_backend(state) == TR_BACKEND_VERICORE);
    tr_term item = tr_const(ctx, "item");
    tr_guard condition = {.kind = TR_G_ABSENT, .a = item};
    tr_make product = {.label = item};
    tr_firing step = {.guards = &condition, .nguards = 1, .makes = &product, .nmakes = 1};
    tr_occ made = 0;
    tr_result result = {.made = &made};
    REQUIRE(tr_fire(state, &step, &result) == TR_ADMITTED);
    REQUIRE(result.decision_route == TR_DECISION_VERICORE && made);
    uint64_t revision = tr_state_revision(state);
    result = (tr_result){0};
    REQUIRE(tr_fire(state, &step, &result) == TR_REFUSED);
    REQUIRE(result.decision_route == TR_DECISION_VERICORE && result.reason == TR_GUARD);
    REQUIRE(tr_state_revision(state) == revision);

    condition = (tr_guard){.kind = TR_G_QUERY, .seen = &made, .nseen = 1, .region = everything};
    result = (tr_result){0};
    REQUIRE(tr_fire(state, &step, &result) == TR_NO_VERDICT);
    REQUIRE(result.decision_route == TR_DECISION_VERICORE_DECLINED);
    tr_term label = TR_NONE;
    REQUIRE(tr_state_revision(state) == revision);
    REQUIRE(tr_next_present(state, 0, &label) == made && label == item);
    REQUIRE(!tr_next_present(state, made, &label));
    /* The query is satisfiable. Only a host decision can establish it. */
    tr_state_set_backend(state, TR_BACKEND_C);
    REQUIRE(tr_admits(state, &step, NULL) == TR_ADMITTED);
    tr_state_free(state);
    tr_ctx_free(ctx);
    puts("PASS: strict x86 admits once, refuses a duplicate, and declines an unsupported host query");
    return 0;
}
