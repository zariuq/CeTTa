#include "tcalc_solver.h"

#include <assert.h>

typedef struct {
    tr_term from, to;
} Alias;

static tr_term normalize_alias(tr_ctx *ctx, tr_term term, void *env) {
    (void)ctx;
    const Alias *alias = env;
    return term == alias->from ? alias->to : term;
}

int main(void) {
    tr_ctx *ctx = tr_ctx_new();
    tr_state *state = tr_state_new(ctx);
    tr_state_set_backend(state, TR_BACKEND_CHECKED);
    tr_term initial = tr_const(ctx, "initial");
    tr_make product = {.label = initial};
    tr_firing firing = {.makes = &product, .nmakes = 1};
    tr_occ made = 0;
    tr_result result = {.made = &made};
    assert(tr_fire(state, &firing, &result) == TR_ADMITTED);
    assert(result.decision_route == TR_DECISION_CHECKED && made);

    tr_state_set_eta(state, true);
    tr_term eta = tr_const(ctx, "eta");
    product.label = eta;
    tr_occ extra = 0;
    result = (tr_result){.made = &extra};
    assert(tr_fire(state, &firing, &result) == TR_ADMITTED);
    assert(extra && (result.decision_route == TR_DECISION_CHECKED ||
                     result.decision_route == TR_DECISION_HOST_RESUME));

    tr_state_set_eta(state, false);
    tr_state_set_rational(state, true);
    tr_eq apart = {initial, eta};
    firing.apart = &apart;
    firing.napart = 1;
    tr_term separated = tr_const(ctx, "separated");
    product.label = separated;
    tr_occ rational = 0;
    result = (tr_result){.made = &rational};
    assert(tr_fire(state, &firing, &result) == TR_ADMITTED && rational);
    apart.right = initial;
    result = (tr_result){0};
    assert(tr_fire(state, &firing, &result) == TR_REFUSED && result.reason == TR_SHAPES);
    firing.napart = 0;
    tr_state_set_rational(state, false);

    Alias alias = {tr_const(ctx, "alias"), initial};
    tr_state_set_theory(state, normalize_alias, &alias);
    tr_guard guard = {.kind = TR_G_EQUAL, .a = alias.from, .b = alias.to};
    firing.guards = &guard;
    firing.nguards = 1;
    tr_term hosted = tr_const(ctx, "hosted");
    product.label = hosted;
    tr_occ host = 0;
    result = (tr_result){.made = &host};
    assert(tr_fire(state, &firing, &result) == TR_ADMITTED);
    assert(result.decision_route == TR_DECISION_HOST && host);

    guard.b = tr_const(ctx, "distinct");
    product.label = guard.b;
    result = (tr_result){0};
    assert(tr_fire(state, &firing, &result) == TR_REFUSED);
    assert(result.reason == TR_GUARD);
    tr_term label = TR_NONE;
    assert(tr_next_present(state, 0, &label) == made && label == initial);
    assert(tr_next_present(state, made, &label) == extra && label == eta);
    assert(tr_next_present(state, extra, &label) == rational && label == separated);
    assert(tr_next_present(state, rational, &label) == host && label == hosted);
    assert(tr_next_present(state, host, &label) == 0);

    tr_state_free(state);
    tr_ctx_free(ctx);
    puts("PASS: checked mode handles first-order, higher-order, and host decisions");
    return 0;
}
