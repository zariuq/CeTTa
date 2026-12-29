/* Compare fresh equations with direct solver firings. Test the fuel
 * returned as well as the decision. A tuple may be inside a program
 * with binders even though this particular pair uses no binder. */
#include "tcalc_binder.h"
#include "tcalc_scoped.h"
#include "tcalc_solver.h"

#include <assert.h>
#include <stdio.h>
#include <stdlib.h>

static size_t comparisons, admitted, exhausted, refused;

static void compare(TcTerms *terms, tr_ctx *ctx, TcTerm left, TcTerm right,
                    uint32_t width, uint64_t limit) {
    tr_term a = tr_term_of(ctx, left), b = tr_term_of(ctx, right);
    assert(a && b && width <= 12);
    tr_state *frame = tr_state_new(ctx);
    tr_state_set_backend(frame, TR_BACKEND_C);
    tr_eq eq = {a,b};
    tr_firing step = {.locals = width, .ntells = 1, .tells = &eq};
    tr_firing_ext how = {.has_budget = true, .budget = limit, .general = true};
    tr_term locals[12] = {0};
    tr_result result = {.locals = locals};
    tr_verdict expected = tr_fire_ext(frame, &step, &how, &result);
    TcScopedVerdict kind = expected == TR_ADMITTED ? TC_SCOPED_ADMITTED :
                           expected == TR_REFUSED ? TC_SCOPED_REFUSED :
                           expected == TR_BUDGET_EXHAUSTED ? TC_SCOPED_EXHAUSTED :
                           TC_SCOPED_UNDECIDED;
    uint64_t remaining = tr_state_last_fuel_remaining(frame);
    tr_state_free(frame);

    TcTerm values[12] = {0};
    uint32_t count = width;
    uint64_t fuel = limit;
    TcScopedVerdict got = tc_scoped_request(terms, TC_SCOPED_SOLVE, left, right, width,
                                           values, &count, &fuel);
    if (got != kind || remaining != fuel) {
        fprintf(stderr, "field equation %u %u at %llu: got %d/%llu, expected %d/%llu\n",
                left, right, (unsigned long long)limit, got, (unsigned long long)fuel,
                kind, (unsigned long long)remaining);
        abort();
    }
    ++comparisons;
    refused += got == TC_SCOPED_REFUSED;
    admitted += got == TC_SCOPED_ADMITTED;
    exhausted += got == TC_SCOPED_EXHAUSTED;
}

int main(void) {
    TcTerms *terms = tc_terms_new();
    assert(terms);
    tr_ctx *ctx = tr_ctx_on_fields(terms);
    assert(ctx);
    TcTerm f = tc_symbol(terms, "f", 1), g = tc_symbol(terms, "g", 1);
    TcTerm x = tc_unknown(terms, 0), y = tc_unknown(terms, 1);
    TcTerm u = tc_expression(terms, (TcTerm[]){f,x}, 2);
    TcTerm nested = tc_expression(terms, (TcTerm[]){g,g,f}, 3);
    TcTerm z = tc_integer(terms, 0);
    TcTerm ix = tc_binding_form(terms, TC_BINDER_INDEX, &z, 1);
    TcTerm identity = tc_binding_form(terms, TC_BINDER_LAMBDA, &ix, 1);
    TcTerm redex = tc_binding_form(terms, TC_BINDER_APPLY, (TcTerm[]){identity,f}, 2);
    TcTerm lhs[] = {x, y, f, u, nested, z}, rhs[] = {f, g, nested, z};
    assert(f && g && x && y && u && nested && z && identity && redex);
    /* In particular include two uses of x that are assigned incompatible
     * values before reaching a disagreement at the first field. */
    for (unsigned i = 0; i < 36; ++i) {
        for (unsigned j = 0; j < 16; ++j) {
            TcTerm a = tc_expression(terms, (TcTerm[]){f,lhs[i/6],lhs[i%6]}, 3);
            TcTerm fields[] = {g,rhs[j/4],rhs[j%4]};
            TcTerm b = tc_expression(terms, fields, 3);
            fields[0] = f;
            TcTerm same = tc_expression(terms, fields, 3);
            TcTerm shorter = tc_expression(terms, fields, 2);
            for (uint64_t fuel = 1; fuel <= 6; ++fuel) {
                compare(terms, ctx, a, b, 2, fuel);
                compare(terms, ctx, a, same, 2, fuel);
                compare(terms, ctx, a, shorter, 2, fuel);
            }
        }
    }
    for (uint32_t n = 1; n <= 12; ++n) {
        TcTerm a[13] = {f}, b[13] = {g};
        for (uint32_t j = 1; j <= n; ++j) {
            a[j] = tc_unknown(terms, j-1);
            b[j] = nested;
        }
        TcTerm l = tc_expression(terms, a, n+1), r = tc_expression(terms, b, n+1);
        for (uint64_t fuel = 1; fuel <= n+4; ++fuel) compare(terms, ctx, l, r, n, fuel);
    }
    /* A head can actually reduce, or be a variable. Both may meet f. */
    TcTerm unit = tc_expression(terms, &f, 1);
    TcTerm by_step = tc_expression(terms, &redex, 1);
    TcTerm by_var = tc_expression(terms, &x, 1);
    for (uint64_t fuel = 1; fuel <= 24; ++fuel) {
        compare(terms, ctx, by_step, unit, 0, fuel);
        compare(terms, ctx, by_var, unit, 1, fuel);
    }
    assert(refused && admitted && exhausted);
    tr_ctx_free(ctx);
    tc_terms_free(terms);
    printf("PASS: %zu field equations with matching verdict and remaining fuel\n", comparisons);
    return 0;
}
