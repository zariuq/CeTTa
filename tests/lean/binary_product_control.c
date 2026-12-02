#define _POSIX_C_SOURCE 200809L
#include "tcalc_compiled.h"

#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum Variant { AUTHORED, RENAMED, MISSING, WRONG, SHADOW, RETURN_SHADOW, EFFECT };
static enum Variant variant;
static unsigned left_width = 67, right_width = 67;
static bool sparse, zero_tail;

static TcTerm fixture_symbol(TcTerms *t, const char *name, size_t length) {
    static const char *const roles[] = {"bn_z", "bn_0", "bn_1", "ret", "bn_mul", "bn_mk0", "bn_succ",
        "bn_add", "bn_addc", "k_bn_0", "k_bn_1", "k_bn_mk0", "k_bn_mul1", "k_bn_add_r"};
    if (variant == RENAMED) {
        for (size_t i = 0; i < sizeof roles / sizeof roles[0]; ++i) {
            if (strlen(roles[i]) == length && !memcmp(name, roles[i], length)) {
                char changed[32];
                int n = snprintf(changed, sizeof changed, "digit_operation_%zu", i);
                return tc_symbol(t, changed, (size_t)n);
            }
        }
    }
    return tc_symbol(t, name, length);
}

static TcTerm symbol(TcTerms *t, const char *name) { return fixture_symbol(t, name, strlen(name)); }

static bool fixture_rule(TcCompiled *s, const TcRule *rule, TcAsk ask, uint32_t fresh) {
    TcRule copy = *rule;
    if (variant == RENAMED) copy.name = "renamed";
    if (!strcmp(rule->name, "bn_add_11")) {
        if (variant == MISSING) return true;
        if (variant == WRONG) {
            TcTerms *t = tc_compiled_terms(s);
            TcTerm args[] = {symbol(t, "ret"), tc_local(t, 2), symbol(t, "bn_z")};
            TcTerm output = tc_compiled_placement(s, 0, tc_expression(t, args, 3));
            copy.make = &output;
            return tc_compiled_rule(s, &copy, ask, fresh);
        }
        if (variant == EFFECT) {
            TcTerm effect = tc_compiled_placement(s, 1, symbol(tc_compiled_terms(s), "observed"));
            TcTerm outputs[] = {rule->make[0], effect};
            copy.makes = 2;
            copy.make = outputs;
            return tc_compiled_rule(s, &copy, ask, fresh);
        }
    }
    return tc_compiled_rule(s, &copy, ask, fresh);
}

/* Use the shipped rule definitions for the controls. Interpose only on fixture
 * registration so renamed symbols and changed effects reach the same compiler. */
#define tc_symbol fixture_symbol
#define tc_compiled_rule fixture_rule
#include "lean_kernel_program.c"
#undef tc_compiled_rule
#undef tc_symbol

static void add_shadow(TcCompiled *s) {
    TcTerms *t = tc_compiled_terms(s);
    TcTerm args[] = {symbol(t, "bn_mul"), tc_local(t, 0), tc_local(t, 1), tc_local(t, 2)};
    TcTerm result[] = {symbol(t, "ret"), tc_local(t, 2), symbol(t, "bn_z")};
    TcTerm in = tc_compiled_placement(s, 0, tc_expression(t, args, 4));
    TcTerm out = tc_compiled_placement(s, 0, tc_expression(t, result, 3));
    TcRule rule = {.name = "other_product", .locals = 3, .takes = 1, .take = &in, .makes = 1, .make = &out};
    assert(tc_compiled_rule(s, &rule, TC_ASK_AFTER_TELLS, 0));
}

static void intercept_return(TcCompiled *s) {
    TcTerms *t = tc_compiled_terms(s);
    TcTerm frame[] = {symbol(t, "k_bn_mul1"), tc_local(t, 0), tc_local(t, 1)};
    TcTerm returning[] = {symbol(t, "ret"), tc_expression(t, frame, 3), tc_local(t, 2)};
    TcTerm in = tc_compiled_placement(s, 0, tc_expression(t, returning, 3));
    TcTerm out = tc_compiled_placement(s, 1, symbol(t, "intercepted"));
    TcRule rule = {.name = "publish_return", .locals = 3, .takes = 1, .take = &in, .makes = 1, .make = &out};
    assert(tc_compiled_rule(s, &rule, TC_ASK_AFTER_TELLS, 0));
}

typedef struct {
    char *store;
    size_t steps;
    uint64_t products, covered;
} Outcome;

static TcTerm operand(TcTerms *t, bool left, bool malformed) {
    TcTerm zero = symbol(t, "bn_z"), even = symbol(t, "bn_0"), odd = symbol(t, "bn_1");
    TcTerm n = malformed ? tc_expression(t, (TcTerm[]){even, zero}, 2) : zero;
    unsigned width = left ? left_width : right_width;
    for (unsigned i = width; i-- > 0;) {
        bool set = !sparse || i == width - 1;
        if (sparse && left) set |= i == width - 2 || (!zero_tail && (i == 0 || i % 197 == 9));
        if (sparse && !left) set |= i % 3 != 1;
        n = tc_expression(t, (TcTerm[]){set ? odd : even, n}, 2);
    }
    return n;
}

static Outcome run(TcCompiled *s, bool summarize, size_t budget, bool malformed) {
    assert(tc_compiled_begin(s));
    TcTerms *t = tc_compiled_terms(s);
    TcTerm args[] = {symbol(t, "bn_mul"), operand(t, true, malformed), operand(t, false, false),
                     symbol(t, "done")};
    assert(tc_compiled_put(s, 0, tc_expression(t, args, 4)));
    uint64_t previous, charged;
    tc_compiled_product_stats(s, &previous, &charged);
    Outcome out = {0};
    assert(summarize ? tc_compiled_run_result(s, budget, &out.steps) : tc_compiled_run(s, budget, &out.steps));
    tc_compiled_product_stats(s, &out.products, &out.covered);
    out.products -= previous;
    out.covered -= charged;
    size_t size = 0;
    FILE *snapshot = open_memstream(&out.store, &size);
    assert(snapshot);
    for (uint32_t space = 0; space < 6; ++space) {
        fprintf(snapshot, "%u\n", space);
        for (size_t i = 0; i < tc_compiled_count(s, space); ++i) {
            tc_print(t, tc_compiled_at(s, space, i), snapshot);
            fputc('\n', snapshot);
        }
    }
    assert(fclose(snapshot) == 0);
    tc_compiled_end(s, false);
    assert(tc_compiled_count(s, 0) == 0 && tc_compiled_count(s, 1) == 0);
    return out;
}

static size_t compare(TcCompiled *s, size_t budget, bool malformed, bool admitted) {
    Outcome source = run(s, false, budget, malformed);
    Outcome compiled = run(s, true, budget, malformed);
    assert(source.steps == compiled.steps && !strcmp(source.store, compiled.store));
    assert(compiled.products == (admitted ? 1u : 0u));
    if (admitted) assert(compiled.covered == source.steps);
    if (budget == SIZE_MAX && variant == RETURN_SHADOW) assert(strstr(source.store, "intercepted"));
    if (budget == SIZE_MAX && variant == EFFECT) assert(strstr(source.store, "observed"));
    free(source.store);
    free(compiled.store);
    return source.steps;
}

int main(void) {
    for (variant = AUTHORED; variant <= EFFECT; ++variant) {
        TcCompiled *s = tc_compiled_new(6, 0, 1);
        assert(s);
        if (variant == SHADOW) add_shadow(s);
        if (variant == RETURN_SHADOW) intercept_return(s);
        assert(cetta_lean_rules(s) && tc_compiled_seal(s) && tc_compiled_prepare(s));
        bool admitted = variant == AUTHORED || variant == RENAMED;
        size_t cost = compare(s, SIZE_MAX, false, admitted);
        assert(cost > 0);
        compare(s, cost - 1, false, false);
        compare(s, cost, false, admitted);
        if (admitted) {
            compare(s, SIZE_MAX, true, false);
            static const unsigned widths[][2] = {{257,65}, {322,193}, {769,511}, {193,512}, {449,128}};
            sparse = true;
            for (size_t i = 0; i < sizeof widths / sizeof widths[0]; ++i) {
                left_width = widths[i][0];
                right_width = widths[i][1];
                zero_tail = i % 2 != 0;
                size_t sparse_cost = compare(s, SIZE_MAX, false, true);
                compare(s, sparse_cost - 1, false, false);
            }
            sparse = false;
            left_width = right_width = 67;
            tc_compiled_capture_firings(s);
            compare(s, SIZE_MAX, false, false);
        }
        tc_compiled_free(s);
    }
    puts("PASS: binary product plans preserve the store and exact budget at the cut");
}
