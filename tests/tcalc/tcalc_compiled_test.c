#include "tcalc_compiled.h"
#include "tcalc_pool.h"

#include <assert.h>
#include <string.h>

static TcTerm symbol(TcTerms *terms, const char *name) {
    return tc_symbol(terms, name, strlen(name));
}

static TcTerm unary(TcTerms *terms, const char *name, TcTerm arg) {
    TcTerm items[] = {symbol(terms, name), arg};
    return tc_expression(terms, items, 2);
}

static void guarded_bag(void) {
    enum { WORK, ENV, PINS, OUT, SPACES };
    TcCompiled *s = tc_compiled_new(SPACES, WORK, ENV);
    assert(s);
    TcTerms *t = tc_compiled_terms(s);
    TcTerm var = tc_local(t, 0), trial = tc_local(t, 1);
    TcTerm pin = tc_compiled_placement(s, PINS, unary(t, "pin", var));
    TcTerm takes[] = {tc_compiled_placement(s, WORK, unary(t, "check", var)), pin, pin};
    TcTerm reads[] = {tc_compiled_placement(s, ENV, unary(t, "declared", var))};
    TcTerm makes[] = {tc_compiled_placement(s, ENV, unary(t, "learned", var)),
                     tc_compiled_placement(s, OUT, unary(t, "verdict", var))};
    TcTerm blocked[] = {symbol(t, "block"), var, trial};
    TcTerm pair = symbol(t, "pair");
    TcTerm value[] = {pair, symbol(t, "trial"), symbol(t, "fixed")};
    TcTerm probe[] = {pair, trial, var};
    TcCheck checks[] = {
        {.kind = TC_CHECK_DIFFERENT, .left = tc_expression(t, value, 3),
         .right = tc_expression(t, probe, 3)},
        {.kind = TC_CHECK_ABSENT, .left = tc_compiled_placement(s, ENV, tc_expression(t, blocked, 3))},
    };
    TcRule rule = {.name = "check", .take = takes, .takes = 3, .read = reads, .reads = 1,
                   .make = makes, .makes = 2, .check = checks, .checks = 2, .locals = 2,
                   .quantified_guards = true};
    assert(tc_compiled_rule(s, &rule, TC_ASK_BEFORE_TELLS, 0));
    assert(tc_compiled_seal(s));

    TcTerm a = symbol(t, "a");
    TcTerm declared = unary(t, "declared", a);
    assert(tc_compiled_put(s, ENV, declared));
    assert(tc_compiled_begin(s));
    assert(tc_compiled_put(s, WORK, unary(t, "check", a)));
    assert(tc_compiled_put(s, PINS, unary(t, "pin", a)));
    assert(tc_compiled_step(s) == TC_DECIDED_DECLINED);
    assert(tc_compiled_put(s, PINS, unary(t, "pin", a)));
    assert(tc_compiled_step(s) == TC_DECIDED_ADMITTED);
    assert(tc_compiled_count(s, PINS) == 0);
    assert(tc_compiled_at(s, OUT, 0) == unary(t, "verdict", a));
    assert(tc_compiled_count(s, ENV) == 2);
    tc_compiled_end(s, false);
    assert(tc_compiled_count(s, OUT) == 0);
    assert(tc_compiled_count(s, ENV) == 1 && tc_compiled_at(s, ENV, 0) == declared);

    TcTerm constraint[] = {symbol(t, "block"), a, tc_integer(t, 12)};
    assert(tc_compiled_put(s, ENV, tc_expression(t, constraint, 3)));
    assert(tc_compiled_begin(s));
    assert(tc_compiled_put(s, WORK, unary(t, "check", a)));
    assert(tc_compiled_put(s, PINS, unary(t, "pin", a)));
    assert(tc_compiled_put(s, PINS, unary(t, "pin", a)));
    assert(tc_compiled_step(s) == TC_DECIDED_DECLINED);
    assert(tc_compiled_count(s, PINS) == 2);
    tc_compiled_end(s, false);
    tc_compiled_free(s);
}

static void dispatch_priority(void) {
    TcCompiled *s = tc_compiled_new(2, 0, 1);
    assert(s);
    TcTerms *t = tc_compiled_terms(s);
    TcTerm x = tc_local(t, 0);
    TcTerm take[] = {tc_compiled_placement(s, 0, unary(t, "go", x))};
    TcTerm make[] = {tc_compiled_placement(s, 0, unary(t, "generic", x)),
                     tc_compiled_placement(s, 1, unary(t, "written", x))};
    TcRule rule = {.name = "wild", .take = take, .takes = 1, .make = make, .makes = 2, .locals = 1};
    assert(tc_compiled_rule(s, &rule, TC_ASK_AFTER_TELLS, 0));
    take[0] = tc_compiled_placement(s, 0, unary(t, "go", unary(t, "key", x)));
    make[0] = tc_compiled_placement(s, 0, unary(t, "specific", x));
    rule.name = "keyed";
    assert(tc_compiled_rule(s, &rule, TC_ASK_AFTER_TELLS, 0));
    assert(tc_compiled_seal(s));

    TcTerm a = symbol(t, "a");
    assert(tc_compiled_begin(s));
    assert(tc_compiled_put(s, 0, unary(t, "go", unary(t, "key", a))));
    assert(tc_compiled_step(s) == TC_DECIDED_ADMITTED);
    assert(strcmp(tc_compiled_last_rule(s), "keyed") == 0);
    assert(tc_compiled_at(s, 0, 0) == unary(t, "specific", a));
    assert(tc_compiled_at(s, 1, 0) == unary(t, "written", a));
    tc_compiled_end(s, false);
    assert(tc_compiled_count(s, 1) == 0);
    tc_compiled_free(s);
}

static TcTerm index_term(TcTerms *t, uint32_t index) {
    TcTerm value = tc_integer(t, index);
    return tc_binder_term(t, TC_BINDER_INDEX, &value, 1);
}

static void inspect_binder_syntax(void) {
    TcCompiled *s = tc_compiled_new(2, 0, 1);
    assert(s);
    TcTerms *t = tc_compiled_terms(s);
    TcTerm x = tc_local(t, 0);
    TcTerm lambda = tc_binder_term(t, TC_BINDER_LAMBDA, &x, 1);
    TcTerm take[] = {tc_compiled_placement(s, 0, unary(t, "tag", lambda))};
    TcTerm make[] = {tc_compiled_placement(s, 1, unary(t, "seen", x))};
    TcRule rule = {.name = "inspect", .take = take, .takes = 1, .make = make, .makes = 1, .locals = 1};
    assert(tc_compiled_rule(s, &rule, TC_ASK_AFTER_TELLS, 0));
    assert(tc_compiled_seal(s));

    TcTerm zero = index_term(t, 0);
    assert(tc_compiled_begin(s));
    assert(tc_compiled_put(s, 0, unary(t, "tag", zero)));
    assert(tc_compiled_step(s) == TC_DECIDED_DECLINED);
    tc_compiled_end(s, false);

    lambda = tc_binder_term(t, TC_BINDER_LAMBDA, &zero, 1);
    assert(tc_compiled_begin(s));
    assert(tc_compiled_put(s, 0, unary(t, "tag", lambda)));
    assert(tc_compiled_step(s) == TC_DECIDED_ADMITTED);
    assert(tc_compiled_at(s, 1, 0) == unary(t, "seen", zero));
    tc_compiled_end(s, true);
    tc_compiled_free(s);
}

static void binders(void) {
    TcTerms *t = tc_terms_new();
    assert(t);
    TcBinder *b = tc_binder_new(t);
    assert(b);
    TcTerm zero = index_term(t, 0), one = index_term(t, 1);
    TcTerm closed = tc_binder_term(t, TC_BINDER_LAMBDA, &zero, 1);
    TcTerm open = tc_binder_term(t, TC_BINDER_LAMBDA, &one, 1);
    assert(tc_binder_substitute(b, closed, zero) == closed);
    assert(tc_binder_substitute(b, open, zero) == open);

    TcTerm constant = symbol(t, "constant");
    TcTerm apply_args[] = {constant, zero};
    TcTerm application = tc_binder_term(t, TC_BINDER_BUILD_APPLY, apply_args, 2);
    assert(tc_binder_make(b, application, 0, 0) ==
           tc_binder_term(t, TC_BINDER_APPLY, apply_args, 2));

    TcTerm deep = index_term(t, 2999), expected = constant;
    for (int i = 0; i < 2999; ++i) {
        deep = tc_binder_term(t, TC_BINDER_LAMBDA, &deep, 1);
        expected = tc_binder_term(t, TC_BINDER_LAMBDA, &expected, 1);
    }
    assert(tc_binder_substitute(b, deep, constant) == expected);
    tc_binder_free(b);
    tc_terms_free(t);
}

static void recycled_binder_info(void) {
    TcTerms *t = tc_terms_new();
    assert(t);
    TcBinder *b = tc_binder_new(t);
    assert(b);
    TcTerm a = symbol(t, "a");
    assert(symbol(t, "b"));
    TcTerm old = symbol(t, "closed");
    assert(tc_binder_substitute(b, old, a) == old);
    assert(tc_terms_collect(t, 1, NULL, 0));
    tc_binder_forget_recycled(b);
    TcTerm zero = index_term(t, 0);
    assert(zero == old);
    TcTerm value = symbol(t, "new");
    assert(tc_binder_substitute(b, zero, value) == value);
    tc_binder_free(b);
    tc_terms_free(t);
}

int main(void) {
    guarded_bag();
    dispatch_priority();
    inspect_binder_syntax();
    binders();
    recycled_binder_info();
    puts("PASS: compiled Transform firing, rollback, priority, and binder substitution");
    return 0;
}
