#include "tcalc_binder.h"
#include "tcalc_compiled.h"
#include "tcalc_cursor.h"
#include "tcalc_pool.h"
#include "tcalc_records.h"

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

static void dispatch_priority(bool prepared) {
    TcCompiled *s = tc_compiled_new(2, 0, 1);
    assert(s);
    TcTerms *t = tc_compiled_terms(s);
    TcTerm x = tc_local(t, 0);
    TcTerm take[] = {tc_compiled_placement(s, 0, unary(t, "go", x))};
    TcTerm make[] = {tc_compiled_placement(s, 0, unary(t, "generic", x)),
                     tc_compiled_placement(s, 1, unary(t, "written", x))};
    TcRule rule = {.name = "wild", .take = take, .takes = 1, .make = make, .makes = 2, .locals = 1};
    assert(tc_compiled_rule(s, &rule, TC_ASK_AFTER_TELLS, 0));
    TcTerm long_key[] = {symbol(t, "key"), symbol(t, "sentinel"), x};
    take[0] = tc_compiled_placement(s, 0, unary(t, "go", tc_expression(t, long_key, 3)));
    rule.name = "long_key";
    assert(tc_compiled_rule(s, &rule, TC_ASK_AFTER_TELLS, 0));
    take[0] = tc_compiled_placement(s, 0, unary(t, "go", unary(t, "key", x)));
    make[0] = tc_compiled_placement(s, 0, unary(t, "specific", x));
    rule.name = "keyed";
    TcCheck absent = {.kind = TC_CHECK_ABSENT,
                      .left = tc_compiled_placement(s, 1, unary(t, "blocked", x))};
    rule.check = &absent;
    rule.checks = 1;
    assert(tc_compiled_rule(s, &rule, TC_ASK_AFTER_TELLS, 0));

    rule = (TcRule){.name = "produce", .take = take, .takes = 1,
                    .make = make, .makes = 1, .locals = 1};
    take[0] = tc_compiled_placement(s, 0, unary(t, "produce", x));
    make[0] = tc_compiled_placement(s, 0, unary(t, "go", unary(t, "key", x)));
    assert(tc_compiled_rule(s, &rule, TC_ASK_AFTER_TELLS, 0));
    rule.name = "produce_again";
    take[0] = tc_compiled_placement(s, 0, unary(t, "produce_again", x));
    assert(tc_compiled_rule(s, &rule, TC_ASK_AFTER_TELLS, 0));
    rule.name = "relay";
    take[0] = tc_compiled_placement(s, 0, unary(t, "relay", x));
    make[0] = tc_compiled_placement(s, 0, unary(t, "go", x));
    assert(tc_compiled_rule(s, &rule, TC_ASK_AFTER_TELLS, 0));
    rule.name = "catch_all";
    take[0] = tc_compiled_placement(s, 0, x);
    make[0] = tc_compiled_placement(s, 1, unary(t, "finished", x));
    assert(tc_compiled_rule(s, &rule, TC_ASK_AFTER_TELLS, 0));
    assert(tc_compiled_seal(s));
    assert(tc_compiled_residual_nodes(s) == 0);
    if (prepared) {
        assert(tc_compiled_prepare(s));
        /* Both producers share the keyed, ordinary and wildcard suffixes. */
        assert(tc_compiled_residual_nodes(s) == 3);
        assert(tc_compiled_prepare(s) && tc_compiled_residual_nodes(s) == 3);
    }

    TcTerm a = symbol(t, "a");
    TcTerm key = unary(t, "key", a);
    TcTerm go = unary(t, "go", key);
    assert(tc_compiled_begin(s));
    assert(tc_compiled_put(s, 0, go));
    assert(tc_compiled_step(s) == TC_DECIDED_ADMITTED);
    assert(strcmp(tc_compiled_last_rule(s), "keyed") == 0);
    assert(tc_compiled_at(s, 0, 0) == unary(t, "specific", a));
    assert(tc_compiled_at(s, 1, 0) == unary(t, "written", a));
    assert(tc_compiled_step(s) == TC_DECIDED_ADMITTED);
    assert(strcmp(tc_compiled_last_rule(s), "catch_all") == 0);
    assert(tc_compiled_count(s, 0) == 0);
    assert(tc_compiled_at(s, 1, 1) == unary(t, "finished", unary(t, "specific", a)));
    tc_compiled_end(s, false);
    assert(tc_compiled_count(s, 1) == 0);

    assert(tc_compiled_begin(s));
    assert(tc_compiled_put(s, 0, unary(t, "produce", a)));
    size_t interrupted;
    assert(tc_compiled_run(s, 1, &interrupted) && interrupted == 1);
    assert(!tc_compiled_prepare(s));
    tc_compiled_end(s, false);
    assert(tc_compiled_count(s, 0) == 0);

    TcTerm bare_key = symbol(t, "key");
    const struct { TcTerm work, argument; bool blocked, keyed; } inputs[] = {
        {unary(t, "produce", a), key, false, true},
        {unary(t, "produce_again", a), key, false, true},
        {unary(t, "relay", key), key, false, true},
        {unary(t, "produce", a), key, true, false},
        {unary(t, "relay", bare_key), bare_key, false, false},
    };
    for (size_t i = 0; i < sizeof inputs / sizeof *inputs; ++i) {
        assert(tc_compiled_begin(s));
        assert(tc_compiled_put(s, 0, inputs[i].work));
        size_t committed;
        assert(tc_compiled_run(s, 1, &committed) && committed == 1);
        assert(tc_compiled_at(s, 0, 0) == unary(t, "go", inputs[i].argument));
        bool blocked = inputs[i].blocked;
        if (blocked) assert(tc_compiled_put(s, 1, unary(t, "blocked", a)));
        assert(tc_compiled_step(s) == TC_DECIDED_ADMITTED);
        bool keyed = inputs[i].keyed;
        assert(strcmp(tc_compiled_last_rule(s), keyed ? "keyed" : "wild") == 0);
        TcTerm payload = keyed ? a : inputs[i].argument;
        TcTerm next = unary(t, keyed ? "specific" : "generic", payload);
        assert(tc_compiled_at(s, 0, 0) == next);
        assert(tc_compiled_at(s, 1, blocked) == unary(t, "written", payload));
        tc_compiled_end(s, false);
        assert(tc_compiled_count(s, 1) == 0);
    }
    tc_compiled_free(s);
}

static TcTerm index_term(TcTerms *t, uint32_t index) {
    TcTerm value = tc_integer(t, index);
    return tc_binder_term(t, TC_BINDER_INDEX, &value, 1);
}

static void failed_product_keeps_work(bool prepared) {
    TcCompiled *s = tc_compiled_new(2, 0, 1);
    assert(s);
    TcTerms *t = tc_compiled_terms(s);
    TcTerm x = tc_local(t, 0);
    TcTerm review = unary(t, "review", unary(t, "line", x));
    TcTerm take[] = {tc_compiled_placement(s, 0, unary(t, "start", x))};
    TcTerm make[] = {tc_compiled_placement(s, 0, review), 0};
    TcRule rule = {.name = "start", .take = take, .takes = 1, .make = make, .makes = 1, .locals = 1};
    assert(tc_compiled_rule(s, &rule, TC_ASK_AFTER_TELLS, 0));

    TcTerm long_line[] = {symbol(t, "line"), symbol(t, "confirmed"), x};
    take[0] = tc_compiled_placement(s, 0, unary(t, "review", tc_expression(t, long_line, 3)));
    rule.name = "confirmed";
    rule.makes = 0;
    assert(tc_compiled_rule(s, &rule, TC_ASK_AFTER_TELLS, 0));

    TcTerm slot = tc_integer(t, 0);
    TcTerm unallocated = tc_binder_term(t, TC_BINDER_BUILD_FRESH, &slot, 1);
    take[0] = tc_compiled_placement(s, 0, review);
    make[0] = tc_compiled_placement(s, 0, unary(t, "next", x));
    make[1] = tc_compiled_placement(s, 1, unary(t, "receipt", unallocated));
    rule.name = "missing_fresh";
    rule.makes = 2;
    assert(tc_compiled_rule(s, &rule, TC_ASK_AFTER_TELLS, 0));
    assert(tc_compiled_seal(s));
    if (prepared) assert(tc_compiled_prepare(s) && tc_compiled_residual_nodes(s) == 1);

    TcTerm item = symbol(t, "book");
    TcTerm original = unary(t, "review", unary(t, "line", item));
    assert(tc_compiled_begin(s));
    assert(tc_compiled_put(s, 0, unary(t, "start", item)));
    assert(tc_compiled_step(s) == TC_DECIDED_ADMITTED);
    assert(tc_compiled_step(s) == TC_DECIDED_NO_MEMORY);
    assert(tc_compiled_at(s, 0, 0) == original && tc_compiled_count(s, 1) == 0);
    assert(strcmp(tc_compiled_last_rule(s), "start") == 0);
    assert(tc_compiled_step(s) == TC_DECIDED_NO_MEMORY);
    assert(tc_compiled_at(s, 0, 0) == original && tc_compiled_count(s, 1) == 0);
    tc_compiled_end(s, false);
    tc_compiled_free(s);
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

static TcTerm nested_binder(TcTerms *t, TcTerm term, unsigned count) {
    for (unsigned i = 0; i < count; ++i)
        term = tc_binder_term(t, TC_BINDER_LAMBDA, &term, 1);
    return term;
}

static void lifted_interval(void) {
    TcTerms *t = tc_terms_new();
    assert(t);
    TcBinder *b = tc_binder_new(t);
    assert(b);
    TcTerm label = symbol(t, "record");
    TcTerm x = tc_expression(t, (TcTerm[]){label, index_term(t, 0), index_term(t, 3),
                                         index_term(t, 35)}, 4);
    for (unsigned epoch = 0; epoch < 3; ++epoch) {
        /* Warm both plan and edit tables after each collection. */
        for (unsigned n = 100; n < 400; ++n) assert(tc_binder_shift(b, x, n));
        TcTerm lifted = tc_binder_shift(b, x, 7);
        TcTerm more = tc_binder_shift(b, x, 11);
        TcTerm a = symbol(t, "left"), other = symbol(t, "right");
        TcTerm args[8];
        for (unsigned j = 0; j < 8; ++j) args[j] = a;
        for (unsigned d = 0; d <= 7; ++d) {
            TcTerm source = nested_binder(t, lifted, d);
            TcTerm expected = nested_binder(t, tc_binder_shift(b, x, d), d);
            assert(tc_binder_instantiate(b, source, args, 7-d) == expected);
            assert(tc_binder_shift(b, source, 4) == nested_binder(t, more, d));
            /* Consuming the next position reads the first argument.
             * The two remaining free variables share a support bit. */
            TcTerm crossed = tc_expression(t, (TcTerm[]){label, a, index_term(t, 2+d),
                                                        index_term(t, 34+d)}, 4);
            TcTerm value = tc_binder_instantiate(b, source, args, 8-d);
            assert(value == nested_binder(t, crossed, d));
            args[0] = other;
            assert(tc_binder_instantiate(b, source, args, 8-d) != value);
            args[0] = a;
        }
        assert(tc_terms_collect(t, 1, &x, 1));
        for (unsigned i = 0; i < 160; ++i) assert(tc_integer(t, 2000+epoch*160+i));
    }
    tc_binder_free(b);
    tc_terms_free(t);
}

static void raised_labels(void) {
    TcCompiled *s = tc_compiled_new(2, 0, 1);
    assert(s);
    TcTerms *t = tc_compiled_terms(s);
    TcBinder *b = tc_binder_new(t);
    assert(b);
    TcTerm j = tc_integer(t, 0), x = tc_binding_form(t, TC_BINDER_INDEX, &j, 1);
    TcTerm y = tc_binder_term(t, TC_BINDER_INDEX, &j, 1);
    assert(x != y);
    for (unsigned epoch = 0; epoch < 3; ++epoch) {
        for (uint32_t i = 1; i < 80; ++i) {
            TcTerm digit = tc_integer(t, i);
            TcTerm native = tc_binding_form(t, TC_BINDER_INDEX, &digit, 1);
            TcTerm image = tc_binder_term(t, TC_BINDER_INDEX, &digit, 1);
            assert(native != image);
            assert(tc_binder_shift(b, x, i) == native);
            assert(tc_binder_shift(b, y, i) == image);
            assert(tc_binder_shift(b, x, i) == native);
        }
        assert(tc_terms_collect(t, 1, (TcTerm[]){x, y}, 2));
        for (unsigned i = 0; i < 90; ++i) assert(tc_integer(t, 1000 + epoch*90 + i));
    }
    tc_binder_free(b);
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
    assert(tc_binder_shift(b, closed, UINT32_MAX) == closed);
    /* A nested expression is not an index. Neither the label nor a
     * cached parent of the expression can supply a scalar payload. */
    TcTerm invalid[] = {closed, tc_integer(t, -1), tc_integer(t, INT64_C(1) << 32)};
    for (unsigned j = 0; j < sizeof invalid / sizeof *invalid; ++j) {
        TcTerm malformed = tc_binding_form(t, TC_BINDER_INDEX, &invalid[j], 1);
        assert(!tc_binder_shift(b, malformed, 1));
        assert(!tc_binder_instantiate(b, malformed, &one, 1));
        assert(tc_locally_closed(t, malformed) == TC_DECIDED_DECLINED);
        assert(tc_locally_closed(t, unary(t, "uses", malformed)) == TC_DECIDED_DECLINED);
    }
    assert(!tc_binder_shift(b, open, UINT32_MAX));
    TcTerm shifted = index_term(t, 1 + zero);
    TcTerm raised = tc_binder_term(t, TC_BINDER_LAMBDA, &shifted, 1);
    assert(raised != open && tc_binder_shift(b, open, zero) == raised);
    assert(tc_binder_substitute(b, open, zero) == open);
    assert(tc_binder_shift(b, open, zero) == raised);

    /* Compare a simultaneous opening with successive removal of the
     * outermost remaining binder. Use the same variable at two depths.
     * The last reference belongs to the surrounding context. */
    TcTerm supplied[] = {one, zero, closed, open, one, open, zero};
    for (uint32_t n = 0; n <= 7; ++n) {
        for (uint32_t i = 0; i <= n+2; ++i) {
            TcTerm ref = index_term(t, i);
            TcTerm under = tc_binder_term(t, TC_BINDER_LAMBDA, &ref, 1);
            TcTerm pair = tc_expression(t, (TcTerm[]){symbol(t, "pair"), ref, under}, 3);
            TcTerm expected = pair;
            for (uint32_t j = n; j; --j)
                expected = tc_binder_substitute_at(b, expected, j-1, supplied[n-j]);
            TcBinderInstance view = {pair,supplied,n};
            assert(expected && tc_binder_readback(b, view, expected) == expected);
            assert(tc_binder_readback(b, view, closed) == expected);
            assert(tc_binder_instantiate(b, pair, supplied, n) == expected);
            assert(tc_binder_images_agree(b, (TcBinderInstance){pair,supplied,n},
                                            (TcBinderInstance){expected,NULL,0}));
        }
    }
    assert(!tc_binder_instantiate(b, closed, (TcTerm[]){zero, 0}, 2));
    /* Without its argument an instance does not exist, whether or not the variable occurs. */
    assert(!tc_binder_substitute(b, zero, 0));
    assert(!tc_binder_substitute(b, closed, 0));
    assert(!tc_binder_substitute_at(b, one, 1, 0));
    assert(tc_binder_instantiate(b, one, (TcTerm[]){one, zero}, 2) == one);
    assert(tc_binder_instantiate(b, one, (TcTerm[]){closed, zero}, 2) == closed);
    assert(tc_binder_instantiate(b, one, (TcTerm[]){closed, open, zero}, 3) == open);

    /* Read the same slot at the top and under an abstraction. The
     * replacement there must be lifted, even when it is itself open. */
    TcTerm pair = tc_expression(t, (TcTerm[]){symbol(t, "pair"), zero, open}, 3);
    TcTerm under_one = index_term(t, 2);
    TcTerm nested_one = tc_binder_term(t, TC_BINDER_LAMBDA, &under_one, 1);
    TcTerm picture = tc_expression(t, (TcTerm[]){symbol(t, "pair"), one, nested_one}, 3);
    TcBinderInstance simple = {pair, &one, 1};
    assert(tc_binder_images_agree(b, simple, (TcBinderInstance){picture,NULL,0}));
    assert(!tc_binder_images_agree(b, simple, (TcBinderInstance){pair,NULL,0}));
    assert(tc_binder_images_agree(b, simple, (TcBinderInstance){pair, (TcTerm[]){open,one}, 2}));
    assert(!tc_binder_images_agree(b, simple, (TcBinderInstance){pair, (TcTerm[]){one,open}, 2}));
    assert(!tc_binder_images_agree(b, simple, (TcBinderInstance){pair, (TcTerm[]){one,0}, 2}));
    assert(tc_binder_images_agree(b, (TcBinderInstance){under_one,&zero,1},
                                   (TcBinderInstance){one,NULL,0}));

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
    assert(!tc_binder_images_agree(b, (TcBinderInstance){deep,&constant,1},
                                     (TcBinderInstance){expected,NULL,0}));
    assert(tc_binder_readback(b, (TcBinderInstance){deep,(TcTerm[]){constant,constant},2},
                              expected) == expected);
    assert(tc_binder_substitute(b, deep, constant) == expected);
    /* A pending application at the bottom exercises metadata, substitution
     * and normalization. Native call-stack depth must not bound any of them. */
    TcTerm identity = tc_binder_term(t, TC_BINDER_LAMBDA, &zero, 1);
    TcTerm suspended[] = {identity, zero};
    TcTerm nested = tc_binder_term(t, TC_BINDER_APPLY, suspended, 2);
    expected = constant;
    for (uint32_t level = 0; level < 65536; ++level) {
        nested = unary(t, "wrap", nested);
        expected = unary(t, "wrap", expected);
    }
    TcTerm function = tc_binder_term(t, TC_BINDER_LAMBDA, &nested, 1);
    assert(tc_binder_apply(b, function, &constant, 1) == expected);
    tc_binder_free(b);
    tc_terms_free(t);
}

static void child_cursor(void) {
    TcTerms *t = tc_terms_new();
    assert(t);
    TcTerm a = symbol(t, "a"), b = symbol(t, "b");
    TcTerm root = tc_expression(t, (TcTerm[]){b, a}, 2);
    TcChildren c = tc_children(t, root);
    assert(c.count == 2 && tc_child(c, 0) == b);
    assert(tc_first_item(t, root) == b);
    int64_t packed = tc_expression_word(UINT32_MAX, UINT32_MAX-1);
    assert(tc_expression_label(packed) == UINT32_MAX && (TcTerm)packed == UINT32_MAX-1);
    assert(tc_expression_word(UINT32_C(1) << 31, 0) == INT64_MIN);
    assert(!tc_first_item(t, tc_expression(t, NULL, 0)));
    assert(!tc_first_item(t, a) && !tc_first_item(t, UINT32_MAX));
    assert(!tc_first_item(t, tc_integer(t, INT64_MIN)) && !tc_first_item(t, 0));
    assert(!tc_child(c, 2) && !tc_child(c, UINT32_MAX));
    assert(!tc_children(t, a).count && !tc_children(t, 0).count);
    assert(!tc_children(t, UINT32_MAX).count);
    TcTerm x = root;
    for (unsigned i = 0; i < 8192; ++i) x = unary(t, "wrap", x);
    assert(x && tc_child(c, 1) == a);
    assert(tc_terms_collect(t, 1, &root, 1));
    assert(!tc_children(t, x).count && !tc_first_item(t, x));
    assert(tc_child(tc_children(t, root), 1) == a);
    assert(tc_first_item(t, root) == b && !tc_value(t, root));
    TcTerm dynamic = tc_expression(t, (TcTerm[]){root, a}, 2);
    assert(tc_first_item(t, dynamic) == root && tc_first_item(t, root) == b);
    assert(!tc_value(t, root) && !tc_value(t, dynamic));
    tc_terms_free(t);
}

/* Another consumer can collect the result while every input stays
 * live. Reuse its id for unrelated data before opening the same body. */
static void recycled_opening(void) {
    for (uint32_t count = 2; count <= 7; ++count) {
        TcTerms *terms = tc_terms_new();
        assert(terms);
        TcBinder *binder = tc_binder_new(terms);
        assert(binder);
        TcTerm args[7];
        for (uint32_t i = 0; i < count; ++i) args[i] = tc_integer(terms, 100 + i);
        TcTerm key = symbol(terms, "pair");
        TcTerm body = tc_expression(terms, (TcTerm[]){key, index_term(terms, count - 1),
                                                     index_term(terms, 0)}, 3);
        TcTerm first = tc_binder_instantiate(binder, body, args, count);
        assert(first && first == tc_expression(terms, (TcTerm[]){key, args[0], args[count-1]}, 3));
        assert(tc_binder_instantiate(binder, body, args, count) == first);
        assert(tc_terms_collect(terms, first, NULL, 0));
        assert(tc_integer(terms, 8000) == first);
        TcTerm reopened = tc_binder_instantiate(binder, body, args, count);
        assert(reopened && reopened != first);
        assert(reopened == tc_expression(terms, (TcTerm[]){key, args[0], args[count-1]}, 3));
        args[count-1] = args[0];
        assert(tc_binder_instantiate(binder, body, args, count) ==
               tc_expression(terms, (TcTerm[]){key, args[0], args[0]}, 3));
        tc_binder_free(binder);
        tc_terms_free(terms);
    }
}

/* Use one open body at many pairs of arguments, including a reference
 * that has to cross a binder. Collect all the instances while preserving
 * the body, then reuse the result id for an unrelated integer. */
static void repeated_opening(void) {
    TcTerms *terms = tc_terms_new();
    assert(terms);
    TcBinder *binder = tc_binder_new(terms);
    assert(binder);
    TcTerm pair = symbol(terms, "pair"), held = symbol(terms, "held");
    TcTerm zero = index_term(terms, 0), one = index_term(terms, 1);
    TcTerm nested = tc_binder_term(terms, TC_BINDER_LAMBDA, &one, 1);
    TcTerm body = tc_expression(terms, (TcTerm[]){pair, one, nested}, 3);
    size_t pinned = tc_terms_extent(terms);
    for (uint32_t j = 1; j <= 1024; ++j) {
        TcTerm args[] = {tc_integer(terms, j + 3000), index_term(terms, j)};
        TcTerm opened = tc_binder_instantiate(binder, body, args, 2);
        TcTerm next = index_term(terms, j + 1);
        TcTerm under = tc_binder_term(terms, TC_BINDER_LAMBDA, &next, 1);
        assert(opened == tc_expression(terms, (TcTerm[]){pair, args[0], under}, 3));
        args[0] = held;
        assert(tc_binder_instantiate(binder, body, args, 2) ==
               tc_expression(terms, (TcTerm[]){pair, held, under}, 3));
    }
    TcTerm bad[] = {held, index_term(terms, UINT32_MAX)};
    assert(!tc_binder_instantiate(binder, body, bad, 2));
    TcTerm good[] = {held, zero};
    TcTerm last = tc_binder_instantiate(binder, body, good, 2);
    assert(last && last == tc_expression(terms, (TcTerm[]){pair, held, nested}, 3));
    uint32_t arity;
    assert(tc_binder_spine(binder, pair, last, &arity) == held && arity == 1);
    assert(tc_binder_spine(binder, held, last, &arity) == last && !arity);
    assert(tc_binder_spine(binder, pair, last, &arity) == held && arity == 1);
    assert(tc_terms_collect(terms, pinned, NULL, 0));
    for (size_t j = pinned; j <= last; ++j)
        assert(tc_integer(terms, 100000 + (int64_t)j) == j);
    TcTerm again = tc_binder_instantiate(binder, body, good, 2);
    assert(again && again != last);
    assert(again == tc_expression(terms, (TcTerm[]){pair, held, nested}, 3));
    assert(tc_binder_spine(binder, pair, last, &arity) == last && !arity);
    tc_binder_free(binder);
    tc_terms_free(terms);
}

static void recycled_binder_info(void) {
    TcTerms *t = tc_terms_new();
    assert(t);
    TcBinder *b = tc_binder_new(t);
    assert(b);
    TcTerm a = symbol(t, "a");
    assert(symbol(t, "b"));
    assert(symbol(t, "c"));
    TcTerm old = symbol(t, "closed");
    assert(tc_binder_substitute(b, old, a) == old);
    assert(tc_terms_collect(t, 1, &a, 1));
    tc_binder_forget_recycled(b);
    TcTerm zero = index_term(t, 0);
    assert(zero == old);
    assert(tc_binder_substitute(b, zero, a) == a);
    /* A second consumer of the same pool can collect between calls.
     * The old result id now belongs to an unrelated term. */
    TcTerm seven = tc_binder_shift(b, zero, 7);
    assert(seven == index_term(t, 7));
    assert(tc_terms_collect(t, 1, &zero, 1));
    assert(symbol(t, "p"));
    assert(symbol(t, "q"));
    assert(symbol(t, "r") == seven);
    TcTerm moved = tc_binder_shift(b, zero, 7);
    assert(moved != seven && moved == index_term(t, 7));
    tc_binder_free(b);
    tc_terms_free(t);
}

static void term_index_survivors(void) {
    TcTerms *t = tc_terms_new();
    assert(t);
    TcTerm left = tc_integer(t, 39176), right = tc_integer(t, 70428);
    assert(left != right && t->node[left].hash == t->node[right].hash);
    assert(tc_integer(t, 39176) == left && tc_integer(t, 70428) == right);
    TcTerm f = symbol(t, "f"), g = symbol(t, "g"), h = symbol(t, "h");
    size_t pinned = tc_terms_extent(t);
    TcTerm child = tc_expression(t, (TcTerm[]){h, left, right}, 3);
    TcTerm a[] = {f, child}, b[] = {g, child}, c[] = {h, child};
    TcTerm first = tc_expression(t, a, 2), second = tc_expression(t, b, 2);
    assert(first && second && first != second);
    assert(tc_expression(t, a, 2) == first && tc_expression(t, b, 2) == second);
    assert(tc_terms_collect(t, pinned, &second, 1));
    assert(tc_expression(t, b, 2) == second);
    TcTerm third = tc_expression(t, c, 2);
    assert(third && third != second && tc_expression(t, c, 2) == third);
    assert(tc_terms_collect(t, pinned, &child, 1));
    first = tc_expression(t, a, 2);
    assert(first && tc_expression(t, a, 2) == first);
    assert(tc_expression(t, b, 2) != first && tc_value(t, child) == 0 && tc_index(t, child) == 0);
    tc_terms_free(t);
}

static void pinned_recycled_parent(void) {
    TcTerms *t = tc_terms_new();
    assert(t);
    TcTerm head = symbol(t, "head");
    size_t prefix = tc_terms_extent(t);
    TcTerm hole = symbol(t, "temporary");
    TcTerm child = symbol(t, "child");
    assert(tc_terms_collect(t, prefix, &child, 1));
    TcTerm fields[] = {head, child};
    TcTerm parent = tc_expression(t, fields, 2);
    assert(parent == hole && parent < child);
    assert(tc_terms_collect(t, (size_t)parent + 1, NULL, 0));
    assert(symbol(t, "other") != child);
    assert(tc_expression(t, fields, 2) == parent && symbol(t, "child") == child);
    tc_terms_free(t);
}

typedef struct { TcTerm a, b; bool complete; } RootPair;

static bool pair_roots(TcRetainer *r, const void *context) {
    const RootPair *pair = context;
    return tc_retain_term(r, pair->a) && tc_retain_term(r, pair->a) &&
           tc_retain_term(r, pair->b) && pair->complete;
}

/* Previously retained roots need not be enumerated again. Recycling
 * an intervening identifier never inherits a retained mark. A failed
 * enumeration must change neither the old prefix nor the pool. */
static void growing_roots(void) {
    TcTerms *t = tc_terms_new(), *other = tc_terms_new();
    TcRootPrefix *prefix = NULL;
    assert(t && other);
    TcTerm a = unary(t, "a", tc_integer(t, 3));
    TcTerm hole = symbol(t, "discard");
    TcTerm b = unary(t, "b", a);
    RootPair pair = {a, b, false};
    assert(!tc_terms_collect_append(t, 1, pair_roots, &pair, &prefix));
    assert(!prefix && symbol(t, "discard") == hole);
    pair.complete = true;
    assert(tc_terms_collect_append(t, 1, pair_roots, &pair, &prefix));
    assert(prefix && !tc_terms_collect_append(other, 1, pair_roots, &pair, &prefix));
    TcTerm c = symbol(t, "third");
    assert(c == hole);
    TcTerm d = unary(t, "d", c);
    pair = (RootPair){d, d, false};
    assert(!tc_terms_collect_append(t, 1, pair_roots, &pair, &prefix));
    pair.complete = true;
    size_t before = tc_terms_live(t);
    for (unsigned i = 0; i < 80; ++i) {
        TcTerm old = pair.b;
        pair.a = pair.b = unary(t, "b", old);
        for (unsigned j = 0; j < i; ++j) tc_integer(t, j+100);
        assert(tc_terms_collect_append(t, 1, pair_roots, &pair, &prefix));
        assert(tc_terms_live(t) == before + i + 1);
        assert(unary(t, "b", old) == pair.b && unary(t, "d", c) == d);
        assert(unary(t, "b", a) == b && unary(t, "a", tc_integer(t, 3)) == a);
    }
    assert(tc_terms_collect(t, 1, &a, 1));
    assert(!tc_terms_collect_append(t, 1, pair_roots, &pair, &prefix));
    assert(unary(t, "a", tc_integer(t, 3)) == a);
    tc_root_prefix_free(prefix);
    tc_terms_free(other);
    tc_terms_free(t);
}

typedef struct {
    TcTerm ordinary, left, right;
    const TcStoredTerm **shared, **a, **b;
    bool complete;
} StoreSet;

static bool store_set(TcRetainer *r, const void *context) {
    const StoreSet *s = context;
    return tc_retain_term(r, s->ordinary) &&
           tc_retain_stored(r, s->ordinary, s->shared) &&
           tc_retain_stored(r, s->left, s->a) &&
           tc_retain_stored(r, s->right, s->b) && s->complete;
}

/* Each level shares both edges. A tree traversal would be exponential.
 * One child remains owned by the caller through every collection. */
static TcTerm diamond(TcTerms *t, TcTerm ordinary, TcTerm leaf) {
    TcTerm f = symbol(t, "fork");
    TcTerm v = tc_binder_term(t, TC_BINDER_LAMBDA, &leaf, 1);
    v = tc_expression(t, (TcTerm[]){f, ordinary, v}, 3);
    for (unsigned i = 0; i < 2048; ++i)
        v = tc_expression(t, (TcTerm[]){f, v, v}, 3);
    return v;
}

static void stored_roots(void) {
    TcTerms *t = tc_terms_new(), *other = tc_terms_new();
    assert(t && other);
    TcBinder *binder = tc_binder_new(t);
    assert(binder);
    TcRootPrefix *prefix = NULL;
    const TcStoredTerm *a = NULL, *b = NULL, *shared = NULL;
    TcTerm ordinary = unary(t, "external", tc_integer(t, 777));
    TcTerm left = diamond(t, ordinary, index_term(t, 1)), right = unary(t, "outer", left);
    StoreSet roots = {ordinary, left, right, &shared, &a, &b, false};
    size_t before = tc_terms_live(t);
    assert(!tc_terms_collect_append(t, 1, store_set, &roots, &prefix));
    assert(!prefix && !a && !b && !shared && tc_terms_live(t) == before);
    roots.complete = true;
    assert(tc_terms_collect_append(t, 1, store_set, &roots, &prefix));
    assert(prefix && a && b && !shared && tc_terms_live(t)+2048 < before);
    assert(!tc_stored_term(other, a));
    for (unsigned i = 0; i < 4; ++i) {
        for (unsigned j = 0; j < 2200; ++j) assert(tc_integer(t, 9000+j+i*2200));
        assert(unary(t, "external", tc_integer(t, 777)) == ordinary);
        TcTerm value = tc_stored_term(t, a);
        assert(value && value == tc_stored_term(t, a));
        assert(value == diamond(t, ordinary, index_term(t, 1)));
        assert(value != diamond(t, ordinary, index_term(t, 0)));
        assert(unary(t, "outer", value) == tc_stored_term(t, b));
        TcTerm lifted = tc_binder_substitute(binder, value, index_term(t, 2));
        assert(lifted == diamond(t, ordinary, index_term(t, 3)));
        RootPair pair = {ordinary, ordinary, true};
        assert(tc_terms_collect_append(t, 1, pair_roots, &pair, &prefix));
    }
    assert(tc_terms_collect(t, 1, &ordinary, 1));
    assert(!tc_stored_term(t, a));
    tc_root_prefix_free(prefix);
    tc_binder_free(binder);
    tc_terms_free(t);
    tc_terms_free(other);
}

/* Each binding refers separately to the environment of the delayed
 * argument and the rest of the captured context. Here #0 uses the
 * first slot, while #1 names the second slot directly. */
static void delayed_arguments(void) {
    TcTerms *terms = tc_terms_new();
    TcBinder *b = tc_binder_new(terms);
    assert(b);
    TcTerm x = index_term(terms, 0), y = index_term(terms, 1);
    TcTerm z = index_term(terms, 2), w = index_term(terms, 3);
    TcTerm tag = symbol(terms, "args"), value = symbol(terms, "v");
    TcTerm body = tc_expression(terms, (TcTerm[]){tag,x,y,z,w}, 5);
    TcTerm fn = tc_binder_term(terms, TC_BINDER_LAMBDA, &body, 1);
    TcTerm direct = tc_expression(terms, (TcTerm[]){tag,x,y,value,y}, 5);
    TcTerm expected = tc_binder_term(terms, TC_BINDER_LAMBDA, &direct, 1);
    TcDelayedBinding env[64] = {{{x,0},0}, {{value,0},0}, {{x,1},2}};
    TcDelayedTerm cases[] = {{x,3},{y,3},{z,3},{fn,3},{x,2},{fn,0}};
    TcTerm answers[6];
    for (unsigned j = 0; j < 2; ++j) {
        assert(tc_binder_delayed(b, env, 3, cases, answers, 6));
        assert(answers[0] == x && answers[1] == value && answers[2] == x);
        assert(answers[3] == expected && answers[4] == value && answers[5] == fn);
        assert(answers[3] != tc_binder_term(terms, TC_BINDER_LAMBDA, &x, 1));
        assert(tc_terms_collect(terms, 1, (TcTerm[]){fn,expected}, 2));
    }
    env[2].outer = 3;
    assert(!tc_binder_delayed(b, env, 3, cases, answers, 6));
    env[2].outer = 2;
    env[2].argument.scope = 3;
    assert(!tc_binder_delayed(b, env, 3, cases, answers, 6));
    env[2].argument.scope = 1;
    cases[0].scope = 4;
    assert(!tc_binder_delayed(b, env, 3, cases, answers, 6));
    cases[0].scope = 3;
    assert(!tc_binder_delayed(b, env, 65, cases, answers, 6));

    /* Positions 0 and 32 share a support bit. The argument at 32
     * has an environment of its own. Its occurrence must be read back. */
    for (unsigned i = 0; i < 64; ++i)
        env[i] = (TcDelayedBinding){{tc_integer(terms, i+10),0},i};
    env[31].argument = (TcDelayedTerm){x,1};
    TcTerm key = tc_expression(terms, (TcTerm[]){tag,x,index_term(terms,32),
                                                 index_term(terms,63),index_term(terms,64)}, 5);
    TcTerm ready = tc_expression(terms, (TcTerm[]){tag,tc_integer(terms,73),
                                                   tc_integer(terms,10),tc_integer(terms,10),x}, 5);
    cases[0] = (TcDelayedTerm){key,64};
    assert(tc_binder_delayed(b, env, 64, cases, answers, 1) && answers[0] == ready);
    env[31].argument.scope = 2;
    assert(tc_binder_delayed(b, env, 64, cases, answers, 1) && answers[0] != ready);
    tc_binder_free(b);
    tc_terms_free(terms);
}

static void enumerated_roots(void) {
    TcTerms *t = tc_terms_new();
    assert(t);
    TcTerm xs[257];
    for (size_t j = 0; j < 257; ++j) xs[j] = unary(t, "index", tc_integer(t, j));
    TcTerm a = tc_expression(t, xs, 257);
    TcTerm hole = symbol(t, "discard");
    TcTerm b = tc_expression(t, NULL, 0);
    RootPair pair = {a, b, false};
    size_t before = tc_terms_live(t);
    assert(!tc_terms_collect_from(t, 1, pair_roots, &pair));
    assert(tc_terms_live(t) == before && hole == symbol(t, "discard"));
    pair.complete = true;
    pair.b = UINT32_MAX;
    assert(!tc_terms_collect_from(t, 1, pair_roots, &pair));
    assert(tc_terms_live(t) == before && tc_expression(t, xs, 257) == a);
    pair.b = b;
    assert(tc_terms_collect_from(t, 1, pair_roots, &pair));
    assert(tc_terms_live(t) + 1 == before);
    assert(tc_expression(t, xs, 257) == a && tc_expression(t, NULL, 0) == b);
    assert(!tc_terms_collect(t, 1, &hole, 1));
    for (uint32_t j = 0; j < 257; ++j) {
        assert(tc_child(tc_children(t, a), j) == xs[j]);
        assert(xs[j] == unary(t, "index", tc_integer(t, j)));
    }
    tc_terms_free(t);
}

/* A field range supplies the same ordered arguments as an explicit
 * array. Check a projection, a closed product and a term under a
 * binder. Collect the template itself and reuse its id for a different
 * projection, with the original field range still present. */
static void readback_fields(void) {
    TcTerms *terms = tc_terms_new();
    assert(terms);
    TcBinder *binder = tc_binder_new(terms);
    assert(binder);
    TcTerm label = symbol(terms, "row"), actual[70];
    actual[0] = label;
    for (unsigned i = 1; i < 70; ++i) actual[i] = tc_integer(terms, i+30);
    actual[67] = index_term(terms, 3);
    TcTerm tuple = tc_expression(terms, actual, 70);
    TcTerm last = index_term(terms, 0), first = index_term(terms, 65);
    TcTerm one = index_term(terms, 1), four = index_term(terms, 4);
    TcTerm closed = tc_binding_form(terms, TC_BINDER_LAMBDA, &last, 1);
    TcTerm nested = tc_binding_form(terms, TC_BINDER_LAMBDA, &one, 1);
    TcTerm shifted = tc_binding_form(terms, TC_BINDER_LAMBDA, &four, 1);
    TcTerm inside = tc_expression(terms, (TcTerm[]){label, nested, closed}, 3);
    assert(tc_binder_readback_fields(binder, closed, tuple, 2, 66, 0) == closed);
    assert(tc_binder_readback_fields(binder, inside, tuple, 2, 66, inside) ==
           tc_expression(terms, (TcTerm[]){label, shifted, closed}, 3));
    assert(tc_binder_readback_fields(binder, first, tuple, 2, 66, 0) == actual[2]);
    assert(tc_binder_readback_fields(binder, first, tuple, 70, 0, 0) == first);
    assert(!tc_binder_readback_fields(binder, first, tuple, 71, 0, 0));
    assert(!tc_binder_readback_fields(binder, closed, tuple, 2, UINT32_MAX, 0));
    assert(!tc_binder_readback_fields(binder, first, label, 0, 1, 0));

    TcTerm x = tc_expression(terms, (TcTerm[]){label, actual[2], closed, actual[67]}, 4);
    TcTerm y = tc_expression(terms, (TcTerm[]){label, actual[67], closed, actual[2]}, 4);
    assert(x && y && x != y);
    size_t pinned = tc_terms_extent(terms);
    TcTerm template = tc_expression(terms, (TcTerm[]){label, first, closed, last}, 4);
    assert(template == pinned);
    assert(tc_binder_readback_fields(binder, template, tuple, 2, 66, y) == x);
    assert(tc_binder_readback_fields(binder, template, tuple, 2, 66, x) == x);
    TcTerm shorter = tc_binder_instantiate(binder, template, actual+2, 65);
    assert(shorter && shorter != x);
    assert(tc_binder_readback_fields(binder, template, tuple, 2, 65, x) == shorter);
    assert(tc_terms_collect(terms, pinned, NULL, 0));
    TcTerm other = tc_expression(terms, (TcTerm[]){label, last, closed, first}, 4);
    assert(other == template);
    assert(tc_binder_readback_fields(binder, other, tuple, 2, 66, x) == y);
    tc_binder_free(binder);
    tc_terms_free(terms);
}

/* Gaps in the loose indices can share an opening. Indices with the
 * same residue can still require different images, even under lambdas. */
static void sparse_openings(void) {
    TcTerms *terms = tc_terms_new();
    assert(terms);
    TcBinder *binder = tc_binder_new(terms);
    assert(binder);
    TcTerm label = symbol(terms, "row"), a = symbol(terms, "a"), b = symbol(terms, "b");
    TcTerm x = index_term(terms, 0), y = index_term(terms, 5);
    TcTerm high = index_term(terms, 33), last = index_term(terms, 65);
    TcTerm target = tc_expression(terms, (TcTerm[]){label, y, high, last}, 4);
    TcTerm lower = tc_expression(terms, (TcTerm[]){label, index_term(terms, 4),
        index_term(terms, 32), index_term(terms, 64)}, 4);
    for (unsigned i = 0; i < 5; ++i)
        assert(tc_binder_substitute_at(binder, target, i, i & 1 ? a : b) == lower);
    assert(tc_binder_substitute_at(binder, target, 5, a) ==
        tc_expression(terms, (TcTerm[]){label, a, index_term(terms, 32), index_term(terms, 64)}, 4));
    assert(tc_binder_substitute_at(binder, target, 5, b) !=
           tc_binder_substitute_at(binder, target, 5, a));
    assert(tc_binder_substitute_at(binder, target, 6, b) ==
        tc_expression(terms, (TcTerm[]){label, y, index_term(terms, 32), index_term(terms, 64)}, 4));
    assert(tc_binder_substitute_at(binder, target, 33, b) ==
        tc_expression(terms, (TcTerm[]){label, y, b, index_term(terms, 64)}, 4));
    assert(tc_binder_substitute_at(binder, target, 65, a) ==
        tc_expression(terms, (TcTerm[]){label, y, high, a}, 4));

    TcTerm source = tc_expression(terms, (TcTerm[]){label, x, y, high}, 4);
    TcTerm args[] = {a, b, a, b, a, b, a};
    TcTerm expected = tc_expression(terms, (TcTerm[]){label, b, a, index_term(terms, 27)}, 4);
    assert(tc_binder_instantiate(binder, source, args, 6) == expected);
    args[3] = last;
    assert(tc_binder_instantiate(binder, source, args, 6) == expected);
    args[0] = b;
    assert(tc_binder_instantiate(binder, source, args, 6) ==
        tc_expression(terms, (TcTerm[]){label, b, b, index_term(terms, 27)}, 4));
    assert(tc_binder_instantiate(binder, source, args, 7) ==
        tc_expression(terms, (TcTerm[]){label, a, b, index_term(terms, 26)}, 4));
    TcTerm inner = tc_binding_form(terms, TC_BINDER_LAMBDA, &high, 1);
    TcTerm nested = tc_binding_form(terms, TC_BINDER_LAMBDA, &inner, 1);
    TcTerm two = index_term(terms, 2), far = index_term(terms, 35);
    TcTerm once = tc_binding_form(terms, TC_BINDER_LAMBDA, &far, 1);
    TcTerm twice = tc_binding_form(terms, TC_BINDER_LAMBDA, &once, 1);
    assert(tc_binder_substitute_at(binder, nested, 31, two) == twice);
    assert(tc_binder_shift(binder, nested, 2) == twice);
    assert(tc_binder_substitute_at(binder, nested, 32, a) == nested);
    tc_binder_free(binder);
    tc_terms_free(terms);
}

/* Each supplied argument can be read under different binder depths.
 * A collision on the last argument is not enough for reuse. */
static void simultaneous_arguments(void) {
    TcTerms *terms = tc_terms_new();
    TcBinder *binder = tc_binder_new(terms);
    assert(terms && binder);
    TcTerm zero = index_term(terms, 0), one = index_term(terms, 1);
    TcTerm closed = tc_binder_term(terms, TC_BINDER_LAMBDA, &zero, 1);
    TcTerm args[65];
    for (unsigned j = 0; j < 65; ++j) args[j] = tc_integer(terms, 100 + j);
    for (uint32_t count = 1; count <= 65; ++count) {
        /* A loose index beyond the entire vector must still shift. */
        assert(tc_binder_instantiate(binder, index_term(terms, count + 1), args, count) == one);
        for (uint32_t j = 0; j < count; ++j) {
            TcTerm ref = index_term(terms, count - 1 - j);
            TcTerm under = index_term(terms, count - j);
            TcTerm lambda = tc_binder_term(terms, TC_BINDER_LAMBDA, &under, 1);
            TcTerm body = tc_expression(terms, (TcTerm[]){symbol(terms, "pair"), ref, lambda}, 3);
            TcTerm original = args[j];
            TcTerm values[] = {original, zero, closed, one, original};
            for (unsigned i = 0; i < sizeof values / sizeof *values; ++i) {
                args[j] = values[i];
                TcTerm raised = values[i] == zero ? one :
                    values[i] == one ? index_term(terms, 2) : values[i];
                TcTerm result = tc_binder_term(terms, TC_BINDER_LAMBDA, &raised, 1);
                TcTerm pair = tc_expression(terms,
                    (TcTerm[]){symbol(terms, "pair"), values[i], result}, 3);
                assert(tc_binder_instantiate(binder, body, args, count) == pair);
                assert(tc_binder_instantiate(binder, ref, args, count) == values[i]);
                assert(tc_binder_instantiate(binder, closed, args, count) == closed);
                assert(tc_binder_instantiate(binder, body, args, count) == pair);
            }
            args[j] = 0;
            assert(!tc_binder_instantiate(binder, closed, args, count));
            assert(!tc_binder_instantiate(binder, zero, args, count));
            assert(!tc_binder_instantiate(binder, body, args, count));
            args[j] = original;
        }
    }
    tc_binder_free(binder);
    tc_terms_free(terms);
}

int main(void) {
    simultaneous_arguments();
    readback_fields();
    sparse_openings();
    child_cursor();
    term_index_survivors();
    pinned_recycled_parent();
    enumerated_roots();
    growing_roots();
    delayed_arguments();
    stored_roots();
    guarded_bag();
    dispatch_priority(false);
    dispatch_priority(true);
    failed_product_keeps_work(false);
    failed_product_keeps_work(true);
    inspect_binder_syntax();
    binders();
    raised_labels();
    lifted_interval();
    recycled_binder_info();
    recycled_opening();
    repeated_opening();
    puts("PASS: compiled Transform firing, rollback, priority, and binder substitution");
    return 0;
}
