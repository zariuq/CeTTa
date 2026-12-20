#include "retained.h"
#include "contexts.h"

#include <assert.h>

static void offer(TbStore *store, uint64_t allowance) {
    store->work_limit = allowance;
    store->work_used = 0u;
    store->exhausted = false;
}

static TbList settled(TbCallRun *run) {
    TbList answers;
    assert(tb_call_run_readback(run, &answers) == TB_CALL_RUN_DONE);
    return answers;
}

static void check_unsettled(TbCallRun *run, TbCallRunStatus status) {
    TbList answers;
    assert(tb_call_run_readback(run, &answers) == status && !answers.len);
}

static TbTerm next_number(void *unused, TbTerm current) {
    (void)unused;
    return TB_IS_INT(current) && TB_INT_VAL(current) < 32u ? TB_INT(TB_INT_VAL(current) + 1u) : TB_NONE;
}

static void check_growing_reply_prefix(relational_Ctx *ctx) {
    ctx->host_ud = ctx;
    ctx->rel_next_number = next_number;
    relational_bind_read_next_number(ctx, tb_pinned_read_stamp);
    offer(&ctx->S, UINT64_MAX);
    TbList expected = relational_fn_ask_count_up(ctx);
    const uint64_t expected_work = ctx->S.work_used;
    assert(expected.len == 33u);
    assert(expected.items[0] == TB_INT(0u));
    assert(expected.items[1] == TB_INT(26u));
    assert(expected.items[7] == TB_INT(32u));
    assert(expected.items[8] == TB_INT(1u));

    TbCallRun run = {0};
    assert(relational_start_ask_count_up(ctx, &run));
    bool grew_while_reading = false;
    uint64_t spent = 0u;
    for (;;) {
        offer(&ctx->S, 1u);
        TbCallRunStatus status = relational_advance(ctx, &run);
        spent += ctx->S.work_used != 0u;
        if (status == TB_CALL_RUN_DONE) break;
        assert(status == TB_CALL_RUN_PENDING && spent <= expected_work);
        if (run.frame.stage && run.frame.iterator_count) {
            const TbCallIterator *reader = &run.frame.iterators[0];
            grew_while_reading |= reader->ceiling == 8u && reader->source->answers.cap > 8u;
        }
    }
    assert(grew_while_reading && spent == expected_work);
    TbList observed = settled(&run);
    assert(observed.len == expected.len &&
           !memcmp(observed.items, expected.items, expected.len * sizeof *expected.items));
    tb_list_free(&observed);
    tb_list_free(&expected);
    tb_call_run_free(&run);
}

static void check_fresh_returns(void) {
    contexts_Ctx ctx;
    contexts_init(&ctx, 64u);
    TbStore *store = &ctx.S;
    const uint64_t quanta[] = {1u, 2u, 7u, UINT64_MAX};
    TbTerm identity = tb_mk_lam(store, TB_BVAR(0u));
    TbTerm alpha = tb_sym_intern(store, "Alpha");
    TbTerm constant = tb_mk_lam(store, alpha);
    const struct { const char *name; size_t length; TbTerm answers[2]; } tests[] = {
        {"Abstracted", 1u, {identity}},
        {"Distinct", 1u, {alpha}},
        {"Escape", 0u, {0}},
        {"NestedEscape", 0u, {0}},
        {"Leak", 0u, {0}},
        {"Nested", 2u, {tb_mk2(store, contexts_TAG_pair_2, identity, identity),
                         tb_mk2(store, contexts_TAG_pair_2, constant, identity)}},
    };
    bool cut_in_lexical_rule = false;
    bool cut_in_inner_loop = false;
    for (size_t i = 0; i < sizeof tests / sizeof *tests; ++i) {
        TbTerm key = tb_sym_intern(store, tests[i].name);
        ctx.context = TB_NONE;
        offer(store, UINT64_MAX);
        TbList expected = contexts_fn_ask_find(&ctx, TB_INT(0u), key);
        uint64_t expected_work = store->work_used;
        assert(!store->exhausted);
        assert(expected.len == tests[i].length);
        for (size_t j = 0; j < tests[i].length; ++j) {
            bool present = false;
            for (size_t k = 0; k < expected.len; ++k)
                present |= expected.items[k] == tests[i].answers[j];
            assert(present);
        }

        for (size_t q = 0; q < sizeof quanta / sizeof *quanta; ++q) {
            TbCallRun run = {0};
            ctx.context = TB_NONE;
            assert(contexts_start_ask_find(&ctx, &run, TB_INT(0u), key));
            const TbTerm outside = TB_INT(7u);
            ctx.context = outside;
            uint64_t spent = 0u;
            for (size_t slices = 0;; ++slices) {
                assert(slices <= expected_work);
                uint64_t allowance = quanta[q];
                offer(store, allowance);
                TbCallRunStatus status = contexts_advance(&ctx, &run);
                /* The counter also records the attempt that hit the cut. */
                spent += store->work_used > allowance ? allowance : store->work_used;
                assert(ctx.context == outside && !ctx.calls);
                if (status == TB_CALL_RUN_DONE) break;
                assert(status == TB_CALL_RUN_PENDING && spent <= expected_work);
                if (i == 0u) cut_in_lexical_rule |= run.frame.stage != 0u;
                if (expected.len == 2u && run.frame.stage && run.frame.iterator_count >= 2u) {
                    const TbCallIterator *inner = &run.frame.iterators[1];
                    cut_in_inner_loop |= inner->next < inner->ceiling;
                }
            }
            TbList replies = settled(&run);
            assert(spent == expected_work && replies.len == expected.len);
            assert(!expected.len ||
                   !memcmp(replies.items, expected.items, expected.len * sizeof *expected.items));
            tb_list_free(&replies);
            tb_call_run_free(&run);
        }
        tb_list_free(&expected);
    }
    assert(cut_in_lexical_rule && cut_in_inner_loop);
    contexts_free(&ctx);
    puts("Scoped returns preserve fresh names and exact work at every tested quantum");
}

typedef struct {
    TbStore *store;
    uint64_t colour, swatch;
    unsigned reads;
    bool available, revise_during_read;
} Palette;

static bool colour_stamp(void *opaque, uint64_t *version) {
    const Palette *palette = opaque;
    *version = palette->colour;
    return palette->available;
}

static bool swatch_stamp(void *opaque, uint64_t *version) {
    const Palette *palette = opaque;
    *version = palette->swatch;
    return true;
}

static TbTerm read_colour(void *opaque, TbTerm key) {
    Palette *palette = opaque;
    if (!tb_work_tick(palette->store)) return TB_NONE;
    ++palette->reads;
    TbTerm first = tb_sym_intern(palette->store, "First");
    if (key == tb_sym_intern(palette->store, "Optional") && palette->colour == 1u)
        return TB_NONE;
    const char *name = key == first ? (palette->colour == 1u ? "Key1" : "Key2")
                                  : (palette->colour == 1u ? "Blue" : "Red");
    if (palette->revise_during_read && key != first) ++palette->colour;
    return tb_sym_intern(palette->store, name);
}

static TbTerm read_swatch(void *opaque, TbTerm key) {
    (void)key;
    Palette *palette = opaque;
    if (!tb_work_tick(palette->store)) return TB_NONE;
    return tb_sym_intern(palette->store, palette->swatch == 1u ? "Light" : "Dark");
}

static void cut_paint_pair(relational_Ctx *ctx, TbCallRun *run) {
    assert(relational_start_ask_paint_pair(ctx, run));
    offer(&ctx->S, 2u);
    assert(relational_advance(ctx, run) == TB_CALL_RUN_PENDING && run->frame.stage);
}

static void check_source_cuts(void) {
    relational_Ctx ctx;
    relational_init(&ctx, 64u);
    Palette palette = {.store = &ctx.S, .colour = 1u, .swatch = 1u, .available = true};
    ctx.host_ud = &palette;
    ctx.rel_read_colour = read_colour;
    ctx.rel_read_swatch = read_swatch;
    TbCallRun run = {0};

    assert(relational_start_ask_paint_pair(&ctx, &run));
    offer(&ctx.S, 100u);
    assert(relational_advance(&ctx, &run) == TB_CALL_RUN_UNAVAILABLE);
    check_unsettled(&run, TB_CALL_RUN_UNAVAILABLE);
    tb_call_run_free(&run);
    relational_bind_read_read_colour(&ctx, colour_stamp);
    relational_bind_read_read_swatch(&ctx, swatch_stamp);

    cut_paint_pair(&ctx, &run);
    ++palette.swatch;
    offer(&ctx.S, 100u);
    assert(relational_advance(&ctx, &run) == TB_CALL_RUN_DONE);
    TbList answers = settled(&run);
    const TbTerm blue[] = {tb_sym_intern(&ctx.S, "Key1"), tb_sym_intern(&ctx.S, "Blue")};
    assert(answers.len == 1 && answers.items[0] == tb_pack_results(&ctx.S, 2, blue));
    tb_list_free(&answers);
    assert(relational_start_ask_paint_across(&ctx, &run));
    offer(&ctx.S, 100u);
    assert(relational_advance(&ctx, &run) == TB_CALL_RUN_STALE);
    check_unsettled(&run, TB_CALL_RUN_STALE);
    tb_call_run_free(&run);

    assert(relational_start_ask_paint_default(&ctx, &run));
    offer(&ctx.S, 2u);
    assert(relational_advance(&ctx, &run) == TB_CALL_RUN_PENDING);
    ++palette.colour;
    offer(&ctx.S, 100u);
    assert(relational_advance(&ctx, &run) == TB_CALL_RUN_STALE);
    check_unsettled(&run, TB_CALL_RUN_STALE);
    tb_call_run_free(&run);

    cut_paint_pair(&ctx, &run);
    ++palette.colour;
    offer(&ctx.S, 100u);
    assert(relational_advance(&ctx, &run) == TB_CALL_RUN_STALE && ctx.S.work_used == 0);
    check_unsettled(&run, TB_CALL_RUN_STALE);
    tb_call_run_free(&run);

    assert(relational_start_ask_paint_pair(&ctx, &run));
    offer(&ctx.S, 100u);
    assert(relational_advance(&ctx, &run) == TB_CALL_RUN_DONE);
    relational_bind_read_read_colour(&ctx, colour_stamp);
    check_unsettled(&run, TB_CALL_RUN_STALE);
    run.root = NULL;
    assert(!relational_start_ask_paint_pair(&ctx, &run));
    assert(relational_advance(&ctx, &run) == TB_CALL_RUN_STALE);
    check_unsettled(&run, TB_CALL_RUN_STALE);
    tb_call_run_free(&run);

    cut_paint_pair(&ctx, &run);
    palette.available = false;
    assert(relational_advance(&ctx, &run) == TB_CALL_RUN_UNAVAILABLE);
    palette.available = true;
    check_unsettled(&run, TB_CALL_RUN_UNAVAILABLE);
    tb_call_run_free(&run);

    palette.revise_during_read = true;
    assert(relational_start_ask_paint_pair(&ctx, &run));
    offer(&ctx.S, 100u);
    assert(relational_advance(&ctx, &run) == TB_CALL_RUN_STALE);
    check_unsettled(&run, TB_CALL_RUN_STALE);
    tb_call_run_free(&run);
    relational_free(&ctx);
    puts("Retained calls keep their source cut across unrelated edits, late reads and readback");
}

static void check_nested_returns(void) {
    relational_Ctx ctx;
    relational_init(&ctx, 64u);
    TbStore *store = &ctx.S;
    Palette palette = {.store = store, .colour = 1u, .available = true};
    ctx.host_ud = &palette;
    ctx.rel_read_nested_colour = read_colour;
    relational_bind_read_read_nested_colour(&ctx, colour_stamp);

    TbTerm a = tb_sym_intern(store, "A");
    TbTerm end = tb_sym_intern(store, "palette-end");
    uint16_t cons = relational_TAG_palette_cons_2;
    TbTerm members = tb_mk2(store, cons, a, tb_mk2(store, cons, a, end));
    TbTerm batches = tb_mk2(store, cons, members, tb_mk2(store, cons, members, end));
    const TbTerm colours[] = {tb_sym_intern(store, "Key1"), tb_sym_intern(store, "Blue")};
    const TbTerm pair = tb_pack_results(store, 2u, colours);
    const TbTerm outside = TB_INT(7u);
    const uint64_t quanta[] = {1u, 2u, 7u};
    const struct {
        TbList (*query)(relational_Ctx *, TbTerm);
        bool (*start)(relational_Ctx *, TbCallRun *, TbTerm);
        TbTerm input, result;
        uint64_t version;
    } cases[] = {
        {relational_fn_ask_nested_palette, relational_start_ask_nested_palette, a, pair, 1u},
        {relational_fn_ask_nested_batches, relational_start_ask_nested_batches, batches, TB_MEMO_OK, 1u},
        {relational_fn_ask_nested_batches, relational_start_ask_nested_batches, batches, TB_NONE, 2u},
    };
    bool cut_at_growth = false, cut_in_body = false;
    for (size_t i = 0; i < sizeof cases / sizeof *cases; ++i) {
        palette.colour = cases[i].version;
        ctx.context = TB_NONE;
        offer(store, UINT64_MAX);
        TbList expected = cases[i].query(&ctx, cases[i].input);
        uint64_t expected_work = store->work_used;
        assert(!store->exhausted && expected.len == (cases[i].result != TB_NONE));
        if (expected.len) assert(expected.items[0] == cases[i].result);
        for (size_t q = 0; q < sizeof quanta / sizeof *quanta; ++q) {
            TbCallRun run = {0};
            ctx.context = TB_NONE;
            assert(cases[i].start(&ctx, &run, cases[i].input));
            ctx.context = outside;
            uint64_t spent = 0u;
            for (size_t cuts = 0;; ++cuts) {
                assert(cuts <= expected_work);
                offer(store, quanta[q]);
                TbCallRunStatus status = relational_advance(&ctx, &run);
                spent += store->work_used > quanta[q] ? quanta[q] : store->work_used;
                assert(ctx.context == outside && !ctx.calls);
                if (status == TB_CALL_RUN_DONE) break;
                assert(status == TB_CALL_RUN_PENDING && spent <= expected_work);
                cut_at_growth |= run.call_depth >= 5u;
                if (run.call_depth) cut_in_body |= tb_call_run_frame(&run)->stage != 0u;
            }
            TbList observed = settled(&run);
            assert(spent == expected_work && observed.len == expected.len);
            if (expected.len) assert(observed.items[0] == expected.items[0]);
            tb_list_free(&observed);
            tb_call_run_free(&run);
        }
        tb_list_free(&expected);
    }
    assert(cut_at_growth && cut_in_body);

    TbCallRun run = {0};
    palette.colour = 1u;
    palette.reads = 0u;
    ctx.context = TB_NONE;
    assert(relational_start_ask_nested_batches(&ctx, &run, batches));
    for (size_t cuts = 0; !palette.reads; ++cuts) {
        assert(cuts < 100u);
        offer(store, 1u);
        assert(relational_advance(&ctx, &run) == TB_CALL_RUN_PENDING);
    }
    assert(run.call_depth >= 2u);
    ++palette.colour;
    offer(store, 7u);
    assert(relational_advance(&ctx, &run) == TB_CALL_RUN_STALE && store->work_used == 0u);
    check_unsettled(&run, TB_CALL_RUN_STALE);
    tb_call_run_free(&run);
    relational_free(&ctx);
    puts("Nested returns preserve child scope, member cursors, charged work and source cuts");
}

int main(void) {
    relational_Ctx ctx, other;
    relational_init(&ctx, 64u);
    relational_init(&other, 64u);
    TbTerm a = tb_sym_intern(&ctx.S, "A");
    TbList expected = relational_fn_ask_checked(&ctx, a);
    assert(expected.len == 4u);

    TbCallRun run = {0};
    assert(relational_start_ask_checked(&ctx, &run, a));
    assert(relational_advance(&other, &run) == TB_CALL_RUN_INVALID);
    size_t cuts = 0u;
    bool cut_in_rule = false;
    for (;;) {
        offer(&ctx.S, 1u);
        TbCallRunStatus status = relational_advance(&ctx, &run);
        assert(!ctx.calls);
        if (status == TB_CALL_RUN_DONE) break;
        assert(status == TB_CALL_RUN_PENDING && ctx.S.exhausted && ++cuts < 1000u);
        check_unsettled(&run, TB_CALL_RUN_PENDING);
        assert(!relational_start_ask_unproductive(&ctx, &run, a));
        cut_in_rule |= run.frame.stage != 0u;
    }
    assert(cut_in_rule);
    TbList observed = settled(&run);
    assert(observed.len == expected.len &&
           !memcmp(observed.items, expected.items, expected.len * sizeof *expected.items));
    tb_list_free(&observed);
    tb_list_free(&expected);

    assert(relational_start_ask_scoped_pair(&ctx, &run, a));
    TbTerm outside = TB_INT(7u);
    ctx.context = outside;
    TbCallRunStatus status;
    size_t passes = 0u;
    do {
        assert(++passes < 1000u);
        offer(&ctx.S, 1u);
        status = relational_advance(&ctx, &run);
        assert(ctx.context == outside);
    } while (status == TB_CALL_RUN_PENDING);
    assert(status == TB_CALL_RUN_DONE);
    TbList scoped = settled(&run);
    TbTerm first = tb_sym_intern(&ctx.S, "First"), second = tb_sym_intern(&ctx.S, "Second");
    const TbTerm pair[] = {first, second};
    assert(scoped.len == 1u && scoped.items[0] == tb_pack_results(&ctx.S, 2u, pair));
    tb_list_free(&scoped);
    ctx.context = TB_NONE;

    const size_t reached = run.table.count;
    assert(relational_start_ask_unproductive(&ctx, &run, a));
    do {
        assert(++passes < 1000u);
        offer(&ctx.S, 1u);
        status = relational_advance(&ctx, &run);
    } while (status == TB_CALL_RUN_PENDING);
    assert(status == TB_CALL_RUN_DONE);
    TbList empty = settled(&run);
    assert(run.table.count == reached + 1u && !empty.len);
    tb_list_free(&empty);

    assert(relational_start_ask_grow(&ctx, &run, a));
    offer(&ctx.S, 12u);
    assert(relational_advance(&ctx, &run) == TB_CALL_RUN_PENDING);
    tb_call_run_free(&run);
    check_growing_reply_prefix(&ctx);

    offer(&ctx.S, 64u);
    TbList recursive_reference = relational_fn_ask_recursive_request(&ctx, a);
    assert(ctx.S.exhausted && !recursive_reference.len);
    tb_list_free(&recursive_reference);
    assert(relational_start_ask_recursive_request(&ctx, &run, a));
    for (size_t paid = 1u; paid <= 64u; ++paid) {
        offer(&ctx.S, 1u);
        assert(relational_advance(&ctx, &run) == TB_CALL_RUN_PENDING && ctx.S.exhausted);
        assert(run.call_depth == paid);
        check_unsettled(&run, TB_CALL_RUN_PENDING);
    }
    tb_call_run_free(&run);
    puts("Mutual synchronous recursion retains its charged stack without a premature result");

    relational_free(&ctx);
    relational_free(&other);
    puts("Retained calls preserve ordered answers and release a suspended recursive table");
    check_fresh_returns();
    check_source_cuts();
    check_nested_returns();
}
