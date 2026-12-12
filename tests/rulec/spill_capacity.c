#include <assert.h>
#include <stdio.h>
#include <stdlib.h>

static unsigned allocations, fail_at;

static void *test_calloc(size_t count, size_t width) {
    if (++allocations == fail_at) return NULL;
    return calloc(count, width);
}

static void *test_realloc(void *old, size_t bytes) {
    if (++allocations == fail_at) return NULL;
    return realloc(old, bytes);
}

#define calloc test_calloc
#define realloc test_realloc
#include "native/rule_components/rc_tcalc_binder.h"
#undef calloc
#undef realloc

static void check_capacity_boundaries(void) {
    uint32_t end, capacity;
    assert(tb_spill_plan(1018u, 1024u, 9u, &end, &capacity));
    assert(end == 1027u && capacity == 2048u);
    assert(tb_spill_plan(0u, 0u, 4u, &end, &capacity));
    assert(end == 4u && capacity == 1024u);

    const uint32_t half = UINT32_C(2147483648);
    assert(tb_ht_next_capacity(256u) == 512u);
    assert(tb_ht_next_capacity(half) == 0u);
    if (SIZE_MAX / sizeof(TbTerm) >= UINT32_MAX) {
        assert(tb_ht_next_capacity(half / 2u) == half);
        assert(tb_spill_plan(half, half, 4u, &end, &capacity));
        assert(end == half + 4u && capacity == UINT32_MAX);
        assert(tb_spill_plan(UINT32_MAX - 4u, UINT32_MAX, 4u, &end, &capacity));
        assert(end == UINT32_MAX && capacity == UINT32_MAX);
    } else {
        assert(!tb_spill_plan(half, half, 4u, &end, &capacity));
    }
    assert(!tb_spill_plan(UINT32_MAX - 3u, UINT32_MAX, 4u, &end, &capacity));
}

static void check_spill_prefix(void) {
    TbStore store;
    tb_store_init(&store, 256u, NULL);
    TbTerm first = TB_NONE;
    TbTerm last = TB_NONE;
    for (uint32_t i = 0u; i <= 256u; i++) {
        TbTerm children[] = {TB_INT(i), TB_INT(1u), TB_INT(2u), TB_INT(3u)};
        last = tb_intern(&store, 4u, 4u, 0u, 0u, children);
        if (i == 0u) first = last;
    }
    assert(store.npool == 1028u && store.pool_cap == 2048u);
    assert(tb_kid(&store, first, 0u) == TB_INT(0u));
    assert(tb_kid(&store, first, 3u) == TB_INT(3u));
    assert(tb_kid(&store, last, 0u) == TB_INT(256u));
    assert(tb_kid(&store, last, 3u) == TB_INT(3u));
    tb_store_free(&store);
}

static void fill_before_growth(TbStore *store) {
    fail_at = 0;
    tb_store_init(store, 256u, NULL);
    for (uint32_t i = 0; i < 127u; ++i) {
        TbTerm fields[] = {TB_INT(i), TB_INT(1), TB_INT(2), TB_INT(3),
                          TB_INT(4), TB_INT(5), TB_INT(6), TB_INT(7)};
        assert(tb_intern(store, 4u, 8u, 0u, 0u, fields) == i + 1u);
    }
    assert(store->nnodes == 128 && store->npool == 1016);
}

static void check_interner_retry(void) {
    TbTerm old[] = {TB_INT(126), TB_INT(1), TB_INT(2), TB_INT(3),
                   TB_INT(4), TB_INT(5), TB_INT(6), TB_INT(7)};
    TbTerm next[] = {TB_INT(127), TB_INT(1), TB_INT(2), TB_INT(3), TB_INT(4),
                    TB_INT(5), TB_INT(6), TB_INT(7), TB_INT(8)};
    for (unsigned failure = 1; failure <= 3; ++failure) {
        TbStore store;
        fill_before_growth(&store);
        allocations = 0;
        fail_at = failure; /* Directory, node arena, then spill storage. */
        assert(tb_try_intern(&store, 4u, 9u, 0u, 0u, next) == TB_NONE);
        assert(allocations == failure && store.nnodes == 128 && store.npool == 1016);

        fail_at = 0;
        assert(tb_try_intern(&store, 4u, 8u, 0u, 0u, old) == 127u);
        assert(tb_kid(&store, 127u, 0) == TB_INT(126));
        TbTerm added = tb_try_intern(&store, 4u, 9u, 0u, 0u, next);
        assert(added == 128u && store.nnodes == 129 && store.npool == 1025);
        assert(tb_kid(&store, added, 8) == TB_INT(8));
        assert(tb_try_intern(&store, 4u, 9u, 0u, 0u, next) == added);
        tb_store_free(&store);
    }

    TbStore store;
    fill_before_growth(&store);
    allocations = 0;
    fail_at = 1;
    assert(tb_try_intern(&store, 4u, 8u, 0u, 0u, old) == 127u);
    assert(allocations == 1 && store.nnodes == 128 && store.npool == 1016);
    fail_at = 0;
    tb_store_free(&store);
}

static void check_call_frame_storage(void) {
    TbTerm locals[] = {TB_INT(1), TB_INT(2)};
    TbCallFrame frame = {0};
    assert(tb_call_frame_try_save(&frame, 2u, 3u, locals, 1u));
    allocations = 0;
    fail_at = 1u;
    assert(!tb_call_frame_try_save(&frame, 4u, 5u, locals, 2u));
    assert(frame.rule == 2u && frame.stage == 3u && frame.local_count == 1u);
    assert(frame.locals[0] == locals[0]);

    const TbCallEntry entry = {.answers.len = 2u};
    fail_at = 0;
    assert(tb_call_frame_try_open_iterator(&frame, 0u, &entry));
    allocations = 0;
    fail_at = 1u;
    assert(!tb_call_frame_try_open_iterator(&frame, 1u, &entry));
    assert(frame.iterator_count == 1u && frame.iterators[0].source == &entry);
    assert(frame.iterators[0].ceiling == 2u);
    tb_call_frame_free(&frame);

    for (unsigned failure = 1u; failure <= 2u; ++failure) {
        TbCallRun run = {0};
        fail_at = 0;
        for (size_t i = 0; i < 4u; ++i) tb_call_run_push(&run, 7u, 1u, locals, TB_NONE);
        assert(run.call_depth == 4u && !run.failure);
        allocations = 0;
        fail_at = failure; /* The child array or its new argument vector. */
        tb_call_run_push(&run, 8u, 2u, locals, TB_NONE);
        assert(allocations == failure && run.failure == TB_CALL_RUN_STORAGE);
        assert(run.call_depth == 4u && tb_call_run_frame(&run)->inputs[0] == locals[0]);
        TbList replies;
        assert(tb_call_run_take_answers(&run, &replies) == TB_CALL_RUN_STORAGE);
        assert(!replies.len && !replies.items);
        tb_call_run_free(&run);
    }
    fail_at = 0;
}

#ifdef RC_CHECK_BINDERS
static void check_independent_closedness(void) {
    TbStore store;
    tb_store_init(&store, 256u, NULL);
    TbTerm open = tb_mk2(&store, 4u, TB_INT(3), TB_BVAR(1));
    TbTerm lam = tb_mk_lam(&store, open);
    TbTerm closed = tb_mk_lam(&store, lam);
    TbTerm shared = tb_mk2(&store, 4u, open, closed);
    TbTerm deep = tb_mk_lam(&store, TB_BVAR(65535));

    allocations = 0;
    fail_at = 1;
    assert(!tb_k_closed_ground(&store, shared, 1) && allocations == 1 && !store.checked_needs);
    fail_at = 0;
    assert(!tb_k_closed_ground(&store, shared, 1));
    assert(tb_k_closed_ground(&store, shared, 2));
    assert(tb_k_closed_ground(&store, closed, 0));
    assert(!tb_k_closed_ground(&store, deep, 65534));
    assert(tb_k_closed_ground(&store, deep, 65535));

    const uint32_t capacity = store.checked_capacity;
    TbTerm newest = open;
    for (uint32_t i = 0; i <= capacity; ++i)
        newest = tb_mk2(&store, 4u, TB_INT(i), newest);
    allocations = 0;
    fail_at = 1;
    assert(tb_k_closed_ground(&store, newest, 2) && allocations == 1 && store.checked_capacity == capacity);
    fail_at = 0;
    assert(tb_k_closed_ground(&store, newest, 2) && store.checked_capacity > capacity);
    for (TbTerm t = 1; t < store.nnodes; ++t) {
        for (uint32_t depth = 0; depth <= 3; ++depth)
            assert(tb_k_closed_ground(&store, t, depth) == tb_k_closed_ground_naive(&store, t, depth));
    }
    store.nodes[open].bvar_bound = 0;
    assert(tb_is_closed(&store, open));
    assert(!tb_k_closed_ground(&store, open, 0));
    tb_store_free(&store);
}
#endif

int main(void) {
    check_capacity_boundaries();
    check_spill_prefix();
    check_interner_retry();
    check_call_frame_storage();
    puts("PASS: retained frame storage failures are terminal without a reply");
#ifdef RC_CHECK_BINDERS
    check_independent_closedness();
    puts("PASS: independently indexed binder scope checks");
#endif
    puts("PASS: binder capacity boundaries and recoverable interning");
    return 0;
}
