#include <assert.h>
#include <stdio.h>

#include "native/rule_components/rc_tcalc_binder.h"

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

int main(void) {
    check_capacity_boundaries();
    check_spill_prefix();
    puts("PASS: binder spill extent, directory and spill capacity rounding, and retained operands");
    return 0;
}
