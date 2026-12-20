#include "native/rule_components/rc_tcalc_binder.h"

#include <assert.h>

int main(void) {
    TbCallTable table = {0};
    TbCallEntry *root = tb_call_request(&table, 0, 0, NULL, TB_NONE);
    TbCallEntry *entries[128];
    for (uint32_t i = 0; i < 128; ++i) {
        const TbTerm key[] = {TB_INT(i), TB_INT(600u - i)};
        entries[i] = tb_call_request(&table, 4, 2, key, TB_INT(8));
    }
    assert(table.index_capacity > 32);
    for (uint32_t i = 0; i < 128; ++i) {
        const TbTerm key[] = {TB_INT(i), TB_INT(600u - i)};
        assert(tb_call_request(&table, 4, 2, key, TB_INT(8)) == entries[i]);
    }
    const TbTerm key[] = {TB_INT(1), TB_INT(599)};
    const TbTerm swapped[] = {key[1], key[0]};
    const TbTerm context = TB_INT(8);
    assert(tb_call_poll(&table) == root);
    for (uint32_t i = 0; i < 128; ++i) assert(tb_call_poll(&table) == entries[i]);
    assert(!tb_call_poll(&table));

    table.active = root;
    assert(tb_call_request(&table, 4, 2, key, context) == entries[1]);
    assert(tb_call_request(&table, 4, 2, key, context) == entries[1]);
    assert(entries[1]->ncallers == 1);
    for (uint32_t i = 0; i < 256; ++i) {
        TbTerm answer = TB_INT(255u - i);
        tb_call_yield(&table, entries[1], answer);
        tb_call_yield(&table, entries[1], answer);
    }
    assert(entries[1]->answer_index.cap != 0);
    assert(entries[1]->answers.len == 256);
    assert(tb_call_poll(&table) == root);
    assert(!tb_call_poll(&table));
    tb_call_yield(&table, entries[1], TB_INT(0));
    tb_call_yield(&table, entries[1], TB_NONE);
    assert(!tb_call_poll(&table));
    for (uint32_t i = 0; i < 256; ++i)
        assert(entries[1]->answers.items[i] == TB_INT(255u - i));

    TbCallEntry *reversed = tb_call_request(&table, 4, 2, swapped, context);
    TbCallEntry *shorter = tb_call_request(&table, 4, 1, key, context);
    TbCallEntry *other_context = tb_call_request(&table, 4, 2, key, TB_INT(9));
    TbCallEntry *other_mode = tb_call_request(&table, 5, 2, key, context);
    assert(!reversed->answers.len && !shorter->answers.len);
    assert(!other_context->answers.len && !other_mode->answers.len);
    assert(tb_call_poll(&table) == reversed && tb_call_poll(&table) == shorter);
    assert(tb_call_poll(&table) == other_context && tb_call_poll(&table) == other_mode);
    assert(tb_call_request(&table, 0, 0, NULL, TB_NONE) == root);
    TbList results = tb_call_finish(&table, entries[1]);
    assert(results.len == 256 && results.items[0] == TB_INT(255));
    tb_list_free(&results);
    puts("indexed request identity, answer order and wakeup controls passed");
    return 0;
}
