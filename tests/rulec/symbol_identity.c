#include <assert.h>
#include <stdio.h>
#include <string.h>

#include "native/rule_components/rc_tcalc_binder.h"

int main(void) {
    TbStore store;
    tb_store_init(&store, 256, NULL);

    /* A counted symbol's display terminator is separate from its bytes. */
    const char symbol[] = {'q', '\0', 'a', 'b'};
    TbTerm prefix = tb_sym_intern(&store, "q");
    TbTerm short_word = tb_sym_intern_n(&store, symbol, 3);
    TbTerm long_word = tb_sym_intern_n(&store, symbol, sizeof(symbol));
    assert(prefix != short_word && short_word != long_word && prefix != long_word);
    assert(tb_sym_intern_n(&store, symbol, 3) == short_word);
    assert(tb_sym_intern_n(&store, symbol, sizeof(symbol)) == long_word);

    uint32_t first_capacity = store.syms.ht_cap;
    TbTerm fillers[2048];
    for (unsigned i = 0; i < sizeof(fillers) / sizeof(*fillers); ++i) {
        char label[32];
        snprintf(label, sizeof(label), "symbol-%u", i);
        fillers[i] = tb_sym_intern(&store, label);
    }

    assert(store.syms.ht_cap > first_capacity);
    assert(tb_sym_intern_n(&store, symbol, 3) == short_word);
    assert(tb_sym_intern_n(&store, symbol, sizeof(symbol)) == long_word);
    assert(tb_sym_intern(&store, "q") == prefix);
    assert(tb_sym_len(&store, short_word) == 3);
    assert(tb_sym_len(&store, long_word) == sizeof(symbol));
    assert(memcmp(store.syms.names[TB_SYM_VAL(long_word)], symbol, sizeof(symbol)) == 0);

    uint32_t interned = store.syms.len;
    for (unsigned i = 0; i < sizeof(fillers) / sizeof(*fillers); ++i) {
        char label[32];
        snprintf(label, sizeof(label), "symbol-%u", i);
        assert(tb_sym_intern(&store, label) == fillers[i]);
    }
    assert(store.syms.len == interned);
    tb_store_free(&store);
    puts("counted symbol identity passed");
    return 0;
}
