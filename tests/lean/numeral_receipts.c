#include "lean_ndjson_facts.h"

#include <assert.h>
#include <stdint.h>
#include <stdio.h>

int main(void) {
    tr_ctx *terms = tr_ctx_new();
    assert(terms);
    const uint64_t low = UINT64_C(0x93e41ba5072c00f5);
    const uint32_t digits[] = {tr_symbol(terms, "bn_0", 1), tr_symbol(terms, "bn_1", 1)};
    tr_term n = tr_const(terms, "bn_z");
    for (size_t i = 262144; i-- > 0;) {
        unsigned bit = i == 262143 || (i < 64 && ((low >> i) & 1u));
        n = tr_app(terms, digits[bit], &n);
        assert(n != TR_NONE);
    }
    uint32_t literal = tr_symbol(terms, "e_nat", 1);
    tr_term large = tr_app(terms, literal, &n);
    tr_term small_value = nd_encode_u64_bn(terms, low);
    tr_term small = tr_app(terms, literal, &small_value);
    assert(large != small);
    uint64_t expected = (UINT64_C(9) ^ low) * UINT64_C(1099511628211);
    assert(nd_expr_alpha_hash(terms, large) == expected);
    assert(nd_expr_alpha_hash(terms, small) == expected);
    tr_ctx_free(terms);
    puts("PASS: a 262144-bit numeral preserves the low-word receipt and its distinct term");
}
