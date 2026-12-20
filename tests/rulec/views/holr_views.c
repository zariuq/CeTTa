/* Exercise the generated HOLR reader through its actual instance names. */
#include "native/holr_reader_module/generated/holr_reader_instance_names.h"
#include "native/rule_runtime/rc_rt.h"
#include "native/holr_reader_module/generated/holr_reader_ids.h"
#include "native/rule_components/rc_order.h"
#include <setjmp.h>
#include <stdio.h>
#include <string.h>
#include <stdlib.h>

#define CHECK(e) do { if (!(e)) { fprintf(stderr, "HOLR view failed at line %d\n", __LINE__); return 1; } } while (0)

static jmp_buf refused;

static void order_refusal(const char *reason) {
    if (strcmp(reason, "structural order on an invalid interned value")) abort();
    longjmp(refused, 1);
}

int main(void) {
    rc_runtime_init(0);
    rc_components_init();
    T *zero = rc_construct(C_Bit0, NULL), *one = rc_construct(C_Bit1, NULL);
    T *bits[16], *storage[18] = {0};
    for (size_t i = 0; i < 16; ++i) bits[i] = i % 3 == 0 ? one : zero;
    T *word = rc_construct(C_Word16Bits, bits);
    CHECK(rc_ctor_arity[C_Word16Bits] == 16);
    CHECK(rc_view(S_Word16, word, NULL) == C_Word16Bits);
    storage[0] = one;
    storage[17] = zero;
    CHECK(rc_view(S_Word16, word, storage + 1) == C_Word16Bits);
    CHECK(storage[0] == one && storage[17] == zero);
    for (size_t i = 0; i < 16; ++i) CHECK(storage[i + 1] == bits[i]);
    bits[15] = zero;
    CHECK(!rc_value_equal(S_Word16, word, rc_construct(C_Word16Bits, bits)));

    CHECK(rc_view(S_Bit, zero, NULL) == C_Bit0);
    CHECK(rc_view(S_Ordering, zero, storage + 1) == -1);
    CHECK(!rc_value_equal(S_Ordering, zero, zero));
    CHECK(rc_view(S_Word16, zero, storage + 1) == -1);
    CHECK(rc_view(S_Bit, word, storage + 1) == -1);
    CHECK(rc_view(S_Bit, NULL, NULL) == -1);
    CHECK(rc_view(-1, zero, NULL) == -1);
    CHECK(rc_view(S_Bit, rc_mk1(C_Bit0, zero), NULL) == -1);
    CHECK(storage[1] == one && storage[17] == zero);
    T *end = rc_construct(C_FieldsEnd, NULL);
    T *field[] = {rc_construct(C_WordField, NULL), end};
    T *left = rc_construct(C_FieldNext, field);
    field[0] = rc_construct(C_BytesField, NULL);
    T *right = rc_construct(C_FieldNext, field);
    CHECK(rc_order_cmp(S_FieldLayout, left, right) < 0);
    CHECK(rc_order_cmp(S_FieldLayout, right, left) > 0);
    CHECK(rc_order_cmp(S_FieldLayout, left, left) == 0);
    T *foreign = rc_construct(C_SchemasNil, NULL);
    CHECK(rc_view(S_FieldLayout, foreign, NULL) == -1);
    rc_fail_hook = order_refusal;
    if (!setjmp(refused)) {
        rc_order_cmp(S_FieldLayout, end, foreign);
        return 1;
    }
    rc_fail_hook = NULL;
    puts("HOLR views: 16 ordered children, tag-only access and sort/arity refusals passed");
    return 0;
}
