/* views.c - the driver of Views.module: what other C code learns of a module's values through the
 * functions rulec writes for it.  A view gives a value's constructor, and its children only to a
 * caller that has room for them; a value of another sort, a tag with a child, or nothing at all is
 * no value of the sort; the structural order refuses a value that is not of its sort.
 */
#include "rc_rt.h"
#include "views_ids.h"
#include "rc_order.h"

#include <setjmp.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define CHECK(e) do { if (!(e)) { fprintf(stderr, "FAIL: views.c:%d: %s\n", __LINE__, #e); return 1; } } while (0)

static jmp_buf refused;

static void order_refusal(const char *reason) {
    if (strcmp(reason, "structural order on an invalid interned value")) abort();
    longjmp(refused, 1);
}

int main(void) {
    rc_runtime_init(0);
    rc_components_init();
    T *zero = rc_construct(C_v_zero, NULL), *one = rc_construct(C_v_one, NULL);

    /* A word's sixteen children, in their order, between two guards. */
    T *digits[16], *storage[18] = {0};
    for (size_t i = 0; i < 16; ++i) digits[i] = i % 3 == 0 ? one : zero;
    T *word = rc_construct(C_v_word, digits);
    CHECK(rc_ctor_arity[C_v_word] == 16);
    CHECK(rc_view(S_Word, word, NULL) == C_v_word);
    storage[0] = one;
    storage[17] = zero;
    CHECK(rc_view(S_Word, word, storage + 1) == C_v_word);
    CHECK(storage[0] == one && storage[17] == zero);
    for (size_t i = 0; i < 16; ++i) CHECK(storage[i + 1] == digits[i]);
    digits[15] = zero;
    CHECK(!rc_value_equal(S_Word, word, rc_construct(C_v_word, digits)));

    /* What is no value of the sort asked. */
    CHECK(rc_view(S_Digit, zero, NULL) == C_v_zero);
    CHECK(rc_view(S_Order, zero, storage + 1) == -1);
    CHECK(!rc_value_equal(S_Order, zero, zero));
    CHECK(rc_view(S_Word, zero, storage + 1) == -1);
    CHECK(rc_view(S_Digit, word, storage + 1) == -1);
    CHECK(rc_view(S_Digit, NULL, NULL) == -1);
    CHECK(rc_view(-1, zero, NULL) == -1);
    CHECK(rc_view(S_Digit, rc_mk1(C_v_zero, zero), NULL) == -1);
    CHECK(storage[1] == one && storage[17] == zero);

    /* The structural order of interned lists, and its refusal. */
    T *end = rc_construct(C_v_end, NULL);
    T *cell[] = {rc_construct(C_v_short, NULL), end};
    T *left = rc_construct(C_v_mark, cell);
    cell[0] = rc_construct(C_v_long, NULL);
    T *right = rc_construct(C_v_mark, cell);
    CHECK(rc_order_cmp(S_Marks, left, right) < 0);
    CHECK(rc_order_cmp(S_Marks, right, left) > 0);
    CHECK(rc_order_cmp(S_Marks, left, left) == 0);

    /* The children of an interned value and of a term, in their order and no more. */
    T *seen[4] = {zero, zero, zero, zero};
    CHECK(rc_view(S_Marks, right, seen) == C_v_mark);
    CHECK(seen[0] == cell[0] && seen[1] == end && seen[2] == zero);
    T *parts[] = {one, rc_construct(C_v_less, NULL), end};
    CHECK(rc_view(S_Place, rc_construct(C_v_place, parts), seen) == C_v_place);
    CHECK(seen[0] == one && seen[1] == parts[1] && seen[2] == end && seen[3] == zero);

    T *foreign = rc_construct(C_v_other, NULL);
    CHECK(rc_view(S_Marks, foreign, NULL) == -1);
    rc_fail_hook = order_refusal;
    if (!setjmp(refused)) {
        rc_order_cmp(S_Marks, end, foreign);
        fprintf(stderr, "FAIL: views.c: the order answers for a value of another sort\n");
        return 1;
    }
    rc_fail_hook = NULL;
    puts("PASS: a value is seen as its sort has it: its children in order, tags alone, and nothing of another sort");
    return 0;
}
