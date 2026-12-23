#ifndef CETTA_TCALC_TERM_MEMO_H
#define CETTA_TCALC_TERM_MEMO_H

#include "tcalc_core.h"
#include <stdlib.h>

/* One pure traversal with fixed parameters. Include the local depth in
 * the key whenever it affects the image. Zero never denotes a result. */
typedef struct { uint64_t key; TcTerm value; } TcTermEntry;
typedef struct TcTermMemo {
    TcTermEntry *slots;
    size_t capacity, used;
} TcTermMemo;

static inline TcTermEntry *tc_memo_slot(TcTermEntry *slots, size_t capacity, uint64_t key) {
    uint64_t mixed = (key ^ (key >> 29)) * UINT64_C(0x9e3779b97f4a7c15);
    size_t i = (size_t)(mixed ^ (mixed >> 33)) & (capacity - 1);
    while (slots[i].value && slots[i].key != key) i = (i + 1) & (capacity - 1);
    return slots + i;
}

static inline TcTerm tc_memo_get(const TcTermMemo *memo, uint64_t key) {
    return memo->capacity ? tc_memo_slot(memo->slots, memo->capacity, key)->value : 0;
}

/* A successful write leaves precisely this nonzero value at the key.
 * If growth fails, an identical existing answer still suffices. */
static inline bool tc_memo_put(TcTermMemo *memo, uint64_t key, TcTerm value) {
    if (!value) return false;
    if (memo->used >= memo->capacity / 2) {
        if (memo->capacity > SIZE_MAX / 2 / sizeof(TcTermEntry)) return tc_memo_get(memo, key) == value;
        size_t cap = memo->capacity ? memo->capacity * 2 : 16;
        TcTermEntry *slots = calloc(cap, sizeof *slots);
        if (!slots) return tc_memo_get(memo, key) == value;
        for (size_t i = 0; i < memo->capacity; ++i) {
            TcTermEntry item = memo->slots[i];
            if (item.value) *tc_memo_slot(slots, cap, item.key) = item;
        }
        free(memo->slots);
        memo->slots = slots;
        memo->capacity = cap;
    }
    TcTermEntry *slot = tc_memo_slot(memo->slots, memo->capacity, key);
    if (!slot->value) ++memo->used;
    *slot = (TcTermEntry){key, value};
    return true;
}

#endif
