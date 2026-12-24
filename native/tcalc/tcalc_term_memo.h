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
    return memo->used ? tc_memo_slot(memo->slots, memo->capacity, key)->value : 0;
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


typedef struct { uint32_t g, a, b, value; } TcTripleEntry;
typedef struct TcTripleMemo {
    TcTripleEntry *slots;
    size_t capacity, used;
} TcTripleMemo;

static inline TcTripleEntry *tc_triple_slot(TcTripleEntry *slots, size_t capacity,
                                            uint32_t g, uint32_t a, uint32_t b) {
    uint64_t h = (((uint64_t)a << 32) | b) ^ ((uint64_t)g * UINT64_C(0x9e3779b97f4a7c15));
    h ^= h >> 29;
    h *= UINT64_C(0xbf58476d1ce4e5b9);
    size_t i = (size_t)(h ^ (h >> 32)) & (capacity - 1);
    while (slots[i].value && (slots[i].a != a || slots[i].b != b || slots[i].g != g))
        i = (i + 1) & (capacity - 1);
    return slots + i;
}

static inline uint32_t tc_triple_get(const TcTripleMemo *memo, uint32_t g, uint32_t a, uint32_t b) {
    return memo->capacity ? tc_triple_slot(memo->slots, memo->capacity, g, a, b)->value : 0;
}

static inline bool tc_triple_put(TcTripleMemo *memo, uint32_t g, uint32_t a, uint32_t b, uint32_t value) {
    if (!value) return false;
    if (memo->used >= memo->capacity / 2) {
        if (memo->capacity > SIZE_MAX / 2 / sizeof(TcTripleEntry))
            return tc_triple_get(memo, g, a, b) == value;
        size_t cap = memo->capacity ? memo->capacity * 2 : 16;
        TcTripleEntry *slots = calloc(cap, sizeof *slots);
        if (!slots) return tc_triple_get(memo, g, a, b) == value;
        for (size_t i = 0; i < memo->capacity; ++i) {
            TcTripleEntry item = memo->slots[i];
            if (item.value) *tc_triple_slot(slots, cap, item.g, item.a, item.b) = item;
        }
        free(memo->slots);
        memo->slots = slots;
        memo->capacity = cap;
    }
    TcTripleEntry *slot = tc_triple_slot(memo->slots, memo->capacity, g, a, b);
    if (!slot->value) ++memo->used;
    *slot = (TcTripleEntry){g, a, b, value};
    return true;
}

#endif
