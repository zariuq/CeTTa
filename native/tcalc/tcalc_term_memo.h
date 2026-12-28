#ifndef CETTA_TCALC_TERM_MEMO_H
#define CETTA_TCALC_TERM_MEMO_H

#include "tcalc_core.h"
#include "tcalc_memory.h"
#include <stdlib.h>
#include <string.h>

/* One pure traversal with fixed parameters. Include the local depth in
 * the key whenever it affects the image. Zero never denotes a result. */
typedef struct { uint64_t key; TcTerm value; } TcTermEntry;
typedef struct TcTermMemo {
    TcTermEntry *slots;
    size_t capacity, used;
} TcTermMemo;

static inline size_t tc_memo_home(size_t capacity, uint64_t key) {
    uint64_t mixed = (key ^ (key >> 29)) * UINT64_C(0x9e3779b97f4a7c15);
    return (size_t)(mixed ^ (mixed >> 33)) & (capacity - 1);
}

static inline TcTermEntry *tc_memo_slot(TcTermEntry *slots, size_t capacity, uint64_t key) {
    size_t i = tc_memo_home(capacity, key);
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
    if (tc_table_grows(memo->used, memo->capacity)) {
        size_t cap = memo->capacity ? memo->capacity * 2 : 16;
        TcTermEntry *slots = memo->capacity > SIZE_MAX / 2 / sizeof *slots ? NULL : calloc(cap, sizeof *slots);
        if (slots) {
            for (size_t i = 0; i < memo->capacity; ++i) {
                TcTermEntry item = memo->slots[i];
                if (item.value) *tc_memo_slot(slots, cap, item.key) = item;
            }
            free(memo->slots);
            memo->slots = slots;
            memo->capacity = cap;
        } else if (!tc_table_room(memo->used, memo->capacity)) return tc_memo_get(memo, key) == value;
    }
    TcTermEntry *slot = tc_memo_slot(memo->slots, memo->capacity, key);
    if (!slot->value) ++memo->used;
    *slot = (TcTermEntry){key, value};
    return true;
}

/* Another value at a key that has one. With zero the key has none any more,
 * and the entries that had to pass it move up. */
static inline void tc_memo_replace(TcTermMemo *memo, uint64_t key, TcTerm value) {
    if (!memo->used) return;
    TcTermEntry *slots = memo->slots;
    size_t mask = memo->capacity - 1, hole = (size_t)(tc_memo_slot(slots, memo->capacity, key) - slots);
    if (!slots[hole].value) return;
    slots[hole].value = value;
    if (value) return;
    --memo->used;
    for (size_t i = (hole + 1) & mask; slots[i].value; i = (i + 1) & mask) {
        size_t home = tc_memo_home(memo->capacity, slots[i].key);
        if (((i - home) & mask) < ((i - hole) & mask)) continue;
        slots[hole] = slots[i];
        slots[i].value = 0;
        hole = i;
    }
}


typedef struct { uint32_t g, a, b, value; } TcTripleEntry;
typedef struct TcTripleMemo {
    TcTripleEntry *slots;
    size_t capacity, used;
} TcTripleMemo;

static inline size_t tc_triple_home(size_t capacity, uint32_t g, uint32_t a, uint32_t b) {
    uint64_t h = (((uint64_t)a << 32) | b) ^ ((uint64_t)g * UINT64_C(0x9e3779b97f4a7c15));
    h ^= h >> 29;
    h *= UINT64_C(0xbf58476d1ce4e5b9);
    return (size_t)(h ^ (h >> 32)) & (capacity - 1);
}

static inline TcTripleEntry *tc_triple_slot(TcTripleEntry *slots, size_t capacity,
                                            uint32_t g, uint32_t a, uint32_t b) {
    size_t i = tc_triple_home(capacity, g, a, b);
    while (slots[i].value && (slots[i].a != a || slots[i].b != b || slots[i].g != g))
        i = (i + 1) & (capacity - 1);
    return slots + i;
}

static inline uint32_t tc_triple_get(const TcTripleMemo *memo, uint32_t g, uint32_t a, uint32_t b) {
    return memo->capacity ? tc_triple_slot(memo->slots, memo->capacity, g, a, b)->value : 0;
}

static inline bool tc_triple_put(TcTripleMemo *memo, uint32_t g, uint32_t a, uint32_t b, uint32_t value) {
    if (!value) return false;
    if (tc_table_grows(memo->used, memo->capacity)) {
        size_t cap = memo->capacity ? memo->capacity * 2 : 16;
        TcTripleEntry *slots = memo->capacity > SIZE_MAX / 2 / sizeof *slots ? NULL : calloc(cap, sizeof *slots);
        if (slots) {
            for (size_t i = 0; i < memo->capacity; ++i) {
                TcTripleEntry item = memo->slots[i];
                if (item.value) *tc_triple_slot(slots, cap, item.g, item.a, item.b) = item;
            }
            free(memo->slots);
            memo->slots = slots;
            memo->capacity = cap;
        } else if (!tc_table_room(memo->used, memo->capacity)) return tc_triple_get(memo, g, a, b) == value;
    }
    TcTripleEntry *slot = tc_triple_slot(memo->slots, memo->capacity, g, a, b);
    if (!slot->value) ++memo->used;
    *slot = (TcTripleEntry){g, a, b, value};
    return true;
}

/* As tc_memo_replace, if the value is `before`. */
static inline void tc_triple_replace(TcTripleMemo *memo, uint32_t g, uint32_t a, uint32_t b, uint32_t before, uint32_t value) {
    if (!memo->used) return;
    TcTripleEntry *slots = memo->slots;
    size_t mask = memo->capacity - 1, hole = (size_t)(tc_triple_slot(slots, memo->capacity, g, a, b) - slots);
    if (slots[hole].value != before) return;
    slots[hole].value = value;
    if (value) return;
    --memo->used;
    for (size_t i = (hole + 1) & mask; slots[i].value; i = (i + 1) & mask) {
        size_t home = tc_triple_home(memo->capacity, slots[i].g, slots[i].a, slots[i].b);
        if (((i - home) & mask) < ((i - hole) & mask)) continue;
        slots[hole] = slots[i];
        slots[i].value = 0;
        hole = i;
    }
}

/* Epoch-stamped O(1)-clear hash tables for reusable per-walk and per-scope memos.
 * Epoch 0 never denotes a live entry. Clearing increments epoch in O(1), only
 * zeroing the backing array on 32-bit rollover (UINT32_MAX -> 0 -> 1). */
typedef struct { uint64_t key; TcTerm value; uint32_t epoch; } TcStampedEntry;
typedef struct TcStampedMemo {
    TcStampedEntry *slots;
    size_t capacity, used;
    uint32_t epoch;
} TcStampedMemo;

static inline TcStampedEntry *tc_stamped_slot(TcStampedEntry *slots, size_t capacity,
                                              uint64_t key, uint32_t epoch) {
    size_t i = tc_memo_home(capacity, key);
    while (slots[i].epoch == epoch && slots[i].key != key) i = (i + 1) & (capacity - 1);
    return slots + i;
}

static inline TcTerm tc_stamped_memo_get(const TcStampedMemo *memo, uint64_t key) {
    if (!memo->used) return 0;
    const TcStampedEntry *s = tc_stamped_slot(memo->slots, memo->capacity, key, memo->epoch);
    return s->epoch == memo->epoch ? s->value : 0;
}

static inline bool tc_stamped_memo_put(TcStampedMemo *memo, uint64_t key, TcTerm value) {
    if (!value) return false;
    if (!memo->epoch) memo->epoch = 1;
    uint32_t epoch = memo->epoch;
    if (tc_table_grows(memo->used, memo->capacity)) {
        size_t cap = memo->capacity ? memo->capacity * 2 : 16;
        TcStampedEntry *slots = memo->capacity > SIZE_MAX / 2 / sizeof *slots ? NULL : calloc(cap, sizeof *slots);
        if (slots) {
            for (size_t i = 0; i < memo->capacity; ++i) {
                TcStampedEntry item = memo->slots[i];
                if (item.epoch == epoch) *tc_stamped_slot(slots, cap, item.key, epoch) = item;
            }
            free(memo->slots);
            memo->slots = slots;
            memo->capacity = cap;
        } else if (!tc_table_room(memo->used, memo->capacity)) return tc_stamped_memo_get(memo, key) == value;
    }
    TcStampedEntry *slot = tc_stamped_slot(memo->slots, memo->capacity, key, epoch);
    if (slot->epoch != epoch) ++memo->used;
    *slot = (TcStampedEntry){key, value, epoch};
    return true;
}

static inline void tc_stamped_memo_replace(TcStampedMemo *memo, uint64_t key, TcTerm value) {
    if (!memo->used) return;
    uint32_t epoch = memo->epoch;
    TcStampedEntry *slots = memo->slots;
    size_t mask = memo->capacity - 1;
    size_t hole = (size_t)(tc_stamped_slot(slots, memo->capacity, key, epoch) - slots);
    if (slots[hole].epoch != epoch) return;
    if (value) { slots[hole].value = value; return; }
    slots[hole].epoch = 0;
    slots[hole].value = 0;
    --memo->used;
    for (size_t i = (hole + 1) & mask; slots[i].epoch == epoch; i = (i + 1) & mask) {
        size_t home = tc_memo_home(memo->capacity, slots[i].key);
        if (((i - home) & mask) < ((i - hole) & mask)) continue;
        slots[hole] = slots[i];
        slots[i].epoch = 0;
        slots[i].value = 0;
        hole = i;
    }
}

static inline void tc_stamped_memo_clear(TcStampedMemo *memo) {
    if (!memo->used) {
        if (!memo->epoch) memo->epoch = 1;
        return;
    }
    memo->used = 0;
    if (++memo->epoch == 0) {
        if (memo->slots) memset(memo->slots, 0, memo->capacity * sizeof *memo->slots);
        memo->epoch = 1;
    }
}

static inline void tc_stamped_memo_shrink_or_clear(TcStampedMemo *memo, size_t keep_cap) {
    if (memo->capacity > keep_cap && memo->used < memo->capacity / 8) {
        free(memo->slots);
        *memo = (TcStampedMemo){.epoch = 1};
        return;
    }
    tc_stamped_memo_clear(memo);
}

static inline void tc_stamped_memo_free(TcStampedMemo *memo) {
    free(memo->slots);
    *memo = (TcStampedMemo){0};
}

typedef struct { uint32_t g, a, b, value, epoch; } TcStampedTripleEntry;
typedef struct TcStampedTripleMemo {
    TcStampedTripleEntry *slots;
    size_t capacity, used;
    uint32_t epoch;
} TcStampedTripleMemo;

static inline TcStampedTripleEntry *tc_stamped_triple_slot(TcStampedTripleEntry *slots, size_t capacity,
                                                           uint32_t g, uint32_t a, uint32_t b, uint32_t epoch) {
    size_t i = tc_triple_home(capacity, g, a, b);
    while (slots[i].epoch == epoch && (slots[i].a != a || slots[i].b != b || slots[i].g != g))
        i = (i + 1) & (capacity - 1);
    return slots + i;
}

static inline uint32_t tc_stamped_triple_get(const TcStampedTripleMemo *memo, uint32_t g, uint32_t a, uint32_t b) {
    if (!memo->used) return 0;
    const TcStampedTripleEntry *s = tc_stamped_triple_slot(memo->slots, memo->capacity, g, a, b, memo->epoch);
    return s->epoch == memo->epoch ? s->value : 0;
}

static inline bool tc_stamped_triple_put(TcStampedTripleMemo *memo, uint32_t g, uint32_t a, uint32_t b, uint32_t value) {
    if (!value) return false;
    if (!memo->epoch) memo->epoch = 1;
    uint32_t epoch = memo->epoch;
    if (tc_table_grows(memo->used, memo->capacity)) {
        size_t cap = memo->capacity ? memo->capacity * 2 : 16;
        TcStampedTripleEntry *slots = memo->capacity > SIZE_MAX / 2 / sizeof *slots ? NULL : calloc(cap, sizeof *slots);
        if (slots) {
            for (size_t i = 0; i < memo->capacity; ++i) {
                TcStampedTripleEntry item = memo->slots[i];
                if (item.epoch == epoch)
                    *tc_stamped_triple_slot(slots, cap, item.g, item.a, item.b, epoch) = item;
            }
            free(memo->slots);
            memo->slots = slots;
            memo->capacity = cap;
        } else if (!tc_table_room(memo->used, memo->capacity)) return tc_stamped_triple_get(memo, g, a, b) == value;
    }
    TcStampedTripleEntry *slot = tc_stamped_triple_slot(memo->slots, memo->capacity, g, a, b, epoch);
    if (slot->epoch != epoch) ++memo->used;
    *slot = (TcStampedTripleEntry){g, a, b, value, epoch};
    return true;
}

static inline void tc_stamped_triple_replace(TcStampedTripleMemo *memo, uint32_t g, uint32_t a, uint32_t b,
                                             uint32_t before, uint32_t value) {
    if (!memo->used) return;
    uint32_t epoch = memo->epoch;
    TcStampedTripleEntry *slots = memo->slots;
    size_t mask = memo->capacity - 1;
    size_t hole = (size_t)(tc_stamped_triple_slot(slots, memo->capacity, g, a, b, epoch) - slots);
    if (slots[hole].epoch != epoch || slots[hole].value != before) return;
    if (value) { slots[hole].value = value; return; }
    slots[hole].epoch = 0;
    slots[hole].value = 0;
    --memo->used;
    for (size_t i = (hole + 1) & mask; slots[i].epoch == epoch; i = (i + 1) & mask) {
        size_t home = tc_triple_home(memo->capacity, slots[i].g, slots[i].a, slots[i].b);
        if (((i - home) & mask) < ((i - hole) & mask)) continue;
        slots[hole] = slots[i];
        slots[i].epoch = 0;
        slots[i].value = 0;
        hole = i;
    }
}

static inline void tc_stamped_triple_clear(TcStampedTripleMemo *memo) {
    if (!memo->used) {
        if (!memo->epoch) memo->epoch = 1;
        return;
    }
    memo->used = 0;
    if (++memo->epoch == 0) {
        if (memo->slots) memset(memo->slots, 0, memo->capacity * sizeof *memo->slots);
        memo->epoch = 1;
    }
}

static inline void tc_stamped_triple_shrink_or_clear(TcStampedTripleMemo *memo, size_t keep_cap) {
    if (memo->capacity > keep_cap && memo->used < memo->capacity / 8) {
        free(memo->slots);
        *memo = (TcStampedTripleMemo){.epoch = 1};
        return;
    }
    tc_stamped_triple_clear(memo);
}

static inline void tc_stamped_triple_free(TcStampedTripleMemo *memo) {
    free(memo->slots);
    *memo = (TcStampedTripleMemo){0};
}

#endif
