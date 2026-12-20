#ifndef CETTA_ANSWER_INDEX_H
#define CETTA_ANSWER_INDEX_H

#include "atom.h"
#include "stats.h"
#include <string.h>

/* A key in an ordered stream of answers. A membership observer keeps
 * the first position and counts repeats. A join observer advances the
 * position when a better value arrives. Neither operation changes old
 * answers while a reader may still need them. Keys belong to the stream.
 * The caller supplies equality and a compatible hash. Zero requests
 * exhaustive equality testing for keys without a stable hash. */
typedef struct {
    Atom *key;
    size_t position;
    size_t count;
} CettaAnswerSlot;

typedef struct {
    CettaAnswerSlot *slots;
    size_t capacity, keys, positions;
    bool equality_fallback;
} CettaAnswerIndex;

typedef bool (*CettaAnswerEqual)(void *context, Atom *left, Atom *right);
typedef uint32_t (*CettaAnswerHash)(void *context, Atom *key);

static inline CettaAnswerSlot *cetta_answer_index_find(
    CettaAnswerIndex *index, Atom *key, uint32_t hash,
    CettaAnswerEqual equal, void *ctx) {
    if (!index || !key || index->capacity == 0u)
        return NULL;
    if (hash == 0u)
        index->equality_fallback = true;
    if (index->equality_fallback) {
        for (size_t slot = 0u; slot < index->capacity; slot++) {
            if (!index->slots[slot].key)
                continue;
            if (equal(ctx, index->slots[slot].key, key))
                return &index->slots[slot];
            cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_ATOM_TABLE_KEY_PROBE);
        }
        return NULL;
    }
    size_t slot = (size_t)hash & (index->capacity - 1u);
    while (index->slots[slot].key) {
        if (equal(ctx, index->slots[slot].key, key))
            return &index->slots[slot];
        slot = (slot + 1u) & (index->capacity - 1u);
        cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_ATOM_TABLE_KEY_PROBE);
    }
    return NULL;
}

/* Grows into a fresh arena block; the old slots stay with the arena. */
static inline bool cetta_answer_index_grow(Arena *arena, CettaAnswerIndex *index,
                                             CettaAnswerHash key_hash, void *ctx) {
    size_t capacity = index->capacity ? index->capacity * 2u : 16u;
    if (capacity <= index->capacity ||
        capacity > SIZE_MAX / sizeof(CettaAnswerSlot))
        return false;
    if (!arena_try_reserve(arena, capacity * sizeof(CettaAnswerSlot)))
        return false;
    CettaAnswerSlot *slots = arena_alloc(arena, sizeof(*slots) * capacity);
    memset(slots, 0, sizeof(*slots) * capacity);
    for (size_t old = 0u; old < index->capacity; old++) {
        if (!index->slots[old].key)
            continue;
        uint32_t hash = key_hash(ctx, index->slots[old].key);
        if (hash == 0u)
            index->equality_fallback = true;
        size_t slot = (size_t)hash & (capacity - 1u);
        while (slots[slot].key)
            slot = (slot + 1u) & (capacity - 1u);
        slots[slot] = index->slots[old];
    }
    index->slots = slots;
    index->capacity = capacity;
    return true;
}

/* Adds a key absent from the index at the next position. */
static inline CettaAnswerSlot *cetta_answer_index_append(
    Arena *arena, CettaAnswerIndex *index, Atom *key, uint32_t hash,
    CettaAnswerHash key_hash, void *ctx) {
    if (!index || !key || index->positions == SIZE_MAX ||
        index->keys >= SIZE_MAX / 4u)
        return NULL;
    if ((index->keys + 1u) * 2u > index->capacity &&
        !cetta_answer_index_grow(arena, index, key_hash, ctx))
        return NULL;
    if (hash == 0u)
        index->equality_fallback = true;
    size_t slot = (size_t)hash & (index->capacity - 1u);
    while (index->slots[slot].key) {
        slot = (slot + 1u) & (index->capacity - 1u);
        cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_ATOM_TABLE_KEY_PROBE);
    }
    index->slots[slot] = (CettaAnswerSlot){
        .key = key, .position = index->positions++, .count = 1u};
    index->keys++;
    return &index->slots[slot];
}

#endif
