#ifndef CETTA_MAM_PLACE_ENV_H
#define CETTA_MAM_PLACE_ENV_H

#include "cetta_mam_place.h"
#include <stdlib.h>
#include <string.h>

/* A scope belongs to a single pinned view. Zero denotes the empty
 * environment. Extension preserves all earlier scopes, including those
 * of saved arguments. A binding's value need not use the receiving scope.
 * The host owns the node and decides how to encode a scope in a place.
 *
 * A single writer extends or discards a private environment. A frozen
 * environment admits concurrent readers. No read updates a cache.
 *
 * Each call takes a non-null environment. Output pointers must be
 * non-null except for the optional outputs of cetta_mam_place_frame.
 * The index passed to ancestor or resolve is an in/out parameter.
 * A caller may use a returned binding only on CETTA_MAM_PLACE_BOUND. */
typedef uint64_t CettaMamPlaceScope;

typedef enum {
    CETTA_MAM_PLACE_INVALID,
    CETTA_MAM_PLACE_UNBOUND,
    CETTA_MAM_PLACE_BOUND
} CettaMamPlaceResult;

typedef struct {
    CettaMamPlace value;
    uint64_t key;
    /* One-based rows. A run [first,row] follows consecutive parent
     * links. A branch starts a new run over the chosen parent. */
    uint32_t outer, first;
} CettaMamPlaceFrame;

typedef struct {
    uint32_t bucket, previous;
} CettaMamPlaceName;

typedef struct {
    CettaMamPlaceFrame *frames;
    CettaMamPlaceName *names;
    uint64_t base;
    uint32_t used, capacity;
    /* Set before the first extension to index named bindings. */
    bool index_names;
} CettaMamPlaceEnv;

static inline uint32_t cetta_mam_place_row(const CettaMamPlaceEnv *env, CettaMamPlaceScope id) {
    uint64_t row = id - env->base;
    return id > env->base && row <= env->used ? (uint32_t)row : 0;
}

static inline uint32_t cetta_mam_place_bucket(uint64_t key, uint32_t capacity) {
    key ^= key >> 32;
    key *= UINT64_C(0x9E3779B97F4A7C15);
    return (uint32_t)(key ^ (key >> 32)) & (capacity - 1);
}

/* Each bucket contains one-based rows, newest first. Clients with
 * lexical scopes can remove the latest row before its number is reused.
 * The array starts zeroed, with power-of-two capacity, and each pushed
 * row is fresh in 1..capacity. A bucket hit only selects candidates.
 * The client decides exact name equality. */
static inline uint32_t cetta_mam_place_name_head(const CettaMamPlaceName *names,
                                                 uint32_t capacity, uint64_t key) {
    return names[cetta_mam_place_bucket(key, capacity)].bucket;
}

static inline void cetta_mam_place_name_push(CettaMamPlaceName *names, uint32_t capacity,
                                              uint32_t row, uint64_t key) {
    uint32_t bucket = cetta_mam_place_bucket(key, capacity);
    names[row - 1].previous = names[bucket].bucket;
    names[bucket].bucket = row;
}

/* Requires the most recent row in this bucket and the key used to push it. */
static inline void cetta_mam_place_name_pop(CettaMamPlaceName *names, uint32_t capacity,
                                             uint32_t row, uint64_t key) {
    names[cetta_mam_place_bucket(key, capacity)].bucket = names[row - 1].previous;
}

static inline void cetta_mam_place_link(CettaMamPlaceEnv *env, uint32_t row, uint64_t key) {
    cetta_mam_place_name_push(env->names, env->capacity, row, key);
}

static inline bool cetta_mam_place_grow(CettaMamPlaceEnv *env) {
    uint32_t capacity = env->capacity ? 2 * env->capacity : 16;
    if (capacity <= env->capacity || SIZE_MAX / capacity < sizeof(*env->frames)) return false;
    CettaMamPlaceName *names = NULL;
    if (env->index_names && !(names = calloc(capacity, sizeof(*names)))) return false;
    CettaMamPlaceFrame *frames = realloc(env->frames, capacity * sizeof(*frames));
    if (!frames) {
        free(names);
        return false;
    }
    free(env->names);
    env->names = names;
    env->frames = frames;
    env->capacity = capacity;
    if (names)
        for (uint32_t i = 0; i < env->used; ++i)
            cetta_mam_place_link(env, i + 1, frames[i].key);
    return true;
}

/* All keys, including zero, are valid. Positional clients may use the
 * same key for every binder. Failure leaves earlier scopes intact. */
static inline bool cetta_mam_place_extend(CettaMamPlaceEnv *env, CettaMamPlaceScope outer,
                                           uint64_t key, CettaMamPlace value, CettaMamPlaceScope *out) {
    uint32_t parent = cetta_mam_place_row(env, outer);
    if ((outer && !parent) || UINT64_MAX - env->base <= env->used) return false;
    if (env->used == env->capacity && !cetta_mam_place_grow(env)) return false;
    uint32_t row = env->used + 1;
    uint32_t first = parent && parent == env->used ? env->frames[parent - 1].first : row;
    env->frames[env->used++] = (CettaMamPlaceFrame){value, key, parent, first};
    if (env->names) cetta_mam_place_link(env, row, key);
    *out = env->base + row;
    return true;
}

/* Read an entry by value. Any output may be omitted. An index outside
 * a live scope is unbound. A nonzero scope outside the view is invalid. */
static inline CettaMamPlaceResult cetta_mam_place_frame(const CettaMamPlaceEnv *env,
        CettaMamPlaceScope id, CettaMamPlaceScope *outer, uint64_t *key, CettaMamPlace *value) {
    if (!id) return CETTA_MAM_PLACE_UNBOUND;
    uint32_t row = cetta_mam_place_row(env, id);
    if (!row) return CETTA_MAM_PLACE_INVALID;
    const CettaMamPlaceFrame *frame = &env->frames[row - 1];
    if (outer) *outer = frame->outer ? env->base + frame->outer : 0;
    if (key) *key = frame->key;
    if (value) *value = frame->value;
    return CETTA_MAM_PLACE_BOUND;
}

/* A reference beyond the installed arguments still names a variable
 * in the surrounding context. Return its lowered index on a miss. */
static inline CettaMamPlaceResult cetta_mam_place_ancestor(const CettaMamPlaceEnv *env,
        CettaMamPlaceScope id, uint32_t *index, CettaMamPlaceScope *binder) {
    uint32_t row = cetta_mam_place_row(env, id);
    if (id && !row) return CETTA_MAM_PLACE_INVALID;
    while (row) {
        uint32_t first = env->frames[row - 1].first;
        if (*index <= row - first) {
            *binder = env->base + row - *index;
            return CETTA_MAM_PLACE_BOUND;
        }
        *index -= row - first + 1;
        row = env->frames[first - 1].outer;
    }
    return CETTA_MAM_PLACE_UNBOUND;
}

static inline CettaMamPlaceResult cetta_mam_place_resolve(const CettaMamPlaceEnv *env,
        CettaMamPlaceScope id, uint32_t *index, CettaMamPlace *value) {
    CettaMamPlaceScope binder;
    CettaMamPlaceResult r = cetta_mam_place_ancestor(env, id, index, &binder);
    if (r == CETTA_MAM_PLACE_BOUND)
        *value = env->frames[binder - env->base - 1].value;
    return r;
}

/* The innermost binder has index zero. Jump past entire runs, even
 * for a body mentioning a variable far outside the last binder. */
static inline CettaMamPlaceResult cetta_mam_place_index(const CettaMamPlaceEnv *env,
        CettaMamPlaceScope id, uint32_t index, CettaMamPlace *value) {
    return cetta_mam_place_resolve(env, id, &index, value);
}

/* Both the bucket and the scope run from newest to oldest. Intersect
 * them so a binding on a sibling branch never shadows an ancestor. */
static inline CettaMamPlaceResult cetta_mam_place_lookup(const CettaMamPlaceEnv *env,
        CettaMamPlaceScope id, uint64_t key, CettaMamPlace *value) {
    uint32_t row = cetta_mam_place_row(env, id);
    if (!row) return id ? CETTA_MAM_PLACE_INVALID : CETTA_MAM_PLACE_UNBOUND;
    uint32_t candidate = env->names ?
        cetta_mam_place_name_head(env->names, env->capacity, key) : row;
    while (candidate && row) {
        const CettaMamPlaceFrame *frame = &env->frames[candidate - 1];
        if (candidate <= row && frame->key == key) {
            while (row && candidate < env->frames[row - 1].first)
                row = env->frames[env->frames[row - 1].first - 1].outer;
            if (candidate <= row) {
                *value = frame->value;
                return CETTA_MAM_PLACE_BOUND;
            }
        }
        candidate = env->names ? env->names[candidate - 1].previous : frame->outer;
    }
    return CETTA_MAM_PLACE_UNBOUND;
}

/* Never reissue a nonempty scope within this owner's lifetime, even
 * when the same memory and row numbers are reused. Hosts must release
 * or invalidate caches that borrow syntax before recycling the view. */
static inline void cetta_mam_place_env_reset(CettaMamPlaceEnv *env) {
    env->base += env->used;
    env->used = 0;
    if (env->names) memset(env->names, 0, env->capacity * sizeof(*env->names));
}

static inline void cetta_mam_place_env_free(CettaMamPlaceEnv *env) {
    free(env->names);
    free(env->frames);
    env->names = NULL;
    env->frames = NULL;
    env->base += env->used;
    env->used = env->capacity = 0;
}

#endif
