#ifndef CETTA_SHARDED_RENDEZVOUS_H
#define CETTA_SHARDED_RENDEZVOUS_H

#include <pthread.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#ifndef CETTA_SHARDED_RENDEZVOUS_NO_ARENA
#include "atom.h"
#endif

/*
 * Language-agnostic key-partitioned sharded rendezvous table.
 *
 * Keys are hashed by the caller and partitioned across a power-of-two array of
 * cache-line-aligned shards (default 256).  Each shard holds a lazily created
 * arena for buckets and copied keys so idle shards allocate zero arena memory
 * and active shards never call malloc per key.
 *
 * Waiting items link into two intrusive FIFO queues per bucket (`side_a` and
 * `side_b`) via an embedded `CettaRendezvousNode`, incurring zero per-waiter
 * allocation.  Multi-key joins can acquire an arbitrary set of shard locks in
 * canonical ascending deduplicated order via
 * `cetta_sharded_rendezvous_lock_shards` / `_unlock_shards`.
 *
 * ABI / TU-isolation invariant for `CETTA_SHARDED_RENDEZVOUS_NO_ARENA`:
 * Defining `CETTA_SHARDED_RENDEZVOUS_NO_ARENA` omits `Arena` from
 * `CettaShardedRendezvousShard` and adds `key_heap_allocated` to
 * `CettaRendezvousBucket`, changing struct layout and allocation ownership.
 * All operations in this header are `static inline`, and any
 * `CettaShardedRendezvous` instance constructed under
 * `CETTA_SHARDED_RENDEZVOUS_NO_ARENA` MUST remain strictly translation-unit
 * private (never passed across TU boundaries compiled with different settings
 * or embedded by value in a shared header).
 */

#define CETTA_SHARDED_RENDEZVOUS_DEFAULT_SHARDS 256u

typedef struct CettaRendezvousNode CettaRendezvousNode;
struct CettaRendezvousNode {
    CettaRendezvousNode *prev;
    CettaRendezvousNode *next;
};

#define CETTA_RENDEZVOUS_ENTRY(ptr, type, member) \
    ((type *)((char *)(ptr) - offsetof(type, member)))

typedef struct {
    CettaRendezvousNode *head;
    CettaRendezvousNode *tail;
    uint32_t count;
} CettaRendezvousQueue;

static inline void cetta_rendezvous_queue_append(CettaRendezvousQueue *q,
                                                 CettaRendezvousNode *node) {
    node->prev = q->tail;
    node->next = NULL;
    if (q->tail) {
        q->tail->next = node;
    } else {
        q->head = node;
    }
    q->tail = node;
    q->count++;
}

static inline CettaRendezvousNode *cetta_rendezvous_queue_pop(
    CettaRendezvousQueue *q) {
    CettaRendezvousNode *node = q->head;
    if (!node) return NULL;
    q->head = node->next;
    if (q->head) {
        q->head->prev = NULL;
    } else {
        q->tail = NULL;
    }
    node->prev = NULL;
    node->next = NULL;
    if (q->count > 0u) q->count--;
    return node;
}

static inline bool cetta_rendezvous_queue_remove(CettaRendezvousQueue *q,
                                                 CettaRendezvousNode *node) {
    if (!q || !node) return false;
    if (!node->prev && q->head != node) return false;
    if (!node->next && q->tail != node) return false;
    if (node->prev) {
        node->prev->next = node->next;
    } else {
        q->head = node->next;
    }
    if (node->next) {
        node->next->prev = node->prev;
    } else {
        q->tail = node->prev;
    }
    node->prev = NULL;
    node->next = NULL;
    if (q->count > 0u) q->count--;
    return true;
}

static inline bool cetta_rendezvous_queue_is_empty(
    const CettaRendezvousQueue *q) {
    return q->head == NULL;
}

static inline bool cetta_rendezvous_queue_nonempty(
    const CettaRendezvousQueue *q) {
    return q->head != NULL;
}

static inline uint32_t cetta_rendezvous_queue_count(
    const CettaRendezvousQueue *q) {
    return q->count;
}

typedef struct CettaRendezvousBucket CettaRendezvousBucket;
struct CettaRendezvousBucket {
    void *key;
    uint64_t hash;
    CettaRendezvousQueue side_a;
    CettaRendezvousQueue side_b;
    CettaRendezvousBucket *next;
    bool heap_allocated;
#ifdef CETTA_SHARDED_RENDEZVOUS_NO_ARENA
    bool key_heap_allocated;
#endif
};

typedef struct __attribute__((aligned(64))) {
    pthread_mutex_t mutex;
    CettaRendezvousBucket **slots;
    uint32_t cap;
    uint32_t len;
#ifndef CETTA_SHARDED_RENDEZVOUS_NO_ARENA
    Arena arena;
    bool arena_ready;
#endif
    bool has_heap_buckets;
} CettaShardedRendezvousShard;

_Static_assert(sizeof(CettaShardedRendezvousShard) % 64u == 0u,
               "CettaShardedRendezvousShard must be a multiple of cache line size");

typedef struct {
    CettaShardedRendezvousShard *shards;
    uint32_t shard_count;
    uint32_t shard_mask;
    uint32_t shard_rshift;
} CettaShardedRendezvous;

typedef bool (*CettaRendezvousKeyEqFn)(const void *stored_key,
                                       const void *lookup_key,
                                       void *ctx);
#ifndef CETTA_SHARDED_RENDEZVOUS_NO_ARENA
typedef void *(*CettaRendezvousKeyCopyFn)(Arena *arena,
                                          const void *lookup_key,
                                          void *ctx);
#else
typedef void *(*CettaRendezvousKeyCopyFn)(void *unused_alloc,
                                          const void *lookup_key,
                                          void *ctx);
#endif
typedef void (*CettaRendezvousNodeVisitFn)(CettaRendezvousNode *node,
                                           void *user);

static inline bool cetta_sharded_rendezvous_init(CettaShardedRendezvous *table,
                                                 uint32_t shard_count) {
    if (shard_count == 0u)
        shard_count = CETTA_SHARDED_RENDEZVOUS_DEFAULT_SHARDS;
    if ((shard_count & (shard_count - 1u)) != 0u) {
        table->shards = NULL;
        table->shard_count = 0u;
        table->shard_mask = 0u;
        table->shard_rshift = 0u;
        return false;
    }
    size_t bytes = sizeof(CettaShardedRendezvousShard) * (size_t)shard_count;
    if (bytes / sizeof(CettaShardedRendezvousShard) != (size_t)shard_count) {
        table->shards = NULL;
        table->shard_count = 0u;
        table->shard_mask = 0u;
        table->shard_rshift = 0u;
        return false;
    }
    void *mem = aligned_alloc(64u, bytes);
    if (!mem) {
        table->shards = NULL;
        table->shard_count = 0u;
        table->shard_mask = 0u;
        table->shard_rshift = 0u;
        return false;
    }
    memset(mem, 0, bytes);
    table->shards = (CettaShardedRendezvousShard *)mem;
    table->shard_count = shard_count;
    table->shard_mask = shard_count - 1u;
    uint32_t bits = 0u;
    for (uint32_t n = shard_count; n > 1u; n >>= 1u)
        bits++;
    table->shard_rshift = bits > 0u ? (64u - bits) : 0u;
    for (uint32_t i = 0u; i < shard_count; i++) {
        pthread_mutex_init(&table->shards[i].mutex, NULL);
    }
    return true;
}

static inline void cetta_sharded_rendezvous_free(
    CettaShardedRendezvous *table) {
    if (!table->shards) return;
    for (uint32_t i = 0u; i < table->shard_count; i++) {
        CettaShardedRendezvousShard *shard = &table->shards[i];
        if (shard->has_heap_buckets && shard->slots) {
            for (uint32_t slot = 0u; slot < shard->cap; slot++) {
                CettaRendezvousBucket *bucket = shard->slots[slot];
                while (bucket) {
                    CettaRendezvousBucket *next = bucket->next;
#ifdef CETTA_SHARDED_RENDEZVOUS_NO_ARENA
                    if (bucket->key_heap_allocated)
                        free(bucket->key);
#endif
                    if (bucket->heap_allocated)
                        free(bucket);
                    bucket = next;
                }
            }
        }
        free(shard->slots);
#ifndef CETTA_SHARDED_RENDEZVOUS_NO_ARENA
        if (shard->arena_ready)
            arena_free(&shard->arena);
#endif
        pthread_mutex_destroy(&shard->mutex);
    }
    free(table->shards);
    table->shards = NULL;
    table->shard_count = 0u;
    table->shard_mask = 0u;
    table->shard_rshift = 0u;
}

static inline uint32_t cetta_sharded_rendezvous_shard_index(
    const CettaShardedRendezvous *table, uint64_t hash) {
    if (table->shard_mask == 0u) return 0u;
    uint64_t mixed = (hash ^ (hash >> 32)) * UINT64_C(0x9e3779b97f4a7c15);
    return (uint32_t)(mixed >> table->shard_rshift) & table->shard_mask;
}

static inline CettaShardedRendezvousShard *cetta_sharded_rendezvous_shard(
    CettaShardedRendezvous *table, uint64_t hash) {
    return &table->shards[cetta_sharded_rendezvous_shard_index(table, hash)];
}

/*
 * Read-only probe for the bucket matching `key` (prehashed as `hash`) in
 * `shard` while `shard->mutex` is held.  Returns NULL on miss without
 * allocating slots, buckets, or arena storage.
 */
static inline CettaRendezvousBucket *
cetta_sharded_rendezvous_lookup_locked(
    CettaShardedRendezvousShard *shard,
    const void *key,
    uint64_t hash,
    CettaRendezvousKeyEqFn eq_fn,
    void *ctx) {
    if (!shard || !eq_fn || shard->cap == 0u) return NULL;
    uint32_t slot = (uint32_t)hash & (shard->cap - 1u);
    for (CettaRendezvousBucket *bucket = shard->slots[slot]; bucket;
         bucket = bucket->next) {
        if (bucket->hash == hash && eq_fn(bucket->key, key, ctx)) {
            return bucket;
        }
    }
    return NULL;
}

/*
 * Lookup or insert the bucket for `key` (prehashed as `hash`) in `shard`
 * while `shard->mutex` is held.  `eq_fn` and `copy_fn` inline cleanly when
 * passed as static function pointers at the call site.  When `copy_fn` is
 * NULL, `key` is stored directly without initializing `shard->arena`.
 */
static inline CettaRendezvousBucket *
cetta_sharded_rendezvous_get_or_create_locked(
    CettaShardedRendezvousShard *shard,
    const void *key,
    uint64_t hash,
    CettaRendezvousKeyEqFn eq_fn,
    CettaRendezvousKeyCopyFn copy_fn,
    void *ctx) {
    if (!shard || !eq_fn) return NULL;
    CettaRendezvousBucket *existing = cetta_sharded_rendezvous_lookup_locked(
        shard, key, hash, eq_fn, ctx);
    if (existing) return existing;

    if (shard->cap == 0u ||
        ((uint64_t)shard->len + 1u) * 4u > (uint64_t)shard->cap * 3u) {
        if (shard->cap > UINT32_MAX / 2u) return NULL;
        uint32_t new_cap = shard->cap ? shard->cap * 2u : 16u;
        size_t slot_bytes = (size_t)new_cap * sizeof(*shard->slots);
        if (slot_bytes / sizeof(*shard->slots) != (size_t)new_cap) return NULL;
        CettaRendezvousBucket **new_slots = calloc(new_cap, sizeof(*new_slots));
        if (!new_slots) return NULL;
        for (uint32_t i = 0u; i < shard->cap; i++) {
            CettaRendezvousBucket *bucket = shard->slots[i];
            while (bucket) {
                CettaRendezvousBucket *next = bucket->next;
                uint32_t slot = (uint32_t)bucket->hash & (new_cap - 1u);
                bucket->next = new_slots[slot];
                new_slots[slot] = bucket;
                bucket = next;
            }
        }
        free(shard->slots);
        shard->slots = new_slots;
        shard->cap = new_cap;
    }

    CettaRendezvousBucket *bucket = NULL;
    void *stored = NULL;
    bool heap_allocated = false;
#ifdef CETTA_SHARDED_RENDEZVOUS_NO_ARENA
    bool key_heap_allocated = false;
    bucket = calloc(1u, sizeof(*bucket));
    if (!bucket) return NULL;
    heap_allocated = true;
    if (copy_fn) {
        stored = copy_fn(NULL, key, ctx);
        if (!stored) {
            free(bucket);
            return NULL;
        }
        key_heap_allocated = true;
    } else {
        stored = (void *)key;
    }
    shard->has_heap_buckets = true;
#else
    if (copy_fn) {
        if (!shard->arena_ready) {
            if (!arena_try_init_detached(&shard->arena))
                return NULL;
            shard->arena_ready = true;
        }
        bucket = arena_alloc(&shard->arena, sizeof(*bucket));
        stored = bucket ? copy_fn(&shard->arena, key, ctx) : NULL;
        if (!stored) return NULL;
    } else {
        bucket = malloc(sizeof(*bucket));
        if (!bucket) return NULL;
        stored = (void *)key;
        heap_allocated = true;
        shard->has_heap_buckets = true;
    }
#endif

    bucket->key = stored;
    bucket->hash = hash;
    bucket->side_a = (CettaRendezvousQueue){0};
    bucket->side_b = (CettaRendezvousQueue){0};
    bucket->heap_allocated = heap_allocated;
#ifdef CETTA_SHARDED_RENDEZVOUS_NO_ARENA
    bucket->key_heap_allocated = key_heap_allocated;
#endif
    uint32_t slot = (uint32_t)hash & (shard->cap - 1u);
    bucket->next = shard->slots[slot];
    shard->slots[slot] = bucket;
    shard->len++;
    return bucket;
}

/*
 * Sort and deduplicate `shard_indices[0..count-1]` in place, returning the
 * number of distinct shard indices (`<= count`).
 */
static inline uint32_t cetta_sharded_rendezvous_normalize_shards(
    uint32_t *shard_indices, uint32_t count) {
    if (count <= 1u) return count;
    for (uint32_t i = 1u; i < count; i++) {
        uint32_t key = shard_indices[i];
        uint32_t j = i;
        while (j > 0u && shard_indices[j - 1u] > key) {
            shard_indices[j] = shard_indices[j - 1u];
            j--;
        }
        shard_indices[j] = key;
    }
    uint32_t unique = 1u;
    for (uint32_t i = 1u; i < count; i++) {
        if (shard_indices[i] != shard_indices[unique - 1u])
            shard_indices[unique++] = shard_indices[i];
    }
    return unique;
}

/*
 * Acquire the mutexes for `shard_indices[0..count-1]` in canonical ascending
 * deduplicated order for deadlock-free multi-key joins.  Returns `true` on
 * success and writes the deduplicated count to `*out_unique` for
 * `cetta_sharded_rendezvous_unlock_shards`.  Returns `false` without locking
 * any shard if `table` is uninitialized or any index is `>= shard_count`.
 */
static inline bool cetta_sharded_rendezvous_lock_shards(
    CettaShardedRendezvous *table, uint32_t *shard_indices, uint32_t count,
    uint32_t *out_unique) {
    if (out_unique) *out_unique = 0u;
    if (!table || !table->shards || !out_unique ||
        (count > 0u && !shard_indices)) {
        return false;
    }
    if (count == 0u) return true;
    uint32_t unique = cetta_sharded_rendezvous_normalize_shards(
        shard_indices, count);
    if (shard_indices[unique - 1u] >= table->shard_count)
        return false;
    for (uint32_t i = 0u; i < unique; i++) {
        pthread_mutex_lock(&table->shards[shard_indices[i]].mutex);
    }
    *out_unique = unique;
    return true;
}

static inline void cetta_sharded_rendezvous_unlock_shards(
    CettaShardedRendezvous *table, const uint32_t *shard_indices,
    uint32_t unique_count) {
    if (!table || !table->shards || !shard_indices || unique_count == 0u)
        return;
    for (uint32_t i = unique_count; i > 0u; i--) {
        uint32_t idx = shard_indices[i - 1u];
        if (idx < table->shard_count)
            pthread_mutex_unlock(&table->shards[idx].mutex);
    }
}

static inline bool cetta_sharded_rendezvous_has_matched_pair(
    CettaShardedRendezvous *table) {
    bool found = false;
    for (uint32_t s = 0u; s < table->shard_count && !found; s++) {
        CettaShardedRendezvousShard *shard = &table->shards[s];
        pthread_mutex_lock(&shard->mutex);
        for (uint32_t i = 0u; i < shard->cap && !found; i++) {
            for (CettaRendezvousBucket *bucket = shard->slots[i]; bucket;
                 bucket = bucket->next) {
                if (bucket->side_a.head && bucket->side_b.head) {
                    found = true;
                    break;
                }
            }
        }
        pthread_mutex_unlock(&shard->mutex);
    }
    return found;
}

static inline uint64_t cetta_sharded_rendezvous_total_buckets(
    const CettaShardedRendezvous *table) {
    uint64_t total = 0u;
    for (uint32_t s = 0u; s < table->shard_count; s++)
        total += table->shards[s].len;
    return total;
}

/* Quiescent traversal of all parked nodes across both sides of every bucket. */
static inline void cetta_sharded_rendezvous_visit_nodes(
    CettaShardedRendezvous *table,
    CettaRendezvousNodeVisitFn visit_fn,
    void *user) {
    for (uint32_t s = 0u; s < table->shard_count; s++) {
        CettaShardedRendezvousShard *shard = &table->shards[s];
        for (uint32_t i = 0u; i < shard->cap; i++) {
            for (CettaRendezvousBucket *bucket = shard->slots[i]; bucket;
                 bucket = bucket->next) {
                for (CettaRendezvousNode *node = bucket->side_a.head; node;) {
                    CettaRendezvousNode *next = node->next;
                    visit_fn(node, user);
                    node = next;
                }
                for (CettaRendezvousNode *node = bucket->side_b.head; node;) {
                    CettaRendezvousNode *next = node->next;
                    visit_fn(node, user);
                    node = next;
                }
            }
        }
    }
}

static inline void cetta_sharded_rendezvous_clear_queues(
    CettaShardedRendezvous *table) {
    for (uint32_t s = 0u; s < table->shard_count; s++) {
        CettaShardedRendezvousShard *shard = &table->shards[s];
        for (uint32_t i = 0u; i < shard->cap; i++) {
            for (CettaRendezvousBucket *bucket = shard->slots[i]; bucket;
                 bucket = bucket->next) {
                bucket->side_a = (CettaRendezvousQueue){0};
                bucket->side_b = (CettaRendezvousQueue){0};
            }
        }
    }
}

#endif /* CETTA_SHARDED_RENDEZVOUS_H */
