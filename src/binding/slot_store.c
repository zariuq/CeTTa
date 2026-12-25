#include "slot_store_internal.h"
#include "../native_memory.h"

#include <assert.h>
#include <pthread.h>
#include <stdalign.h>
#include <stddef.h>
#include <stdlib.h>
#include <string.h>

#if defined(__SANITIZE_ADDRESS__)
#define SLOT_STORE_ASAN 1
#elif defined(__has_feature)
#if __has_feature(address_sanitizer)
#define SLOT_STORE_ASAN 1
#endif
#endif
#ifdef SLOT_STORE_ASAN
#include <sanitizer/asan_interface.h>
#define SLOT_STORE_POISON(ptr, bytes) ASAN_POISON_MEMORY_REGION((ptr), (bytes))
#define SLOT_STORE_UNPOISON(ptr, bytes) ASAN_UNPOISON_MEMORY_REGION((ptr), (bytes))
#else
#define SLOT_STORE_POISON(ptr, bytes) ((void)(ptr), (void)(bytes))
#define SLOT_STORE_UNPOISON(ptr, bytes) ((void)(ptr), (void)(bytes))
#endif

/* Single-allocation backing slab for one contextual frame's slot storage.
 * `references` sits at offset 0 so `entry->storage_references` continues to
 * identify the slab uniquely (including in relocation tables while retained). */
typedef struct BindingsFrameStorage {
    _Atomic uint32_t references;
    uint32_t cap;
    struct BindingsFrameStorage *next_free;
} BindingsFrameStorage;

_Static_assert(offsetof(BindingsFrameStorage, references) == 0u,
               "BindingsFrameStorage.references must sit at offset 0");

enum {
    BINDINGS_FRAME_STORAGE_ALIGN =
        alignof(BindingValue) > alignof(uint64_t)
            ? alignof(BindingValue) : alignof(uint64_t),
    BINDINGS_FRAME_STORAGE_HEADER =
        (sizeof(BindingsFrameStorage) + BINDINGS_FRAME_STORAGE_ALIGN - 1u) &
        ~(BINDINGS_FRAME_STORAGE_ALIGN - 1u),
    BINDINGS_FRAME_STORAGE_CLASSES = 5u,
};

static const uint32_t k_bindings_frame_storage_class_caps[
    BINDINGS_FRAME_STORAGE_CLASSES] = {4u, 8u, 16u, 32u, 64u};

/* Bounded per-thread retention: worst-case ~460 KiB across all five classes. */
static const uint32_t k_bindings_frame_storage_class_limits[
    BINDINGS_FRAME_STORAGE_CLASSES] = {1024u, 512u, 256u, 64u, 32u};

typedef struct {
    BindingsFrameStorage *head[BINDINGS_FRAME_STORAGE_CLASSES];
    uint32_t len[BINDINGS_FRAME_STORAGE_CLASSES];
    uint32_t scope_depth;
    bool key_registered;
} BindingsFrameStoragePool;

static _Thread_local BindingsFrameStoragePool g_frame_storage_pool;
static pthread_key_t g_frame_storage_pool_key;
static pthread_once_t g_frame_storage_pool_once = PTHREAD_ONCE_INIT;

static inline BindingsFrameStorage *bindings_frame_storage_from_ref(
        _Atomic uint32_t *references) {
    return (BindingsFrameStorage *)(void *)references;
}

static inline size_t bindings_frame_storage_payload_bytes(uint32_t cap) {
    return (size_t)cap * (sizeof(BindingValue) + sizeof(uint64_t));
}

static inline BindingValue *bindings_frame_storage_values(
        BindingsFrameStorage *slab) {
    return slab && slab->cap
        ? (BindingValue *)(void *)((char *)slab + BINDINGS_FRAME_STORAGE_HEADER)
        : NULL;
}

static inline uint64_t *bindings_frame_storage_versions(
        BindingsFrameStorage *slab) {
    return slab && slab->cap
        ? (uint64_t *)(void *)(bindings_frame_storage_values(slab) + slab->cap)
        : NULL;
}

static inline uint32_t bindings_frame_storage_class_for_cap(
        uint32_t needed, uint32_t *rounded_cap_out) {
    if (needed == 0u) {
        *rounded_cap_out = 0u;
        return BINDINGS_FRAME_STORAGE_CLASSES;
    }
    if (needed <= 4u)  { *rounded_cap_out = 4u;  return 0u; }
    if (needed <= 8u)  { *rounded_cap_out = 8u;  return 1u; }
    if (needed <= 16u) { *rounded_cap_out = 16u; return 2u; }
    if (needed <= 32u) { *rounded_cap_out = 32u; return 3u; }
    if (needed <= 64u) { *rounded_cap_out = 64u; return 4u; }
    *rounded_cap_out = needed;
    return BINDINGS_FRAME_STORAGE_CLASSES;
}

static inline uint32_t bindings_frame_storage_exact_class(uint32_t cap) {
    switch (cap) {
    case 4u:  return 0u;
    case 8u:  return 1u;
    case 16u: return 2u;
    case 32u: return 3u;
    case 64u: return 4u;
    default:  return BINDINGS_FRAME_STORAGE_CLASSES;
    }
}

void cetta_bindings_frame_storage_pool_drain(void) {
    BindingsFrameStoragePool *pool = &g_frame_storage_pool;
    for (uint32_t cls = 0u; cls < BINDINGS_FRAME_STORAGE_CLASSES; cls++) {
        BindingsFrameStorage *slab = pool->head[cls];
        pool->head[cls] = NULL;
        pool->len[cls] = 0u;
        while (slab) {
            BindingsFrameStorage *next = slab->next_free;
            if (slab->cap) {
                SLOT_STORE_UNPOISON((char *)slab + BINDINGS_FRAME_STORAGE_HEADER,
                                    bindings_frame_storage_payload_bytes(slab->cap));
            }
            free(slab);
            slab = next;
        }
    }
}

static void bindings_frame_storage_pool_thread_exit(void *unused) {
    (void)unused;
    cetta_bindings_frame_storage_pool_drain();
    g_frame_storage_pool.scope_depth = 0u;
    g_frame_storage_pool.key_registered = false;
}

static void bindings_frame_storage_pool_key_init(void) {
    (void)pthread_key_create(&g_frame_storage_pool_key,
                             bindings_frame_storage_pool_thread_exit);
}

void cetta_bindings_frame_storage_pool_enter(void) {
    BindingsFrameStoragePool *pool = &g_frame_storage_pool;
    if (!pool->key_registered) {
        (void)pthread_once(&g_frame_storage_pool_once,
                           bindings_frame_storage_pool_key_init);
        (void)pthread_setspecific(g_frame_storage_pool_key, (void *)1);
        pool->key_registered = true;
    }
    if (pool->scope_depth < UINT32_MAX)
        pool->scope_depth++;
}

void cetta_bindings_frame_storage_pool_leave(void) {
    BindingsFrameStoragePool *pool = &g_frame_storage_pool;
    if (pool->scope_depth == 0u)
        return;
    pool->scope_depth--;
    if (pool->scope_depth == 0u)
        cetta_bindings_frame_storage_pool_drain();
}

static BindingsFrameStorage *bindings_frame_storage_alloc(
        uint32_t needed, bool *reused_out) {
    if (reused_out)
        *reused_out = false;
    uint32_t cap = 0u;
    uint32_t cls = bindings_frame_storage_class_for_cap(needed, &cap);
    if (cls < BINDINGS_FRAME_STORAGE_CLASSES) {
        BindingsFrameStoragePool *pool = &g_frame_storage_pool;
        BindingsFrameStorage *slab = pool->head[cls];
        if (slab) {
            pool->head[cls] = slab->next_free;
            pool->len[cls]--;
            slab->next_free = NULL;
            SLOT_STORE_UNPOISON((char *)slab + BINDINGS_FRAME_STORAGE_HEADER,
                                bindings_frame_storage_payload_bytes(slab->cap));
            atomic_init(&slab->references, 1u);
            if (reused_out)
                *reused_out = true;
            return slab;
        }
    }
    const size_t stride = sizeof(BindingValue) + sizeof(uint64_t);
    if ((size_t)cap > (SIZE_MAX - BINDINGS_FRAME_STORAGE_HEADER) / stride)
        return NULL;
    size_t total = BINDINGS_FRAME_STORAGE_HEADER + (size_t)cap * stride;
    BindingsFrameStorage *slab = cetta_malloc(total);
    if (!slab)
        return NULL;
    atomic_init(&slab->references, 1u);
    slab->cap = cap;
    slab->next_free = NULL;
    return slab;
}

static void bindings_frame_storage_release(BindingsFrameStorage *slab) {
    if (!slab)
        return;
    BindingsFrameStoragePool *pool = &g_frame_storage_pool;
    uint32_t cls = bindings_frame_storage_exact_class(slab->cap);
    if (pool->scope_depth > 0u &&
        cls < BINDINGS_FRAME_STORAGE_CLASSES &&
        pool->len[cls] < k_bindings_frame_storage_class_limits[cls] &&
        !(cetta_native_memory_limited && cetta_native_memory_limited())) {
        assert(slab->cap == k_bindings_frame_storage_class_caps[cls]);
        SLOT_STORE_POISON((char *)slab + BINDINGS_FRAME_STORAGE_HEADER,
                          bindings_frame_storage_payload_bytes(slab->cap));
        slab->next_free = pool->head[cls];
        pool->head[cls] = slab;
        pool->len[cls]++;
        return;
    }
    free(slab);
}

static void bindings_frame_index_entry_free(
        BindingsFrameIndexEntry *entry);

static void bindings_frame_index_entry_retain(
        BindingsFrameIndexEntry *entry);

static bool bindings_frame_table_reserve(
        BindingsFrameIndex *index, uint32_t needed);

static void bindings_frame_table_relocate(BindingsFrameIndex *index);

static bool bindings_frame_index_spare_reserve(
        BindingsFrameIndex *index, uint32_t needed);

static bool bindings_frame_index_recycle_entry(
        BindingsFrameIndex *index, BindingsFrameIndexEntry *entry);

static bool bindings_frame_index_initialize_entry(
        BindingsFrameIndex *index, BindingsFrameIndexEntry *entry,
        const VarId *source_ids, uint32_t source_len,
        CettaFrameIdentity epoch, BindingsFrameSchema *prepared_schema,
        bool store_empty);

static BindingsFrameIndex *bindings_frame_index_alloc(void);

static bool bindings_frame_index_contains_sources(
        const BindingsFrameIndexEntry *frame,
        const VarId *source_ids, uint32_t source_len);

static BindingsFrameIndex *bindings_frame_index_clone(
        const BindingsFrameIndex *source);

static bool bindings_frame_index_write_slot(
        Bindings *bindings, CettaFrameIdentity epoch, uint32_t slot,
        BindingValue value, uint64_t *version_out,
        bool *authority_moved_out);

static bool bindings_builder_restore_frame_registration_count(
        BindingsBuilder *bb, uint32_t target_len);

/* The bytes a frame's slot arrays of capacity `cap` occupy, kept as a live
 * total and its peak where runtime statistics are built in. */
#if CETTA_BUILD_WITH_RUNTIME_STATS
static _Atomic uint64_t g_bindings_frame_storage_bytes;

static uint64_t bindings_frame_storage_bytes(uint32_t cap) {
    return (uint64_t)cap * (sizeof(BindingValue) + sizeof(uint64_t));
}

static void bindings_frame_storage_account(uint64_t added, uint64_t removed) {
    uint64_t live = added >= removed
        ? atomic_fetch_add_explicit(&g_bindings_frame_storage_bytes,
                                    added - removed, memory_order_relaxed) +
            (added - removed)
        : atomic_fetch_sub_explicit(&g_bindings_frame_storage_bytes,
                                    removed - added, memory_order_relaxed) -
            (removed - added);
    cetta_runtime_stats_set(CETTA_RUNTIME_COUNTER_BINDINGS_FRAME_STORAGE_BYTES,
                            live);
    cetta_runtime_stats_update_max(
        CETTA_RUNTIME_COUNTER_BINDINGS_FRAME_STORAGE_BYTES_PEAK, live);
}
#else
#define bindings_frame_storage_account(added, removed) ((void)0)
#endif

static void bindings_frame_index_entry_free(
        BindingsFrameIndexEntry *entry) {
    if (!entry)
        return;
    if (entry->owns_identity)
        cetta_frame_identity_release(entry->epoch);
    if (entry->schema)
        bindings_frame_schema_release(entry->schema);
    if (entry->storage_references) {
        uint32_t previous = atomic_fetch_sub_explicit(
            entry->storage_references, 1u, memory_order_acq_rel);
        assert(previous > 0u);
        if (previous == 1u) {
            BindingsFrameStorage *slab =
                bindings_frame_storage_from_ref(entry->storage_references);
            assert(slab->cap == entry->cap);
            bindings_frame_storage_account(
                0u, bindings_frame_storage_bytes(entry->cap));
            bindings_frame_storage_release(slab);
        }
    }
    memset(entry, 0, sizeof(*entry));
}

static void bindings_frame_index_entry_retain(
        BindingsFrameIndexEntry *entry) {
    if (!entry || !entry->storage_references)
        return;
    assert(entry->schema);
    if (entry->owns_identity && !cetta_frame_identity_retain(entry->epoch))
        abort();
    bindings_frame_schema_retain(entry->schema);
    uint32_t previous = atomic_fetch_add_explicit(
        entry->storage_references, 1u, memory_order_relaxed);
    assert(previous > 0u && previous < UINT32_MAX);
}

void bindings_frame_index_entry_hold(BindingsFrameIndexEntry *image,
                                     const BindingsFrameIndexEntry *source) {
    assert(image && source && source->storage_references);
    *image = *source;
    bindings_frame_index_entry_retain(image);
}

void bindings_frame_index_entry_drop(BindingsFrameIndexEntry *image) {
    bindings_frame_index_entry_free(image);
}

void bindings_frame_index_entry_share_payload(BindingsFrameIndexEntry *view,
                                              const BindingsFrameIndexEntry *image) {
    assert(view && image && image->storage_references && view->slot_len == image->slot_len);
    BindingsFrameIndexEntry retained = *image;
    retained.owns_identity = false;
    bindings_frame_index_entry_retain(&retained);
    BindingsFrameIndexEntry old = *view;
    old.owns_identity = false;
    view->schema = retained.schema;
    view->storage_references = retained.storage_references;
    view->values = retained.values;
    view->write_version = retained.write_version;
    view->cap = retained.cap;
    bindings_frame_index_entry_free(&old);
}

bool bindings_frame_index_entry_detach(
        BindingsFrameIndexEntry *entry) {
    if (!entry || !entry->storage_references)
        return false;
    uint32_t references = atomic_load_explicit(
        entry->storage_references, memory_order_acquire);
    if (references == 1u)
        return true;
    BindingsFrameStorage *slab =
        bindings_frame_storage_alloc(entry->cap, NULL);
    if (!slab)
        return false;
    BindingValue *values = bindings_frame_storage_values(slab);
    uint64_t *write_version = bindings_frame_storage_versions(slab);
    uint32_t copied = entry->slot_len < entry->cap ? entry->slot_len : entry->cap;
    if (copied > 0u) {
        memcpy(values, entry->values,
               (size_t)copied * sizeof(*values));
        memcpy(write_version, entry->write_version,
               (size_t)copied * sizeof(*write_version));
    }
    if (slab->cap > copied) {
        memset(values + copied, 0,
               (size_t)(slab->cap - copied) * sizeof(*values));
        memset(write_version + copied, 0,
               (size_t)(slab->cap - copied) * sizeof(*write_version));
    }
    bindings_frame_storage_account(bindings_frame_storage_bytes(slab->cap), 0u);
    uint32_t previous = atomic_fetch_sub_explicit(
        entry->storage_references, 1u, memory_order_acq_rel);
    assert(previous > 0u);
    if (previous == 1u) {
        BindingsFrameStorage *old_slab =
            bindings_frame_storage_from_ref(entry->storage_references);
        bindings_frame_storage_account(
            0u, bindings_frame_storage_bytes(old_slab->cap));
        bindings_frame_storage_release(old_slab);
    }
    entry->storage_references = &slab->references;
    entry->values = values;
    entry->write_version = write_version;
    entry->cap = slab->cap;
    cetta_runtime_stats_inc(
        CETTA_RUNTIME_COUNTER_BINDINGS_FRAME_STORAGE_DETACH);
    cetta_runtime_stats_add(
        CETTA_RUNTIME_COUNTER_BINDINGS_FRAME_STORAGE_COPIED_SLOT,
        copied);
    return true;
}

static bool bindings_frame_reserve_value_prefix(
        BindingsFrameIndexEntry *frame, uint32_t needed) {
    if (needed <= frame->cap)
        return true;
    if (!bindings_frame_index_entry_detach(frame))
        return false;
    if (needed <= frame->cap)
        return true;
    uint32_t cap = frame->cap ? frame->cap : 8u;
    while (cap < needed) {
        if (cap > UINT32_MAX / 2u) {
            cap = needed;
            break;
        }
        cap *= 2u;
    }
    BindingsFrameStorage *new_slab = bindings_frame_storage_alloc(cap, NULL);
    if (!new_slab)
        return false;
    BindingValue *values = bindings_frame_storage_values(new_slab);
    uint64_t *versions = bindings_frame_storage_versions(new_slab);
    if (frame->cap) {
        memcpy(values, frame->values, (size_t)frame->cap * sizeof(*values));
        memcpy(versions, frame->write_version, (size_t)frame->cap * sizeof(*versions));
    }
    memset(values + frame->cap, 0,
           (size_t)(new_slab->cap - frame->cap) * sizeof(*values));
    memset(versions + frame->cap, 0,
           (size_t)(new_slab->cap - frame->cap) * sizeof(*versions));
    BindingsFrameStorage *old_slab =
        bindings_frame_storage_from_ref(frame->storage_references);
    assert(atomic_load_explicit(&old_slab->references, memory_order_acquire) == 1u);
    bindings_frame_storage_account(bindings_frame_storage_bytes(new_slab->cap),
                                    bindings_frame_storage_bytes(frame->cap));
    atomic_store_explicit(&old_slab->references, 0u, memory_order_relaxed);
    bindings_frame_storage_release(old_slab);
    frame->storage_references = &new_slab->references;
    frame->values = values;
    frame->write_version = versions;
    frame->cap = new_slab->cap;
    return true;
}

/* Place an entry in the handle table; the caller has reserved room. */
static void bindings_frame_table_insert(
        BindingsFrameIndex *index, BindingsFrameIndexEntry *entry) {
    uint32_t mask = index->handle_table_mask;
    uint32_t slot = bindings_frame_table_home(
        index, cetta_frame_handle(entry->epoch));
    while (index->handle_table[slot])
        slot = (slot + 1u) & mask;
    index->handle_table[slot] = entry;
}

/* Rebuild the table from the owning vector: entry addresses change when
 * `frames` grows, and a removal is cheapest as a rebuild at these sizes. */
static void bindings_frame_table_relocate(BindingsFrameIndex *index) {
    if (!index->handle_table)
        return;
    memset(index->handle_table, 0,
        ((size_t)index->handle_table_mask + 1u) * sizeof(*index->handle_table));
    for (uint32_t i = 0u; i < index->len; i++) {
        if (!cetta_frame_identity_is_none(index->frames[i].epoch))
            bindings_frame_table_insert(index, &index->frames[i]);
    }
}

/* Ensure the table can hold `frames` entries at no more than half load. */
static bool bindings_frame_table_reserve(
        BindingsFrameIndex *index, uint32_t frames) {
    if (!index || frames > CETTA_FRAME_HANDLE_LIMIT)
        return false;
    uint32_t capacity = index->handle_table ? index->handle_table_mask + 1u : 0u;
    if (frames * 2u <= capacity)
        return true;
    uint32_t next = capacity ? capacity : 8u;
    while (next < frames * 2u)
        next *= 2u;
    uint32_t shift = 32u;
    for (uint32_t bits = next; bits > 1u; bits >>= 1u)
        shift--;
    BindingsFrameIndexEntry **table = cetta_malloc(
        (size_t)next * sizeof(*index->handle_table));
    if (!table) return false;
    free(index->handle_table);
    index->handle_table = table;
    index->handle_table_mask = next - 1u;
    index->handle_table_shift = shift;
    bindings_frame_table_relocate(index);
    return true;
}

/* Remove `handle` from the table by backward shift (Knuth's deletion for
 * linear probing): later entries of the same run move down when their home
 * lies at or before the hole, so no tombstones and no rebuild. */
static void bindings_frame_table_remove(
        BindingsFrameIndex *index, uint32_t handle) {
    if (!index->handle_table)
        return;
    uint32_t mask = index->handle_table_mask;
    uint32_t slot = bindings_frame_table_home(index, handle);
    while (index->handle_table[slot] &&
           cetta_frame_handle(index->handle_table[slot]->epoch) != handle)
        slot = (slot + 1u) & mask;
    if (!index->handle_table[slot])
        return;
    uint32_t hole = slot;
    for (uint32_t next = (hole + 1u) & mask; index->handle_table[next];
         next = (next + 1u) & mask) {
        uint32_t home = bindings_frame_table_home(
            index, cetta_frame_handle(index->handle_table[next]->epoch));
        bool stays = hole <= next
            ? (home > hole && home <= next)
            : (home > hole || home <= next);
        if (!stays) {
            index->handle_table[hole] = index->handle_table[next];
            hole = next;
        }
    }
    index->handle_table[hole] = NULL;
}

/* Point the table at `entry` for its handle after the entry moved. */
static void bindings_frame_table_relink(
        BindingsFrameIndex *index, BindingsFrameIndexEntry *entry) {
    uint32_t handle = cetta_frame_handle(entry->epoch);
    uint32_t mask = index->handle_table_mask;
    uint32_t slot = bindings_frame_table_home(index, handle);
    while (index->handle_table[slot] &&
           cetta_frame_handle(index->handle_table[slot]->epoch) != handle)
        slot = (slot + 1u) & mask;
    if (index->handle_table[slot])
        index->handle_table[slot] = entry;
}

static bool bindings_frame_index_spare_reserve(
        BindingsFrameIndex *index, uint32_t needed) {
    if (!index)
        return false;
    if (needed <= index->spare_cap)
        return true;
    uint32_t cap = index->spare_cap ? index->spare_cap * 2u : 8u;
    while (cap < needed) {
        if (cap > UINT32_MAX / 2u)
            return false;
        cap *= 2u;
    }
    if ((size_t)cap > SIZE_MAX / sizeof(*index->spares))
        return false;
    /* Spares only save work, so this request may be refused: a rollback
     * that removes a frame needs no memory. */
    BindingsFrameIndexEntry *spares = realloc(index->spares, (size_t)cap * sizeof(*spares));
    if (!spares) return false;
    index->spares = spares;
    index->spare_cap = cap;
    return true;
}

static bool bindings_frame_index_recycle_entry(
        BindingsFrameIndex *index, BindingsFrameIndexEntry *entry) {
    if (!index || !entry || !entry->storage_references ||
        index->bound_value_count < entry->bound_value_count)
        return false;
    uint32_t handle = cetta_frame_handle(entry->epoch);
    if (bindings_frame_table_lookup(index, handle) != entry)
        return false;
    bindings_frame_table_remove(index, handle);
    index->bound_value_count -= entry->bound_value_count;
    index->private_value_count -= entry->private_value_count;
    if (__builtin_expect(entry->list_carrier_value_count != 0u, 0)) {
        assert(index->list_carrier_value_count >= entry->list_carrier_value_count);
        index->list_carrier_value_count -= entry->list_carrier_value_count;
        entry->list_carrier_value_count = 0u;
    }
    entry->bound_value_count = 0u;
    entry->private_value_count = 0u;
    uint32_t references = atomic_load_explicit(
        entry->storage_references, memory_order_acquire);
    /* Keep up to 16 uniquely owned spares directly on the index so tight
     * push/pop loops (including prepared-schema frames) avoid atomic
     * refcount churn; overflow slabs and released indices return to the
     * O(1) size-classed thread pool. */
    bool keep_in_index_spares =
        references == 1u &&
        (g_frame_storage_pool.scope_depth == 0u ||
         index->spare_len < 16u);
    if (!keep_in_index_spares || !bindings_frame_index_spare_reserve(
            index, index->spare_len + 1u)) {
        bindings_frame_index_entry_free(entry);
        return true;
    }
    if (entry->owns_identity)
        cetta_frame_identity_release(entry->epoch);
    entry->owns_identity = false;
    entry->epoch = CETTA_FRAME_IDENTITY_NONE;
    entry->activation_write_boundary = 0u;
    entry->has_activation_write_boundary = false;
    entry->schema_complete = false;
    entry->rhs_escaped = false;
    entry->lasting = false;
    index->spares[index->spare_len++] = *entry;
    memset(entry, 0, sizeof(*entry));
    return true;
}

static bool bindings_frame_index_initialize_entry(
        BindingsFrameIndex *index, BindingsFrameIndexEntry *entry,
        const VarId *source_ids, uint32_t source_len,
        CettaFrameIdentity epoch, BindingsFrameSchema *prepared_schema,
        bool store_empty) {
    if (!index || !entry || !source_ids || source_len == 0u || cetta_frame_identity_is_none(epoch))
        return false;
    BindingsFrameIndexEntry storage = {0};
    uint32_t initial = source_len < BINDINGS_DIRECT_FRAME_SLOT_CAP
        ? source_len : BINDINGS_DIRECT_FRAME_SLOT_CAP;
    uint32_t spare = index->spare_len;
    while (spare > 0u) {
        spare--;
        if (index->spares[spare].cap < initial)
            continue;
        storage = index->spares[spare];
        index->spare_len--;
        if (spare < index->spare_len) {
            index->spares[spare] =
                index->spares[index->spare_len];
        }
        memset(&index->spares[index->spare_len], 0,
               sizeof(*index->spares));
        cetta_runtime_stats_inc(
            CETTA_RUNTIME_COUNTER_BINDINGS_FRAME_STORAGE_REUSE);
        break;
    }
    if (!storage.storage_references) {
        bool reused_from_pool = false;
        BindingsFrameStorage *slab =
            bindings_frame_storage_alloc(initial, &reused_from_pool);
        if (!slab) return false;
        storage.storage_references = &slab->references;
        storage.values = bindings_frame_storage_values(slab);
        storage.write_version = bindings_frame_storage_versions(slab);
        storage.cap = slab->cap;
        bindings_frame_storage_account(
            bindings_frame_storage_bytes(slab->cap), 0u);
        cetta_runtime_stats_inc(reused_from_pool
            ? CETTA_RUNTIME_COUNTER_BINDINGS_FRAME_STORAGE_REUSE
            : CETTA_RUNTIME_COUNTER_BINDINGS_FRAME_STORAGE_ALLOC);
    }
    if (prepared_schema) {
        if (storage.schema != prepared_schema) {
            bindings_frame_schema_retain(prepared_schema);
            if (storage.schema)
                bindings_frame_schema_release(storage.schema);
            storage.schema = prepared_schema;
        }
    } else {
        if (!storage.schema || storage.schema->cap < source_len ||
            atomic_load_explicit(&storage.schema->references, memory_order_acquire) != 1u) {
            bindings_frame_schema_release(storage.schema);
            storage.schema = bindings_frame_schema_alloc(source_len);
        } else {
            /* A recycled inventory still presents its last activation's
             * variables; the new activation starts with none. */
            for (uint32_t slot = 0u; slot < source_len; slot++)
                storage.schema->spellings[slot] = SYMBOL_ID_NONE;
            memset(storage.schema->name_keys, 0,
                   (size_t)source_len * sizeof(*storage.schema->name_keys));
        }
        if (!storage.schema) { bindings_frame_index_entry_free(&storage); return false; }
        memcpy(storage.schema->source_ids, source_ids,
               (size_t)source_len * sizeof(*storage.schema->source_ids));
        /* A spare has storage capacity, not the new source's presentation.
         * Its old name keys may even point into an already retired arena.
         * Raw inventories learn presentation anew; prepared schemas above
         * keep the caller-supplied presentation. */
        for (uint32_t slot = 0u; slot < source_len; slot++)
            storage.schema->spellings[slot] = SYMBOL_ID_NONE;
        memset(storage.schema->name_keys, 0,
               (size_t)source_len * sizeof(*storage.schema->name_keys));
        bindings_frame_schema_publish(storage.schema, source_len);
    }
    storage.epoch = epoch;
    storage.owns_identity = cetta_frame_identity_retain(epoch);
    storage.bound_value_count = 0u;
    storage.private_value_count = 0u;
    storage.list_carrier_value_count = 0u;
    storage.slot_len = source_len;
    storage.activation_write_boundary = 0u;
    storage.has_activation_write_boundary = false;
    storage.schema_complete = false;
    /* FrameEscapeOccursCheck.openFrame (per-store EscapeClosed invariant):
     * every stored RHS in `bindings` (flat entries and frame slots) registers
     * all of its non-private framed epochs in `bindings->frame_index` via
     * prepare_value_context and sets `rhs_escaped = true` on that store's
     * entry.  On a new entry (`existing == NULL`, so `epoch` is absent from
     * `bindings->frame_index`):
     *   - if `store_empty`, zero bindings exist in this store;
     *   - if `owns_identity`, `epoch` is a live facility-issued (handle, gen)
     *     not present in `bindings->frame_index`, so by EscapeClosed no stored
     *     RHS in this store mentions `epoch` (handle reuse strictly advances
     *     `generation`, any stored mention retains its (handle, gen) in this
     *     index blocking handle reuse, and same-handle collisions are rejected
     *     at bindings_frame_table_lookup);
     *   - otherwise (unowned, hand-crafted, or prematurely released epoch on a
     *     non-empty store), start conservatively escaped (`true`).
     * A value that was stored for good can mention `epoch` although a rollback
     * took its registration back. `keeps_values` stands for all such values. */
    storage.rhs_escaped = !(store_empty || storage.owns_identity);
    storage.lasting = false;
    if (storage.cap > 0u) {
        memset(storage.values, 0,
               (size_t)storage.cap * sizeof(*storage.values));
        memset(storage.write_version, 0,
               (size_t)storage.cap * sizeof(*storage.write_version));
    }
    *entry = storage;
    return true;
}

static BindingsFrameIndex *bindings_frame_index_alloc(void) {
    BindingsFrameIndex *index = cetta_malloc(sizeof(*index));
    if (!index) return NULL;
    atomic_init(&index->references, 1u);
    index->schema_revision = 1u;
    index->write_clock = 0u;
    index->displaced = 0u;
    index->bound_value_count = 0u;
    index->private_value_count = 0u;
    index->list_carrier_value_count = 0u;
    index->max_schema_len = 0u;
    index->frames = NULL;
    index->len = 0u;
    index->cap = 0u;
    index->handle_table = NULL;
    index->handle_table_mask = 0u;
    index->handle_table_shift = 32u;
    index->spares = NULL;
    index->spare_len = 0u;
    index->spare_cap = 0u;
    index->keeps_values = false;
    index->replaces = false;
    return index;
}

void bindings_frame_index_retain(BindingsFrameIndex *index) {
    if (!index)
        return;
    uint32_t previous = atomic_fetch_add_explicit(
        &index->references, 1u, memory_order_relaxed);
    assert(previous > 0u && previous < UINT32_MAX);
}

void bindings_frame_index_release(BindingsFrameIndex *index) {
    if (!index)
        return;
    uint32_t previous = atomic_fetch_sub_explicit(
        &index->references, 1u, memory_order_acq_rel);
    assert(previous > 0u);
    if (previous != 1u)
        return;
    for (uint32_t i = 0u; i < index->len; i++)
        bindings_frame_index_entry_free(&index->frames[i]);
    for (uint32_t i = 0u; i < index->spare_len; i++)
        bindings_frame_index_entry_free(&index->spares[i]);
    free(index->frames);
    free(index->handle_table);
    free(index->spares);
    free(index);
}

bool bindings_frame_index_grow_slots(Bindings *bindings,
        CettaFrameIdentity identity, uint32_t needed) {
    const BindingsFrameIndexEntry *known = bindings_frame_index_find_frame_const(
        bindings->frame_index, identity);
    if (!known || !known->schema->source_ids_contiguous ||
        !var_id_eq(known->schema->source_first_id, var_id_from_base(1u)))
        return false;
    if (needed <= known->slot_len)
        return true;
    if (bindings->frame_index->schema_revision == UINT64_MAX ||
        !bindings_frame_index_detach(bindings))
        return false;
    BindingsFrameIndexEntry *frame = bindings_frame_index_find_frame(
        bindings->frame_index, identity);
    if (!bindings_frame_index_entry_detach(frame))
        return false;
    uint32_t initialized = needed < frame->cap ? needed : frame->cap;
    if (initialized > frame->slot_len) {
        memset(frame->values + frame->slot_len, 0,
            (size_t)(initialized - frame->slot_len) * sizeof(*frame->values));
        memset(frame->write_version + frame->slot_len, 0,
            (size_t)(initialized - frame->slot_len) * sizeof(*frame->write_version));
    }
    frame->slot_len = needed;
    bindings->frame_index->schema_revision++;
    if (bindings->frame_index->max_schema_len < needed)
        bindings->frame_index->max_schema_len = needed;
    return true;
}

static bool bindings_frame_index_contains_sources(
        const BindingsFrameIndexEntry *frame,
        const VarId *source_ids, uint32_t source_len) {
    if (!frame || (source_len > 0u && !source_ids))
        return false;
    if (frame->schema->source_ids_contiguous && var_id_eq(frame->schema->source_first_id, var_id_from_base(1u)))
        return source_len == 0u || (source_ids[0].base >= 1u &&
            source_ids[source_len - 1u].base <= frame->slot_len);
    uint32_t frame_slot = 0u;
    uint32_t source_slot = 0u;
    while (frame_slot < frame->schema->len && source_slot < source_len) {
        if (frame->schema->source_ids[frame_slot].base < source_ids[source_slot].base) {
            frame_slot++;
        } else if (var_id_eq(frame->schema->source_ids[frame_slot], source_ids[source_slot])) {
            frame_slot++;
            source_slot++;
        } else {
            return false;
        }
    }
    return source_slot == source_len;
}

static BindingsFrameIndex *bindings_frame_index_clone(
        const BindingsFrameIndex *source) {
    BindingsFrameIndex *copy = bindings_frame_index_alloc();
    if (!copy) return NULL;
    if (!source)
        return copy;
    copy->schema_revision = source->schema_revision;
    copy->write_clock = source->write_clock;
    copy->displaced = source->displaced;
    copy->bound_value_count = source->bound_value_count;
    copy->private_value_count = source->private_value_count;
    copy->list_carrier_value_count = source->list_carrier_value_count;
    copy->max_schema_len = source->max_schema_len;
    copy->keeps_values = source->keeps_values;
    copy->replaces = source->replaces;
    if (source->len > 0u) {
        copy->frames = cetta_malloc(
            (size_t)source->len * sizeof(*copy->frames));
        if (!copy->frames) { bindings_frame_index_release(copy); return NULL; }
        memset(copy->frames, 0,
               (size_t)source->len * sizeof(*copy->frames));
        copy->cap = source->len;
    }
    for (uint32_t i = 0u; i < source->len; i++) {
        BindingsFrameIndexEntry *to = &copy->frames[i];
        *to = source->frames[i];
        bindings_frame_index_entry_retain(to);
        copy->len++;
    }
    if (!bindings_frame_table_reserve(copy, copy->len)) {
        bindings_frame_index_release(copy); return NULL;
    }
    return copy;
}

bool bindings_frame_index_detach(Bindings *bindings) {
    if (!bindings)
        return false;
    if (!bindings->frame_index) {
        bindings->frame_index = bindings_frame_index_alloc();
        return bindings->frame_index != NULL;
    }
    uint32_t references = atomic_load_explicit(
        &bindings->frame_index->references, memory_order_acquire);
    if (references == 1u)
        return true;
    BindingsFrameIndex *copy = bindings_frame_index_clone(
        bindings->frame_index);
    if (!copy) return false;
    bindings_frame_index_release(bindings->frame_index);
    bindings->frame_index = copy;
    cetta_runtime_stats_inc(
        CETTA_RUNTIME_COUNTER_BINDINGS_FRAME_DIRECTORY_DETACH);
    return true;
}

bool bindings_frame_index_ensure_presentation_slot(
        Bindings *bindings, BindingsFrameRef ref, uint32_t slot,
        VarId id, SymbolId spelling, Atom *name_key) {
    if (!bindings || !bindings->frame_index ||
        !bindings_frame_ref_is_valid(ref) ||
        !cetta_frame_identity_eq(ref.identity, var_epoch_suffix(id))) {
        return false;
    }
    BindingsFrameIndexEntry *frame = bindings_frame_index_find_ref(
        bindings->frame_index, ref);
    if (!frame)
        return false;
    if (bindings_frame_slot_presents(frame, slot, id, spelling, name_key))
        return true;
    if (slot >= frame->slot_len ||
        !var_id_eq(bindings_frame_slot_source_id(frame, slot), var_source_id(id))) {
        return false;
    }
    SymbolId existing_spelling = slot < frame->schema->cap
        ? frame->schema->spellings[slot] : SYMBOL_ID_NONE;
    Atom *existing_key = bindings_frame_slot_name_key(frame, slot);
    if (existing_key && name_key &&
        !atom_eq(existing_key, name_key)) {
        return false;
    }
    bool needs_spelling = existing_spelling == SYMBOL_ID_NONE &&
        spelling != SYMBOL_ID_NONE;
    /* An equal presentation supplies no new information. In particular a
     * temporary matching image must not replace the longer-lived key already
     * attached to this frame; rollback may retire that image immediately. */
    bool needs_key = name_key && !existing_key;
    if (!needs_spelling && !needs_key)
        return true;
    if (!bindings_frame_index_detach(bindings))
        return false;
    frame = bindings_frame_index_find_ref(bindings->frame_index, ref);
    if (!frame || slot >= frame->slot_len ||
        !var_id_eq(bindings_frame_slot_source_id(frame, slot), var_source_id(id)))
        return false;
    BindingsFrameSchema *schema = frame->schema;
    /* Presentation is private while this schema is exclusively owned. Grow
     * geometrically and copy only shared snapshots, rather than copying the
     * entire manufactured-slot extent for every fresh variable binding. */
    if (schema->cap < frame->slot_len ||
        atomic_load_explicit(&schema->references, memory_order_acquire) != 1u) {
        uint32_t capacity = schema->cap ? schema->cap : 1u;
        while (capacity < frame->slot_len) {
            capacity = capacity > UINT32_MAX / 2u
                ? frame->slot_len : capacity * 2u;
        }
        schema = bindings_frame_schema_clone_capacity(frame->schema, capacity);
        if (!schema)
            return false;
        bindings_frame_schema_release(frame->schema);
        frame->schema = schema;
    }
    if (needs_spelling)
        schema->spellings[slot] = spelling;
    if (needs_key)
        schema->name_keys[slot] = name_key;
    if (bindings->frame_index->schema_revision != UINT64_MAX)
        bindings->frame_index->schema_revision++;
    return true;
}

bool bindings_frame_index_ensure_presentation(
        Bindings *bindings, VarId id, SymbolId spelling,
        Atom *name_key) {
    const BindingsFrameIndexEntry *frame = NULL;
    uint32_t slot = 0u;
    if (!bindings_frame_index_find_coordinate(
            bindings, id, &frame, &slot)) {
        return false;
    }
    BindingsFrameRef ref = bindings_frame_ref_from_entry(
        bindings->frame_index, frame);
    return bindings_frame_index_ensure_presentation_slot(
        bindings, ref, slot, id, spelling, name_key);
}

bool bindings_frame_index_replace_slot_version(
        BindingsFrameIndexEntry *frame, uint32_t slot, uint64_t version) {
    if (!frame || slot >= frame->slot_len)
        return false;
    if (bindings_frame_slot_version(frame, slot) == version)
        return true;
    if (!bindings_frame_index_entry_detach(frame) ||
        !bindings_frame_reserve_value_prefix(frame, slot + 1u))
        return false;
    frame->write_version[slot] = version;
    return true;
}

bool bindings_frame_index_replace_slot_value(
        BindingsFrameIndex *index, BindingsFrameIndexEntry *frame,
        uint32_t slot, BindingValue value) {
    if (!index || !frame || slot >= frame->slot_len ||
        !bindings_frame_reserve_value_prefix(frame, slot + 1u))
        return false;
    bool current_bound = frame->values[slot].skeleton != NULL;
    bool replacement_bound = value.skeleton != NULL;
    if (current_bound != replacement_bound) {
        if (replacement_bound) {
            if (frame->bound_value_count == UINT32_MAX ||
                index->bound_value_count == SIZE_MAX) {
                return false;
            }
            frame->bound_value_count++;
            index->bound_value_count++;
        } else {
            if (frame->bound_value_count == 0u ||
                index->bound_value_count == 0u) {
                return false;
            }
            frame->bound_value_count--;
            index->bound_value_count--;
        }
    }
    bool was_private = atom_has_private_variant_vars(frame->values[slot].skeleton);
    bool is_private = atom_has_private_variant_vars(value.skeleton);
    if (was_private != is_private) {
        if (is_private) {
            frame->private_value_count++;
            index->private_value_count++;
        } else {
            assert(frame->private_value_count && index->private_value_count);
            frame->private_value_count--;
            index->private_value_count--;
        }
    }
    if (__builtin_expect(atom_list_carrier_built(), 0)) {
        bool was_carrier = frame->list_carrier_value_count != 0u &&
            binding_value_may_have_list_carrier(frame->values[slot]);
        bool is_carrier = binding_value_may_have_list_carrier(value);
        if (__builtin_expect(was_carrier != is_carrier, 0)) {
            if (is_carrier) {
                frame->list_carrier_value_count++;
                index->list_carrier_value_count++;
            } else {
                assert(frame->list_carrier_value_count && index->list_carrier_value_count);
                frame->list_carrier_value_count--;
                index->list_carrier_value_count--;
            }
        }
    }
    frame->values[slot] = value;
    return true;
}

bool bindings_frame_index_write_resolved_slot(
        Bindings *bindings, BindingsFrameIndexEntry *frame, uint32_t slot,
        BindingValue value, uint64_t *version_out,
        bool *authority_moved_out) {
    if (version_out)
        *version_out = 0u;
    if (authority_moved_out)
        *authority_moved_out = false;
    if (!bindings || !bindings->frame_index || !frame || slot >= frame->slot_len)
        return false;
    bool directory_shared = atomic_load_explicit(
        &bindings->frame_index->references, memory_order_acquire) != 1u;
    bool authority_moved =
        directory_shared ||
        atomic_load_explicit(
            frame->storage_references,
            memory_order_acquire) != 1u;
    if (directory_shared) {
        BindingsFrameRef ref = {.identity = frame->epoch};
        if (!bindings_frame_index_detach(bindings))
            return false;
        frame = bindings_frame_index_find_ref(bindings->frame_index, ref);
        if (!frame || slot >= frame->slot_len)
            return false;
    }
    /* An unshared slab has nothing to detach. */
    if (authority_moved && !bindings_frame_index_entry_detach(frame))
        return false;
    if (bindings->frame_index->write_clock == UINT64_MAX ||
        !bindings_frame_index_replace_slot_value(
            bindings->frame_index, frame, slot, value)) {
        return false;
    }
    uint64_t version = ++bindings->frame_index->write_clock;
    frame->write_version[slot] = version;
    if (version_out)
        *version_out = version;
    if (authority_moved_out)
        *authority_moved_out = authority_moved;
    return true;
}

bool bindings_frame_index_write_slot_ref(
        Bindings *bindings, BindingsFrameRef ref, uint32_t slot,
        BindingValue value, uint64_t *version_out,
        bool *authority_moved_out) {
    BindingsFrameIndexEntry *frame = bindings
        ? bindings_frame_index_find_ref(bindings->frame_index, ref) : NULL;
    return bindings_frame_index_write_resolved_slot(
        bindings, frame, slot, value, version_out, authority_moved_out);
}

BindingsFrameIndexEntry *bindings_frame_index_detach_entry_ref(
        Bindings *bindings, BindingsFrameRef ref) {
    if (!bindings || !bindings->frame_index ||
        !bindings_frame_ref_is_valid(ref) ||
        !bindings_frame_index_detach(bindings))
        return NULL;
    BindingsFrameIndexEntry *frame =
        bindings_frame_index_find_ref(bindings->frame_index, ref);
    return frame && bindings_frame_index_entry_detach(frame) ? frame : NULL;
}

bool bindings_frame_index_fill_slot(
        BindingsFrameIndex *index, BindingsFrameIndexEntry *frame,
        uint32_t slot, BindingValue value) {
    if (!index || !frame || slot >= frame->slot_len || !value.skeleton ||
        bindings_frame_slot_value(frame, slot).skeleton ||
        index->write_clock == UINT64_MAX ||
        !bindings_frame_index_replace_slot_value(index, frame, slot, value))
        return false;
    frame->write_version[slot] = ++index->write_clock;
    return true;
}

static bool bindings_frame_index_write_slot(
        Bindings *bindings, CettaFrameIdentity epoch, uint32_t slot,
        BindingValue value, uint64_t *version_out,
        bool *authority_moved_out) {
    BindingsFrameIndexEntry *frame = bindings && bindings->frame_index
        ? bindings_frame_index_find_frame(bindings->frame_index, epoch)
        : NULL;
    BindingsFrameRef ref = bindings_frame_ref_from_entry(
        bindings ? bindings->frame_index : NULL, frame);
    return bindings_frame_index_write_slot_ref(
        bindings, ref, slot, value, version_out, authority_moved_out);
}

bool bindings_frame_index_record(
        Bindings *bindings, VarId id, BindingValue value) {
    const BindingsFrameIndexEntry *frame = NULL;
    uint32_t slot = 0u;
    return bindings_frame_index_find_coordinate(
               bindings, id, &frame, &slot) &&
        bindings_frame_index_write_slot(
            bindings, var_epoch_suffix(id), slot,
            value, NULL, NULL);
}

bool bindings_frame_index_mark_activation_boundary_ref(
        Bindings *bindings, BindingsFrameRef ref, uint64_t boundary) {
    if (!bindings || !bindings->frame_index ||
        !bindings_frame_ref_is_valid(ref) ||
        !bindings_frame_index_detach(bindings)) {
        return false;
    }
    BindingsFrameIndexEntry *frame = bindings_frame_index_find_ref(
        bindings->frame_index, ref);
    if (!frame)
        return false;
    frame->activation_write_boundary = boundary;
    frame->has_activation_write_boundary = true;
    return true;
}

bool bindings_frame_index_register_kind(
        Bindings *bindings, const VarId *source_ids,
        uint32_t source_len, CettaFrameIdentity epoch, bool schema_complete,
        BindingsFrameSchema *prepared_schema,
        BindingsFrameRef *ref_out,
        bool registration_change_proved) {
    if (ref_out)
        *ref_out = (BindingsFrameRef){0};
    if (!bindings || cetta_frame_identity_is_none(epoch) ||
        (source_len > 0u && !source_ids)) {
        return false;
    }
    if (!prepared_schema) {
        for (uint32_t i = 0u; i < source_len; i++) {
            if (var_id_is_none(source_ids[i]) ||
                !cetta_frame_identity_is_none(var_epoch_suffix(source_ids[i])) ||
                (i > 0u && source_ids[i - 1u].base >= source_ids[i].base)) {
                return false;
            }
        }
    }
    if (source_len == 0u)
        return true;
    cetta_runtime_stats_inc(
        CETTA_RUNTIME_COUNTER_BINDINGS_FRAME_REGISTRATION);
    const BindingsFrameIndexEntry *known_frame = registration_change_proved
        ? NULL
        : bindings_frame_index_find_frame_const(
              bindings->frame_index, epoch);
    if (((prepared_schema && known_frame && known_frame->schema == prepared_schema) ||
         bindings_frame_index_contains_sources(known_frame, source_ids, source_len)) &&
        (!schema_complete || known_frame->schema_complete)) {
        cetta_runtime_stats_inc(
            CETTA_RUNTIME_COUNTER_BINDINGS_FRAME_REGISTRATION_KNOWN);
        if (ref_out) {
            *ref_out = bindings_frame_ref_from_entry(
                bindings->frame_index, known_frame);
        }
        return true;
    }
    if (!bindings_frame_index_detach(bindings))
        return false;
    BindingsFrameIndex *index = bindings->frame_index;
    BindingsFrameIndexEntry *existing = bindings_frame_index_find_frame(index, epoch);
    if (existing) {
        if ((existing->schema_complete || existing->slot_len > existing->schema->len) &&
            !bindings_frame_index_contains_sources(
                existing, source_ids, source_len)) {
            /* An activation with manufactured slots has a fixed inventory.
             * Adding a source-name schema here would renumber live slots.
             * Runtime extension and transport use grow_slots instead. */
            return false;
        }
        if (bindings_frame_index_contains_sources(
                existing, source_ids, source_len)) {
            existing->schema_complete =
                existing->schema_complete || schema_complete;
            cetta_runtime_stats_inc(
                CETTA_RUNTIME_COUNTER_BINDINGS_FRAME_REGISTRATION_KNOWN);
            if (ref_out)
                *ref_out = bindings_frame_ref_from_entry(index, existing);
            return true;
        }
        uint32_t old_slot = 0u;
        uint32_t new_slot = 0u;
        uint32_t merged_len = 0u;
        while (old_slot < existing->schema->len || new_slot < source_len) {
            if (new_slot >= source_len ||
                (old_slot < existing->schema->len &&
                 existing->schema->source_ids[old_slot].base < source_ids[new_slot].base)) {
                old_slot++;
            } else if (old_slot >= existing->schema->len ||
                       source_ids[new_slot].base < existing->schema->source_ids[old_slot].base) {
                new_slot++;
            } else {
                old_slot++;
                new_slot++;
            }
            if (merged_len == UINT32_MAX)
                return false;
            merged_len++;
        }
        if (merged_len == existing->schema->len) {
            cetta_runtime_stats_inc(
                CETTA_RUNTIME_COUNTER_BINDINGS_FRAME_REGISTRATION_KNOWN);
            if (ref_out)
                *ref_out = bindings_frame_ref_from_entry(index, existing);
            return true;
        }

        if (!bindings_frame_index_entry_detach(existing))
            return false;
        if (index->schema_revision == UINT64_MAX)
            return false;

        BindingsFrameSchema *merged_schema = bindings_frame_schema_alloc(merged_len);
        BindingsFrameStorage *merged_slab = merged_schema
            ? bindings_frame_storage_alloc(merged_len, NULL) : NULL;
        if (!merged_schema || !merged_slab) {
            bindings_frame_schema_release(merged_schema);
            if (merged_slab) {
                atomic_store_explicit(&merged_slab->references, 0u,
                                      memory_order_relaxed);
                bindings_frame_storage_release(merged_slab);
            }
            return false;
        }
        VarId *merged_ids = merged_schema->source_ids;
        BindingValue *merged_values = bindings_frame_storage_values(merged_slab);
        uint64_t *merged_versions = bindings_frame_storage_versions(merged_slab);
        old_slot = 0u;
        new_slot = 0u;
        uint32_t merged_slot = 0u;
        while (old_slot < existing->schema->len || new_slot < source_len) {
            if (new_slot >= source_len ||
                (old_slot < existing->schema->len &&
                 existing->schema->source_ids[old_slot].base < source_ids[new_slot].base)) {
                merged_ids[merged_slot++] =
                    existing->schema->source_ids[old_slot++];
            } else if (old_slot >= existing->schema->len ||
                       source_ids[new_slot].base < existing->schema->source_ids[old_slot].base) {
                merged_ids[merged_slot++] = source_ids[new_slot++];
            } else {
                merged_ids[merged_slot++] = source_ids[new_slot];
                old_slot++;
                new_slot++;
            }
        }
        assert(merged_slot == merged_len);
        bindings_frame_schema_publish(merged_schema, merged_len);
        memset(merged_values, 0,
               (size_t)merged_slab->cap * sizeof(*merged_values));
        memset(merged_versions, 0,
               (size_t)merged_slab->cap * sizeof(*merged_versions));
        for (uint32_t slot = 0u; slot < existing->schema->len; slot++) {
            uint32_t low = 0u;
            uint32_t high = merged_len;
            VarId source_id = existing->schema->source_ids[slot];
            while (low < high) {
                uint32_t middle = low + (high - low) / 2u;
                if (merged_ids[middle].base < source_id.base)
                    low = middle + 1u;
                else
                    high = middle;
            }
            assert(low < merged_len && var_id_eq(merged_ids[low], source_id));
            merged_values[low] = bindings_frame_slot_value(existing, slot);
            merged_versions[low] = bindings_frame_slot_version(existing, slot);
            merged_schema->spellings[low] =
                existing->schema->spellings[slot];
            merged_schema->name_keys[low] =
                existing->schema->name_keys[slot];
        }
        if (prepared_schema) {
            for (uint32_t slot = 0u; slot < prepared_schema->len; slot++) {
                uint32_t merged_position = 0u;
                if (!bindings_frame_schema_find_slot(
                        merged_schema,
                        prepared_schema->source_ids[slot],
                        &merged_position)) {
                    continue;
                }
                if (merged_schema->spellings[merged_position] ==
                        SYMBOL_ID_NONE) {
                    merged_schema->spellings[merged_position] =
                        prepared_schema->spellings[slot];
                }
                if (!merged_schema->name_keys[merged_position]) {
                    merged_schema->name_keys[merged_position] =
                        prepared_schema->name_keys[slot];
                }
            }
        }
        bindings_frame_schema_release(existing->schema);
        BindingsFrameStorage *old_slab =
            bindings_frame_storage_from_ref(existing->storage_references);
        assert(atomic_load_explicit(&old_slab->references, memory_order_acquire) == 1u);
        bindings_frame_storage_account(bindings_frame_storage_bytes(merged_slab->cap),
                                       bindings_frame_storage_bytes(existing->cap));
        atomic_store_explicit(&old_slab->references, 0u, memory_order_relaxed);
        bindings_frame_storage_release(old_slab);
        existing->schema = merged_schema;
        existing->storage_references = &merged_slab->references;
        existing->values = merged_values;
        existing->write_version = merged_versions;
        existing->cap = merged_slab->cap;
        existing->slot_len = merged_len;
        existing->schema_complete = schema_complete;
        if (index->max_schema_len < merged_len)
            index->max_schema_len = merged_len;
        index->schema_revision++;
        cetta_runtime_stats_inc(
            CETTA_RUNTIME_COUNTER_BINDINGS_FRAME_REGISTRATION_EXTENDED);
        if (ref_out)
            *ref_out = bindings_frame_ref_from_entry(index, existing);
        return true;
    }
    uint32_t handle = cetta_frame_handle(epoch);
    if (bindings_frame_table_lookup(index, handle) ||
        index->schema_revision == UINT64_MAX ||
        !bindings_frame_table_reserve(index, index->len + 1u))
        return false;
    if (index->len == index->cap) {
        uint32_t capacity = index->cap ? index->cap * 2u : 8u;
        if (capacity < index->cap ||
            (size_t)capacity > SIZE_MAX / sizeof(*index->frames))
            return false;
        BindingsFrameIndexEntry *frames = cetta_realloc(index->frames,
            (size_t)capacity * sizeof(*index->frames));
        if (!frames) return false;
        index->frames = frames;
        index->cap = capacity;
        bindings_frame_table_relocate(index);
    }
    BindingsFrameIndexEntry *frame = &index->frames[index->len];
    memset(frame, 0, sizeof(*frame));
    bool store_empty = bindings->len == 0u && index->bound_value_count == 0u;
    if (!bindings_frame_index_initialize_entry(
            index, frame, source_ids, source_len, epoch, prepared_schema,
            store_empty))
        return false;
    frame->schema_complete = schema_complete;
    if (index->max_schema_len < frame->schema->len)
        index->max_schema_len = frame->schema->len;
    index->len++;
    bindings_frame_table_insert(index, frame);
    index->schema_revision++;
    cetta_runtime_stats_update_max(
        CETTA_RUNTIME_COUNTER_BINDINGS_FRAME_COUNT_PEAK,
        index->len);
    cetta_runtime_stats_inc(
        CETTA_RUNTIME_COUNTER_BINDINGS_FRAME_REGISTRATION_NEW);
    if (ref_out)
        *ref_out = bindings_frame_ref_from_entry(index, frame);
    return true;
}

bool bindings_frame_index_register(
        Bindings *bindings, const VarId *source_ids,
        uint32_t source_len, CettaFrameIdentity epoch) {
    return bindings_frame_index_register_kind(
        bindings, source_ids, source_len, epoch, false, NULL, NULL,
        false);
}

/* Imported writes are merged in the recipient's chronology. Keep its clock
 * past both histories before stamping those writes. A newly admitted frame
 * also brings its activation boundary and unbound-slot history; an existing
 * activation keeps its own boundary. */
static bool bindings_frame_index_merge_lineage(
        Bindings *destination, const BindingsFrameIndexEntry *source,
        uint64_t source_clock, bool new_frame) {
    if (!destination || !destination->frame_index || !source)
        return false;
    if ((new_frame || destination->frame_index->write_clock < source_clock) &&
        !bindings_frame_index_detach(destination))
        return false;
    if (destination->frame_index->write_clock < source_clock)
        destination->frame_index->write_clock = source_clock;
    if (!new_frame)
        return true;
    BindingsFrameIndexEntry *target = bindings_frame_index_find_frame(
        destination->frame_index, source->epoch);
    if (!target || !bindings_frame_index_entry_detach(target))
        return false;
    target->rhs_escaped = source->rhs_escaped;
    target->activation_write_boundary = source->activation_write_boundary;
    target->has_activation_write_boundary = source->has_activation_write_boundary;
    for (uint32_t slot = 0u; slot < source->slot_len; slot++) {
        uint32_t target_slot = 0u;
        if (!bindings_frame_index_find_slot(target,
                bindings_frame_slot_source_id(source, slot), &target_slot))
            return false;
        if (!bindings_frame_index_replace_slot_version(
                target, target_slot, bindings_frame_slot_version(source, slot)))
            return false;
    }
    return true;
}

/* A frame numbered from its first identifier names each slot past its schema
 * by its position.  A receiving frame that names its slots by a schema of its
 * own cannot grow by position; it takes the source's slots by those names,
 * presented as the source presents them.  The schema of those names: */
static BindingsFrameSchema *bindings_frame_positional_schema(
        const BindingsFrameIndexEntry *frame) {
    if (!frame->schema->source_ids_contiguous ||
        !var_id_eq(frame->schema->source_first_id, var_id_from_base(1u)) ||
        frame->slot_len <= frame->schema->len ||
        (size_t)frame->slot_len > SIZE_MAX / sizeof(VarId))
        return NULL;
    VarId *ids = cetta_malloc((size_t)frame->slot_len * sizeof(*ids));
    if (!ids)
        return NULL;
    for (uint32_t slot = 0u; slot < frame->slot_len; slot++)
        ids[slot] = bindings_frame_slot_source_id(frame, slot);
    BindingsFrameSchema *schema = bindings_frame_schema_new(ids, frame->slot_len);
    free(ids);
    if (!schema)
        return NULL;
    for (uint32_t slot = 0u; slot < frame->slot_len; slot++) {
        schema->spellings[slot] = bindings_frame_slot_spelling(frame, slot);
        schema->name_keys[slot] = bindings_frame_slot_name_key(frame, slot);
    }
    return schema;
}

static bool bindings_frame_index_register_positional_slots(
        Bindings *destination, const BindingsFrameIndexEntry *frame) {
    BindingsFrameSchema *schema = bindings_frame_positional_schema(frame);
    if (!schema)
        return false;
    bool registered = bindings_frame_index_register_kind(
        destination, schema->source_ids, schema->len, frame->epoch,
        frame->schema_complete, schema, NULL, false);
    bindings_frame_schema_release(schema);
    return registered;
}

bool bindings_frame_index_merge_schemas(
    Bindings *destination, const Bindings *source) {
    if (!destination || !source)
        return false;
    if (!source->frame_index || source->frame_index->len == 0u)
        return true;
    for (uint32_t i = 0u; i < source->frame_index->len; i++) {
        const BindingsFrameIndexEntry *frame =
            &source->frame_index->frames[i];
        bool new_frame = !bindings_frame_index_find_frame_const(
            destination->frame_index, frame->epoch);
        if (!bindings_frame_index_register_kind(
                destination, frame->schema->source_ids, frame->schema->len,
                frame->epoch, frame->schema_complete, frame->schema, NULL,
                false) ||
            (frame->slot_len > frame->schema->len &&
             !bindings_frame_index_grow_slots(destination, frame->epoch, frame->slot_len) &&
             !bindings_frame_index_register_positional_slots(destination, frame))) {
            return false;
        }
        if (!bindings_frame_index_merge_lineage(destination, frame,
                source->frame_index->write_clock, new_frame))
            return false;
    }
    return true;
}

bool bindings_register_contextual_frame(
        Bindings *bindings, const VarId *source_ids,
        uint32_t source_len, CettaFrameIdentity epoch) {
    return bindings_frame_index_register(
        bindings, source_ids, source_len, epoch);
}

bool bindings_register_complete_contextual_frame(
        Bindings *bindings, const VarId *source_ids,
        uint32_t source_len, CettaFrameIdentity epoch) {
    return bindings_frame_index_register_kind(
        bindings, source_ids, source_len, epoch, true, NULL, NULL,
        false);
}

bool bindings_register_complete_frame_schema(
        Bindings *bindings, BindingsFrameSchema *schema, CettaFrameIdentity epoch) {
    return schema && bindings_frame_index_register_kind(
        bindings, schema->source_ids, schema->len, epoch, true, schema, NULL,
        false);
}

bool bindings_builder_register_frame_kind(
        BindingsBuilder *builder, const VarId *source_ids,
        uint32_t source_len, CettaFrameIdentity epoch, bool schema_complete,
        BindingsFrameSchema *prepared_schema,
        BindingsFrameRef *ref_out) {
    if (ref_out)
        *ref_out = (BindingsFrameRef){0};
    if (!builder || cetta_frame_identity_is_none(epoch) ||
        (source_len > 0u && !source_ids)) {
        return false;
    }
    if (!prepared_schema) {
        for (uint32_t i = 0u; i < source_len; i++) {
            if (var_id_is_none(source_ids[i]) ||
                !cetta_frame_identity_is_none(var_epoch_suffix(source_ids[i])) ||
                (i > 0u && source_ids[i - 1u].base >= source_ids[i].base)) {
                return false;
            }
        }
    }
    const BindingsFrameIndexEntry *known =
        bindings_frame_index_find_frame_const(
            builder->current.frame_index, epoch);
    bool changes = source_len > 0u &&
        !((((prepared_schema && known &&
             known->schema == prepared_schema) ||
            bindings_frame_index_contains_sources(
                known, source_ids, source_len)) &&
           (!schema_complete || (known && known->schema_complete))));
    if (!changes) {
        if (source_len == 0u)
            return true;
        cetta_runtime_stats_inc(
            CETTA_RUNTIME_COUNTER_BINDINGS_FRAME_REGISTRATION);
        cetta_runtime_stats_inc(
            CETTA_RUNTIME_COUNTER_BINDINGS_FRAME_REGISTRATION_KNOWN);
        if (ref_out) {
            *ref_out = bindings_frame_ref_from_entry(
                builder->current.frame_index, known);
        }
        return !ref_out || bindings_frame_ref_is_valid(*ref_out);
    }
    if (builder->frame_registration_undo_len == UINT32_MAX ||
        builder->trail_len == UINT32_MAX ||
        !bindings_builder_trail_reserve(
            builder, builder->trail_len + 1u) ||
        (bindings_prime_present(&builder->current) &&
         (builder->prime_trail_len == UINT32_MAX ||
          !bindings_builder_prime_trail_reserve(
              builder, builder->prime_trail_len + 1u)))) {
        return false;
    }
    if (builder->frame_registration_undo_len ==
            builder->frame_registration_undo_cap) {
        uint32_t cap = builder->frame_registration_undo_cap
            ? builder->frame_registration_undo_cap * 2u : 8u;
        if (cap < builder->frame_registration_undo_cap ||
            (size_t)cap >
                SIZE_MAX / sizeof(*builder->frame_registration_undo)) {
            return false;
        }
        BindingsFrameRegistrationUndoEntry *grown =
            builder->frame_registration_undo
                ? cetta_realloc(
                      builder->frame_registration_undo,
                      (size_t)cap *
                          sizeof(*builder->frame_registration_undo))
                : cetta_malloc(
                      (size_t)cap *
                          sizeof(*builder->frame_registration_undo));
        if (!grown) return false;
        builder->frame_registration_undo = grown;
        builder->frame_registration_undo_cap = cap;
    }
    uint32_t undo_start = builder->frame_registration_undo_len;
    BindingsFrameRegistrationUndoEntry undo = {
        .epoch = epoch,
        .trail_mark = builder->trail_len,
        .previous_schema = known ? known->schema : NULL,
        .frame_existed = known != NULL,
        .previous_schema_complete = known && known->schema_complete,
        .previous_slot_len = known ? known->slot_len : 0u,
    };
    bindings_frame_schema_retain(undo.previous_schema);
    builder->frame_registration_undo[
        builder->frame_registration_undo_len++] = undo;
    if (!bindings_frame_index_register_kind(
            &builder->current, source_ids, source_len, epoch,
            schema_complete, prepared_schema, ref_out, true)) {
        /* Registration may fail after publishing an extended schema (for
         * example at the monotone-version boundary). Restore through the
         * same inverse record used by branch rollback, rather than leaving
         * a partially changed frame directory behind. */
        (void)bindings_builder_restore_frame_registration_count(
            builder, undo_start);
        return false;
    }
    builder->frame_registration_save_barrier = true;
    return true;
}

bool bindings_builder_register_frame(
        BindingsBuilder *builder, const VarId *source_ids,
        uint32_t source_len, CettaFrameIdentity epoch) {
    return bindings_builder_register_frame_kind(
        builder, source_ids, source_len, epoch, false, NULL, NULL);
}

bool bindings_builder_register_frame_schema(
        BindingsBuilder *builder, BindingsFrameSchema *schema,
        CettaFrameIdentity epoch) {
    return schema && bindings_builder_register_frame_kind(
        builder, schema->source_ids, schema->len, epoch, false, schema, NULL);
}

bool bindings_builder_register_complete_frame_schema(
        BindingsBuilder *builder, BindingsFrameSchema *schema,
        CettaFrameIdentity epoch) {
    return schema && bindings_builder_register_frame_kind(
        builder, schema->source_ids, schema->len, epoch, true, schema, NULL);
}

bool bindings_builder_register_complete_frame_schema_ref(
        BindingsBuilder *builder, BindingsFrameSchema *schema,
        CettaFrameIdentity epoch, BindingsFrameRef *ref_out) {
    return schema && ref_out && bindings_builder_register_frame_kind(
        builder, schema->source_ids, schema->len, epoch, true, schema,
        ref_out);
}

bool bindings_builder_register_contextual_frame(
        BindingsBuilder *builder, const VarId *source_ids,
        uint32_t source_len, CettaFrameIdentity epoch) {
    return bindings_builder_register_frame(
        builder, source_ids, source_len, epoch);
}

static bool bindings_builder_merge_frame_by_growth(
        BindingsBuilder *builder, const BindingsFrameIndexEntry *frame) {
    const BindingsFrameIndexEntry *known =
        bindings_frame_index_find_frame_const(
            builder->current.frame_index, frame->epoch);
    /* Only the fixed-inventory refusal is answered by growth. */
    if (!known || !known->schema->source_ids_contiguous ||
        !var_id_eq(known->schema->source_first_id, var_id_from_base(1u)) ||
        !(known->schema_complete ||
          known->slot_len > known->schema->len))
        return false;
    uint32_t needed = frame->schema->source_ids_contiguous &&
                              var_id_eq(frame->schema->source_first_id, var_id_from_base(1u))
                          ? frame->slot_len : 0u;
    for (uint32_t id = 0u; id < frame->schema->len; id++) {
        VarId source_id = frame->schema->source_ids[id];
        if (source_id.base > UINT32_MAX)
            return false;
        if ((uint32_t)source_id.base > needed)
            needed = (uint32_t)source_id.base;
    }
    return bindings_frame_index_grow_slots(
        &builder->current, frame->epoch, needed);
}

/* A receiving frame whose slots extend past its named schema numbers every
 * slot contiguously from the first source identifier, so a new name schema
 * would renumber live slots.  Those slots already denote the contiguous source
 * identifiers; a source frame's names extend them by growth instead. */
static bool bindings_frame_merge_slot_extent(
        const BindingsFrameIndexEntry *known,
        const BindingsFrameIndexEntry *frame, uint32_t *needed) {
    if (!known || known->slot_len <= known->schema->len ||
        !known->schema->source_ids_contiguous ||
        !var_id_eq(known->schema->source_first_id, var_id_from_base(1u)))
        return false;
    uint32_t extent = frame->schema->source_ids_contiguous &&
            var_id_eq(frame->schema->source_first_id, var_id_from_base(1u))
        ? frame->slot_len : 0u;
    for (uint32_t k = 0u; k < frame->schema->len; k++) {
        VarId id = frame->schema->source_ids[k];
        if (var_id_is_none(id) || id.base > UINT32_MAX)
            return false;
        if ((uint32_t)id.base > extent)
            extent = (uint32_t)id.base;
    }
    *needed = extent;
    return true;
}

static bool bindings_builder_register_positional_slots(
        BindingsBuilder *builder, const BindingsFrameIndexEntry *frame) {
    BindingsFrameSchema *schema = bindings_frame_positional_schema(frame);
    if (!schema)
        return false;
    bool registered = bindings_builder_register_frame_kind(
        builder, schema->source_ids, schema->len, frame->epoch,
        frame->schema_complete, schema, NULL);
    bindings_frame_schema_release(schema);
    return registered;
}

bool bindings_builder_merge_frame_schemas(
        BindingsBuilder *builder, const Bindings *source) {
    if (!builder || !source)
        return false;
    if (source->frame_index) {
        for (uint32_t index = 0u;
             index < source->frame_index->len; index++) {
            const BindingsFrameIndexEntry *frame =
                &source->frame_index->frames[index];
            const BindingsFrameIndexEntry *existing =
                bindings_frame_index_find_frame_const(
                    builder->current.frame_index, frame->epoch);
            uint32_t needed = 0u;
            if (bindings_frame_merge_slot_extent(existing, frame, &needed)) {
                if (!bindings_frame_index_grow_slots(
                        &builder->current, frame->epoch, needed))
                    return false;
                if (!bindings_frame_index_merge_lineage(&builder->current,
                        frame, source->frame_index->write_clock, false))
                    return false;
                continue;
            }
            bool frame_existed = existing != NULL;
            if (!bindings_builder_register_frame_kind(
                    builder, frame->schema->source_ids,
                    frame->schema->len, frame->epoch,
                    frame->schema_complete, frame->schema, NULL)) {
                /* Refused because the frame grew slots past its schema.  A
                 * contiguous frame names each slot by its position, the grown
                 * ones too, so the image's identifiers join it by growing it
                 * (transport uses grow_slots, as the registration rule says);
                 * a schema of the image's own would renumber them. */
                if (!bindings_builder_merge_frame_by_growth(
                        builder, frame))
                    return false;
                if (!bindings_frame_index_merge_lineage(&builder->current,
                        frame, source->frame_index->write_clock, false))
                    return false;
                continue;
            }
            if (frame->slot_len > frame->schema->len &&
                !bindings_frame_index_grow_slots(
                    &builder->current, frame->epoch, frame->slot_len) &&
                !bindings_builder_register_positional_slots(builder, frame)) {
                return false;
            }
            if (!bindings_frame_index_merge_lineage(&builder->current, frame,
                    source->frame_index->write_clock, !frame_existed))
                return false;
        }
    }
    return true;
}

/* A manufacture frame holds slots 1.. of one spelling.  Its one-slot
 * inventory is immutable (presentation changes copy a shared schema), so one
 * published copy serves every registration, including the re-registration
 * after each rollback that undid the previous one. */
static BindingsFrameSchema *bindings_manufacture_schema(SymbolId spelling) {
    static _Atomic(BindingsFrameSchema *) published = NULL;
    BindingsFrameSchema *schema =
        atomic_load_explicit(&published, memory_order_acquire);
    if (schema)
        return schema->spellings[0] == spelling ? schema : NULL;
    VarId first = var_id_from_base(1u);
    BindingsFrameSchema *fresh = bindings_frame_schema_new(&first, 1u);
    if (!fresh)
        return NULL;
    fresh->spellings[0] = spelling;
    BindingsFrameSchema *expected = NULL;
    if (!atomic_compare_exchange_strong_explicit(
            &published, &expected, fresh,
            memory_order_acq_rel, memory_order_acquire)) {
        bindings_frame_schema_release(fresh);
        return expected->spellings[0] == spelling ? expected : NULL;
    }
    return fresh;
}

Atom *bindings_builder_new_variable(BindingsBuilder *builder, Arena *arena,
                                    CettaFrameIdentity identity) {
    if (!builder || !arena || cetta_frame_identity_is_none(identity))
        return NULL;
    const BindingsFrameIndexEntry *frame = bindings_frame_index_find_frame_const(
        builder->current.frame_index, identity);
    if (frame && (!frame->schema->source_ids_contiguous ||
                  !var_id_eq(frame->schema->source_first_id, var_id_from_base(1u))))
        return NULL;
    uint32_t slot = 0u;
    if (!cetta_frame_identity_new_slot(identity, frame ? frame->slot_len : 0u, &slot))
        return NULL;
    Atom *variable = atom_var_with_spelling(
        arena, g_builtin_syms.petta_machine_spelling,
        var_epoch_id(var_id_from_base(slot), identity));
    if (!variable)
        return NULL;
    if (!frame) {
        VarId first = var_id_from_base(1u);
        BindingsFrameSchema *shared = bindings_manufacture_schema(
            atom_symbol_current_id(variable));
        BindingsFrameSchema *schema = shared;
        if (!schema) {
            schema = bindings_frame_schema_new(&first, 1u);
            if (!schema)
                return NULL;
            schema->spellings[0] = atom_symbol_current_id(variable);
        }
        bool installed = bindings_builder_register_frame_kind(
            builder, &first, 1u, identity, false, schema, NULL);
        if (!shared)
            bindings_frame_schema_release(schema);
        if (!installed)
            return NULL;
    }
    return bindings_frame_index_grow_slots(&builder->current, identity, slot)
        ? variable : NULL;
}

/*
 * An image that does not run an activation registers only the identifiers it
 * holds.  The dense inventory of a frame belongs to the builder that mints its
 * slots (`bindings_builder_frame_index_ensure_id`); copying that whole extent
 * into every published or projected image is what made each answer own the
 * root activation's entire hole inventory.  A sparse schema here is the
 * captured projection of the frame: correct for every lookup the image can
 * make, and proportional to what the image references.
 */
bool bindings_frame_index_ensure_id(
        Bindings *bindings, VarId id) {
    if (!bindings || var_id_is_none(id))
        return false;
    CettaFrameIdentity epoch = var_epoch_suffix(id);
    if (cetta_frame_identity_is_none(epoch) || bindings_frame_index_owns_id(bindings, id))
        return true;
    VarId source_id = var_source_id(id);
    if (bindings_frame_index_grow_slots(bindings, epoch, (uint32_t)source_id.base))
        return true;
    return bindings_frame_index_register(
        bindings, &source_id, 1u, epoch);
}

bool bindings_builder_frame_index_ensure_id(
        BindingsBuilder *builder, VarId id) {
    if (!builder || var_id_is_none(id))
        return false;
    CettaFrameIdentity epoch = var_epoch_suffix(id);
    if (cetta_frame_identity_is_none(epoch) ||
        bindings_frame_index_owns_id(&builder->current, id)) {
        return true;
    }
    VarId source_id = var_source_id(id);
    /* A slot beyond the entry was issued after the entry was sized, and an
     * allocator's slots are bound roughly in the order it issues them.  Size
     * the entry to everything issued so far, as registration below does, so
     * one growth serves the whole block an activation took, not one bind. */
    uint32_t extent = 0u;
    bool issued = cetta_frame_identity_slot_count(epoch, &extent) &&
        source_id.base <= extent;
    if (bindings_frame_index_grow_slots(&builder->current, epoch,
            issued ? extent : (uint32_t)source_id.base))
        return true;
    if (issued) {
        BindingsFrameSchema *schema = bindings_frame_schema_dense(extent);
        if (!schema)
            return false;
        bool registered = bindings_builder_register_frame_kind(
            builder, schema->source_ids, extent, epoch, false, schema, NULL);
        bindings_frame_schema_release(schema);
        return registered;
    }
    return bindings_builder_register_frame(
        builder, &source_id, 1u, epoch);
}

bool bindings_builder_restore_frame_values(
        BindingsBuilder *bb, uint32_t trail_mark) {
    if (!bb)
        return false;
    if (!bb->frame_undo_len || bb->frame_undo[bb->frame_undo_len - 1u].trail_mark < trail_mark)
        return true;
    /* Only the values change in this pass. The directory and the slot
     * inventory remain fixed until registration rollback. Obtain a
     * writable directory once and reuse each consecutive frame. */
    if (!bb->current.frame_index || !bindings_frame_index_detach(&bb->current))
        return false;
    BindingsFrameIndex *index = bb->current.frame_index;
    BindingsFrameIndexEntry *frame = NULL;
    while (bb->frame_undo_len) {
        const BindingsFrameUndoEntry *undo = &bb->frame_undo[bb->frame_undo_len - 1u];
        if (undo->trail_mark < trail_mark)
            break;
        if (undo->written_write_version == 0u) { /* forgotten */
            --bb->frame_undo_len;
            continue;
        }
        if (!frame || !cetta_frame_identity_eq(frame->epoch, undo->frame_ref.identity)) {
            frame = bindings_frame_index_find_ref(index, undo->frame_ref);
            if (!frame || !bindings_frame_index_entry_detach(frame))
                return false;
        }
        uint32_t slot = undo->slot;
        /* Extending a sparse inventory can move the saved coordinate. */
        if ((slot >= frame->slot_len ||
             bindings_frame_slot_source_id(frame, slot).base != undo->source_id) &&
            !bindings_frame_index_find_slot(frame, var_id_from_base(undo->source_id), &slot))
            return false;
        /* A content written for good after this one has a later version. */
        uint64_t version = bindings_frame_slot_version(frame, slot);
        if ((frame->lasting ? version < undo->written_write_version
                            : version != undo->written_write_version) ||
            !bindings_frame_index_replace_slot_value(index, frame, slot, undo->previous_value))
            return false;
        if (undo->previous_value.skeleton && atom_has_vars(undo->previous_value.skeleton))
            index->displaced++;
        frame->write_version[slot] = undo->previous_write_version;
        --bb->frame_undo_len;
    }
    return true;
}

static bool bindings_builder_restore_frame_registration_count(
        BindingsBuilder *bb, uint32_t target_len) {
    if (!bb || target_len > bb->frame_registration_undo_len)
        return false;
    while (bb->frame_registration_undo_len > target_len) {
        BindingsFrameRegistrationUndoEntry *undo =
            &bb->frame_registration_undo[
                bb->frame_registration_undo_len - 1u];
        if (!bindings_frame_index_detach(&bb->current))
            return false;
        BindingsFrameIndex *index = bb->current.frame_index;
        BindingsFrameIndexEntry *frame = bindings_frame_index_find_frame(index, undo->epoch);
        if (!frame) {
            /* A registration that failed before making its frame left
             * nothing to remove. */
            if (undo->frame_existed)
                return false;
        } else if (!undo->frame_existed) {
            uint32_t position = (uint32_t)(frame - index->frames);
            if (!bindings_frame_index_recycle_entry(index, frame))
                return false;
            index->len--;
            if (position < index->len) {
                *frame = index->frames[index->len];
                bindings_frame_table_relink(index, frame);
            }
            memset(&index->frames[index->len], 0, sizeof(*index->frames));
        } else {
            if (!undo->previous_schema ||
                !bindings_frame_index_entry_detach(frame)) {
                return false;
            }
            BindingsFrameSchema *current_schema = frame->schema;
            uint32_t retained_bound_value_count = 0u;
            uint32_t retained_private_value_count = 0u;
            uint32_t retained_list_carrier_value_count = 0u;
            for (uint32_t previous_slot = 0u;
                 previous_slot < undo->previous_slot_len;
                 previous_slot++) {
                uint32_t current_slot = 0u;
                VarId source_id = previous_slot < undo->previous_schema->len
                    ? undo->previous_schema->source_ids[previous_slot]
                    : var_id_from_base((uint64_t)previous_slot + 1u);
                if (!bindings_frame_index_find_slot(
                        frame, source_id,
                        &current_slot)) {
                    return false;
                }
                BindingValue value = bindings_frame_slot_value(frame, current_slot);
                uint64_t version = bindings_frame_slot_version(frame, current_slot);
                if (previous_slot < frame->cap || value.skeleton || version) {
                    if (!bindings_frame_reserve_value_prefix(frame, previous_slot + 1u))
                        return false;
                    frame->values[previous_slot] = value;
                    frame->write_version[previous_slot] = version;
                }
                if (value.skeleton)
                    retained_bound_value_count++;
                if (atom_has_private_variant_vars(value.skeleton))
                    retained_private_value_count++;
                if (__builtin_expect(frame->list_carrier_value_count != 0u, 0) &&
                    binding_value_may_have_list_carrier(value))
                    retained_list_carrier_value_count++;
            }
            if (index->bound_value_count < frame->bound_value_count)
                return false;
            index->bound_value_count -= frame->bound_value_count;
            index->bound_value_count += retained_bound_value_count;
            frame->bound_value_count = retained_bound_value_count;
            index->private_value_count -= frame->private_value_count;
            index->private_value_count += retained_private_value_count;
            frame->private_value_count = retained_private_value_count;
            if (__builtin_expect(frame->list_carrier_value_count != 0u, 0)) {
                assert(index->list_carrier_value_count >= frame->list_carrier_value_count);
                index->list_carrier_value_count -= frame->list_carrier_value_count;
                index->list_carrier_value_count += retained_list_carrier_value_count;
                frame->list_carrier_value_count = retained_list_carrier_value_count;
            }
            frame->schema = undo->previous_schema;
            undo->previous_schema = NULL;
            frame->schema_complete = undo->previous_schema_complete;
            frame->slot_len = undo->previous_slot_len;
            bindings_frame_schema_release(current_schema);
        }
        if (index->schema_revision == UINT64_MAX)
            return false;
        index->schema_revision++;
        bindings_frame_schema_release(undo->previous_schema);
        bb->frame_registration_undo_len--;
    }
    bb->frame_registration_save_barrier =
        bb->frame_registration_undo_len > 0u &&
        bb->frame_registration_undo[
            bb->frame_registration_undo_len - 1u].trail_mark ==
            bb->trail_len;
    return true;
}

bool bindings_builder_restore_frame_registrations(
        BindingsBuilder *bb, uint32_t trail_mark) {
    if (!bb)
        return false;
    uint32_t target_len = bb->frame_registration_undo_len;
    while (target_len > 0u &&
           bb->frame_registration_undo[target_len - 1u].trail_mark >=
               trail_mark) {
        target_len--;
    }
    return bindings_builder_restore_frame_registration_count(
        bb, target_len);
}

void bindings_builder_discard_frame_registration_history(
        BindingsBuilder *bb, bool release_storage) {
    if (!bb)
        return;
    for (uint32_t i = 0u;
         i < bb->frame_registration_undo_len; i++) {
        bindings_frame_schema_release(
            bb->frame_registration_undo[i].previous_schema);
    }
    bb->frame_registration_undo_len = 0u;
    bb->frame_registration_save_barrier = false;
    if (release_storage) {
        free(bb->frame_registration_undo);
        bb->frame_registration_undo = NULL;
        bb->frame_registration_undo_cap = 0u;
    }
}
