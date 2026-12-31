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

/* What a thread keeps for its next frames while a request runs, at most
 * ~460 KiB across all five classes, ~700 KiB of frames, ~40 KiB of nodes and
 * ~30 KiB of directories, and what stays of it after the request, ~35 KiB:
 * a small request then allocates nothing here. */
static const uint32_t k_bindings_frame_storage_class_limits[
    BINDINGS_FRAME_STORAGE_CLASSES] = {1024u, 512u, 256u, 64u, 32u};
static const uint32_t k_bindings_frame_storage_class_rests[
    BINDINGS_FRAME_STORAGE_CLASSES] = {64u, 32u, 16u, 4u, 0u};
enum {
    BINDINGS_KEPT_FRAME, BINDINGS_KEPT_NODE, BINDINGS_KEPT_INDEX, BINDINGS_KEPT_KINDS
};
static const struct {
    size_t size;
    uint32_t limit, rest;
} k_bindings_kept[BINDINGS_KEPT_KINDS] = {
    [BINDINGS_KEPT_FRAME] = {sizeof(BindingsFrameIndexEntry), 8192u, 64u},
    [BINDINGS_KEPT_NODE] = {sizeof(BindingsFrameNode), 256u, 32u},
    [BINDINGS_KEPT_INDEX] = {sizeof(BindingsFrameIndex), 256u, 16u},
};

/* A frame, a node or a directory that nobody uses. */
typedef struct BindingsKept {
    struct BindingsKept *next;
} BindingsKept;

typedef struct {
    BindingsKept *first;
    uint32_t len;
} BindingsKeptList;

typedef struct {
    BindingsFrameStorage *head[BINDINGS_FRAME_STORAGE_CLASSES];
    uint32_t len[BINDINGS_FRAME_STORAGE_CLASSES];
    BindingsKeptList kept[BINDINGS_KEPT_KINDS];
    bool excess; /* more may be there than stays after a request */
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

/* The first ones stay, they were used last. */
static size_t bindings_kept_trim(BindingsKeptList *list, uint32_t kind, uint32_t rest) {
    if (list->len <= rest)
        return 0u;
    const size_t released = list->len - rest;
    BindingsKept **from = &list->first;
    for (uint32_t i = 0u; i < rest; i++)
        from = &(*from)->next;
    BindingsKept *extra = *from;
    *from = NULL;
    list->len = rest;
    while (extra) {
        BindingsKept *next = extra->next;
        SLOT_STORE_UNPOISON(extra + 1, k_bindings_kept[kind].size - sizeof(*extra));
        free(extra);
        extra = next;
    }
    return released;
}

/* The number of objects that went. */
static size_t bindings_frame_storage_pool_trim(BindingsFrameStoragePool *pool, bool all) {
    if (!all && !pool->excess)
        return 0u;
    size_t released = 0u;
    pool->excess = false;
    for (uint32_t cls = 0u; cls < BINDINGS_FRAME_STORAGE_CLASSES; cls++) {
        const uint32_t rest = all ? 0u : k_bindings_frame_storage_class_rests[cls];
        if (pool->len[cls] <= rest)
            continue;
        BindingsFrameStorage **list = &pool->head[cls];
        for (uint32_t i = 0u; i < rest; i++)
            list = &(*list)->next_free;
        BindingsFrameStorage *slab = *list;
        *list = NULL;
        released += pool->len[cls] - rest;
        pool->len[cls] = rest;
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
    for (uint32_t kind = 0u; kind < BINDINGS_KEPT_KINDS; kind++)
        released += bindings_kept_trim(&pool->kept[kind], kind,
                                       all ? 0u : k_bindings_kept[kind].rest);
    return released;
}

void cetta_bindings_frame_storage_pool_rest(void) {
    (void)bindings_frame_storage_pool_trim(&g_frame_storage_pool, false);
}

size_t cetta_bindings_frame_storage_pool_drain(void) {
    return bindings_frame_storage_pool_trim(&g_frame_storage_pool, true);
}

static void bindings_frame_storage_pool_thread_exit(void *unused) {
    (void)unused;
    (void)cetta_bindings_frame_storage_pool_drain();
    g_frame_storage_pool.scope_depth = 0u;
    g_frame_storage_pool.key_registered = false;
}

static void bindings_frame_storage_pool_key_init(void) {
    (void)pthread_key_create(&g_frame_storage_pool_key,
                             bindings_frame_storage_pool_thread_exit);
}

static void bindings_frame_storage_pool_register(BindingsFrameStoragePool *pool);

void cetta_bindings_frame_storage_pool_enter(void) {
    BindingsFrameStoragePool *pool = &g_frame_storage_pool;
    bindings_frame_storage_pool_register(pool);
    if (pool->scope_depth < UINT32_MAX)
        pool->scope_depth++;
}

void cetta_bindings_frame_storage_pool_leave(void) {
    BindingsFrameStoragePool *pool = &g_frame_storage_pool;
    if (pool->scope_depth == 0u)
        return;
    pool->scope_depth--;
    if (pool->scope_depth == 0u)
        cetta_bindings_frame_storage_pool_rest();
}

/* At its end a thread returns what it still keeps. */
static void bindings_frame_storage_pool_register(BindingsFrameStoragePool *pool) {
    if (__builtin_expect(pool->key_registered, 1))
        return;
    (void)pthread_once(&g_frame_storage_pool_once,
                       bindings_frame_storage_pool_key_init);
    (void)pthread_setspecific(g_frame_storage_pool_key, (void *)1);
    pool->key_registered = true;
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
        if (slab && cetta_native_memory_can_reuse()) {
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
    if (cls < BINDINGS_FRAME_STORAGE_CLASSES &&
        pool->len[cls] < k_bindings_frame_storage_class_limits[cls] &&
        cetta_native_memory_can_cache(slab)) {
        bindings_frame_storage_pool_register(pool);
        assert(slab->cap == k_bindings_frame_storage_class_caps[cls]);
        SLOT_STORE_POISON((char *)slab + BINDINGS_FRAME_STORAGE_HEADER,
                          bindings_frame_storage_payload_bytes(slab->cap));
        slab->next_free = pool->head[cls];
        pool->head[cls] = slab;
        if (++pool->len[cls] > k_bindings_frame_storage_class_rests[cls])
            pool->excess = true;
        return;
    }
    free(slab);
}

static inline void *bindings_kept_take(uint32_t kind) {
    BindingsKeptList *list = &g_frame_storage_pool.kept[kind];
    BindingsKept *kept = list->first;
    if (!kept || !cetta_native_memory_can_reuse())
        return cetta_malloc(k_bindings_kept[kind].size);
    list->first = kept->next;
    list->len--;
    SLOT_STORE_UNPOISON(kept + 1, k_bindings_kept[kind].size - sizeof(*kept));
    return kept;
}

static inline void bindings_kept_give(uint32_t kind, void *unused) {
    BindingsKeptList *list = &g_frame_storage_pool.kept[kind];
    if (list->len >= k_bindings_kept[kind].limit ||
        !cetta_native_memory_can_cache(unused)) {
        free(unused);
        return;
    }
    bindings_frame_storage_pool_register(&g_frame_storage_pool);
    BindingsKept *kept = unused;
    SLOT_STORE_POISON(kept + 1, k_bindings_kept[kind].size - sizeof(*kept));
    kept->next = list->first;
    list->first = kept;
    if (++list->len > k_bindings_kept[kind].rest)
        g_frame_storage_pool.excess = true;
}

static bool bindings_frame_index_contains_sources(
        const BindingsFrameIndexEntry *frame,
        const VarId *source_ids, uint32_t source_len);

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

/* Everything but the count of references, which belongs to the object. */
static void bindings_frame_index_entry_assign(BindingsFrameIndexEntry *to,
                                              const BindingsFrameIndexEntry *from) {
    const size_t start = offsetof(BindingsFrameIndexEntry, epoch);
    memcpy((char *)to + start, (const char *)from + start, sizeof(*to) - start);
}

void bindings_frame_index_entry_hold(BindingsFrameIndexEntry *image,
                                     const BindingsFrameIndexEntry *source) {
    assert(image && source && source->storage_references);
    atomic_init(&image->references, 0u);
    bindings_frame_index_entry_assign(image, source);
    bindings_frame_index_entry_retain(image);
}

void bindings_frame_index_entry_drop(BindingsFrameIndexEntry *image) {
    bindings_frame_index_entry_free(image);
}

void bindings_frame_index_entry_share_payload(BindingsFrameIndexEntry *view,
                                              const BindingsFrameIndexEntry *image) {
    assert(view && image && image->storage_references && view->slot_len == image->slot_len);
    BindingsFrameIndexEntry retained = {0}, old = {0};
    bindings_frame_index_entry_assign(&retained, image);
    retained.owns_identity = false;
    bindings_frame_index_entry_retain(&retained);
    bindings_frame_index_entry_assign(&old, view);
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

static void bindings_frame_release(BindingsFrameIndexEntry *frame) {
    uint32_t previous = atomic_fetch_sub_explicit(
        &frame->references, 1u, memory_order_acq_rel);
    assert(previous > 0u);
    if (previous != 1u)
        return;
    bindings_frame_index_entry_free(frame);
    bindings_kept_give(BINDINGS_KEPT_FRAME, frame);
}

static BindingsFrameIndexEntry *bindings_frame_alloc(void) {
    BindingsFrameIndexEntry *frame = bindings_kept_take(BINDINGS_KEPT_FRAME);
    if (!frame)
        return NULL;
    memset(frame, 0, sizeof(*frame));
    atomic_init(&frame->references, 1u);
    return frame;
}

static BindingsFrameNode *bindings_frame_node_alloc(uint32_t shift, uint32_t prefix) {
    BindingsFrameNode *node = bindings_kept_take(BINDINGS_KEPT_NODE);
    if (!node)
        return NULL;
    memset(node, 0, sizeof(*node));
    atomic_init(&node->references, 1u);
    node->shift = (uint8_t)shift;
    node->prefix = prefix;
    return node;
}

static void bindings_frame_node_free(BindingsFrameNode *node) {
    bindings_kept_give(BINDINGS_KEPT_NODE, node);
}

/* The largest handle is released first, as by a rollback. The next frames then
 * get ascending handles, and among them the order of their variables is that
 * of their age. The depth of the tree bounds the recursion. */
static void bindings_frame_node_release(BindingsFrameNode *node) {
    if (!node)
        return;
    uint32_t previous = atomic_fetch_sub_explicit(
        &node->references, 1u, memory_order_acq_rel);
    assert(previous > 0u);
    if (previous != 1u)
        return;
    for (uint32_t left = node->present; left;) {
        const uint32_t i = 31u - (uint32_t)__builtin_clz(left);
        BindingsFrameChild child = node->child[i];
        left ^= 1u << i;
        if (node->shift)
            bindings_frame_node_release(child.node);
        else
            bindings_frame_release(child.frame);
    }
    bindings_frame_node_free(node);
}

static inline uint32_t bindings_frame_node_place(
        const BindingsFrameNode *node, uint32_t handle) {
    return (handle >> node->shift) & (BINDINGS_FRAME_NODE_WIDTH - 1u);
}

/* The node at `link` for its holder alone. A shared one is copied, and its
 * children get the copy as a further holder. */
static BindingsFrameNode *bindings_frame_node_own(BindingsFrameNode **link) {
    BindingsFrameNode *node = *link;
    if (atomic_load_explicit(&node->references, memory_order_acquire) == 1u)
        return node;
    BindingsFrameNode *copy = bindings_frame_node_alloc(node->shift, node->prefix);
    if (!copy)
        return NULL;
    copy->present = node->present;
    for (uint32_t left = node->present; left; left &= left - 1u) {
        const uint32_t i = (uint32_t)__builtin_ctz(left);
        copy->child[i] = node->child[i];
        atomic_fetch_add_explicit(
            copy->shift ? &copy->child[i].node->references
                        : &copy->child[i].frame->references,
            1u, memory_order_relaxed);
    }
    bindings_frame_node_release(node);
    *link = copy;
    return copy;
}

/* The place of a frame that is there, in nodes of this directory alone, or
 * NULL without memory. */
static BindingsFrameIndexEntry **bindings_frame_tree_place(
        BindingsFrameIndex *index, uint32_t handle) {
    BindingsFrameNode **link = &index->root, *node;
    while ((node = bindings_frame_node_own(link)) && node->shift)
        link = &node->child[bindings_frame_node_place(node, handle)].node;
    return node ? &node->child[bindings_frame_node_place(node, handle)].frame : NULL;
}

/* Put in a frame whose handle is not there. The tree has the same frames as
 * before when memory ends on the way. */
static bool bindings_frame_tree_insert(
        BindingsFrameIndex *index, BindingsFrameIndexEntry *frame) {
    const uint64_t handle = cetta_frame_handle(frame->epoch);
    BindingsFrameNode **link = &index->root, *parent = NULL, *node;
    for (;;) {
        if (!parent && *link && !(*link)->present) {
            node = bindings_frame_node_own(link);
            if (!node)
                return false;
            node->shift = 0u;
            node->prefix = (uint32_t)(handle >> BINDINGS_FRAME_NODE_BITS);
        } else if (!*link) {
            node = bindings_frame_node_alloc(
                0u, (uint32_t)(handle >> BINDINGS_FRAME_NODE_BITS));
            if (!node)
                return false;
            *link = node;
            if (parent)
                parent->present |= (uint16_t)(
                    1u << bindings_frame_node_place(parent, (uint32_t)handle));
        } else {
            node = bindings_frame_node_own(link);
            if (!node)
                return false;
            /* The lowest node that can hold both the handle and this node. */
            const uint64_t inside = (uint64_t)node->prefix
                << (node->shift + BINDINGS_FRAME_NODE_BITS);
            uint32_t shift = node->shift;
            while ((handle ^ inside) >> (shift + BINDINGS_FRAME_NODE_BITS))
                shift += BINDINGS_FRAME_NODE_BITS;
            if (shift != node->shift) {
                BindingsFrameNode *above = bindings_frame_node_alloc(
                    shift, (uint32_t)(handle >> (shift + BINDINGS_FRAME_NODE_BITS)));
                if (!above)
                    return false;
                const uint32_t place = bindings_frame_node_place(above, (uint32_t)inside);
                above->child[place].node = node;
                above->present = (uint16_t)(1u << place);
                *link = node = above;
            }
        }
        if (!node->shift)
            break;
        parent = node;
        link = &node->child[bindings_frame_node_place(node, (uint32_t)handle)].node;
    }
    const uint32_t place = bindings_frame_node_place(node, (uint32_t)handle);
    assert(!node->child[place].frame);
    node->child[place].frame = frame;
    node->present |= (uint16_t)(1u << place);
    return true;
}

/* Take a frame that is there out of the tree. Its reference goes to the
 * caller. Nodes without a child go, and so do those with a single node below.
 * The last node stays for the next frame. */
static BindingsFrameIndexEntry *bindings_frame_tree_take(
        BindingsFrameIndex *index, uint32_t handle) {
    BindingsFrameIndexEntry **place = bindings_frame_tree_place(index, handle);
    if (!place)
        return NULL;
    BindingsFrameIndexEntry *frame = *place;
    BindingsFrameNode **way[32u / BINDINGS_FRAME_NODE_BITS + 1u];
    uint32_t depth = 0u;
    way[0] = &index->root;
    for (BindingsFrameNode *node; (node = *way[depth])->shift;)
        way[++depth] = &node->child[bindings_frame_node_place(node, handle)].node;
    *place = NULL;
    for (;; depth--) {
        BindingsFrameNode *node = *way[depth];
        node->present &= (uint16_t)~(1u << bindings_frame_node_place(node, handle));
        if (!node->present) {
            if (depth > 0u) {
                *way[depth] = NULL;
                bindings_frame_node_free(node);
                continue;
            }
        } else if (node->shift && !(node->present & (node->present - 1u))) {
            *way[depth] = node->child[__builtin_ctz(node->present)].node;
            bindings_frame_node_free(node);
        }
        return frame;
    }
}

static const BindingsFrameIndexEntry *bindings_frame_node_from(
        const BindingsFrameNode *node, uint64_t handle) {
    const uint64_t first = (uint64_t)node->prefix
        << (node->shift + BINDINGS_FRAME_NODE_BITS);
    uint32_t left = node->present;
    if (handle > first) {
        const uint64_t place = (handle - first) >> node->shift;
        left = place < BINDINGS_FRAME_NODE_WIDTH ? left >> place << place : 0u;
    }
    if (!node->shift)
        return left ? node->child[__builtin_ctz(left)].frame : NULL;
    for (; left; left &= left - 1u) {
        const BindingsFrameIndexEntry *frame = bindings_frame_node_from(
            node->child[__builtin_ctz(left)].node, handle);
        if (frame)
            return frame;
    }
    return NULL;
}

const BindingsFrameIndexEntry *bindings_frame_index_from(
        const BindingsFrameIndex *index, uint32_t handle) {
    return index && index->len ? bindings_frame_node_from(index->root, handle) : NULL;
}

bool bindings_frame_index_owns_shared(
        const BindingsFrameIndex *index, const BindingsFrameIndexEntry *frame) {
    const uint32_t handle = cetta_frame_handle(frame->epoch);
    const BindingsFrameNode *node = index->root;
    while (node && atomic_load_explicit(
                       &node->references, memory_order_acquire) == 1u) {
        BindingsFrameChild child = node->child[bindings_frame_node_place(node, handle)];
        if (!node->shift)
            return child.frame == frame && atomic_load_explicit(
                &frame->references, memory_order_acquire) == 1u;
        node = child.node;
    }
    return false;
}

BindingsFrameIndexEntry *bindings_frame_index_own_frame(
        Bindings *bindings, CettaFrameIdentity epoch) {
    const BindingsFrameIndexEntry *known = bindings
        ? bindings_frame_index_find_frame(bindings->frame_index, epoch) : NULL;
    if (!known || !bindings_frame_index_detach(bindings))
        return NULL;
    BindingsFrameIndex *index = bindings->frame_index;
    if (atomic_load_explicit(&index->exclusive, memory_order_relaxed) ||
        atomic_load_explicit(&index->owned, memory_order_relaxed) == known)
        return (BindingsFrameIndexEntry *)known;
    BindingsFrameIndexEntry **place =
        bindings_frame_tree_place(index, cetta_frame_handle(epoch));
    if (!place)
        return NULL;
    if (atomic_load_explicit(&(*place)->references, memory_order_acquire) != 1u) {
        BindingsFrameIndexEntry *copy = bindings_frame_alloc();
        if (!copy)
            return NULL;
        bindings_frame_index_entry_hold(copy, *place);
        atomic_init(&copy->references, 1u);
        bindings_frame_release(*place);
        *place = copy;
    }
    atomic_store_explicit(&index->owned, *place, memory_order_relaxed);
    return *place;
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
    BindingsFrameIndexEntry **spares = realloc(index->spares, (size_t)cap * sizeof(*spares));
    if (!spares) return false;
    index->spares = spares;
    index->spare_cap = cap;
    return true;
}

/* Take a frame that is there out of the directory of this image alone. */
static bool bindings_frame_index_remove(
        BindingsFrameIndex *index, uint32_t handle) {
    const BindingsFrameIndexEntry *known = bindings_frame_index_find_handle(index, handle);
    if (!known || !known->storage_references ||
        index->bound_value_count < known->bound_value_count)
        return false;
    BindingsFrameIndexEntry *entry = bindings_frame_tree_take(index, handle);
    if (!entry)
        return false;
    atomic_store_explicit(&index->owned, NULL, memory_order_relaxed);
    index->len--;
    index->bound_value_count -= entry->bound_value_count;
    index->private_value_count -= entry->private_value_count;
    if (__builtin_expect(entry->list_carrier_value_count != 0u, 0)) {
        assert(index->list_carrier_value_count >= entry->list_carrier_value_count);
        index->list_carrier_value_count -= entry->list_carrier_value_count;
    }
    /* Keep up to 16 uniquely owned spares directly on the index so tight
     * push/pop loops (including prepared-schema frames) avoid atomic
     * refcount churn; the others go to the O(1) thread pool. */
    bool keep_in_index_spares =
        atomic_load_explicit(&entry->references, memory_order_acquire) == 1u &&
        atomic_load_explicit(entry->storage_references, memory_order_acquire) == 1u &&
        index->spare_len < 16u;
    if (!keep_in_index_spares || !bindings_frame_index_spare_reserve(
            index, index->spare_len + 1u)) {
        bindings_frame_release(entry);
        return true;
    }
    if (entry->owns_identity)
        cetta_frame_identity_release(entry->epoch);
    entry->owns_identity = false;
    entry->epoch = CETTA_FRAME_IDENTITY_NONE;
    index->spares[index->spare_len++] = entry;
    return true;
}

static BindingsFrameIndexEntry *bindings_frame_index_new_frame(
        BindingsFrameIndex *index,
        const VarId *source_ids, uint32_t source_len,
        CettaFrameIdentity epoch, BindingsFrameSchema *prepared_schema,
        bool store_empty) {
    if (!index || !source_ids || source_len == 0u || cetta_frame_identity_is_none(epoch))
        return NULL;
    BindingsFrameIndexEntry *frame = NULL;
    uint32_t initial = source_len < BINDINGS_DIRECT_FRAME_SLOT_CAP
        ? source_len : BINDINGS_DIRECT_FRAME_SLOT_CAP;
    for (uint32_t spare = index->spare_len; !frame && spare > 0u; spare--) {
        if (index->spares[spare - 1u]->cap < initial)
            continue;
        frame = index->spares[spare - 1u];
        index->spares[spare - 1u] = index->spares[--index->spare_len];
        cetta_runtime_stats_inc(
            CETTA_RUNTIME_COUNTER_BINDINGS_FRAME_STORAGE_REUSE);
    }
    if (!frame) {
        frame = bindings_frame_alloc();
        if (!frame)
            return NULL;
        bool reused_from_pool = false;
        BindingsFrameStorage *slab =
            bindings_frame_storage_alloc(initial, &reused_from_pool);
        if (!slab) {
            bindings_frame_release(frame);
            return NULL;
        }
        frame->storage_references = &slab->references;
        frame->values = bindings_frame_storage_values(slab);
        frame->write_version = bindings_frame_storage_versions(slab);
        frame->cap = slab->cap;
        bindings_frame_storage_account(
            bindings_frame_storage_bytes(slab->cap), 0u);
        cetta_runtime_stats_inc(reused_from_pool
            ? CETTA_RUNTIME_COUNTER_BINDINGS_FRAME_STORAGE_REUSE
            : CETTA_RUNTIME_COUNTER_BINDINGS_FRAME_STORAGE_ALLOC);
    }
    if (prepared_schema) {
        if (frame->schema != prepared_schema) {
            bindings_frame_schema_retain(prepared_schema);
            if (frame->schema)
                bindings_frame_schema_release(frame->schema);
            frame->schema = prepared_schema;
        }
    } else {
        if (!frame->schema || frame->schema->cap < source_len ||
            atomic_load_explicit(&frame->schema->references, memory_order_acquire) != 1u) {
            bindings_frame_schema_release(frame->schema);
            frame->schema = bindings_frame_schema_alloc(source_len);
        } else {
            /* A recycled inventory still presents its last activation's
             * variables, and its name keys may point into a retired arena:
             * the new activation starts with none, also for a slot that it
             * reaches by growing.  A prepared inventory keeps what its caller
             * supplied, and a new one starts empty. */
            for (uint32_t slot = 0u; slot < frame->schema->cap; slot++)
                frame->schema->spellings[slot] = SYMBOL_ID_NONE;
            if (frame->schema->cap)
                memset(frame->schema->name_keys, 0,
                       (size_t)frame->schema->cap * sizeof(*frame->schema->name_keys));
        }
        if (!frame->schema) {
            bindings_frame_release(frame);
            return NULL;
        }
        memcpy(frame->schema->source_ids, source_ids,
               (size_t)source_len * sizeof(*frame->schema->source_ids));
        bindings_frame_schema_publish(frame->schema, source_len);
    }
    frame->epoch = epoch;
    frame->owns_identity = cetta_frame_identity_retain(epoch);
    frame->bound_value_count = 0u;
    frame->private_value_count = 0u;
    frame->list_carrier_value_count = 0u;
    frame->slot_len = source_len;
    frame->activation_write_boundary = 0u;
    frame->has_activation_write_boundary = false;
    frame->schema_complete = false;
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
     *     at registration);
     *   - otherwise (unowned, hand-crafted, or prematurely released epoch on a
     *     non-empty store), start conservatively escaped (`true`).
     * A value that was stored for good can mention `epoch` although a rollback
     * took its registration back. `keeps_values` stands for all such values. */
    frame->rhs_escaped = !(store_empty || frame->owns_identity);
    frame->lasting = false;
    if (frame->cap > 0u) {
        memset(frame->values, 0,
               (size_t)frame->cap * sizeof(*frame->values));
        memset(frame->write_version, 0,
               (size_t)frame->cap * sizeof(*frame->write_version));
    }
    return frame;
}

static BindingsFrameIndex *bindings_frame_index_alloc(void) {
    BindingsFrameIndex *index = bindings_kept_take(BINDINGS_KEPT_INDEX);
    if (!index) return NULL;
    atomic_init(&index->references, 1u);
    index->schema_revision = 1u;
    index->write_clock = 0u;
    index->displaced = 0u;
    index->bound_value_count = 0u;
    index->private_value_count = 0u;
    index->list_carrier_value_count = 0u;
    index->max_schema_len = 0u;
    atomic_init(&index->exclusive, true);
    atomic_init(&index->owned, NULL);
    index->root = NULL;
    index->len = 0u;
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
    bindings_frame_node_release(index->root);
    for (uint32_t i = 0u; i < index->spare_len; i++)
        bindings_frame_release(index->spares[i]);
    free(index->spares);
    bindings_kept_give(BINDINGS_KEPT_INDEX, index);
}

bool bindings_frame_index_grow_slots(Bindings *bindings,
        CettaFrameIdentity identity, uint32_t needed) {
    const BindingsFrameIndexEntry *known = bindings_frame_index_find_frame(
        bindings->frame_index, identity);
    if (!known || !known->schema->source_ids_contiguous ||
        !var_id_eq(known->schema->source_first_id, var_id_from_base(1u)))
        return false;
    if (needed <= known->slot_len)
        return true;
    BindingsFrameIndexEntry *frame =
        bindings->frame_index->schema_revision == UINT64_MAX ? NULL
            : bindings_frame_index_own(bindings, known);
    if (!frame || !bindings_frame_index_entry_detach(frame))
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

/* Another directory object with the same frames. */
static BindingsFrameIndex *bindings_frame_index_clone(
        BindingsFrameIndex *source) {
    BindingsFrameIndex *copy = bindings_frame_index_alloc();
    if (!copy) return NULL;
    copy->schema_revision = source->schema_revision;
    copy->write_clock = source->write_clock;
    copy->displaced = source->displaced;
    copy->bound_value_count = source->bound_value_count;
    copy->private_value_count = source->private_value_count;
    copy->list_carrier_value_count = source->list_carrier_value_count;
    copy->max_schema_len = source->max_schema_len;
    copy->keeps_values = source->keeps_values;
    copy->replaces = source->replaces;
    copy->len = source->len;
    copy->root = source->root;
    if (copy->root) {
        atomic_fetch_add_explicit(&copy->root->references, 1u, memory_order_relaxed);
        /* Before the source loses a holder, which can make it writable. */
        atomic_store_explicit(&copy->exclusive, false, memory_order_relaxed);
        atomic_store_explicit(&source->exclusive, false, memory_order_relaxed);
        atomic_store_explicit(&source->owned, NULL, memory_order_relaxed);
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
    const BindingsFrameIndexEntry *known = bindings_frame_index_find_ref(
        bindings->frame_index, ref);
    if (!known)
        return false;
    if (bindings_frame_slot_presents(known, slot, id, spelling, name_key))
        return true;
    if (slot >= known->slot_len ||
        !var_id_eq(bindings_frame_slot_source_id(known, slot), var_source_id(id))) {
        return false;
    }
    SymbolId existing_spelling = slot < known->schema->cap
        ? known->schema->spellings[slot] : SYMBOL_ID_NONE;
    Atom *existing_key = bindings_frame_slot_name_key(known, slot);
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
    BindingsFrameIndexEntry *frame = bindings_frame_index_own_frame(bindings, ref.identity);
    if (!frame)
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
        Bindings *bindings, const BindingsFrameIndexEntry *resolved, uint32_t slot,
        BindingValue value, uint64_t *version_out,
        bool *authority_moved_out) {
    if (version_out)
        *version_out = 0u;
    if (authority_moved_out)
        *authority_moved_out = false;
    if (!bindings || !bindings->frame_index || !resolved || slot >= resolved->slot_len)
        return false;
    BindingsFrameIndexEntry *frame = bindings_frame_index_own(bindings, resolved);
    if (!frame || slot >= frame->slot_len)
        return false;
    bool authority_moved =
        frame != resolved ||
        atomic_load_explicit(
            frame->storage_references,
            memory_order_acquire) != 1u;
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
    const BindingsFrameIndexEntry *frame = bindings
        ? bindings_frame_index_find_ref(bindings->frame_index, ref) : NULL;
    return bindings_frame_index_write_resolved_slot(
        bindings, frame, slot, value, version_out, authority_moved_out);
}

BindingsFrameIndexEntry *bindings_frame_index_detach_entry_ref(
        Bindings *bindings, BindingsFrameRef ref) {
    BindingsFrameIndexEntry *frame =
        bindings_frame_index_own_frame(bindings, ref.identity);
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
    return bindings_frame_index_write_slot_ref(
        bindings, (BindingsFrameRef){.identity = epoch}, slot, value,
        version_out, authority_moved_out);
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
    BindingsFrameIndexEntry *frame =
        bindings_frame_index_own_frame(bindings, ref.identity);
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
    const BindingsFrameIndexEntry *known_frame = bindings->frame_index
        ? bindings_frame_index_find_handle(
              bindings->frame_index, cetta_frame_handle(epoch))
        : NULL;
    /* The handle of an activation that has ended, while its frame is here. */
    if (known_frame && !cetta_frame_identity_eq(known_frame->epoch, epoch))
        return false;
    if (known_frame && !registration_change_proved &&
        ((prepared_schema && known_frame->schema == prepared_schema) ||
         bindings_frame_index_contains_sources(known_frame, source_ids, source_len)) &&
        (!schema_complete || known_frame->schema_complete)) {
        cetta_runtime_stats_inc(
            CETTA_RUNTIME_COUNTER_BINDINGS_FRAME_REGISTRATION_KNOWN);
        if (ref_out)
            *ref_out = (BindingsFrameRef){.identity = epoch};
        return true;
    }
    if (!bindings_frame_index_detach(bindings))
        return false;
    BindingsFrameIndex *index = bindings->frame_index;
    if (known_frame) {
        BindingsFrameIndexEntry *existing =
            bindings_frame_index_own_frame(bindings, epoch);
        if (!existing)
            return false;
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
                *ref_out = (BindingsFrameRef){.identity = epoch};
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
                *ref_out = (BindingsFrameRef){.identity = epoch};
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
            *ref_out = (BindingsFrameRef){.identity = epoch};
        return true;
    }
    if (index->schema_revision == UINT64_MAX || index->len == UINT32_MAX)
        return false;
    BindingsFrameIndexEntry *frame = bindings_frame_index_new_frame(
        index, source_ids, source_len, epoch, prepared_schema,
        bindings->len == 0u && index->bound_value_count == 0u);
    if (!frame)
        return false;
    frame->schema_complete = schema_complete;
    if (!bindings_frame_tree_insert(index, frame)) {
        bindings_frame_release(frame);
        return false;
    }
    if (index->max_schema_len < frame->schema->len)
        index->max_schema_len = frame->schema->len;
    atomic_store_explicit(&index->owned, frame, memory_order_relaxed);
    index->len++;
    index->schema_revision++;
    cetta_runtime_stats_update_max(
        CETTA_RUNTIME_COUNTER_BINDINGS_FRAME_COUNT_PEAK,
        index->len);
    cetta_runtime_stats_inc(
        CETTA_RUNTIME_COUNTER_BINDINGS_FRAME_REGISTRATION_NEW);
    if (ref_out)
        *ref_out = (BindingsFrameRef){.identity = epoch};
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
    BindingsFrameIndexEntry *target =
        bindings_frame_index_own_frame(destination, source->epoch);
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
    BINDINGS_EACH_FRAME(frame, source->frame_index) {
        bool new_frame = !bindings_frame_index_find_frame(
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
        bindings_frame_index_find_frame(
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
        bindings_frame_index_find_frame(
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
        BINDINGS_EACH_FRAME(frame, source->frame_index) {
            const BindingsFrameIndexEntry *existing =
                bindings_frame_index_find_frame(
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
    const BindingsFrameIndexEntry *frame = bindings_frame_index_find_frame(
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
            frame = bindings_frame_index_own_frame(&bb->current, undo->frame_ref.identity);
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
        if (!bindings_frame_index_find_frame(index, undo->epoch)) {
            /* A registration that failed before making its frame left
             * nothing to remove. */
            if (undo->frame_existed)
                return false;
        } else if (!undo->frame_existed) {
            if (!bindings_frame_index_remove(index, cetta_frame_handle(undo->epoch)))
                return false;
        } else {
            BindingsFrameIndexEntry *frame =
                bindings_frame_index_own_frame(&bb->current, undo->epoch);
            if (!undo->previous_schema || !frame ||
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
