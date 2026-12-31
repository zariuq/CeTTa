#define _GNU_SOURCE
#include "atom.h"
#include "atom_fragment.h"
#include "tensor_dense_v1.h"
#include "integer_payload.h"
#include "arena_inline.h"
#include "native_memory.h"
#include "state_cell.h"
#include "u64_index.h"
#pragma weak state_cell_lease_into
#pragma weak state_cell_is_managed
#pragma weak state_cell_snapshot_into
#pragma weak state_cell_snapshot_acquire
#pragma weak state_cell_snapshot_release
#pragma weak cetta_u64_index_init
#pragma weak cetta_u64_index_free
#pragma weak cetta_u64_index_find
#pragma weak cetta_u64_index_insert
#pragma weak cetta_u64_index_bytes
#include "string_literal.h"
#include "lang.h"
#include "petta_numeric.h"
#include "decimal_integer.h"
#include "stats.h"
#include "binding/name_space.h"
#include "generated/cetta_execution_contracts.generated.h"
#include "../native/open_memstream_v1.h"
#include <assert.h>
#include <ctype.h>
#include <errno.h>
#include <inttypes.h>
#include <limits.h>
#include <locale.h>
#include <math.h>
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <stdatomic.h>
#include <execinfo.h>
#include <string.h>
#if defined(__APPLE__)
#include <xlocale.h>
#endif

/* Optional providers are imports in this translation unit. Mach-O needs
 * weak_import for an absent provider to have a NULL address. */
#if defined(__APPLE__)
#define CETTA_ATOM_OPTIONAL_IMPORT __attribute__((weak_import))
#else
#define CETTA_ATOM_OPTIONAL_IMPORT __attribute__((weak))
#endif

const char *space_module_display_name(const void *space)
    CETTA_ATOM_OPTIONAL_IMPORT;
bool space_retain_in_arena(const void *space, Arena *arena)
    CETTA_ATOM_OPTIONAL_IMPORT;

/* The rational-term module (term_graph.c).  A link unit without it builds
 * no graph, so no GV_TERM_GRAPH atom reaches its code. */
const CettaTermGraphRef *term_graph_ref(const CettaTermGraph *graph,
                                        uint32_t node) CETTA_ATOM_OPTIONAL_IMPORT;
void term_graph_retain(void *graph) CETTA_ATOM_OPTIONAL_IMPORT;
void term_graph_release(void *graph) CETTA_ATOM_OPTIONAL_IMPORT;
bool term_graph_infinite(const CettaTermGraph *graph, uint32_t node) CETTA_ATOM_OPTIONAL_IMPORT;
bool term_graph_value_eq(Atom *left, Atom *right,
                         bool (*leaf_eq)(Atom *, Atom *)) CETTA_ATOM_OPTIONAL_IMPORT;
uint32_t term_graph_view_hash(Atom *atom,
                              uint32_t (*leaf_hash)(Atom *))
    CETTA_ATOM_OPTIONAL_IMPORT;
void term_graph_print(const CettaTermGraphRef *ref, FILE *out,
                      bool petta) CETTA_ATOM_OPTIONAL_IMPORT;
Atom *term_graph_open_value(Arena *arena, Atom *atom) CETTA_ATOM_OPTIONAL_IMPORT;

/* Standalone atom tests need not link the optional tensor operations. They
 * cannot construct a tensor without its payload implementation. */
void cetta_dense_tensor_v1_retain(void *tensor) CETTA_ATOM_OPTIONAL_IMPORT;
void cetta_dense_tensor_v1_release(void *tensor) CETTA_ATOM_OPTIONAL_IMPORT;
size_t cetta_dense_tensor_v1_retained_bytes(const CettaDenseTensorV1 *tensor) CETTA_ATOM_OPTIONAL_IMPORT;
bool cetta_dense_tensor_v1_equal(const CettaDenseTensorV1 *left, const CettaDenseTensorV1 *right)
    CETTA_ATOM_OPTIONAL_IMPORT;
uint32_t cetta_dense_tensor_v1_hash(const CettaDenseTensorV1 *tensor) CETTA_ATOM_OPTIONAL_IMPORT;
void cetta_dense_tensor_v1_print(const CettaDenseTensorV1 *tensor, FILE *out) CETTA_ATOM_OPTIONAL_IMPORT;

#define CETTA_ATOM_DEEP_COPY_MEMO_INLINE_CAP 64u

#ifndef CETTA_STRUCTURAL_NAME_TRANSPORT_MUTATION
#define CETTA_STRUCTURAL_NAME_TRANSPORT_MUTATION 0
#endif

#ifndef CETTA_PRIME_CONTEXT_MUTATION
#define CETTA_PRIME_CONTEXT_MUTATION 0
#endif

struct CettaBigInt {
    /* A leaf starts with limbs, decimal text, or both. Each cached view
     * is immutable once published. Large payloads have an owner shared
     * by all arenas holding that value. */
    _Atomic(char *) text;
#if CETTA_BUILD_WITH_GMP
    union {
        mpz_t value;
        _Atomic(mpz_ptr) parsed;
    };
    bool has_value; /* Inline limbs. Otherwise a retained leaf owns parsed. */
    bool retained;
#endif
};

struct CettaRational {
    const char *text;
#if CETTA_BUILD_WITH_GMP
    mpq_t value;
    bool has_value;
#endif
};

struct ArenaFinalizer {
    void (*fn)(void *);
    void *ptr;
    struct ArenaFinalizer *next;
    CettaStorageVisitor storage;
    bool external_owner;
    size_t accounted_payload_bytes;
};

/* One hold per distinct (owner, release) pair.  The holds are finalizers on
 * the arena's chain; `holds` lists them in acquisition order and `slots`
 * indexes them, with the same discipline as the frame-identity set below: a
 * reset pops holds newest first, so the popped hold is always the last record
 * and survivors' probe chains never pass through it.  A hold's storage
 * visitor, when its owner has one, is the finalizer's `storage`. */
struct ArenaRetainedOwnerSet {
    ArenaFinalizer **holds;   /* acquisition order                    */
    uint32_t *slots;          /* index slot -> record position + 1    */
    uint32_t *index;          /* record position -> its index slot    */
    uint32_t len;
    uint32_t cap;
    uint32_t slot_cap;        /* power of two, or zero                */
    uint32_t slot_mask;
};

typedef struct {
    Atom atom;
    void *owner;
    void *lifetime;
    void (*retain)(void *);
    void (*release)(void *);
    CettaStorageVisitor storage;
    size_t (*footprint)(void *);
} NativeHandleIdentifier;

/* Large byte values travel through many publication arenas. Retain their
 * immutable storage instead of copying every byte at each boundary. Small
 * strings remain inline arena allocations; neither form changes Atom's ABI. */
typedef struct {
    _Atomic(size_t) references;
    size_t length;
    char bytes[];
} AtomStringStorage;

typedef struct {
    Atom atom;
    AtomStringStorage *storage;
} RetainedStringAtom;


static bool arena_retained_owner_set_find(const ArenaRetainedOwnerSet *set,
                                          const void *owner,
                                          void (*release)(void *));

static void atom_string_storage_retain(void *ptr) {
    AtomStringStorage *storage = ptr;
    size_t before = atomic_fetch_add_explicit(&storage->references, 1u,
                                              memory_order_relaxed);
    if (before == SIZE_MAX)
        abort();
}

static void atom_string_storage_release(void *ptr) {
    AtomStringStorage *storage = ptr;
    if (atomic_fetch_sub_explicit(&storage->references, 1u,
                                  memory_order_acq_rel) == 1u)
        free(storage);
}

static void atom_string_storage_census(const void *raw, CettaStorageCensus *census) {
    const AtomStringStorage *storage = raw;
    if (storage)
        cetta_storage_object(census, storage,
            sizeof(*storage) + storage->length + 1u, CETTA_STORAGE_BLOCK);
}

static Atom *atom_string_retain_storage(Arena *arena, const Atom *value,
                                        AtomStringStorage *storage) {
    bool held = arena_retained_owner_set_find(arena->retained_owners, storage,
                                              atom_string_storage_release);
    if (!arena_retain_owner_with_storage(arena, storage, atom_string_storage_retain,
                            atom_string_storage_release, atom_string_storage_census))
        return NULL;
    /* Count each reachable buffer once in this arena's allocation pressure,
     * including a restored survivor. Sharing across arenas is conservative
     * pressure accounting, not a claim of unique physical allocation. */
    if (!held)
        arena_account_external_bytes(arena, sizeof(*storage) + cetta_text_room(storage->length));
    RetainedStringAtom *copy = arena_alloc(arena, sizeof(*copy));
    if (!copy) return NULL;
    atom_header_copy(&copy->atom, value);
    copy->atom.arena_id = arena->identity;
    copy->atom.name_key = NULL;
    copy->atom.structural_facts |= ATOM_STRUCTURAL_STRING_STORAGE;
    copy->atom.ground.sval = storage->bytes;
    copy->storage = storage;
    return &copy->atom;
}

static CettaBigInt *cetta_bigint_clone_owned(const CettaBigInt *src);
static void cetta_bigint_free_owned(CettaBigInt *big);
static CettaRational *cetta_rational_clone_owned(const CettaRational *src);
static void cetta_rational_free_owned(CettaRational *rat);
static Atom *atom_prime_context_deep_copy(
    Arena *dst, const CettaPrimeContext *context);
static _Atomic(uint64_t) g_hashcons_reclamation_epoch = 1u;
static _Atomic(uint64_t) g_hashcons_next_instance = 1u;

typedef struct {
    const Atom *src;
    Atom *dst;
} AtomDeepCopyMemoSlot;

typedef struct {
    Atom **source_end;
    Atom *longest;
    Atom *recent;
} AtomDeepCopyBufferSlot;

typedef struct {
    AtomDeepCopyArenaPair pair;
    uint32_t source_identity, destination_identity;
    uint32_t source_older, destination_older;
    uint64_t source_epoch, destination_epoch;
    CettaArenaRuntimeKind runtime_kind;
    bool scalar_cache;
    uint32_t block_capacity;
    bool block_growth;
    const HashConsTable *hashcons;
} AtomDeepCopyArenaState;

/* The storage a session copies out of that dies when the session ends: for
 * each dying arena, its atoms outside the kept ranges, which are the storage
 * that arena keeps below the caller's mark.  A copied atom of a dying arena
 * records its copy in place (ATOM_ARENA_ID_FORWARDED, and its name key the
 * copy) rather than in the session's table.  Both lists grow as needed: any
 * number of dying arenas, and of blocks kept below a mark. */
typedef struct {
    uint32_t identity;
    uint32_t kept_len;
    uintptr_t *kept;          /* kept_len pairs: start, end */
} AtomDeepCopyDyingArena;

typedef struct {
    uint32_t len;
    uint32_t cap;
    AtomDeepCopyDyingArena *arenas;
    /* A copy from live sources may use pages instead of overwriting
     * the sources. The two forms of forwarding are disjoint. */
    struct AtomCopyPages *pages;
} AtomDeepCopyRegion;

/* The identity of a freed arena struct: never an atom's.  Allocating from
 * it is fatal until arena_init opens it again.  (ATOM_ARENA_ID_FORWARDED,
 * the arena id of an atom whose copy it records, is in atom.h.) */
#define ARENA_ID_DEAD (UINT32_MAX - 1u)

/* Arena identities are reclaimable names (binding/name_space.h): an arena
 * owns its name from arena_init to arena_free, and a younger arena linked
 * to it as its older generation owns it too, so the name is reused only
 * once neither can name the arena's atoms.  An identity's generation is the
 * arena's reset epoch, which continues across incarnations of the name, so
 * an (identity, reset epoch) pair never repeats. */
static CettaNameSpace g_arena_names =
    CETTA_NAME_SPACE_INITIALIZER("arena identities", 1u, ARENA_ID_DEAD);
static _Thread_local CettaNameLocal g_arena_name_local;
CETTA_NAME_SPACE_ONCE_FUNCTION(arena_names_once, g_arena_names)

typedef struct AtomDeepCopyMemo {
    AtomDeepCopyMemoSlot inline_slots[CETTA_ATOM_DEEP_COPY_MEMO_INLINE_CAP];
    AtomDeepCopyMemoSlot *slots;
    size_t cap;
    size_t used;
    AtomDeepCopyBufferSlot *buffers;
    size_t buffer_cap;
    size_t buffer_used;
    /* NULL when the ordinary forwarding table below suffices. */
    const AtomDeepCopyRegion *region;
    AtomDeepCopyArenaState *arenas;
    size_t arena_count;
    size_t arena_capacity;
    uint64_t arena_symbol_table;
    bool snapshot, snapshot_unsupported;
    uint32_t snapshot_identity;
    uint64_t snapshot_epoch;
    const HashConsTable *global_owner;
    uint64_t global_instance, global_symbols;
    uint32_t global_count, global_symbol_count;
    const Atom *global_unit;
    struct AtomDeepCopyMemo *global_nodes;
    /* Whether copies drop HE's evaluated marks (a space storing syntax). */
    bool strip_he_marks;
    const uint32_t *loan_arenas;
    size_t loan_arena_count;
} AtomDeepCopyMemo;

typedef struct {
    const void *kind;
    const void *source;
    void *image;
    size_t bytes;
    AtomDeepCopyObjectLifetime retain, release;
    const Arena *destination;
    uint32_t destination_identity;
    uint64_t destination_epoch;
} AtomDeepCopyObjectSlot;

static _Thread_local unsigned g_atom_deep_copy_strip_he_marks;

void atom_deep_copy_strip_he_marks_enter(void) {
    g_atom_deep_copy_strip_he_marks++;
}

void atom_deep_copy_strip_he_marks_leave(void) {
    if (g_atom_deep_copy_strip_he_marks)
        g_atom_deep_copy_strip_he_marks--;
}

/* Whether copying `source` keeps HE's evaluated mark: the copy of a value
 * is the same value, built unshared (never a list buffer view). */
static inline bool atom_deep_copy_keeps_he_mark(const AtomDeepCopyMemo *memo,
                                                const Atom *source) {
    return !memo->strip_he_marks &&
           (source->flags & ATOM_FLAG_HE_EVALUATED) != 0u;
}

/* Whether a copy may share `source` (a settled subtree or a list buffer)
 * rather than rebuild it: a copy that drops evaluated marks rebuilds what
 * may hold one. */
static inline bool atom_deep_copy_may_share(const AtomDeepCopyMemo *memo,
                                            const Atom *source) {
    return !atom_deep_copy_keeps_he_mark(memo, source) &&
           !(memo->strip_he_marks && atom_may_hold_he_mark(source));
}

/* A temporary loan deliberately does not use the older-generation ownership
 * test: a later ordinary publication must still materialize this graph. */
static __attribute__((noinline, cold)) bool atom_deep_copy_may_loan(
        const AtomDeepCopyMemo *memo, const Atom *source) {
    if (!memo->loan_arena_count || !source->arena_id ||
        !(source->flags & ATOM_FLAG_ARENA_CLOSED) ||
        (source->flags & (ATOM_FLAG_HAS_IDENTITY_GROUNDED |
                          ATOM_FLAG_HAS_THREAD_LOCAL_RESOURCE)) ||
        !atom_deep_copy_may_share(memo, source))
        return false;
    for (size_t index = 0u; index < memo->loan_arena_count; index++)
        if (source->arena_id == memo->loan_arenas[index])
            return true;
    return false;
}

typedef struct AtomDeepCopyInventory {
    const void *kind;
    void *value;
    AtomDeepCopyInventoryRelease release;
    CettaStorageVisitor storage;
    struct AtomDeepCopyInventory *next;
} AtomDeepCopyInventory;

typedef struct AtomDeepCopyCursor AtomDeepCopyCursor;

struct AtomDeepCopySession {
    Arena *dst;
    AtomDeepCopyDestinationScope *destination_scope;
    AtomDeepCopyObjectSlot *objects_by_source;
    AtomDeepCopyObjectSlot *objects_by_image;
    size_t object_count, object_capacity;
    AtomDeepCopyMemo memo;
    AtomDeepCopyResolver resolver;
    void *resolver_context;
    AtomDeepCopyLeafMap map;
    void *map_context;
    bool failed;
    bool started;
    AtomDeepCopyRegion region;
    AtomDeepCopyInventory *inventories;
    AtomDeepCopyCursor *cursor;
};

bool atom_deep_copy_session_retain_frame(
        AtomDeepCopySession *session, CettaFrameIdentity identity) {
    return session && atom_deep_copy_session_targets(session, session->dst) &&
        (cetta_frame_identity_is_none(identity) ||
        arena_retain_frame_identity(session->dst, identity));
}

/* ── Arena ──────────────────────────────────────────────────────────────── */

_Noreturn void cetta_oom(size_t size) {
    fprintf(stderr, "fatal: out of memory allocating %zu bytes\n", size);
    abort();
}

static bool arena_runtime_counter_lane(CettaArenaRuntimeKind kind,
                                       CettaRuntimeCounter *alloc_counter,
                                       CettaRuntimeCounter *live_peak_counter,
                                       CettaRuntimeCounter *reserved_peak_counter) {
    switch (kind) {
    case CETTA_ARENA_RUNTIME_KIND_PERSISTENT:
        if (alloc_counter)
            *alloc_counter = CETTA_RUNTIME_COUNTER_PERSISTENT_ARENA_ALLOC_BYTES;
        if (live_peak_counter)
            *live_peak_counter = CETTA_RUNTIME_COUNTER_PERSISTENT_ARENA_LIVE_BYTES_PEAK;
        if (reserved_peak_counter)
            *reserved_peak_counter = CETTA_RUNTIME_COUNTER_PERSISTENT_ARENA_RESERVED_BYTES_PEAK;
        return true;
    case CETTA_ARENA_RUNTIME_KIND_EVAL:
        if (alloc_counter)
            *alloc_counter = CETTA_RUNTIME_COUNTER_EVAL_ARENA_ALLOC_BYTES;
        if (live_peak_counter)
            *live_peak_counter = CETTA_RUNTIME_COUNTER_EVAL_ARENA_LIVE_BYTES_PEAK;
        if (reserved_peak_counter)
            *reserved_peak_counter = CETTA_RUNTIME_COUNTER_EVAL_ARENA_RESERVED_BYTES_PEAK;
        return true;
    case CETTA_ARENA_RUNTIME_KIND_SCRATCH:
        if (alloc_counter)
            *alloc_counter = CETTA_RUNTIME_COUNTER_SCRATCH_ARENA_ALLOC_BYTES;
        if (live_peak_counter)
            *live_peak_counter = CETTA_RUNTIME_COUNTER_SCRATCH_ARENA_LIVE_BYTES_PEAK;
        if (reserved_peak_counter)
            *reserved_peak_counter = CETTA_RUNTIME_COUNTER_SCRATCH_ARENA_RESERVED_BYTES_PEAK;
        return true;
    case CETTA_ARENA_RUNTIME_KIND_SURVIVOR:
        if (alloc_counter)
            *alloc_counter =
                CETTA_RUNTIME_COUNTER_QUERY_EPISODE_SURVIVOR_ARENA_ALLOC_BYTES;
        if (live_peak_counter)
            *live_peak_counter =
                CETTA_RUNTIME_COUNTER_QUERY_EPISODE_SURVIVOR_ARENA_LIVE_BYTES_PEAK;
        if (reserved_peak_counter)
            *reserved_peak_counter =
                CETTA_RUNTIME_COUNTER_QUERY_EPISODE_SURVIVOR_ARENA_RESERVED_BYTES_PEAK;
        return true;
    default:
        return false;
    }
}

static void arena_runtime_note_usage(const Arena *a) {
    CettaRuntimeCounter live_peak_counter;
    CettaRuntimeCounter reserved_peak_counter;

    if (!a ||
        !arena_runtime_counter_lane(a->runtime_kind, NULL, &live_peak_counter,
                                    &reserved_peak_counter))
        return;
    cetta_runtime_stats_update_max(
        live_peak_counter, (uint64_t)arena_accounted_live_bytes(a));
    cetta_runtime_stats_update_max(reserved_peak_counter,
                                   (uint64_t)a->reserved_bytes);
}

static void arena_runtime_note_spare(const Arena *a) {
    if (!a)
        return;
    cetta_runtime_stats_update_max(CETTA_RUNTIME_COUNTER_ARENA_SPARE_BLOCKS_PEAK,
                                   (uint64_t)a->spare_block_count);
    cetta_runtime_stats_update_max(CETTA_RUNTIME_COUNTER_ARENA_SPARE_BYTES_PEAK,
                                   (uint64_t)a->spare_bytes);
}

static void arena_runtime_note_alloc(const Arena *a, size_t size) {
    CettaRuntimeCounter alloc_counter;
    CettaRuntimeCounter live_peak_counter;
    CettaRuntimeCounter reserved_peak_counter;

    if (!a ||
        !arena_runtime_counter_lane(a->runtime_kind, &alloc_counter,
                                    &live_peak_counter,
                                    &reserved_peak_counter))
        return;
    if (a->runtime_kind == CETTA_ARENA_RUNTIME_KIND_SURVIVOR) {
        /* Record the aggregate and its unique semantic role under the same
         * lock.  This is the executable conservation boundary: every
         * survivor byte belongs to exactly one role, including OTHER. */
        cetta_runtime_stats_note_survivor_allocation((uint64_t)size);
    } else {
        cetta_runtime_stats_add(alloc_counter, (uint64_t)size);
    }
    cetta_runtime_stats_update_max(
        live_peak_counter, (uint64_t)arena_accounted_live_bytes(a));
    cetta_runtime_stats_update_max(reserved_peak_counter,
                                   (uint64_t)a->reserved_bytes);
}

/* ── Resource ledger (runtime statistics only) ─────────────────────────
 * An arena created while statistics are enabled is charged, under its
 * ledger tag, one live arena and the bytes of every block it holds (spare
 * blocks included), until it is freed.  Each charge is returned by the
 * arena that made it, so the gauges return to zero with the arenas. */

static CettaArenaLedgerTag arena_ledger_tag_for_kind(
        CettaArenaRuntimeKind kind) {
    switch (kind) {
    case CETTA_ARENA_RUNTIME_KIND_PERSISTENT: return CETTA_ARENA_LEDGER_PERSISTENT;
    case CETTA_ARENA_RUNTIME_KIND_EVAL: return CETTA_ARENA_LEDGER_EVAL;
    case CETTA_ARENA_RUNTIME_KIND_SCRATCH: return CETTA_ARENA_LEDGER_SCRATCH;
    case CETTA_ARENA_RUNTIME_KIND_SURVIVOR: return CETTA_ARENA_LEDGER_SURVIVOR;
    default: return CETTA_ARENA_LEDGER_OTHER;
    }
}

static void arena_ledger_charge(CettaArenaLedgerTag tag, int64_t arenas,
                                int64_t bytes) {
    if (tag == CETTA_ARENA_LEDGER_NONE)
        return;
    CettaRuntimeCounter base = (CettaRuntimeCounter)(
        CETTA_RUNTIME_COUNTER_ARENA_LEDGER_OTHER_LIVE +
        4u * ((uint32_t)tag - (uint32_t)CETTA_ARENA_LEDGER_OTHER));
    if (arenas)
        cetta_runtime_stats_gauge_add(base, (CettaRuntimeCounter)(base + 1u),
                                      arenas);
    if (bytes)
        cetta_runtime_stats_gauge_add((CettaRuntimeCounter)(base + 2u),
                                      (CettaRuntimeCounter)(base + 3u),
                                      bytes);
}

static void arena_ledger_open(Arena *a) {
    a->ledger_tag_named = false;
    a->ledger_tag = cetta_runtime_stats_is_enabled()
        ? (uint8_t)arena_ledger_tag_for_kind(a->runtime_kind)
        : (uint8_t)CETTA_ARENA_LEDGER_NONE;
    arena_ledger_charge((CettaArenaLedgerTag)a->ledger_tag, 1, 0);
}

static void arena_ledger_close(Arena *a) {
    arena_ledger_charge((CettaArenaLedgerTag)a->ledger_tag, -1,
                        -(int64_t)a->reserved_bytes);
    a->ledger_tag = (uint8_t)CETTA_ARENA_LEDGER_NONE;
}

static void arena_ledger_retag(Arena *a, CettaArenaLedgerTag tag) {
    if (a->ledger_tag == CETTA_ARENA_LEDGER_NONE || a->ledger_tag == tag)
        return;
    arena_ledger_charge((CettaArenaLedgerTag)a->ledger_tag, -1,
                        -(int64_t)a->reserved_bytes);
    a->ledger_tag = (uint8_t)tag;
    arena_ledger_charge(tag, 1, (int64_t)a->reserved_bytes);
}

static void arena_ledger_stock(int64_t bytes) {
    cetta_runtime_stats_gauge_add(CETTA_RUNTIME_COUNTER_ARENA_STOCK_BYTES,
                                  CETTA_RUNTIME_COUNTER_ARENA_STOCK_BYTES_PEAK,
                                  bytes);
}

void *cetta_malloc(size_t size) {
    void *ptr = malloc(size == 0 ? 1 : size);
    if (!ptr && !(cetta_native_memory_recover && cetta_native_memory_recover())) cetta_oom(size);
    return ptr;
}

void *cetta_realloc(void *ptr, size_t size) {
    void *out = realloc(ptr, size == 0 ? 1 : size);
    if (!out && !(cetta_native_memory_recover && cetta_native_memory_recover())) cetta_oom(size);
    return out;
}

/* Short-lived arenas, such as a table generator's machine, return their
 * blocks as fast as they take them.  A thread keeps a few full-size blocks
 * of recycling arenas for the next one: given back to the allocator, they
 * would let it trim the heap top and grow it again around every such
 * lifetime.  Other arenas leave the allocator's own reuse undisturbed. */
#define ARENA_THREAD_STOCK_BLOCKS 32u

#if defined(__SANITIZE_ADDRESS__)
#define ARENA_STOCK_ASAN 1
#elif defined(__has_feature)
#if __has_feature(address_sanitizer)
#define ARENA_STOCK_ASAN 1
#endif
#endif
#ifdef ARENA_STOCK_ASAN
#include <sanitizer/asan_interface.h>
#define ARENA_STOCK_POISON(block) \
    ASAN_POISON_MEMORY_REGION((block)->data, (block)->capacity)
#define ARENA_STOCK_UNPOISON(block) \
    ASAN_UNPOISON_MEMORY_REGION((block)->data, (block)->capacity)
#else
#define ARENA_STOCK_POISON(block) ((void)(block))
#define ARENA_STOCK_UNPOISON(block) ((void)(block))
#endif

static _Thread_local ArenaBlock *g_arena_stock;
static _Thread_local uint32_t g_arena_stock_len;
static _Thread_local bool g_arena_stock_registered;
static pthread_key_t g_arena_stock_key;
static pthread_once_t g_arena_stock_once = PTHREAD_ONCE_INIT;

static void arena_stock_release(void *unused) {
    (void)unused;
    ArenaBlock *block = g_arena_stock;
    g_arena_stock = NULL;
    g_arena_stock_len = 0u;
    while (block) {
        ArenaBlock *next = block->next;
        ARENA_STOCK_UNPOISON(block);
        arena_ledger_stock(-(int64_t)block->capacity);
        free(block);
        block = next;
    }
}

static void arena_stock_key_init(void) {
    (void)pthread_key_create(&g_arena_stock_key, arena_stock_release);
}

/* A thread's stock is released when the thread exits. */
static void arena_retire_block(ArenaBlock *block, bool recycle) {
    if (!recycle || block->capacity != ARENA_BLOCK_SIZE ||
        g_arena_stock_len >= ARENA_THREAD_STOCK_BLOCKS ||
        !cetta_native_memory_can_cache(block)) {
        free(block);
        return;
    }
    if (!g_arena_stock_registered) {
        (void)pthread_once(&g_arena_stock_once, arena_stock_key_init);
        (void)pthread_setspecific(g_arena_stock_key, (void *)1);
        g_arena_stock_registered = true;
    }
    block->next = g_arena_stock;
    block->used = 0;
    ARENA_STOCK_POISON(block);
    g_arena_stock = block;
    g_arena_stock_len++;
    arena_ledger_stock((int64_t)block->capacity);
}

static ArenaBlock *arena_stock_take(void) {
    ArenaBlock *block = g_arena_stock;
    if (!block)
        return NULL;
    ARENA_STOCK_UNPOISON(block);
    g_arena_stock = block->next;
    g_arena_stock_len--;
    block->next = NULL;
    block->used = 0;
    arena_ledger_stock(-(int64_t)block->capacity);
    return block;
}

/* A new block, from the thread's stock when it is full-size.  Out of line,
 * so the claim path of small arenas stays as short as before. */
static __attribute__((noinline)) ArenaBlock *arena_block_alloc(
    size_t capacity, bool recycle, bool fallible) {
    ArenaBlock *block = recycle && capacity == ARENA_BLOCK_SIZE &&
                         cetta_native_memory_can_reuse()
        ? arena_stock_take() : NULL;
    if (block)
        return block;
    size_t bytes;
    if (__builtin_add_overflow(sizeof(ArenaBlock) - ARENA_BLOCK_SIZE, capacity, &bytes)) {
        if (fallible) { errno = EOVERFLOW; return NULL; }
        cetta_oom(capacity);
    }
    block = malloc(bytes);
    if (!block) {
        if (fallible || (cetta_native_memory_recover && cetta_native_memory_recover())) return NULL;
        cetta_oom(bytes);
    }
    block->capacity = capacity;
    block->used = 0;
    block->next = NULL;
    return block;
}

static void arena_free_block_list(ArenaBlock *head, bool recycle) {
    while (head) {
        ArenaBlock *next = head->next;
        arena_retire_block(head, recycle);
        head = next;
    }
}

static ArenaBlock *arena_take_spare_block(Arena *a, size_t min_capacity) {
    ArenaBlock **link = &a->spare;
    while (*link) {
        ArenaBlock *block = *link;
        if (block->capacity >= min_capacity) {
            *link = block->next;
            block->next = NULL;
            block->used = 0;
            a->spare_bytes -= block->capacity;
            a->spare_block_count--;
            cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_ARENA_SPARE_HIT);
            arena_runtime_note_spare(a);
            return block;
        }
        link = &block->next;
    }
    return NULL;
}

/* An arena's storage ends with arena_free; only arena_init opens it again.
 * Every allocation from a freed arena reaches a block claim first, since
 * freeing drops all its blocks, so the check costs nothing elsewhere. */
static __attribute__((cold, noinline)) void arena_used_after_free(void) {
    fputs("fatal: arena used after arena_free without arena_init\n", stderr);
    abort();
}

static ArenaBlock *arena_claim_block(Arena *a, size_t min_capacity, bool fallible) {
    if (__builtin_expect(a->identity == ARENA_ID_DEAD, 0)) {
        if (cetta_native_memory_failed && cetta_native_memory_failed()) return NULL;
        arena_used_after_free();
    }
    ArenaBlock *block = arena_take_spare_block(a, min_capacity);
    if (block)
        return block;
    cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_ARENA_SPARE_MISS);

    size_t capacity = a->block_capacity ? a->block_capacity
                                        : ARENA_BLOCK_SIZE;
    if (a->block_growth == ARENA_GROWTH_POW2) {
        /* The least power of two at or above what the arena holds and the
         * least block: the block is that less what it holds. */
        size_t total = a->reserved_bytes + capacity;
        size_t power = total <= 1u ? 1u
            : (size_t)1 << (64 - __builtin_clzll((unsigned long long)total - 1u));
        capacity = power - a->reserved_bytes;
        if (capacity > ARENA_BLOCK_SIZE)
            capacity = ARENA_BLOCK_SIZE;
    } else if (a->block_growth && a->reserved_bytes > capacity)
        capacity = a->reserved_bytes < ARENA_BLOCK_SIZE
            ? a->reserved_bytes : ARENA_BLOCK_SIZE;
    if (min_capacity > capacity)
        capacity = min_capacity;
    block = arena_block_alloc(capacity, a->recycle_blocks, fallible);
    if (!block) return NULL;
    a->reserved_bytes += block->capacity;
    a->block_count++;
    arena_ledger_charge((CettaArenaLedgerTag)a->ledger_tag, 0,
                        (int64_t)block->capacity);
    arena_runtime_note_usage(a);
    return block;
}

static void arena_push_spare_list(Arena *a, ArenaBlock *blocks) {
    if (!a || !blocks)
        return;
    ArenaBlock *tail = blocks;
    uint32_t recycled_blocks = 0;
    size_t recycled_bytes = 0;
    while (tail) {
        recycled_blocks++;
        recycled_bytes += tail->capacity;
        if (!tail->next)
            break;
        tail = tail->next;
    }
    tail->next = a->spare;
    a->spare = blocks;
    a->spare_block_count += recycled_blocks;
    a->spare_bytes += recycled_bytes;
    cetta_runtime_stats_add(CETTA_RUNTIME_COUNTER_ARENA_SPARE_RECYCLE_BLOCK,
                            recycled_blocks);
    arena_runtime_note_spare(a);
}

static bool arena_block_list_owns_ptr(const ArenaBlock *head, const void *ptr) {
    const char *p = (const char *)ptr;
    for (const ArenaBlock *b = head; b; b = b->next) {
        const char *lo = b->data;
        const char *hi = b->data + b->capacity;
        if (p >= lo && p < hi)
            return true;
    }
    return false;
}

bool arena_owns_ptr(const Arena *a, const void *ptr) {
    if (!a || !ptr)
        return false;
    return arena_block_list_owns_ptr(a->head, ptr) ||
           arena_block_list_owns_ptr(a->spare, ptr);
}

bool arena_has_live_span(const Arena *arena, const void *source, size_t bytes) {
    if (!arena || !source || !bytes) return false;
    uintptr_t address = (uintptr_t)source;
    for (const ArenaBlock *block = arena->head; block; block = block->next) {
        uintptr_t start = (uintptr_t)block->data;
        if (address >= start && address - start <= block->used &&
            bytes <= block->used - (address - start)) return true;
    }
    return false;
}

bool arena_owns_atom(const Arena *a, const Atom *atom) {
    return a && atom && a->identity != 0u &&
           atom->arena_id == a->identity;
}

#if CETTA_PROVENANCE_ASSERT
typedef struct ProvenanceArenaNode {
    const Arena *arena;
    struct ProvenanceArenaNode *next;
} ProvenanceArenaNode;

static pthread_mutex_t g_provenance_arena_mutex = PTHREAD_MUTEX_INITIALIZER;
static ProvenanceArenaNode *g_provenance_arenas = NULL;

static const char *arena_runtime_kind_name(CettaArenaRuntimeKind kind) {
    switch (kind) {
    case CETTA_ARENA_RUNTIME_KIND_PERSISTENT: return "PERSISTENT";
    case CETTA_ARENA_RUNTIME_KIND_EVAL: return "EVAL";
    case CETTA_ARENA_RUNTIME_KIND_SCRATCH: return "SCRATCH";
    case CETTA_ARENA_RUNTIME_KIND_SURVIVOR: return "SURVIVOR";
    default: return "OTHER";
    }
}

static bool provenance_tracks_kind(CettaArenaRuntimeKind kind) {
    return kind == CETTA_ARENA_RUNTIME_KIND_EVAL ||
           kind == CETTA_ARENA_RUNTIME_KIND_SURVIVOR;
}

static void provenance_unregister_arena(const Arena *arena) {
    if (!arena)
        return;
    pthread_mutex_lock(&g_provenance_arena_mutex);
    ProvenanceArenaNode **link = &g_provenance_arenas;
    while (*link) {
        ProvenanceArenaNode *node = *link;
        if (node->arena == arena) {
            *link = node->next;
            free(node);
            pthread_mutex_unlock(&g_provenance_arena_mutex);
            return;
        }
        link = &node->next;
    }
    pthread_mutex_unlock(&g_provenance_arena_mutex);
}

static void provenance_register_arena(const Arena *arena) {
    if (!arena || !provenance_tracks_kind(arena->runtime_kind))
        return;
    pthread_mutex_lock(&g_provenance_arena_mutex);
    for (ProvenanceArenaNode *node = g_provenance_arenas; node;
         node = node->next) {
        if (node->arena == arena) {
            pthread_mutex_unlock(&g_provenance_arena_mutex);
            return;
        }
    }
    ProvenanceArenaNode *node = cetta_malloc(sizeof(*node));
    node->arena = arena;
    node->next = g_provenance_arenas;
    g_provenance_arenas = node;
    pthread_mutex_unlock(&g_provenance_arena_mutex);
}

typedef struct {
    const Arena *arena;
    uint32_t older_identity;
} ProvenanceOwners;

static const Arena *provenance_transient_owner_of(const void *ptr,
                                                  ProvenanceOwners allowed_owner) {
    const Arena *owner = NULL;
    if (!ptr)
        return NULL;
    pthread_mutex_lock(&g_provenance_arena_mutex);
    for (ProvenanceArenaNode *node = g_provenance_arenas; node;
         node = node->next) {
        const Arena *arena = node->arena;
        if (arena == allowed_owner.arena ||
            (allowed_owner.older_identity != 0u &&
             arena->identity == allowed_owner.older_identity))
            continue;
        if (arena_owns_ptr(arena, ptr)) {
            owner = arena;
            break;
        }
    }
    pthread_mutex_unlock(&g_provenance_arena_mutex);
    return owner;
}

static void provenance_fail(Atom *root, const char *site, const char *what,
                            const void *ptr, const Arena *owner) {
    fprintf(stderr,
            "fatal: CETTA_PROVENANCE_ASSERT: %s retains %s pointer %p "
            "from %s arena\n",
            site ? site : "<unknown-site>", what ? what : "unknown",
            ptr, owner ? arena_runtime_kind_name(owner->runtime_kind) : "unknown");
    if (root) {
        fprintf(stderr, "  root atom: ");
        atom_print(root, stderr);
        fputc('\n', stderr);
    }
    abort();
}

static void provenance_check_ptr(Atom *root, const char *site,
                                 ProvenanceOwners allowed_owner,
                                 const char *what, const void *ptr) {
    const Arena *owner = provenance_transient_owner_of(ptr, allowed_owner);
    if (owner)
        provenance_fail(root, site, what, ptr, owner);
}

typedef struct {
    const void **slots;
    size_t cap;
    size_t used;
} ProvenancePointerSet;

static size_t provenance_pointer_hash(const void *ptr) {
    uintptr_t bits = (uintptr_t)ptr;
    bits >>= 4u;
    bits ^= bits >> 17u;
    bits *= (uintptr_t)UINT64_C(0x9e3779b97f4a7c15);
    return (size_t)(bits ^ (bits >> 29u));
}

static void provenance_pointer_set_reserve(
    ProvenancePointerSet *set, size_t needed) {
    size_t cap = set->cap ? set->cap : 64u;
    while (needed > cap / 2u) {
        if (cap > SIZE_MAX / 2u)
            cetta_oom(SIZE_MAX);
        cap *= 2u;
    }
    if (cap == set->cap)
        return;

    const void **slots = cetta_malloc(cap * sizeof(*slots));
    memset(slots, 0, cap * sizeof(*slots));
    size_t mask = cap - 1u;
    for (size_t i = 0u; i < set->cap; i++) {
        const void *item = set->slots[i];
        if (!item)
            continue;
        size_t slot = provenance_pointer_hash(item) & mask;
        while (slots[slot])
            slot = (slot + 1u) & mask;
        slots[slot] = item;
    }
    free(set->slots);
    set->slots = slots;
    set->cap = cap;
}

static bool provenance_pointer_set_insert(
    ProvenancePointerSet *set, const void *ptr) {
    provenance_pointer_set_reserve(set, set->used + 1u);
    size_t mask = set->cap - 1u;
    size_t slot = provenance_pointer_hash(ptr) & mask;
    while (set->slots[slot]) {
        if (set->slots[slot] == ptr)
            return false;
        slot = (slot + 1u) & mask;
    }
    set->slots[slot] = ptr;
    set->used++;
    return true;
}

static void provenance_atom_stack_push(
    Atom ***stack_io, size_t *length_io, size_t *capacity_io,
    Atom **inline_stack, size_t inline_capacity, Atom *atom) {
    if (!atom)
        return;
    if (*length_io == *capacity_io) {
        size_t next_capacity = *capacity_io * 2u;
        if (next_capacity < *capacity_io ||
            next_capacity > SIZE_MAX / sizeof(Atom *))
            cetta_oom(SIZE_MAX);
        if (*stack_io == inline_stack) {
            Atom **grown = cetta_malloc(
                next_capacity * sizeof(*grown));
            memcpy(grown, inline_stack,
                   inline_capacity * sizeof(*grown));
            *stack_io = grown;
        } else {
            *stack_io = cetta_realloc(
                *stack_io, next_capacity * sizeof(**stack_io));
        }
        *capacity_io = next_capacity;
    }
    (*stack_io)[(*length_io)++] = atom;
}

static void provenance_check_atom(Atom *root, Atom *atom, const char *site,
                                  ProvenanceOwners allowed_owner,
                                  uint32_t depth) {
    (void)depth;
    if (!atom)
        return;

    Atom *inline_stack[64];
    Atom **stack = inline_stack;
    size_t length = 0u;
    size_t capacity = sizeof(inline_stack) / sizeof(inline_stack[0]);
    ProvenancePointerSet seen = {0};
    provenance_atom_stack_push(
        &stack, &length, &capacity, inline_stack,
        sizeof(inline_stack) / sizeof(inline_stack[0]), atom);

    while (length > 0u) {
        Atom *current = stack[--length];
        if (!provenance_pointer_set_insert(&seen, current))
            continue;

        provenance_check_ptr(
            root, site, allowed_owner, "Atom", current);
        switch (current->kind) {
        case ATOM_SYMBOL:
            break;
        case ATOM_VAR:
            provenance_atom_stack_push(
                &stack, &length, &capacity, inline_stack,
                sizeof(inline_stack) / sizeof(inline_stack[0]),
                current->name_key);
            break;
        case ATOM_GROUNDED:
            switch (current->ground.gkind) {
        case GV_STRING:
            provenance_check_ptr(root, site, allowed_owner, "string payload",
                                 current->ground.sval);
            break;
        case GV_BIGINT:
            provenance_check_ptr(root, site, allowed_owner, "bigint payload",
                                 current->ground.bigint);
            if (current->ground.bigint) {
                provenance_check_ptr(root, site, allowed_owner, "bigint text",
                                     atomic_load_explicit(
                                         &current->ground.bigint->text,
                                         memory_order_acquire));
            }
            break;
        case GV_RATIONAL:
            provenance_check_ptr(root, site, allowed_owner, "rational payload",
                                 current->ground.rational);
            if (current->ground.rational) {
                provenance_check_ptr(root, site, allowed_owner, "rational text",
                                     current->ground.rational->text);
            }
            break;
        case GV_SPACE:
        case GV_STATE:
        case GV_CAPTURE:
        case GV_BINDINGS:
        case GV_FOREIGN:
            provenance_check_ptr(root, site, allowed_owner, "grounded handle",
                                 current->ground.ptr);
            break;
        case GV_TENSOR:
            /* Native tensors own heap storage, with an arena-retained hold. */
            break;
        case GV_TERM_GRAPH: {
            /* The arena retains the sealed graph; its node record and graph
             * are stable handles, not a recursively unfolded atom tree. */
            const CettaTermGraphRef *ref = current->ground.ptr;
            provenance_check_ptr(root, site, allowed_owner,
                                 "rational term node", ref);
            if (ref)
                provenance_check_ptr(root, site, allowed_owner,
                                     "rational term graph", ref->graph);
            break;
        }
        case GV_INTERNAL_TAG:
            break;
        case GV_STRUCTURAL:
        case GV_SEAL:
            /* A seal object is a heap record retained by the arena's hold,
             * not storage of any arena. */
            break;
        case GV_PRIME_NEED_CAPABILITY:
            provenance_check_ptr(root, site, allowed_owner,
                                 "Prime Need capability",
                                 current->ground.prime_need_capability);
            break;
        case GV_PRIME_CONTEXT: {
            const CettaPrimeContext *frame =
                current->ground.prime_context;
            while (frame) {
                if (!provenance_pointer_set_insert(&seen, frame))
                    break;
                provenance_check_ptr(root, site, allowed_owner,
                                     "Prime context frame", frame);
                provenance_atom_stack_push(
                    &stack, &length, &capacity, inline_stack,
                    sizeof(inline_stack) / sizeof(inline_stack[0]),
                    frame->value);
                provenance_atom_stack_push(
                    &stack, &length, &capacity, inline_stack,
                    sizeof(inline_stack) / sizeof(inline_stack[0]),
                    frame->key);
                frame = frame->parent;
            }
            break;
        }
        case GV_INT:
        case GV_FLOAT:
        case GV_BOOL:
            break;
            }
            break;
        case ATOM_EXPR:
            provenance_check_ptr(
                root, site, allowed_owner, "expr elems",
                current->expr.elems);
            for (CettaExprIndex i = current->expr.len; i > 0u; i--) {
                provenance_atom_stack_push(
                    &stack, &length, &capacity, inline_stack,
                    sizeof(inline_stack) / sizeof(inline_stack[0]),
                    current->expr.elems[i - 1u]);
            }
            break;
        }
    }
    free(seen.slots);
    if (stack != inline_stack)
        free(stack);
}

void cetta_provenance_assert_not_transient(Atom *atom, const char *site) {
    cetta_provenance_assert_not_transient_except(atom, site, NULL);
}

void cetta_provenance_assert_not_transient_except(Atom *atom, const char *site,
                                                 const Arena *allowed_owner) {
    provenance_check_atom(atom, atom, site,
                          (ProvenanceOwners){.arena = allowed_owner}, 0);
}

void cetta_provenance_assert_state_cell_not_transient(const StateCell *cell,
                                                     const char *site) {
    if (!cell)
        return;
    provenance_check_ptr(NULL, site, (ProvenanceOwners){0}, "StateCell", cell);
    StateCellSnapshot snapshot = {0};
    bool held = state_cell_snapshot_acquire && state_cell_snapshot_release &&
        state_cell_snapshot_acquire((StateCell *)cell, &snapshot);
    if (!held)
        snapshot = (StateCellSnapshot){.value = cell->value,
                                      .content_type = cell->content_type};
    provenance_check_atom(snapshot.value, snapshot.value, site, (ProvenanceOwners){0}, 0);
    provenance_check_atom(snapshot.content_type, snapshot.content_type, site,
                          (ProvenanceOwners){0}, 0);
    if (held)
        state_cell_snapshot_release(&snapshot);
}
#else
static void provenance_unregister_arena(const Arena *arena) {
    (void)arena;
}

static void provenance_register_arena(const Arena *arena) {
    (void)arena;
}
#endif

/* Copy elision admits the destination's explicitly linked older generation.
 * Publication diagnostics above still admit only their named arena: a
 * borrowing licence must not become a persistent ownership certificate. */
static inline void provenance_assert_settled(Atom *atom, const char *site,
                                             const Arena *destination) {
#if CETTA_PROVENANCE_ASSERT
    provenance_check_atom(atom, atom, site,
        (ProvenanceOwners){destination, destination->older_identity}, 0);
#else
    (void)atom;
    (void)site;
    (void)destination;
#endif
}

enum {
    HASHCONS_SMALL_INT_MIN = -128,
    HASHCONS_SMALL_INT_MAX = 4095,
    HASHCONS_SMALL_INT_COUNT =
        HASHCONS_SMALL_INT_MAX - HASHCONS_SMALL_INT_MIN + 1,
};

/* The cache is two-way set associative: a symbol may live in either slot of
 * its set, so two symbols whose ids hash alike can both stay cached.  With
 * one slot per symbol, a later symbol colliding with the slot's first owner
 * in a scalar-cache arena (whose owners are never replaced) was never cached
 * at all, and which symbols collide shifts whenever the symbol table grows. */
enum {
    ARENA_SYMBOL_CACHE_LOG2_CAPACITY = 6u,
    ARENA_SYMBOL_CACHE_CAPACITY =
        1u << ARENA_SYMBOL_CACHE_LOG2_CAPACITY,
    ARENA_SYMBOL_CACHE_WAYS = 2u,
    ARENA_SYMBOL_CACHE_LOG2_SETS = ARENA_SYMBOL_CACHE_LOG2_CAPACITY - 1u,
};

_Static_assert(ARENA_SYMBOL_CACHE_CAPACITY <= 64u,
               "arena symbol cache occupancy fits one word");

enum {
    ARENA_INT_CACHE_MIN = -16,
    ARENA_INT_CACHE_CAPACITY = 256,
};

struct ArenaSymbolCache {
    Atom *atoms[ARENA_SYMBOL_CACHE_CAPACITY];
    uint64_t epochs[ARENA_SYMBOL_CACHE_CAPACITY];
    uint64_t occupied;
    /* Per set, the way most recently stored or found; the other one is
     * replaced when both hold live entries of an arena without a scalar
     * cache. */
    uint32_t recent;
    uint64_t symbol_table_instance;
    /* An arena with a scalar cache keeps its canonical scalars here instead,
     * in storage its own resets never reclaim: one atom per symbol slot and
     * per small integer, so the owner stays bounded while the scalars
     * outlive every per-call reset of the arena they are handed out by. */
    Atom *ints[ARENA_INT_CACHE_CAPACITY];
    Arena owner;
    bool owner_ready;
};

static size_t arena_symbol_cache_storage_bytes(
    const ArenaSymbolCache *cache) {
    return cache ? sizeof(*cache) : 0u;
}

static void arena_symbol_cache_free(Arena *a) {
    if (!a || !a->symbol_cache)
        return;
    if (a->symbol_cache->owner_ready)
        arena_free(&a->symbol_cache->owner);
    free(a->symbol_cache);
    a->symbol_cache = NULL;
    if (a->persistent_bytes >= sizeof(ArenaSymbolCache))
        a->persistent_bytes -= sizeof(ArenaSymbolCache);
    else
        a->persistent_bytes = 0u;
}

static _Atomic uint64_t managed_symbol_count;
static _Atomic uint64_t managed_symbol_bytes;
static _Atomic uint64_t managed_symbol_allocated_bytes;

void atom_managed_symbol_stats(AtomManagedSymbolStats *out) {
    if (!out) return;
    out->retained_count = atomic_load_explicit(&managed_symbol_count, memory_order_relaxed);
    out->retained_bytes = atomic_load_explicit(&managed_symbol_bytes, memory_order_relaxed);
    out->allocated_bytes = atomic_load_explicit(&managed_symbol_allocated_bytes, memory_order_relaxed);
}

/* Name an arena for a new incarnation: its identity, and a reset epoch
 * above every epoch an earlier incarnation of that name used. */
static bool arena_take_name(Arena *a) {
    uint32_t name = 0u;
    uint64_t generation = 0u;
    errno = 0;
    if (!cetta_name_acquire(&g_arena_names, &g_arena_name_local,
                            arena_names_once, &name, &generation)) {
        if (!errno) errno = EOVERFLOW;
        return false;
    }
    a->identity = name;
    a->reset_epoch = generation;
    return true;
}

static _Thread_local void *g_arena_resource_scope;

void *arena_current_resource_scope(void) {
    return g_arena_resource_scope;
}

void *arena_set_resource_scope(void *scope) {
    void *previous = g_arena_resource_scope;
    g_arena_resource_scope = scope;
    return previous;
}

bool arena_try_init(Arena *a) {
    if (!a) { errno = EINVAL; return false; }
    a->head = NULL;
    a->spare = NULL;
    a->hashcons = g_hashcons;
    a->symbol_cache = NULL;
    a->persistent_bytes = 0u;
    a->live_bytes = 0;
    a->managed_symbol_count = 0u;
    a->managed_symbol_bytes = 0u;
    a->external_bytes = 0;
    a->retained_resource_bytes = 0u;
    a->state_root_acquisition_generation = 0u;
    a->resource_scope = NULL;
    a->reserved_bytes = 0;
    a->spare_bytes = 0;
    a->block_count = 0;
    a->spare_block_count = 0;
    a->runtime_kind = CETTA_ARENA_RUNTIME_KIND_OTHER;
    a->identity = ARENA_ID_DEAD;
    a->reset_epoch = 0u;
    a->older_identity = 0u;
    a->block_capacity = 0u;
    a->finalizers = NULL;
    a->retained_owners = NULL;
    a->frame_identities = NULL;
    a->scalar_cache = false;
    a->own_symbols = false;
    a->read_elsewhere = false;
    a->recycle_blocks = false;
    a->block_growth = false;
    a->ledger_tag_named = false;
    a->ledger_tag = CETTA_ARENA_LEDGER_NONE;
    if (!arena_take_name(a)) return false;
    arena_ledger_open(a);
    return true;
}

void arena_init(Arena *a) {
    if (!arena_try_init(a)) {
        if (cetta_native_memory_recover && cetta_native_memory_recover()) return;
        perror("fatal: arena initialization");
        abort();
    }
}

void arena_init_detached(Arena *a) {
    arena_init(a);
    a->hashcons = NULL;
}

bool arena_try_init_detached(Arena *a) {
    if (!arena_try_init(a)) return false;
    a->hashcons = NULL;
    return true;
}

void arena_set_block_capacity(Arena *a, size_t capacity) {
    a->block_capacity = capacity > ARENA_BLOCK_SIZE ? 0u
                                                    : (uint32_t)capacity;
    a->block_growth = false;
}

void arena_set_block_growth(Arena *a, size_t first) {
    arena_set_block_capacity(a, first);
    a->block_growth = a->block_capacity != 0u &&
        a->block_capacity < ARENA_BLOCK_SIZE;
}

void arena_set_block_growth_pow2(Arena *a, size_t least) {
    arena_set_block_capacity(a, least);
    a->block_growth = a->block_capacity != 0u &&
                              a->block_capacity < ARENA_BLOCK_SIZE
                          ? ARENA_GROWTH_POW2
                          : ARENA_GROWTH_NONE;
}

static void arena_run_finalizers_until(Arena *a, ArenaFinalizer *stop) {
    while (a->finalizers != stop) {
        ArenaFinalizer *node = a->finalizers;
        a->finalizers = node->next;
        ArenaRetainedOwnerSet *owners = a->retained_owners;
        if (owners && owners->len &&
            node == owners->holds[owners->len - 1u]) {
            owners->len--;
            owners->slots[owners->index[owners->len]] = 0u;
        }
        node->fn(node->ptr);
        free(node);
    }
}

static bool arena_register_finalizer(Arena *a, void (*fn)(void *), void *ptr) {
    ArenaFinalizer *node = cetta_malloc(sizeof(ArenaFinalizer));
    if (!node) return false;
    node->fn = fn;
    node->ptr = ptr;
    node->next = a->finalizers;
    node->storage = NULL;
    node->external_owner = false;
    node->accounted_payload_bytes = 0u;
    a->finalizers = node;
    arena_account_external_bytes(a, sizeof(*node));
    return true;
}

enum {
    ARENA_RETAINED_OWNER_SET_MIN_CAPACITY = 8u,
    ARENA_RETAINED_OWNER_SET_MAX_CAPACITY = UINT32_C(0x80000000),
};

static void arena_account_persistent_bytes(Arena *arena, size_t bytes);

static size_t arena_retained_owner_set_bytes(const ArenaRetainedOwnerSet *set) {
    if (!set)
        return 0u;
    return sizeof(*set) + (size_t)set->cap * sizeof(*set->holds) +
           (size_t)set->cap * sizeof(*set->index) +
           (size_t)set->slot_cap * sizeof(*set->slots);
}

static uint32_t arena_retained_owner_slot(const ArenaRetainedOwnerSet *set,
                                          const void *owner,
                                          void (*release)(void *)) {
    uint64_t mixed = (uint64_t)(uintptr_t)owner ^
        ((uint64_t)(uintptr_t)release << 17u ^
         (uint64_t)(uintptr_t)release >> 47u);
    mixed ^= mixed >> 33u;
    mixed *= UINT64_C(0xff51afd7ed558ccd);
    mixed ^= mixed >> 29u;
    return (uint32_t)mixed & set->slot_mask;
}

static bool arena_retained_owner_set_index_reserve(ArenaRetainedOwnerSet *set,
                                                   uint32_t needed) {
    if (needed > ARENA_RETAINED_OWNER_SET_MAX_CAPACITY / 2u)
        return false;
    uint32_t wanted = ARENA_RETAINED_OWNER_SET_MIN_CAPACITY;
    while (wanted < needed * 2u) {
        if (wanted > ARENA_RETAINED_OWNER_SET_MAX_CAPACITY / 2u)
            return false;
        wanted *= 2u;
    }
    if (set->slot_cap >= wanted)
        return true;
    if(SIZE_MAX/(size_t)wanted<sizeof(*set->slots))return false;
    uint32_t *slots=calloc(wanted,sizeof(*slots));
    if(!slots)return false;
    free(set->slots);set->slots=slots;
    set->slot_cap = wanted;
    set->slot_mask = wanted - 1u;
    /* Reinsert in acquisition order, which keeps every probe chain made of
     * records older than the record it leads to. */
    for (uint32_t i = 0u; i < set->len; i++) {
        uint32_t slot = arena_retained_owner_slot(
            set, set->holds[i]->ptr, set->holds[i]->fn);
        while (set->slots[slot])
            slot = (slot + 1u) & set->slot_mask;
        set->slots[slot] = i + 1u;
        set->index[i] = slot;
    }
    return true;
}

static bool arena_retained_owner_set_records_reserve(ArenaRetainedOwnerSet *set,
                                                     uint32_t needed) {
    if (needed <= set->cap)
        return true;
    uint32_t capacity = set->cap ? set->cap
                                 : ARENA_RETAINED_OWNER_SET_MIN_CAPACITY;
    while (capacity < needed) {
        if (capacity > ARENA_RETAINED_OWNER_SET_MAX_CAPACITY / 2u) {
            capacity = needed;
            break;
        }
        capacity *= 2u;
    }
    if (capacity != 0u &&
        (SIZE_MAX / (size_t)capacity < sizeof(*set->holds)||
         SIZE_MAX / (size_t)capacity < sizeof(*set->index)))
        return false;
    ArenaFinalizer **holds=malloc((size_t)capacity*sizeof(*holds));
    uint32_t *index=malloc((size_t)capacity*sizeof(*index));
    if(!holds||!index) {free(holds);free(index);return false;}
    if(set->len) {
        memcpy(holds,set->holds,(size_t)set->len*sizeof(*holds));
        memcpy(index,set->index,(size_t)set->len*sizeof(*index));
    }
    free(set->holds);free(set->index);set->holds=holds;set->index=index;
    set->cap = capacity;
    return true;
}

/* The newest hold is the likeliest repeat (one owner retained by a run of
 * borrows), so it is checked before the index. */
static bool arena_retained_owner_set_find(const ArenaRetainedOwnerSet *set,
                                          const void *owner,
                                          void (*release)(void *)) {
    if (!set || set->len == 0u)
        return false;
    const ArenaFinalizer *newest = set->holds[set->len - 1u];
    if (newest->ptr == owner && newest->fn == release)
        return true;
    if (!set->slot_cap)
        return false;
    uint32_t slot = arena_retained_owner_slot(set, owner, release);
    for (uint32_t entry; (entry = set->slots[slot]) != 0u;
         slot = (slot + 1u) & set->slot_mask) {
        const ArenaFinalizer *held = set->holds[entry - 1u];
        if (held->ptr == owner && held->fn == release)
            return true;
    }
    return false;
}

bool arena_retain_owner_with_storage(Arena *a, void *owner,
        void (*retain)(void *), void (*release)(void *), CettaStorageVisitor storage) {
    if (!a || !owner || !retain || !release)
        return false;
    if (!a->retained_owners) {
        a->retained_owners = malloc(sizeof(*a->retained_owners));
        if(!a->retained_owners)return false;
        *a->retained_owners = (ArenaRetainedOwnerSet){0};
        arena_account_persistent_bytes(
            a, arena_retained_owner_set_bytes(a->retained_owners));
    }
    ArenaRetainedOwnerSet *set = a->retained_owners;
    if (arena_retained_owner_set_find(set, owner, release))
        return true;
    size_t before = arena_retained_owner_set_bytes(set);
    bool ready=set->len<ARENA_RETAINED_OWNER_SET_MAX_CAPACITY/2u&&
        arena_retained_owner_set_records_reserve(set,set->len+1u)&&
        arena_retained_owner_set_index_reserve(set,set->len+1u);
    /* Capacity can survive a refused acquisition, just as it survives a
     * reset. Charge it before any exit; live membership is still unchanged. */
    arena_account_persistent_bytes(a,arena_retained_owner_set_bytes(set)-before);
    if(!ready)return false;
    ArenaFinalizer *held = malloc(sizeof(*held));
    if(!held)return false;
    retain(owner);
    *held = (ArenaFinalizer){.fn = release, .ptr = owner, .next = a->finalizers,
                             .storage = storage};
    a->finalizers = held;
    uint32_t position = set->len;
    uint32_t slot = arena_retained_owner_slot(set, owner, release);
    while (set->slots[slot])
        slot = (slot + 1u) & set->slot_mask;
    set->slots[slot] = position + 1u;
    set->holds[position] = held;
    set->index[position] = slot;
    set->len = position + 1u;
    /* The set's capacity survives a partial reset; the hold itself is
     * released by the reset that pops it. */
    arena_account_external_bytes(a, sizeof(*held));
    return true;
}

bool arena_retain_owner(Arena *a, void *owner,
                        void (*retain)(void *), void (*release)(void *)) {
    return arena_retain_owner_with_storage(a, owner, retain, release, NULL);
}

bool arena_retains_owner(const Arena *a, const void *owner,
                         void (*release)(void *)) {
    if (!a || !owner || !release)
        return false;
    return arena_retained_owner_set_find(a->retained_owners, owner, release);
}

/* Newest first, as holds are released. */
const void *arena_retained_owner_at(const Arena *arena,
    void (*release)(void *), size_t index) {
    if (!arena || !release || !arena->retained_owners) return NULL;
    const ArenaRetainedOwnerSet *set = arena->retained_owners;
    for (uint32_t i = set->len; i-- > 0u;) {
        const ArenaFinalizer *held = set->holds[i];
        if (held->fn != release) continue;
        if (!index) return held->ptr;
        index--;
    }
    return NULL;
}

bool arena_retained_owners_satisfy(const Arena *arena,
        bool (*predicate)(const void *,void (*)(void *),CettaStorageVisitor,void *),
        void *context) {
    if(!arena || !predicate) return false;
    const ArenaRetainedOwnerSet *set=arena->retained_owners;
    if(!set) return true;
    if(set->len>set->cap || (set->cap && (!set->holds || !set->index)) ||
        (set->slot_cap && (!set->slots || (set->slot_cap&(set->slot_cap-1u)) ||
            set->slot_mask!=set->slot_cap-1u)) ||
        (set->len && !set->slot_cap)) return false;
    size_t indexed=0u;
    for(uint32_t slot=0u;slot<set->slot_cap;slot++) {
        uint32_t entry=set->slots[slot];
        if(!entry) continue;
        if(entry>set->len || set->index[entry-1u]!=slot) return false;
        indexed++;
    }
    if(indexed!=set->len) return false;
    for(uint32_t i=0u;i<set->len;i++) {
        const ArenaFinalizer *held=set->holds[i];
        if(!held || !held->ptr || !held->fn || set->index[i]>=set->slot_cap ||
            set->slots[set->index[i]]!=i+1u) return false;
    }
    for(uint32_t i=0u;i<set->len;i++) {
        const ArenaFinalizer *held=set->holds[i];
        if(!predicate(held->ptr,held->fn,held->storage,context)) return false;
    }
    return true;
}

bool arena_finalizers_satisfy(const Arena *arena,
        bool (*predicate)(const void *,void (*)(void *),CettaStorageVisitor,void *),
        void *context) {
    if(!arena || !predicate) return false;
    const ArenaFinalizer *slow=arena->finalizers,*fast=arena->finalizers;
    while(fast && fast->next) {
        slow=slow->next;fast=fast->next->next;
        if(slow==fast) return false;
    }
    for(const ArenaFinalizer *node=arena->finalizers;node;node=node->next)
        if(!node->ptr || !node->fn) return false;
    for(const ArenaFinalizer *node=arena->finalizers;node;node=node->next)
        if(!predicate(node->ptr,node->fn,node->storage,context)) return false;
    return true;
}

/* What one retained owner costs an arena that holds no other: its hold and
 * the smallest owner set.  A later hold of the same arena costs its hold and
 * a share of the set's growth, which is less, so this bounds every link. */
size_t arena_retained_owner_allocation_bytes(void) {
    return sizeof(ArenaFinalizer) + sizeof(ArenaRetainedOwnerSet) +
        (size_t)ARENA_RETAINED_OWNER_SET_MIN_CAPACITY *
            (sizeof(ArenaFinalizer *) + 2u * sizeof(uint32_t));
}

bool arena_retain_owner_sized_with_storage(Arena *a, void *owner,
                              void (*retain)(void *), void (*release)(void *),
                              size_t bytes, CettaStorageVisitor storage) {
    uint32_t before = a && a->retained_owners ? a->retained_owners->len : 0u;
    if (!arena_retain_owner_with_storage(a, owner, retain, release, storage))
        return false;
    if (a->retained_owners->len > before) {
        if (storage)
            a->finalizers->accounted_payload_bytes = bytes;
        arena_account_external_bytes(a, bytes);
    }
    return true;
}

bool arena_retain_owner_sized(Arena *a, void *owner,
                              void (*retain)(void *), void (*release)(void *),
                              size_t bytes) {
    return arena_retain_owner_sized_with_storage(a, owner, retain, release,
                                                 bytes, NULL);
}

static void arena_identity_certificate_retain(void *token) {
    cetta_name_retain(&g_arena_names, (uint32_t)(uintptr_t)token);
}

static void arena_identity_certificate_release(void *token) {
    cetta_name_release(&g_arena_names, &g_arena_name_local, arena_names_once,
        (uint32_t)(uintptr_t)token, 0u);
}

static void arena_identity_certificate_storage(const void *token,
                                               CettaStorageCensus *census) {
    (void)token;
    (void)census;
}
#if CETTA_BUILD_WITH_GMP
static void bigint_release(void *p);
#endif

bool arena_owner_is_atomic_storage(void *owner, void (*release)(void *)) {
    if (!owner || !release)
        return false;
#if CETTA_BUILD_WITH_GMP
    if (release == bigint_release)
        return true;
#endif
    return release == atom_string_storage_release || release == arena_identity_certificate_release;
}

bool arena_retain_identity_certificate(Arena *keeper, const Arena *source,
                                        uint32_t *identity_out) {
    if (identity_out)
        *identity_out = 0u;
    if (!keeper || !source || !identity_out || !keeper->identity ||
        keeper->identity == ARENA_ID_DEAD || !source->identity ||
        source->identity == ARENA_ID_DEAD)
        return false;
    uint32_t name = source->identity;
    if (!arena_retain_owner_with_storage(keeper, (void *)(uintptr_t)name,
            arena_identity_certificate_retain, arena_identity_certificate_release,
            arena_identity_certificate_storage))
        return false;
    *identity_out = name;
    return true;
}

bool arena_retain_resource_sized_with_storage(Arena *a, void *owner,
                                 void (*retain)(void *), void (*release)(void *),
                                 size_t bytes, size_t resource_bytes,
                                 CettaStorageVisitor storage) {
    if (resource_bytes == 0u)
        return arena_retain_owner_sized_with_storage(a, owner, retain, release,
                                                     bytes, storage);
    if (resource_bytes > bytes)
        return false;
    uint32_t before = a && a->retained_owners ? a->retained_owners->len : 0u;
    if (!arena_retain_owner_sized_with_storage(a, owner, retain, release,
                                               bytes, storage))
        return false;
    if (a->retained_owners->len > before)
        a->retained_resource_bytes =
            a->retained_resource_bytes > SIZE_MAX - resource_bytes
                ? SIZE_MAX : a->retained_resource_bytes + resource_bytes;
    return true;
}

bool arena_retain_resource_sized(Arena *a, void *owner,
                                 void (*retain)(void *), void (*release)(void *),
                                 size_t bytes, size_t resource_bytes) {
    return arena_retain_resource_sized_with_storage(a, owner, retain, release,
                                                    bytes, resource_bytes, NULL);
}

bool arena_retain_state_resource_sized_with_storage(Arena *a, void *owner,
                                 void (*retain)(void *), void (*release)(void *),
                                 size_t bytes, size_t resource_bytes,
                                 CettaStorageVisitor storage) {
    uint32_t before = a && a->retained_owners ? a->retained_owners->len : 0u;
    if (!arena_retain_resource_sized_with_storage(a, owner, retain, release,
                                                  bytes, resource_bytes, storage))
        return false;
    if (a->retained_owners->len > before &&
        a->state_root_acquisition_generation != UINT64_MAX)
        a->state_root_acquisition_generation++;
    return true;
}

bool arena_retain_state_resource_sized(Arena *a, void *owner,
                                 void (*retain)(void *), void (*release)(void *),
                                 size_t bytes, size_t resource_bytes) {
    return arena_retain_state_resource_sized_with_storage(
        a, owner, retain, release, bytes, resource_bytes, NULL);
}

/* Called after every hold has been popped from the finalizer chain. */
void arena_visit_retained_owners(const Arena *a, ArenaOwnerVisit visit,
                                  void *context) {
    const ArenaRetainedOwnerSet *set = a ? a->retained_owners : NULL;
    if (!set || !visit)
        return;
    for (uint32_t i = 0u; i < set->len; i++)
        visit(context, set->holds[i]->ptr, set->holds[i]->fn);
}

static bool arena_owner_cursor_current(const Arena *a,
                                        const ArenaOwnerCursor *cursor) {
    return a && cursor && cursor->initialized && a->identity &&
        a->identity != ARENA_ID_DEAD && cursor->identity == a->identity &&
        cursor->reset_epoch == a->reset_epoch;
}

bool arena_owner_cursor_begin(const Arena *a, ArenaOwnerCursor *cursor) {
    if (!a || !cursor || !a->identity || a->identity == ARENA_ID_DEAD)
        return false;
    *cursor = (ArenaOwnerCursor){.identity = a->identity,
        .reset_epoch = a->reset_epoch, .initialized = true};
    return true;
}

ArenaOwnerCursorStep arena_owner_cursor_peek(const Arena *a,
    const ArenaOwnerCursor *cursor, ArenaOwnerView *view) {
    if (!view || !arena_owner_cursor_current(a, cursor))
        return ARENA_OWNER_CURSOR_INVALIDATED;
    const ArenaRetainedOwnerSet *set = a->retained_owners;
    uint32_t length = set ? set->len : 0u;
    if (cursor->position > length)
        return ARENA_OWNER_CURSOR_INVALIDATED;
    if (cursor->position == length)
        return ARENA_OWNER_CURSOR_END;
    const ArenaFinalizer *held = set->holds[cursor->position];
    *view = (ArenaOwnerView){.owner = held->ptr, .release = held->fn};
    return ARENA_OWNER_CURSOR_ITEM;
}

bool arena_owner_cursor_accept(const Arena *a, ArenaOwnerCursor *cursor) {
    if (!arena_owner_cursor_current(a, cursor))
        return false;
    const ArenaRetainedOwnerSet *set = a->retained_owners;
    if (!set || cursor->position >= set->len)
        return false;
    cursor->position++;
    return true;
}

static void arena_release_retained_owner_set(Arena *a) {
    ArenaRetainedOwnerSet *set = a->retained_owners;
    if (!set)
        return;
    size_t bytes = arena_retained_owner_set_bytes(set);
    free(set->holds);
    free(set->slots);
    free(set->index);
    free(set);
    a->retained_owners = NULL;
    a->persistent_bytes = a->persistent_bytes >= bytes
        ? a->persistent_bytes - bytes : 0u;
}

/* ── Arena frame-identity ownership ─────────────────────────────────────── */
/*
 * One hold per distinct full generational identity reachable from this arena's
 * live allocation region.  Syntax construction consults the set for every
 * variable occurrence, so a term mentioning one activation's variable a
 * thousand times performs one retain and keeps one record.
 *
 * Records are appended in acquisition order and never permuted, so a partial
 * reset can drop exactly the suffix acquired after its mark.  The index is an
 * Threading contract: an Arena is owned by one thread at a time, by the same
 * lifetime confinement as the rest of its allocation fields.  Arena access is
 * not synchronized internally — mutual exclusion is the caller's
 * responsibility.  The retain/release it performs calls the global identity
 * allocator, which keeps per-cell atomics; those atomics make the borrow
 * correct across threads.  No GIL is read or held by the set.
 */
enum {
    ARENA_FRAME_IDENTITY_SET_MIN_CAPACITY = 8u,
    ARENA_FRAME_IDENTITY_SET_INLINE_SLOTS = 16u,
    ARENA_FRAME_IDENTITY_SET_MAX_CAPACITY = UINT32_C(0x80000000),
};

struct ArenaFrameIdentitySet {
    /* The younger arena already borrows this generation for its whole lifetime.
     * Keep the census edge with metadata that survives partial reset. */
    const Arena *older_owner;
    CettaFrameIdentity *identities;   /* acquisition order                */
    uint32_t *slots;                  /* index -> record position         */
    uint32_t *index;                  /* record position -> its index slot */
    uint32_t len;                     /* distinct live identities         */
    uint32_t cap;                     /* capacity of `identities`         */
    uint32_t slot_cap;                /* power of two, or zero            */
    uint32_t slot_mask;
    CettaFrameIdentity inline_identities[ARENA_FRAME_IDENTITY_SET_MIN_CAPACITY];
    uint32_t inline_index[ARENA_FRAME_IDENTITY_SET_MIN_CAPACITY];
    uint32_t inline_slots[ARENA_FRAME_IDENTITY_SET_INLINE_SLOTS];
};

static void arena_account_persistent_bytes(Arena *arena, size_t bytes) {
    if (arena->persistent_bytes > SIZE_MAX - bytes)
        arena->persistent_bytes = SIZE_MAX;
    else
        arena->persistent_bytes += bytes;
    arena_runtime_note_usage(arena);
}

static size_t arena_frame_identity_set_bytes(const ArenaFrameIdentitySet *set);

static ArenaFrameIdentitySet *arena_frame_identity_set_alloc(void) {
    ArenaFrameIdentitySet *set = cetta_malloc(sizeof(*set));
    if (!set) return NULL;
    set->older_owner = NULL;
    set->identities = set->inline_identities;
    set->slots = set->inline_slots;
    set->index = set->inline_index;
    set->len = 0u;
    set->cap = ARENA_FRAME_IDENTITY_SET_MIN_CAPACITY;
    set->slot_cap = ARENA_FRAME_IDENTITY_SET_INLINE_SLOTS;
    set->slot_mask = ARENA_FRAME_IDENTITY_SET_INLINE_SLOTS - 1u;
    memset(set->inline_slots, 0, sizeof(set->inline_slots));
    return set;
}

static ArenaFrameIdentitySet *arena_frame_identity_set_ensure(Arena *arena) {
    if (!arena->frame_identities) {
        arena->frame_identities = arena_frame_identity_set_alloc();
        if (!arena->frame_identities) return NULL;
        arena_account_persistent_bytes(arena, sizeof(*arena->frame_identities));
    }
    return arena->frame_identities;
}

static void arena_frame_identity_set_dispose(ArenaFrameIdentitySet *set) {
    if (!set)
        return;
    for (uint32_t i = 0u; i < set->len; i++)
        cetta_frame_identity_release(set->identities[i]);
    if (set->identities != set->inline_identities)
        free(set->identities);
    if (set->slots != set->inline_slots)
        free(set->slots);
    if (set->index != set->inline_index)
        free(set->index);
    free(set);
}

/* Audit finalizer ordering: on reset, identity holds are released *before*
 * per-arena object finalizers (BigInt, rational, etc.) run.  Those finalizers
 * clear GMP payloads; they do not read frame identities.  This ordering is
 * safe — and it is the only order available, because finalizer cleanup is
 * the last stop before arena teardown.
 */

/* Storage retained by the set itself.  The arena must account for this
 * wherever the set lives: allocation policies consult `persistent_bytes`
 * and floors into `live_bytes`.  Capacity that survives a partial reset
 * is still charged; only a full `arena_free` releases the object. */
static size_t arena_frame_identity_set_bytes(const ArenaFrameIdentitySet *set) {
    if (!set)
        return 0u;
    size_t bytes = sizeof(*set);
    if (set->identities != set->inline_identities)
        bytes += (size_t)set->cap * sizeof(*set->identities);
    if (set->index != set->inline_index)
        bytes += (size_t)set->cap * sizeof(*set->index);
    if (set->slots != set->inline_slots)
        bytes += (size_t)set->slot_cap * sizeof(*set->slots);
    return bytes;
}

/* Charge the arena for identity-set storage.  The arena already accounts for
 * the set as part of `persistent_bytes` when it is created and freed, recording
 * the retained block so partial-reset capacity does not masquerade as free
 * space.  This helper only handles shape changes after creation. */
static void arena_frame_identity_set_account_growth(Arena *a,
                                                    size_t previous_bytes) {
    if (!a || !a->frame_identities)
        return;
    size_t now = arena_frame_identity_set_bytes(a->frame_identities);
    if (now >= previous_bytes) {
        if (now > previous_bytes)
            arena_account_persistent_bytes(a, now - previous_bytes);
    } else {
        a->persistent_bytes -= (previous_bytes - now);
    }
}

/* Index slots hold `position + 1` so that zero means "empty". */
static uint32_t arena_frame_identity_index_slot(
        const ArenaFrameIdentitySet *set, CettaFrameIdentity identity) {
    uint64_t mixed = identity.word;
    mixed ^= mixed >> 33u;
    mixed *= UINT64_C(0xff51afd7ed558ccd);
    mixed ^= mixed >> 29u;
    return (uint32_t)mixed & set->slot_mask;
}

static bool arena_frame_identity_set_index_reserve(ArenaFrameIdentitySet *set,
                                                   uint32_t needed) {
    uint32_t wanted = ARENA_FRAME_IDENTITY_SET_MIN_CAPACITY;
    while (wanted < needed * 2u) {
        if (wanted > ARENA_FRAME_IDENTITY_SET_MAX_CAPACITY / 2u)
            return false;
        wanted *= 2u;
    }
    if (set->slot_cap >= wanted)
        return true;
    uint32_t *slots = cetta_malloc((size_t)wanted * sizeof(*slots));
    if (!slots) return false;
    if (set->slots != set->inline_slots)
        free(set->slots);
    set->slots = slots;
    memset(set->slots, 0, (size_t)wanted * sizeof(*set->slots));
    set->slot_cap = wanted;
    set->slot_mask = wanted - 1u;
    for (uint32_t i = 0u; i < set->len; i++) {
        uint32_t slot = arena_frame_identity_index_slot(set, set->identities[i]);
        while (set->slots[slot])
            slot = (slot + 1u) & set->slot_mask;
        set->slots[slot] = i + 1u;
        set->index[i] = slot;
    }
    return true;
}

static bool arena_frame_identity_set_records_reserve(ArenaFrameIdentitySet *set,
                                                     uint32_t needed) {
    if (needed <= set->cap)
        return true;
    uint32_t capacity = set->cap ? set->cap
                                 : ARENA_FRAME_IDENTITY_SET_MIN_CAPACITY;
    while (capacity < needed) {
        if (capacity > ARENA_FRAME_IDENTITY_SET_MAX_CAPACITY / 2u) {
            capacity = needed;
            break;
        }
        capacity *= 2u;
    }
    if (capacity != 0u &&
        (SIZE_MAX / (size_t)capacity < sizeof(*set->identities) ||
         SIZE_MAX / (size_t)capacity < sizeof(*set->index)))
        return false;
    CettaFrameIdentity *identities = cetta_malloc((size_t)capacity * sizeof(*identities));
    uint32_t *index = cetta_malloc((size_t)capacity * sizeof(*index));
    if (!identities || !index) { free(identities); free(index); return false; }
    if (set->len) {
        memcpy(identities, set->identities, (size_t)set->len * sizeof(*identities));
        memcpy(index, set->index, (size_t)set->len * sizeof(*index));
    }
    if (set->identities != set->inline_identities)
        free(set->identities);
    if (set->index != set->inline_index)
        free(set->index);
    set->identities = identities;
    set->index = index;
    set->cap = capacity;
    return true;
}

/* The most recently acquired identity is a likely repeat, so probe the tail
 * before consulting the index.  Repeated occurrences of one variable, which
 * is the common shape in generated activation syntax, are then found without
 * touching the index at all. */
static bool arena_frame_identity_set_find(const ArenaFrameIdentitySet *set,
                                          CettaFrameIdentity identity,
                                          uint32_t *position_out) {
    if (!set || set->len == 0u)
        return false;
    if (cetta_frame_identity_eq(set->identities[set->len - 1u], identity)) {
        if (position_out)
            *position_out = set->len - 1u;
        return true;
    }
    if (!set->slot_cap)
        return false;
    uint32_t slot = arena_frame_identity_index_slot(set, identity);
    for (;;) {
        uint32_t entry = set->slots[slot];
        if (!entry)
            return false;
        uint32_t position = entry - 1u;
        if (cetta_frame_identity_eq(set->identities[position], identity)) {
            if (position_out)
                *position_out = position;
            return true;
        }
        slot = (slot + 1u) & set->slot_mask;
    }
}

/* Claim one hold.  Failure to retain leaves the set untouched, so a stale
 * identity can never become cached membership. */
static bool arena_frame_identity_set_acquire(Arena *a,
                                             CettaFrameIdentity identity) {
    if (cetta_frame_identity_is_none(identity))
        return true;
    ArenaFrameIdentitySet *set = arena_frame_identity_set_ensure(a);
    if (!set) return false;
    if (arena_frame_identity_set_find(set, identity, NULL))
        return true;
    size_t before;
    if (!a->frame_identities)
        before = 0u;
    else
        before = arena_frame_identity_set_bytes(set);
    if (set->len == UINT32_MAX ||
        !arena_frame_identity_set_records_reserve(set, set->len + 1u) ||
        !arena_frame_identity_set_index_reserve(set, set->len + 1u))
        return false;
    if (!cetta_frame_identity_retain(identity))
        return false;
    uint32_t position = set->len;
    uint32_t slot = arena_frame_identity_index_slot(set, identity);
    while (set->slots[slot])
        slot = (slot + 1u) & set->slot_mask;
    set->slots[slot] = position + 1u;
    set->identities[position] = identity;
    set->index[position] = slot;
    set->len = position + 1u;
    arena_frame_identity_set_account_growth(a, before);
    return true;
}

static void arena_frame_identity_set_truncate(Arena *a, uint32_t length) {
    ArenaFrameIdentitySet *set = a->frame_identities;
    if (!set || length >= set->len)
        return;
    for (uint32_t i = length; i < set->len; i++) {
        uint32_t slot = set->index[i];
        set->slots[slot] = 0u;
        cetta_frame_identity_release(set->identities[i]);
    }
    set->len = length;
    /* Survivors keep their slots and `index` positions unchanged.  Their probe
     * chains cannot have depended on any removed slot, because insertion
     * appends records and `index_reserve` reinserts the entire prefix in
     * acquisition order: every probe visited only slots inserted earlier.
     * A removed record was inserted later than any record that survives,
     * so no surviving chain skipped through it. */
}

static void arena_release_frame_identities(Arena *a) {
    if (!a || !a->frame_identities)
        return;
    ArenaFrameIdentitySet *set = a->frame_identities;
    size_t bytes = arena_frame_identity_set_bytes(set);
    arena_frame_identity_set_dispose(a->frame_identities);
    a->frame_identities = NULL;
    if (a->persistent_bytes >= bytes)
        a->persistent_bytes -= bytes;
    else
        a->persistent_bytes = 0u;
}

bool arena_retain_frame_identity(Arena *a, CettaFrameIdentity identity) {
    return a && arena_frame_identity_set_acquire(a, identity);
}

static void arena_invalidate_allocations(
    Arena *a, CettaGsltLifetimeTransition transition) {
    if (!a)
        return;
    if (!cetta_gslt_lifetime_invalidates_allocations(transition)) {
        fputs("fatal: non-invalidating arena transition used as invalidation\n",
              stderr);
        abort();
    }
    if (a->reset_epoch == UINT64_MAX) {
        fputs("fatal: arena allocation epoch space exhausted\n", stderr);
        abort();
    }
    a->reset_epoch++;
}

/* End the incarnation: release the older generation this arena kept named
 * and its own name, whose next incarnation starts above the epochs this one
 * used.  The struct is left dead until arena_init opens it again. */
static void arena_release_names(Arena *a) {
    if (a->older_identity != 0u) {
        cetta_name_release(&g_arena_names, &g_arena_name_local,
                           arena_names_once, a->older_identity, 0u);
        a->older_identity = 0u;
    }
    if (a->identity != 0u && a->identity != ARENA_ID_DEAD) {
        /* The next incarnation starts above every epoch this one used; with
         * none left, the name is retired. */
        uint64_t next = a->reset_epoch == UINT64_MAX ? UINT64_MAX
                                                     : a->reset_epoch + 1u;
        cetta_name_release(&g_arena_names, &g_arena_name_local,
                           arena_names_once, a->identity, next);
        a->identity = ARENA_ID_DEAD;
    }
}

static void arena_free_impl(Arena *a, int poison);

void arena_free(Arena *a) {
    arena_free_impl(a, -1);
}

void arena_free_poisoned(Arena *a, uint8_t byte) {
    arena_free_impl(a, byte);
}

/* POISON, when not negative, overwrites every block's bytes after the
 * finalizers ran (they may read the atoms they finalize) and before the
 * blocks are released. */
static void arena_free_impl(Arena *a, int poison) {
    if (!a)
        return;
#if CETTA_MANAGED_SYMBOLS
    atomic_fetch_sub_explicit(&managed_symbol_count, a->managed_symbol_count, memory_order_relaxed);
    atomic_fetch_sub_explicit(&managed_symbol_bytes, a->managed_symbol_bytes, memory_order_relaxed);
    a->managed_symbol_count = a->managed_symbol_bytes = 0u;
#endif
    arena_invalidate_allocations(a, CETTA_GSLT_LIFETIME_ARENA_FREE);
    provenance_unregister_arena(a);
    arena_run_finalizers_until(a, NULL);
    if (poison >= 0) {
        for (ArenaBlock *block = a->head; block; block = block->next)
            memset(block->data, poison, block->used);
    }
    arena_free_block_list(a->head, a->recycle_blocks);
    arena_free_block_list(a->spare, a->recycle_blocks);
    arena_symbol_cache_free(a);
    arena_release_frame_identities(a);
    arena_release_retained_owner_set(a);
    arena_ledger_close(a);
    arena_release_names(a);
    a->head = NULL;
    a->spare = NULL;
    a->live_bytes = 0;
    a->external_bytes = 0;
    a->retained_resource_bytes = 0u;
    a->state_root_acquisition_generation = 0u;
    a->reserved_bytes = 0;
    a->spare_bytes = 0;
    a->block_count = 0;
    a->spare_block_count = 0;
    a->finalizers = NULL;
}

void arena_reserve(Arena *a, size_t size) {
    if (!a || size == 0)
        return;
    if (!arena_allocation_size(size, &size)) {
        if (cetta_native_memory_recover && cetta_native_memory_recover()) return;
        cetta_oom(size);
    }
    size_t available =
        (a->head && a->head->capacity > a->head->used)
            ? (a->head->capacity - a->head->used)
            : 0;
    if (available >= size)
        return;

    ArenaBlock *b = arena_claim_block(a, size, false);
    if (!b) return;
    b->next = a->head;
    a->head = b;
}

void arena_set_hashcons(Arena *a, HashConsTable *hc) {
    if (!a) return;
    a->hashcons = hc;
}

void arena_set_scalar_cache(Arena *a, bool enabled) {
    if (a)
        a->scalar_cache = enabled;
}

void arena_set_own_symbols(Arena *a, bool enabled) {
    if (a)
        a->own_symbols = enabled;
}

void arena_set_block_recycling(Arena *a, bool enabled) {
    if (a)
        a->recycle_blocks = enabled;
}

void arena_set_runtime_kind(Arena *a, CettaArenaRuntimeKind kind) {
    if (!a) return;
    provenance_unregister_arena(a);
    a->runtime_kind = kind;
    provenance_register_arena(a);
    if (!a->ledger_tag_named)
        arena_ledger_retag(a, arena_ledger_tag_for_kind(kind));
    arena_runtime_note_usage(a);
}

void arena_set_ledger_tag(Arena *a, CettaArenaLedgerTag tag) {
    if (!a || tag == CETTA_ARENA_LEDGER_NONE)
        return;
    a->ledger_tag_named = true;
    arena_ledger_retag(a, tag);
}

void arena_set_older_generation(Arena *young, const Arena *older) {
    if (!young)
        return;
    uint32_t linked = older && older != young &&
        older->older_identity == 0u && older->identity != 0u &&
        older->identity != ARENA_ID_DEAD ? older->identity : 0u;
    if (linked != young->older_identity) {
        /* The link owns the older arena's name, so the name cannot pass to
         * another arena while this one still takes its atoms as settled. */
        if (linked)
            cetta_name_retain(&g_arena_names, linked);
        if (young->older_identity)
            cetta_name_release(&g_arena_names, &g_arena_name_local,
                               arena_names_once, young->older_identity, 0u);
        young->older_identity = linked;
    }
    /* The storage census reaches the older generation through the link. Without
     * room for the link its readers do without the older arena. */
    ArenaFrameIdentitySet *set = young->older_identity
        ? arena_frame_identity_set_ensure(young) : young->frame_identities;
    if (set)
        set->older_owner = young->older_identity ? older : NULL;
}

const Arena *arena_older_generation(const Arena *young) {
    const Arena *older = young && young->older_identity != 0u &&
        young->frame_identities ? young->frame_identities->older_owner : NULL;
    return older && older->identity == young->older_identity ? older : NULL;
}

extern inline size_t arena_accounted_live_bytes(const Arena *a);
extern inline size_t arena_mark_accounted_live_bytes(ArenaMark mark);

void arena_account_external_bytes(Arena *a, size_t size) {
    if (!a || size == 0u)
        return;
    if (a->external_bytes > SIZE_MAX - size)
        a->external_bytes = SIZE_MAX;
    else
        a->external_bytes += size;
    arena_runtime_note_usage(a);
}

ArenaMark arena_mark(const Arena *a) {
    ArenaMark mark = {0};
    if (!a) {
        return mark;
    }
    mark.head = a->head;
    mark.used = a->head ? a->head->used : 0;
    mark.live_bytes = a->live_bytes;
    mark.managed_symbol_count = a->managed_symbol_count;
    mark.managed_symbol_bytes = a->managed_symbol_bytes;
    mark.external_bytes = a->external_bytes;
    mark.persistent_bytes = a->persistent_bytes;
    mark.retained_resource_bytes = a->retained_resource_bytes;
    mark.reserved_bytes = a->reserved_bytes;
    mark.block_count = a->block_count;
    mark.finalizers = a->finalizers;
    mark.frame_identity_len = a->frame_identities
        ? a->frame_identities->len : 0u;
    return mark;
}

bool arena_at_mark(const Arena *a, ArenaMark mark) {
    if (!a)
        return true;
    return a->head == mark.head &&
        (a->head ? a->head->used : 0u) == mark.used &&
        a->live_bytes == mark.live_bytes &&
        a->external_bytes == mark.external_bytes &&
        a->retained_resource_bytes == mark.retained_resource_bytes &&
        a->finalizers == mark.finalizers &&
        (a->frame_identities ? a->frame_identities->len : 0u) ==
            mark.frame_identity_len;
}

void arena_release_spare(Arena *a, size_t keep_bytes) {
    if (!a)
        return;
    size_t kept = 0;
    ArenaBlock **link = &a->spare;
    while (*link) {
        ArenaBlock *block = *link;
        if (kept < keep_bytes) {
            kept += block->capacity;
            link = &block->next;
            continue;
        }
        *link = block->next;
        a->spare_bytes -= block->capacity;
        a->spare_block_count--;
        a->reserved_bytes -= block->capacity;
        a->block_count--;
        arena_ledger_charge((CettaArenaLedgerTag)a->ledger_tag, 0,
                            -(int64_t)block->capacity);
        arena_retire_block(block, a->recycle_blocks);
    }
    arena_runtime_note_usage(a);
    arena_runtime_note_spare(a);
}

void arena_lend_block(Arena *a, void *storage, size_t bytes) {
    size_t header = offsetof(ArenaBlock, data);
    if (!a || !storage || bytes <= header ||
        ((uintptr_t)storage & (_Alignof(ArenaBlock) - 1u)) != 0u) {
        fputs("fatal: arena_lend_block needs an aligned block\n", stderr);
        abort();
    }
    ArenaBlock *block = storage;
    block->capacity = bytes - header;
    block->used = 0;
    block->next = a->head;
    a->head = block;
    a->reserved_bytes += block->capacity;
    a->block_count++;
    arena_ledger_charge((CettaArenaLedgerTag)a->ledger_tag, 0,
                        (int64_t)block->capacity);
    arena_runtime_note_usage(a);
}

ArenaMark arena_lent_mark(void *storage) {
    return (ArenaMark){.head = storage};
}

void arena_free_lent(Arena *a, void *storage) {
    if (!a)
        return;
    /* Kept below every mark the owner resets to, the lent block is in the
     * chain of blocks in use. */
    for (ArenaBlock **link = &a->head; *link; link = &(*link)->next) {
        if (*link == storage) {
            *link = (*link)->next;
            break;
        }
    }
    arena_free(a);
}

void arena_reset(Arena *a, ArenaMark mark) {
    if (!a) return;
#if CETTA_MANAGED_SYMBOLS
    atomic_fetch_sub_explicit(&managed_symbol_count,
        a->managed_symbol_count - mark.managed_symbol_count, memory_order_relaxed);
    atomic_fetch_sub_explicit(&managed_symbol_bytes,
        a->managed_symbol_bytes - mark.managed_symbol_bytes, memory_order_relaxed);
    a->managed_symbol_count = mark.managed_symbol_count;
    a->managed_symbol_bytes = mark.managed_symbol_bytes;
#endif
    arena_invalidate_allocations(a, CETTA_GSLT_LIFETIME_ARENA_RESET);
    if (a->frame_identities && a->frame_identities->len > mark.frame_identity_len)
        arena_frame_identity_set_truncate(a, mark.frame_identity_len);
    if (a->finalizers != mark.finalizers)
        arena_run_finalizers_until(a, mark.finalizers);
    if (a->head != mark.head) {
        ArenaBlock *recycled = NULL;
        while (a->head && a->head != mark.head) {
            ArenaBlock *next = a->head->next;
            a->head->used = 0;
            a->head->next = recycled;
            recycled = a->head;
            a->head = next;
        }
        if (recycled)
            arena_push_spare_list(a, recycled);
    }
    if (a->head && a->head->used > mark.used) {
        a->head->used = mark.used;
    }
    a->live_bytes = mark.live_bytes;
    a->external_bytes = mark.external_bytes;
    a->retained_resource_bytes = mark.retained_resource_bytes;
    arena_runtime_note_usage(a);
}

void arena_reset_for_reuse(Arena *a, size_t keep_spare_bytes,
                           bool keep_frame_identities) {
    if (!a || a->identity == ARENA_ID_DEAD)
        return;
    arena_reset(a, (ArenaMark){0});
    arena_symbol_cache_free(a);
    if (a->older_identity != 0u)
        arena_set_older_generation(a, NULL);
    if (a->retained_owners && a->retained_owners->cap > 64u)
        arena_release_retained_owner_set(a);
    if (a->frame_identities &&
        (!keep_frame_identities || a->frame_identities->cap > 64u))
        arena_release_frame_identities(a);
    /* Strictly cap total retained spare bytes so a single oversized block
     * cannot remain pinned in a pooled arena across firings. */
    size_t kept = 0u;
    ArenaBlock **link = &a->spare;
    while (*link) {
        ArenaBlock *block = *link;
        if (block->capacity <= keep_spare_bytes - kept) {
            kept += block->capacity;
            link = &block->next;
            continue;
        }
        *link = block->next;
        a->spare_bytes -= block->capacity;
        a->spare_block_count--;
        a->reserved_bytes -= block->capacity;
        a->block_count--;
        arena_ledger_charge((CettaArenaLedgerTag)a->ledger_tag, 0,
                            -(int64_t)block->capacity);
        arena_retire_block(block, a->recycle_blocks);
    }
    a->state_root_acquisition_generation = 0u;
    a->resource_scope = NULL;
    a->read_elsewhere = false;
    arena_runtime_note_usage(a);
    arena_runtime_note_spare(a);
}

void arena_poison_spare_blocks(Arena *a) {
    if (!a)
        return;
    for (ArenaBlock *block = a->spare; block; block = block->next)
        ARENA_STOCK_POISON(block);
}

void arena_unpoison_spare_blocks(Arena *a) {
    if (!a)
        return;
    for (ArenaBlock *block = a->spare; block; block = block->next)
        ARENA_STOCK_UNPOISON(block);
}

/* ── Hash-Consing ──────────────────────────────────────────────────────── */

_Thread_local HashConsTable *g_hashcons = NULL;

typedef enum {
    ATOM_COMPARE_STRUCTURAL,
    ATOM_COMPARE_VALUE,
    ATOM_COMPARE_INTERN,
    ATOM_COMPARE_RESOLVED_SPACES
} AtomCompareMode;

static _Thread_local unsigned g_atom_hash_read_scope_depth;

void atom_hash_read_scope_enter(void) {
    if (g_atom_hash_read_scope_depth == UINT_MAX)
        abort();
    g_atom_hash_read_scope_depth++;
}

void atom_hash_read_scope_leave(void) {
    if (g_atom_hash_read_scope_depth == 0u)
        abort();
    g_atom_hash_read_scope_depth--;
}

static bool atom_compare_driver(Atom *left, Atom *right,
                                AtomCompareMode mode, bool all_numbers);

static bool atom_is_hash_stable(const Atom *atom);
static uint32_t atom_number_value_hash(const Atom *atom);

static uint32_t atom_hash_leaf_compute(Atom *a) {
    if (!a) return 0;
    /* A rational term hashes by its unfolding, as atom_eq compares it. */
    if (term_graph_view_hash && atom_structural_has_rational(a))
        return term_graph_view_hash(a, atom_hash);
    uint32_t h = 5381;
    h = ((h << 5) + h) ^ (uint32_t)a->kind;
    switch (a->kind) {
    case ATOM_SYMBOL: {
        uint64_t sh = atom_symbol_spelling_hash(a);
        h = ((h << 5) + h) ^ (uint32_t)(sh & 0xFFFFFFFFu);
        h = ((h << 5) + h) ^ (uint32_t)(sh >> 32);
        break;
    }
    case ATOM_VAR:
        /* A variable without an epoch hashes as when ids were one word:
         * its base, then the base's high half with the epoch folded in. */
        h = ((h << 5) + h) ^ (uint32_t)(a->var_id.base & 0xFFFFFFFFu);
        h = ((h << 5) + h) ^ (uint32_t)((a->var_id.base >> 32) ^
                                        a->var_id.epoch.word ^
                                        (a->var_id.epoch.word >> 32));
        break;
    case ATOM_GROUNDED:
        h = ((h << 5) + h) ^ (uint32_t)a->ground.gkind;
        switch (a->ground.gkind) {
        /* Both halves of a number's 64 bits are mixed in: the low half
         * alone gives all floats of few significant bits (1.0, 2.0, 0.5,
         * ...) one hash, and the integers 1 and 1 + 2^32 one hash. */
        case GV_INT: {
            uint64_t bits = (uint64_t)a->ground.ival;
            h = ((h << 5) + h) ^ (uint32_t)(bits & 0xFFFFFFFFu);
            h = ((h << 5) + h) ^ (uint32_t)(bits >> 32);
            break;
        }
        case GV_FLOAT: {
            union { double d; uint64_t u; } conv;
            conv.d = a->ground.fval;
            h = ((h << 5) + h) ^ (uint32_t)(conv.u & 0xFFFFFFFFu);
            h = ((h << 5) + h) ^ (uint32_t)(conv.u >> 32);
            break;
        }
        case GV_BOOL: h = ((h << 5) + h) ^ (uint32_t)a->ground.bval; break;
        case GV_STRING: {
            const char *p = a->ground.sval;
            for (uint32_t i = 0; i < a->ground.slen; i++)
                h = ((h << 5) + h) ^ (uint32_t)p[i];
            break;
        }
        case GV_BIGINT: {
#if CETTA_PACK_NUMERALS
            /* The transient hash-cons probe may have just a spelling.
             * It must hash exactly as the later, limb-backed value. */
            mpz_srcptr integer = atom_bigint_mpz_view(a);
            size_t bytes = integer_payload_size(integer);
            if (bytes) {
                h = integer_magnitude_mix(h, integer, bytes);
                break;
            }
            if (!integer) {
                const char *text = atom_bigint_cstr(a);
                if (text && strlen(text) >= CETTA_PACK_MIN_TEXT) {
                    mpz_t parsed;
                    mpz_init_set_str(parsed, text, 10);
                    bytes = integer_payload_size(parsed);
                    if (bytes) h = integer_magnitude_mix(h, parsed, bytes);
                    mpz_clear(parsed);
                    if (bytes) break;
                }
            }
#endif
            for (const char *p = atom_bigint_cstr(a); p && *p; p++)
                h = ((h << 5) + h) ^ (uint32_t)*p;
            break;
        }
        case GV_RATIONAL: {
            for (const char *p = atom_rational_cstr(a); p && *p; p++)
                h = ((h << 5) + h) ^ (uint32_t)*p;
            break;
        }
        case GV_TENSOR:
            h = ((h << 5) + h) ^ cetta_dense_tensor_v1_hash(a->ground.ptr);
            break;
        case GV_SPACE:
        case GV_STATE:
        case GV_CAPTURE:
        case GV_BINDINGS:
        case GV_FOREIGN:
        case GV_TERM_GRAPH:
        case GV_PRIME_NEED_CAPABILITY:
        case GV_PRIME_CONTEXT:
            break; /* mutable/contextual — don't hash-cons */
        case GV_SEAL: {
            /* Identity equality: copies of one object hash alike, distinct
             * objects (even of equal payload) usually differ. */
            uint64_t key = atom_seal_identity(a);
            h = ((h << 5) + h) ^ (uint32_t)(key & 0xFFFFFFFFu);
            h = ((h << 5) + h) ^ (uint32_t)(key >> 32);
            break;
        }
        case GV_STRUCTURAL: {
            uint64_t key = atom_structural_hash(a);
            h = ((h << 5) + h) ^ (uint32_t)key;
            h = ((h << 5) + h) ^ (uint32_t)(key >> 32);
            break;
        }
        case GV_INTERNAL_TAG:
            h = ((h << 5) + h) ^ (uint32_t)(a->ground.ival & 0xFFFFFFFF);
            break;
        }
        break;
    case ATOM_EXPR:
        break;
    }
    return h;
}

typedef struct {
    Atom *node;
    CettaExprIndex next;
    uint32_t hash;
} AtomHashFrame;

static uint32_t atom_hash_expr_seed(const Atom *atom, bool value_mode) {
    uint32_t h = ((5381u << 5) + 5381u) ^ (uint32_t)ATOM_EXPR;
    h = ((h << 5) + h) ^ (uint32_t)atom->expr.len;
    if (!value_mode)
        h = ((h << 5) + h) ^ (uint32_t)(atom->expr.len >> 32);
    return h;
}

static inline void atom_hash_cache_store(Atom *atom, uint32_t hash) {
    __atomic_store_n(&atom->hash_cache, hash, __ATOMIC_RELAXED);
}

/* Return a result for a leaf or an already indexed expression.  The root of
 * atom_hash_compute deliberately ignores its cache: closed-arena admission
 * uses that recomputation to check that the cached hash is still truthful. */
static inline __attribute__((always_inline)) bool atom_hash_resolved(
    Atom *atom, bool value_mode, bool ignore_cache, uint32_t *result) {
    if (!atom) {
        *result = 0u;
        return true;
    }
    if (value_mode) {
        if (atom_is_number(atom)) {
            *result = atom_number_value_hash(atom);
            return true;
        }
        if (term_graph_view_hash && atom_structural_has_rational(atom)) {
            *result = term_graph_view_hash(atom, atom_value_hash);
            return true;
        }
        if (atom->kind != ATOM_EXPR) {
            *result = atom_hash(atom);
            return true;
        }
        return false;
    }
    if (!ignore_cache) {
        uint32_t cached = atom_hash_cache_load(atom);
        if (cached != 0u) {
            *result = cached;
            return true;
        }
    }
    if (atom->kind == ATOM_EXPR &&
        !(term_graph_view_hash && atom_structural_has_rational(atom)))
        return false;
    *result = ATOM_HASH_SPELL(atom_hash_leaf_compute(atom));
    if (!ignore_cache && g_atom_hash_read_scope_depth == 0u &&
        atom_is_hash_stable(atom))
        atom_hash_cache_store(atom, *result);
    return true;
}

/* A stable expression keeps its structural hash.  Any other hash is folded
 * anew, and a part that the atom holds in many places would be folded once
 * per path to it.  Past a few steps a walk therefore remembers the hashes of
 * the parts it has folded, in a direct-mapped cache that forgets on a
 * collision and allocates nothing, as an equality walk remembers its pairs. */
#define ATOM_HASH_MEMO_AFTER 32u
#define ATOM_HASH_MEMO_SLOTS 1024u

typedef struct {
    const Atom *node;
    uint64_t walk;
    uint32_t hash;
} AtomHashMemoSlot;

static _Thread_local AtomHashMemoSlot g_atom_hash_memo[ATOM_HASH_MEMO_SLOTS];
static _Thread_local uint64_t g_atom_hash_walks;

static AtomHashMemoSlot *atom_hash_memo_slot(const Atom *node) {
    uint64_t key = (uint64_t)(uintptr_t)node * UINT64_C(0x9E3779B97F4A7C15);
    return &g_atom_hash_memo[(key >> 32) & (ATOM_HASH_MEMO_SLOTS - 1u)];
}

static uint32_t atom_hash_fold(Atom *root, bool value_mode,
                               bool ignore_root_cache) {
    uint32_t result = 0u;
    if (atom_hash_resolved(root, value_mode, ignore_root_cache, &result))
        return result;
    uint32_t steps = 0u;
    uint64_t walk = 0u;
    AtomHashFrame inline_frames[32];
    AtomHashFrame *frames = inline_frames;
    size_t len = 1u, capacity = 32u;
    frames[0] = (AtomHashFrame){root, 0u,
                               atom_hash_expr_seed(root, value_mode)};
    while (len) {
        AtomHashFrame *frame = &frames[len - 1u];
        if (frame->next < frame->node->expr.len) {
            Atom *child = frame->node->expr.elems[frame->next];
            if (atom_hash_resolved(child, value_mode, false, &result)) {
                frame->hash = ((frame->hash << 5) + frame->hash) ^ result;
                frame->next++;
                continue;
            }
            if (value_mode || !atom_is_hash_stable(child)) {
                if (walk) {
                    const AtomHashMemoSlot *met = atom_hash_memo_slot(child);
                    if (met->walk == walk && met->node == child) {
                        frame->hash =
                            ((frame->hash << 5) + frame->hash) ^ met->hash;
                        frame->next++;
                        continue;
                    }
                } else if (++steps > ATOM_HASH_MEMO_AFTER) {
                    walk = ++g_atom_hash_walks;
                }
            }
            if (len == capacity) {
                size_t grown = capacity * 2u;
                if (grown < capacity ||
                    grown > SIZE_MAX / sizeof(*frames))
                    cetta_oom(SIZE_MAX);
                if (frames == inline_frames) {
                    frames = cetta_malloc(grown * sizeof(*frames));
                    memcpy(frames, inline_frames, len * sizeof(*frames));
                } else {
                    frames = cetta_realloc(frames, grown * sizeof(*frames));
                }
                capacity = grown;
            }
            frames[len++] = (AtomHashFrame){
                child, 0u, atom_hash_expr_seed(child, value_mode)};
            continue;
        }
        result = ATOM_HASH_SPELL(atom_hash_expr_finish(frame->hash));
        if (!value_mode && len > 1u && g_atom_hash_read_scope_depth == 0u &&
            atom_is_hash_stable(frame->node))
            atom_hash_cache_store(frame->node, result);
        else if (walk)
            *atom_hash_memo_slot(frame->node) =
                (AtomHashMemoSlot){frame->node, walk, result};
        len--;
        if (len) {
            frame = &frames[len - 1u];
            frame->hash = ((frame->hash << 5) + frame->hash) ^ result;
            frame->next++;
        }
    }
    if (frames != inline_frames)
        free(frames);
    return result;
}

static uint32_t atom_hash_compute(Atom *atom) {
    if (!atom)
        return 0u;
    if (atom->kind != ATOM_EXPR &&
        !(term_graph_view_hash && atom_structural_has_rational(atom)))
        return ATOM_HASH_SPELL(atom_hash_leaf_compute(atom));
    if (atom->kind == ATOM_EXPR &&
        !(term_graph_view_hash && atom_structural_has_rational(atom))) {
        uint32_t hash = atom_hash_expr_seed(atom, false);
        for (CettaExprIndex i = 0u; i < atom->expr.len; i++) {
            uint32_t child_hash;
            if (!atom_hash_resolved(atom->expr.elems[i], false, false,
                                    &child_hash))
                return atom_hash_fold(atom, false, true);
            hash = ((hash << 5) + hash) ^ child_hash;
        }
        return ATOM_HASH_SPELL(atom_hash_expr_finish(hash));
    }
    return atom_hash_fold(atom, false, true);
}

void atom_hash_cache_adopt(Atom *atom, uint32_t hash) {
    if (atom && hash != 0u && atom_is_hash_stable(atom) &&
        atom_hash_cache_load(atom) == 0u)
        atom_hash_cache_store(atom, hash);
}

uint32_t atom_hash(Atom *a) {
    if (!a)
        return 0;
    uint32_t h = atom_hash_cache_load(a);
    if (h != 0u)
        return h;
    h = atom_hash_compute(a);
    if (g_atom_hash_read_scope_depth == 0u && atom_is_hash_stable(a))
        atom_hash_cache_store(a, h);
    return h;
}

bool atom_eq_fast(Atom *a, Atom *b) {
    if (a == b) return true;
    /* If both are hash-consed, pointer equality is authoritative for immutable atoms */
    return atom_eq(a, b);
}

static uint64_t hashcons_issue_instance(void) {
    uint64_t next=atomic_load_explicit(&g_hashcons_next_instance,memory_order_relaxed);
    while(next && next!=UINT64_MAX) {
        if(atomic_compare_exchange_weak_explicit(&g_hashcons_next_instance,
            &next,next+1u,memory_order_relaxed,memory_order_relaxed))return next;
    }
    return 0u;
}

uint64_t hashcons_instance_id(const HashConsTable *hc) {
    return hc && hc->table && hc->instance_id!=UINT64_MAX ? hc->instance_id : 0u;
}

static void hashcons_init_capacity(HashConsTable *hc, uint32_t capacity) {
    hc->instance_id = hashcons_issue_instance();
    hc->frame_identities = (CettaFrameIdentityScope){0};
    hc->size = capacity;
    hc->used = 0;
    hc->symbol_cache = NULL;
    hc->symbol_cache_size = 0u;
    hc->small_int_cache = NULL;
    hc->bool_cache[0] = NULL;
    hc->bool_cache[1] = NULL;
    hc->lookup_count = 0;
    hc->lookup_probes = 0;
    hc->maximum_lookup_probe = 0;
    hc->table = calloc(hc->size, sizeof(Atom *));
    if (!hc->table && !(cetta_native_memory_recover && cetta_native_memory_recover()))
        cetta_oom(sizeof(Atom *) * hc->size);
}

void hashcons_init(HashConsTable *hc) {
    hashcons_init_capacity(hc, HASHCONS_TABLE_SIZE);
}

void hashcons_init_compact(HashConsTable *hc) {
    hashcons_init_capacity(hc, 64u);
}

uint64_t hashcons_reclamation_epoch(void) {
    return atomic_load_explicit(&g_hashcons_reclamation_epoch,
                                memory_order_acquire);
}

static void hashcons_note_reclamation(void) {
    uint64_t epoch = hashcons_reclamation_epoch();
    while (epoch != UINT64_MAX &&
           !atomic_compare_exchange_weak_explicit(
               &g_hashcons_reclamation_epoch, &epoch, epoch + 1u,
               memory_order_acq_rel, memory_order_acquire)) {
    }
}

void hashcons_free(HashConsTable *hc) {
    if (!hc || !hc->table) return;
    hc->instance_id = 0u;
    /* Invalidate borrowed pointer keys before allocations can be reused. */
    hashcons_note_reclamation();
    uint32_t remaining = hc->used;
    for (uint32_t i = 0; remaining != 0u && i < hc->size; i++) {
        Atom *atom = hc->table[i];
        if (!atom) continue;
        remaining--;
        if (atom->kind == ATOM_GROUNDED &&
            atom->ground.gkind == GV_STRING)
            free((void *)atom->ground.sval);
        if (atom->kind == ATOM_GROUNDED &&
            atom->ground.gkind == GV_BIGINT)
            cetta_bigint_free_owned(atom->ground.bigint);
        if (atom->kind == ATOM_GROUNDED &&
            atom->ground.gkind == GV_RATIONAL)
            cetta_rational_free_owned(atom->ground.rational);
        if (atom->kind == ATOM_EXPR)
            free(atom->expr.elems);
        free(atom);
    }
    free(hc->table);
    free(hc->symbol_cache);
    free(hc->small_int_cache);
    cetta_frame_identity_scope_clear(&hc->frame_identities);
    hc->table = NULL;
    hc->size = hc->used = 0;
    hc->symbol_cache = NULL;
    hc->symbol_cache_size = 0u;
    hc->small_int_cache = NULL;
    hc->bool_cache[0] = NULL;
    hc->bool_cache[1] = NULL;
    hc->lookup_count = 0;
    hc->lookup_probes = 0;
    hc->maximum_lookup_probe = 0;
}

uint64_t hashcons_index_reserved_bytes(const HashConsTable *hc) {
    if (!hc)
        return 0u;
    return ((uint64_t)hc->size + (uint64_t)hc->symbol_cache_size +
            (hc->small_int_cache ? HASHCONS_SMALL_INT_COUNT : 0u)) *
           sizeof(Atom *);
}

static bool atom_is_hash_stable(const Atom *atom) {
    return atom && (atom->flags & ATOM_FLAG_HASH_STABLE) != 0;
}

static bool atom_can_hashcons(const Atom *atom) {
    return atom && (atom->flags & ATOM_FLAG_HASHCONS_ELIGIBLE) != 0;
}

static uint32_t atom_hash_flags_for_eligible_leaf(void);
static uint32_t atom_flags_for_grounded_kind(GroundedKind gkind);
static uint32_t atom_flags_for_internal_tag(int64_t tag);
static uint32_t atom_structural_facts_for_internal_tag(int64_t tag);
static uint32_t atom_structural_facts_for_grounded_kind(GroundedKind gkind);
static uint32_t atom_flags_for_symbol(SymbolId sym_id, SymbolSpelling name);

/* The facts a symbol has by its spelling alone. */
static uint32_t atom_structural_facts_for_spelling(SymbolSpelling name) {
    bool binder = name.len == 0u ||
                  (name.len == 3u && memcmp(name.bytes, "idx", 3u) == 0) ||
                  (name.len == 7u && memcmp(name.bytes, "ABTBind", 7u) == 0);
    bool contextual = name.len == 0u ||
                      (name.len == 3u && memcmp(name.bytes, "ctx", 3u) == 0);
    return (binder ? ATOM_STRUCTURAL_MAY_MENTION_BINDER : 0u) |
           (contextual ? ATOM_STRUCTURAL_MAY_BE_CONTEXTUAL : 0u);
}

static uint32_t atom_structural_facts_for_symbol(SymbolId id, SymbolSpelling name) {
    bool check = !g_builtin_syms.empty || !g_builtin_syms.not_reducible ||
                 atom_symbol_is_he_return_marker(id);
    return ATOM_STRUCTURAL_FACTS_VALID | ATOM_STRUCTURAL_OF_EVERY_CHILD |
           (check ? ATOM_STRUCTURAL_MAY_HE_RETURN_MARKER : 0u) |
           atom_structural_facts_for_spelling(name);
}
static inline __attribute__((always_inline)) uint32_t
atom_flags_from_children(uint32_t arena_id, uint32_t older_id, Atom **elems,
                         CettaExprLen len, uint32_t *structural_facts_out);
static VarId atom_single_variable_id_from_children(
    Atom **elems, CettaExprLen len);

/*
 * A hash-cons entry owns its root allocation but retains expression children
 * and variable name keys by pointer.  Admit a graph only when every retained
 * pointer is already globally owned and transitively closed.  Recomputing the
 * expression summary at the publication identity also prevents a stale or
 * hand-built root header from laundering an inadmissible graph.
 */
static bool atom_hashcons_graph_admitted(const Atom *atom) {
    if (!atom_can_hashcons(atom))
        return false;
    uint32_t expected = 0u;
    uint32_t expected_structural_facts = ATOM_STRUCTURAL_FACTS_VALID;
    switch (atom->kind) {
    case ATOM_SYMBOL: {
        SymbolSpelling name = symbol_spelling(g_symbols, atom->symbol_number);
        expected = atom_flags_for_symbol(atom->symbol_number, name);
        expected_structural_facts = atom_structural_facts_for_symbol(atom->symbol_number, name);
        break;
    }
    case ATOM_VAR:
        if (var_id_is_none(atom->var_id) ||
            (atom->name_key &&
             (atom->name_key->arena_id != 0u ||
              (atom->name_key->flags & ATOM_FLAG_ARENA_CLOSED) == 0u))) {
            return false;
        }
        expected = ATOM_FLAG_HAS_VARS |
                   atom_hash_flags_for_eligible_leaf() |
                   atom_var_bloom_for_id(atom->var_id) |
                   (atom_var_id_is_private_variant(atom->var_id)
                        ? ATOM_FLAG_HAS_PRIVATE_VARIANT_VAR : 0u);
        break;
    case ATOM_GROUNDED:
        if (atom->ground.gkind == GV_INTERNAL_TAG) {
            expected = atom_flags_for_internal_tag(atom->ground.ival);
            expected_structural_facts =
                atom_structural_facts_for_internal_tag(atom->ground.ival);
            break;
        }
        expected = atom_flags_for_grounded_kind(atom->ground.gkind);
        expected_structural_facts =
            atom_structural_facts_for_grounded_kind(atom->ground.gkind);
        /* Interning copies a string's bytes into independent global storage;
         * its arena-retention representation is not an admissibility change. */
        if (atom->ground.gkind == GV_STRING)
            expected_structural_facts |= atom->structural_facts &
                ATOM_STRUCTURAL_STRING_STORAGE;
        if (atom->ground.gkind == GV_FLOAT && isnan(atom->ground.fval))
            expected_structural_facts |= ATOM_STRUCTURAL_HAS_NAN;
        break;
    case ATOM_EXPR:
        for (CettaExprIndex i = 0u; i < atom->expr.len; i++) {
            Atom *child = atom->expr.elems ? atom->expr.elems[i] : NULL;
            if (!child || child->arena_id != 0u ||
                (child->flags & ATOM_FLAG_ARENA_CLOSED) == 0u) {
                return false;
            }
        }
        expected = atom_flags_from_children(
            0u, 0u, atom->expr.elems, atom->expr.len,
            &expected_structural_facts);
        if (!var_id_eq(atom->var_id, atom_single_variable_id_from_children(
                atom->expr.elems, atom->expr.len)))
            return false;
        break;
    }
    if (atom->flags != expected)
        return false;
    if (atom->structural_facts != expected_structural_facts)
        return false;
    uint32_t cached = atom_hash_cache_load(atom);
    return cached == 0u || cached == atom_hash_compute((Atom *)atom);
}

/*
 * atom_hash remains the compact cross-substrate hash contract.  The hash-cons
 * table needs an independent index hash because distinct recursive term
 * families can share that 32-bit value.  Eligible expression children are
 * already immutable global hash-cons entries (enforced at publication) in
 * this table's ownership domain or an outliving one, so their pointers remain
 * stable canonical ids.  Mixing those ids gives O(arity) lookup without
 * recursively re-hashing a deep term. Sharing preserves the represented
 * syntax, including variable names; logical atom_eq intentionally observes
 * only variable identity and is too coarse for this table.
 */
static inline uint64_t hashcons_index_mix(uint64_t h, uint64_t value) {
    value += UINT64_C(0x9e3779b97f4a7c15);
    value = (value ^ (value >> 30)) * UINT64_C(0xbf58476d1ce4e5b9);
    value = (value ^ (value >> 27)) * UINT64_C(0x94d049bb133111eb);
    value ^= value >> 31;
    h ^= value;
    h = ((h << 27) | (h >> 37)) * UINT64_C(5) +
        UINT64_C(0x52dce729);
    return h;
}

static uint64_t hashcons_index_mix_span(
    uint64_t h, const uint8_t *bytes, size_t len) {
    uint64_t span = UINT64_C(14695981039346656037);
    for (size_t i = 0; i < len; i++) {
        span ^= bytes[i];
        span *= UINT64_C(1099511628211);
    }
    h = hashcons_index_mix(h, len);
    return hashcons_index_mix(h, span);
}

static inline uint64_t hashcons_index_finalize(uint64_t h) {
    h ^= h >> 33;
    h *= UINT64_C(0xff51afd7ed558ccd);
    h ^= h >> 33;
    h *= UINT64_C(0xc4ceb9fe1a85ec53);
    h ^= h >> 33;
    return h;
}

static inline uint64_t hashcons_slot_hash(Atom *atom) {
    uint64_t h = UINT64_C(0x243f6a8885a308d3);
    h = hashcons_index_mix(h, atom->kind);
    h = hashcons_index_mix(h, atom_hash(atom));
    switch (atom->kind) {
    case ATOM_SYMBOL:
        h = hashcons_index_mix(h, atom->symbol_number);
        break;
    case ATOM_VAR:
        h = hashcons_index_mix(h, var_id_mix(atom->var_id));
        h = hashcons_index_mix(h, atom->symbol_number);
        h = hashcons_index_mix(
            h, (uint64_t)(uintptr_t)atom->name_key);
        break;
    case ATOM_GROUNDED:
        h = hashcons_index_mix(h, atom->ground.gkind);
        switch (atom->ground.gkind) {
        case GV_INT:
        case GV_INTERNAL_TAG:
            h = hashcons_index_mix(h, (uint64_t)atom->ground.ival);
            break;
        case GV_FLOAT: {
            uint64_t bits = 0;
            memcpy(&bits, &atom->ground.fval, sizeof(bits));
            h = hashcons_index_mix(h, bits);
            break;
        }
        case GV_BOOL:
            h = hashcons_index_mix(
                h, atom->ground.bval ? 1u : 0u);
            break;
        case GV_STRING:
            h = hashcons_index_mix_span(
                h, (const uint8_t *)atom->ground.sval,
                atom->ground.slen);
            break;
        case GV_BIGINT:
            /* The structural hash already includes the magnitude. */
            break;
        case GV_RATIONAL: {
            const char *text = atom_rational_cstr(atom);
            h = hashcons_index_mix_span(
                h, (const uint8_t *)text, strlen(text));
            break;
        }
        case GV_SPACE:
        case GV_STATE:
        case GV_CAPTURE:
        case GV_BINDINGS:
        case GV_TENSOR:
        case GV_FOREIGN:
        case GV_TERM_GRAPH:
        case GV_PRIME_NEED_CAPABILITY:
        case GV_PRIME_CONTEXT:
        case GV_STRUCTURAL:
        case GV_SEAL:
            h = hashcons_index_mix(
                h, (uint64_t)(uintptr_t)atom->ground.ptr);
            break;
        }
        break;
    case ATOM_EXPR:
        h = hashcons_index_mix(h, atom->expr.len);
        for (CettaExprIndex i = 0; i < atom->expr.len; i++) {
            h = hashcons_index_mix(
                h, (uint64_t)(uintptr_t)atom->expr.elems[i]);
        }
        break;
    }
    return hashcons_index_finalize(h);
}

typedef struct {
    Atom *node;
    CettaExprIndex next;
    uint64_t value;
} AtomFoldFrame;

typedef struct {
    const Atom *node;
    uint64_t value;
} AtomFoldMemoEntry;

/* Only nested expressions need the map; ordinary flat keys allocate none. */
static AtomFoldMemoEntry *atom_fold_memo_slot(
        AtomFoldMemoEntry *entries, size_t capacity, const Atom *node) {
    size_t index = (size_t)hashcons_index_finalize((uintptr_t)node) & (capacity - 1u);
    while (entries[index].node && entries[index].node != node)
        index = (index + 1u) & (capacity - 1u);
    return &entries[index];
}

/* Fold one expression in postorder. Memoization applies to a whole
 * expression, never to the occurrence of an edge. A cached child and
 * the first visit take exactly the same combine step. */
typedef struct {
    AtomNodeWeight start;
    uint64_t (*combine)(uint64_t, uint64_t);
    uint64_t (*finish)(uint64_t);
} AtomFold;

static inline bool atom_fold_expression(Atom *atom, AtomFold fold, uint64_t *out) {
    AtomFoldFrame inline_frames[32];
    AtomFoldFrame *frames = inline_frames;
    size_t cap = sizeof(inline_frames) / sizeof(inline_frames[0]);
    size_t len = 0u;
    AtomFoldMemoEntry inline_memo[32];
    AtomFoldMemoEntry *memo = NULL;
    size_t memo_cap = 0u, memo_len = 0u;
    frames[len++] = (AtomFoldFrame){
        atom, 0u, fold.start(atom)};
    for (;;) {
        AtomFoldFrame *top = &frames[len - 1u];
        if (top->next < top->node->expr.len) {
            Atom *child = top->node->expr.elems[top->next++];
            if (child->kind != ATOM_EXPR) {
                top->value = fold.combine(top->value, fold.start(child));
                continue;
            }
            if (!memo) {
                memset(inline_memo, 0, sizeof(inline_memo));
                memo = inline_memo;
                memo_cap = sizeof(inline_memo) / sizeof(inline_memo[0]);
            }
            AtomFoldMemoEntry *known = atom_fold_memo_slot(memo, memo_cap, child);
            if (known->node) {
                top->value = fold.combine(top->value, known->value);
                continue;
            }
            if (len == cap) {
                if (cap > SIZE_MAX / 2u / sizeof(*frames))
                    goto failed;
                size_t grown = cap * 2u;
                AtomFoldFrame *p = frames == inline_frames
                    ? malloc(sizeof(*frames) * grown)
                    : realloc(frames, sizeof(*frames) * grown);
                if (!p)
                    goto failed;
                if (frames == inline_frames)
                    memcpy(p, inline_frames, sizeof(inline_frames));
                frames = p;
                cap = grown;
            }
            frames[len++] = (AtomFoldFrame){
                child, 0u, fold.start(child)};
            continue;
        }
        uint64_t done = fold.finish(top->value);
        if (--len == 0u) {
            if (frames != inline_frames)
                free(frames);
            if (memo && memo != inline_memo)
                free(memo);
            *out = done;
            return true;
        }
        if (memo_len + 1u >= memo_cap / 2u) {
            size_t capacity = memo_cap * 2u;
            if (capacity <= memo_cap || capacity > SIZE_MAX / sizeof(*memo))
                goto failed;
            AtomFoldMemoEntry *grown = calloc(capacity, sizeof(*grown));
            if (!grown)
                goto failed;
            for (size_t i = 0u; i < memo_cap; i++)
                if (memo[i].node)
                    *atom_fold_memo_slot(grown, capacity, memo[i].node) = memo[i];
            if (memo != inline_memo)
                free(memo);
            memo = grown;
            memo_cap = capacity;
        }
        *atom_fold_memo_slot(memo, memo_cap, top->node) =
            (AtomFoldMemoEntry){top->node, done};
        memo_len++;
        frames[len - 1u].value = fold.combine(frames[len - 1u].value, done);
    }
failed:
    if (frames != inline_frames)
        free(frames);
    if (memo != inline_memo)
        free(memo);
    return false;
}

static uint64_t atom_weight_sum(uint64_t a, uint64_t b) {
    return UINT64_MAX - a < b ? UINT64_MAX : a + b;
}

static uint64_t atom_weight_done(uint64_t weight) {
    return weight;
}

uint64_t atom_occurrence_weight(Atom *root, AtomNodeWeight charge) {
    if (!root || !charge)
        return UINT64_MAX;
    if (root->kind != ATOM_EXPR)
        return charge(root);
    uint64_t result;
    AtomFold fold = {charge, atom_weight_sum, atom_weight_done};
    return atom_fold_expression(root, fold, &result) ? result : UINT64_MAX;
}

static uint64_t atom_spread_start(const Atom *node) {
    return node->kind == ATOM_EXPR
        ? hashcons_index_mix(UINT64_C(0x243f6a8885a308d3), node->expr.len)
        : atom_hash((Atom *)node);
}

static bool atom_spread_infinite_node(const Atom *atom, void *context) {
    (void)context;
    const CettaTermGraphRef *ref = atom_term_graph_ref(atom);
    return ref && term_graph_infinite &&
        term_graph_infinite(ref->graph, ref->node);
}

bool atom_spread_hash(Atom *atom, uint64_t *out) {
    if (!atom || !out ||
        !(atom->structural_facts & ATOM_STRUCTURAL_FACTS_VALID) ||
        atom_has_identity_grounded(atom))
        return false;
    const uint64_t seed = UINT64_C(0x243f6a8885a308d3);
    if (atom_structural_has_rational(atom)) {
        /* An infinite unfolding cannot equal a finite key. Keep its existing
         * bisimulation hash, including open forms; finite graph views decline
         * because their ordinary representatives use the finite-tree fold. */
        if (!atom_graph_any(atom, atom_spread_infinite_node, NULL))
            return false;
        *out = hashcons_index_finalize(hashcons_index_mix(seed, atom_hash(atom)));
        return true;
    }
    if (atom->kind != ATOM_EXPR) {
        *out = hashcons_index_finalize(
            hashcons_index_mix(seed, atom_hash(atom)));
        return true;
    }
    AtomFold fold = {atom_spread_start, hashcons_index_mix, hashcons_index_finalize};
    return atom_fold_expression(atom, fold, out);
}

/* Interning keeps every distinct term: a float by its bits, so 0.0 and -0.0
 * stay two atoms, and never a numeric promotion across kinds; a variable by
 * its id, its spelling and its structural name, so each keeps its own name.
 * Decide only comparisons that cannot invoke an opaque service: a flat
 * expression may retry through the full driver without replaying a callback.
 * Negative means the full comparison is needed. */
static inline int atom_intern_leaf_compare(Atom *a, Atom *b) {
    if (a == b)
        return 1;
    if (!a || !b || a->kind != b->kind)
        return 0;
    switch (a->kind) {
    case ATOM_SYMBOL:
        return atom_symbols_equal(a, b);
    case ATOM_VAR:
        return var_id_eq(a->var_id, b->var_id) &&
               atom_symbol_current_id(a) == atom_symbol_current_id(b) &&
               a->name_key == b->name_key;
    case ATOM_GROUNDED:
        if (a->ground.gkind != b->ground.gkind)
            return 0;
        if (a->ground.gkind == GV_INT || a->ground.gkind == GV_INTERNAL_TAG)
            return a->ground.ival == b->ground.ival;
        if (a->ground.gkind == GV_FLOAT)
            return memcmp(&a->ground.fval, &b->ground.fval,
                          sizeof(a->ground.fval)) == 0;
        break;
    case ATOM_EXPR:
        break;
    }
    return -1;
}

static bool atom_intern_identical(Atom *a, Atom *b) {
    int leaf = atom_intern_leaf_compare(a, b);
    if (leaf >= 0)
        return leaf != 0;
    if (a->kind != ATOM_EXPR)
        return atom_eq(a, b);
    if (a->expr.len != b->expr.len)
        return false;
    for (CettaExprIndex i = 0u; i < a->expr.len; i++) {
        leaf = atom_intern_leaf_compare(a->expr.elems[i], b->expr.elems[i]);
        if (leaf < 0) {
            /* The table places atoms by their structural hash, so identical
             * atoms hash alike: cached hashes that differ settle it before
             * a comparison that would walk both terms. */
            uint32_t ha = atom_hash_cache_load(a);
            uint32_t hb = atom_hash_cache_load(b);
            if (ha != 0u && hb != 0u && ha != hb)
                return false;
            return atom_compare_driver(a, b, ATOM_COMPARE_INTERN, false);
        }
        if (!leaf)
            return false;
    }
    return true;
}

static uint32_t hashcons_find_slot(HashConsTable *hc, Atom *atom, bool *found) {
    uint32_t mask = hc->size - 1u;
    uint32_t idx = (uint32_t)hashcons_slot_hash(atom) & mask;
    hc->lookup_count++;
    for (uint32_t i = 0; i < hc->size; i++, idx = (idx + 1u) & mask) {
        hc->lookup_probes++;
        if ((uint64_t)i + 1u > hc->maximum_lookup_probe)
            hc->maximum_lookup_probe = (uint64_t)i + 1u;
        if (!hc->table[idx]) {
            *found = false;
            return idx;
        }
        if (atom_intern_identical(hc->table[idx], atom)) {
            *found = true;
            return idx;
        }
    }
    *found = false;
    return hc->size;
}

static Atom *hashcons_leaf_cache_get(HashConsTable *hc, const Atom *atom) {
    Atom *cached = NULL;
    if (!hc || !atom)
        return NULL;
    if (atom->kind == ATOM_SYMBOL) {
        if (atom->symbol_number < hc->symbol_cache_size)
            cached = hc->symbol_cache[atom->symbol_number];
    } else if (atom->kind == ATOM_GROUNDED) {
        if (atom->ground.gkind == GV_INT &&
            atom->ground.ival >= HASHCONS_SMALL_INT_MIN &&
            atom->ground.ival <= HASHCONS_SMALL_INT_MAX &&
            hc->small_int_cache) {
            cached = hc->small_int_cache[
                (size_t)(atom->ground.ival - HASHCONS_SMALL_INT_MIN)];
        } else if (atom->ground.gkind == GV_BOOL) {
            cached = hc->bool_cache[atom->ground.bval ? 1u : 0u];
        }
    }
    if (cached)
        hc->lookup_count++;
    return cached;
}

static void hashcons_leaf_cache_store(HashConsTable *hc, Atom *atom) {
    if (!hc || !atom)
        return;
    if (atom->kind == ATOM_SYMBOL) {
        if (atom->symbol_number >= hc->symbol_cache_size) {
            uint32_t next = hc->symbol_cache_size
                ? hc->symbol_cache_size : 64u;
            while (next <= atom->symbol_number) {
                if (next > UINT32_MAX / 2u)
                    return;
                next *= 2u;
            }
            Atom **grown = cetta_realloc(
                hc->symbol_cache, (size_t)next * sizeof(*grown));
            if (!grown) return;
            memset(grown + hc->symbol_cache_size, 0,
                   (size_t)(next - hc->symbol_cache_size) * sizeof(*grown));
            hc->symbol_cache = grown;
            hc->symbol_cache_size = next;
        }
        hc->symbol_cache[atom->symbol_number] = atom;
    } else if (atom->kind == ATOM_GROUNDED) {
        if (atom->ground.gkind == GV_INT &&
            atom->ground.ival >= HASHCONS_SMALL_INT_MIN &&
            atom->ground.ival <= HASHCONS_SMALL_INT_MAX) {
            if (!hc->small_int_cache) {
                hc->small_int_cache = cetta_malloc(
                    HASHCONS_SMALL_INT_COUNT *
                    sizeof(*hc->small_int_cache));
                if (!hc->small_int_cache) return;
                memset(hc->small_int_cache, 0,
                       HASHCONS_SMALL_INT_COUNT *
                       sizeof(*hc->small_int_cache));
            }
            hc->small_int_cache[
                (size_t)(atom->ground.ival - HASHCONS_SMALL_INT_MIN)] = atom;
        } else if (atom->ground.gkind == GV_BOOL) {
            hc->bool_cache[atom->ground.bval ? 1u : 0u] = atom;
        }
    }
}

static void hashcons_rehash_to(HashConsTable *hc, uint32_t new_size) {
    Atom **old_table = hc->table;
    uint32_t old_size = hc->size;
    Atom **grown = cetta_malloc(sizeof(Atom *) * (size_t)new_size);
    if (!grown) return;
    memset(grown, 0, sizeof(Atom *) * (size_t)new_size);
    hc->size = new_size;
    hc->table = grown;
    if (hc->used != 0u) {
        hc->used = 0;
        uint32_t mask = new_size - 1u;
        for (uint32_t i = 0; i < old_size; i++) {
            Atom *atom = old_table[i];
            if (!atom) continue;
            uint32_t slot = (uint32_t)hashcons_slot_hash(atom) & mask;
            while (hc->table[slot])
                slot = (slot + 1u) & mask;
            hc->table[slot] = atom;
            hc->used++;
        }
    }
    free(old_table);
}

static void hashcons_grow(HashConsTable *hc) {
    if (!hc || hc->size > UINT32_MAX / 2u) return;
    hashcons_rehash_to(hc, hc->size * 2u);
}

void hashcons_reserve(HashConsTable *hc, uint32_t min_capacity) {
    if (!hc || !hc->table || min_capacity <= hc->size)
        return;
    uint32_t target = hc->size ? hc->size : HASHCONS_TABLE_SIZE;
    while (target < min_capacity && target <= UINT32_MAX / 2u)
        target *= 2u;
    if (target > hc->size)
        hashcons_rehash_to(hc, target);
}

static Atom *hashcons_intern_admitted(HashConsTable *hc, Atom *atom);

static Atom *hashcons_alloc_owned(HashConsTable *hc, const Atom *atom) {
    Atom *owned = cetta_malloc(sizeof(Atom));
    if (!owned) return NULL;
    atom_header_copy(owned, atom);
    owned->arena_id = 0u;
    if (atom->kind == ATOM_VAR)
        (void)cetta_frame_identity_scope_retain(
            &hc->frame_identities, var_epoch_suffix(atom->var_id));
    if (atom->kind == ATOM_GROUNDED &&
        atom->ground.gkind == GV_STRING) {
        size_t len = atom->ground.slen;
        char *bytes = malloc(len + 1u);
        if (!bytes) { free(owned); return NULL; }
        memcpy(bytes, atom->ground.sval, len);
        bytes[len] = '\0';
        owned->ground.sval = bytes;
        owned->structural_facts &= ~ATOM_STRUCTURAL_STRING_STORAGE;
    } else if (atom->kind == ATOM_GROUNDED &&
               atom->ground.gkind == GV_BIGINT) {
        owned->ground.bigint = cetta_bigint_clone_owned(atom->ground.bigint);
        if (!owned->ground.bigint) { free(owned); return NULL; }
    } else if (atom->kind == ATOM_GROUNDED &&
               atom->ground.gkind == GV_RATIONAL) {
        owned->ground.rational =
            cetta_rational_clone_owned(atom->ground.rational);
        if (!owned->ground.rational) { free(owned); return NULL; }
    } else if (atom->kind == ATOM_EXPR) {
        if (atom->expr.len == 0) {
            owned->expr.elems = NULL;
        } else {
            if (!cetta_expr_len_mul_fits_size(atom->expr.len, sizeof(Atom *)))
                cetta_oom(SIZE_MAX);
            owned->expr.elems =
                cetta_malloc((size_t)atom->expr.len * sizeof(Atom *));
            if (!owned->expr.elems) { free(owned); return NULL; }
            memcpy(owned->expr.elems, atom->expr.elems,
                   (size_t)atom->expr.len * sizeof(Atom *));
        }
    }
    return owned;
}

/* The symbol atom a table published for `sym_id`, counted as the leaf-cache
 * hit interning would record, or NULL. */
static Atom *hashcons_published_symbol(HashConsTable *hc, SymbolId sym_id) {
    if (!hc || sym_id >= hc->symbol_cache_size)
        return NULL;
    Atom *published = hc->symbol_cache[sym_id];
    if (!published)
        return NULL;
    cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_HASHCONS_ATTEMPT);
    hc->lookup_count++;
    cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_HASHCONS_HIT);
    return published;
}

static inline Atom *hashcons_published_int(HashConsTable *hc, int64_t val) {
    if (!hc || !hc->table || !hc->small_int_cache ||
        val < HASHCONS_SMALL_INT_MIN || val > HASHCONS_SMALL_INT_MAX)
        return NULL;
    Atom *published = hc->small_int_cache[(size_t)(val - HASHCONS_SMALL_INT_MIN)];
    if (!published)
        return NULL;
    cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_HASHCONS_ATTEMPT);
    hc->lookup_count++;
    cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_HASHCONS_HIT);
    return published;
}

static inline Atom *hashcons_published_bool(HashConsTable *hc, bool val) {
    if (!hc || !hc->table)
        return NULL;
    Atom *published = hc->bool_cache[val ? 1u : 0u];
    if (!published)
        return NULL;
    cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_HASHCONS_ATTEMPT);
    hc->lookup_count++;
    cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_HASHCONS_HIT);
    return published;
}

/* The table's representative of `atom`, inserting an owned copy when it has
 * none; NULL when the table cannot hold another.  The input itself is never
 * the answer: constructors pass temporary headers here, and a miss sends
 * them to their own arena instead of publishing the temporary. */
static Atom *hashcons_intern_admitted(HashConsTable *hc, Atom *atom) {
    if (!hc || !hc->table || !atom)
        return NULL;
    cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_HASHCONS_ATTEMPT);
    Atom *cached = hashcons_leaf_cache_get(hc, atom);
    if (cached) {
        cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_HASHCONS_HIT);
        return cached;
    }
    bool found = false;
    uint32_t slot = hashcons_find_slot(hc, atom, &found);
    if (found) {
        cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_HASHCONS_HIT);
        return hc->table[slot];
    }
    if (slot >= hc->size)
        return NULL;
    Atom *owned = hashcons_alloc_owned(hc, atom);
    if (!owned) return NULL;
    hc->table[slot] = owned;
    hc->used++;
    hashcons_leaf_cache_store(hc, owned);
    cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_HASHCONS_INSERT);
    if (hc->used * 2u >= hc->size)
        hashcons_grow(hc);
    return owned;
}

Atom *hashcons_get(HashConsTable *hc, Atom *atom) {
    if (!hc || !atom || !atom_hashcons_graph_admitted(atom))
        return atom;
    /* The caller owns `atom`, so a miss answers with it. */
    Atom *shared = hashcons_intern_admitted(hc, atom);
    return shared ? shared : atom;
}

/* ── Variables / cached literal lookups ────────────────────────────────── */

_Thread_local VarInternTable *g_var_intern = NULL;

#define VAR_INTERN_CHUNK_BITS 14u
#define VAR_INTERN_CHUNK_SIZE (1u << VAR_INTERN_CHUNK_BITS)
#define VAR_INTERN_CHUNK_MASK (VAR_INTERN_CHUNK_SIZE - 1u)
#define VAR_INTERN_CHUNK_COUNT (1u << (32u - VAR_INTERN_CHUNK_BITS))

/* Symbol ids of C string literals, per thread, keyed by the literal's
 * address. A small two-way level answers most lookups; the open
 * addressing level behind it keeps every literal once interned, so two
 * literals the linker happens to place in one direct-mapped slot cost a
 * probe rather than repeated interning. Two alternating literals sharing
 * a slot remain resident together rather than evicting each other. */
#define SYMBOL_LITERAL_DIRECT_SIZE 64u

typedef struct {
    const char *literal;
    SymbolId id;
} SymbolLiteralCacheEntry;

typedef struct {
    const SymbolTable *table;
    uint64_t instance_id;
    SymbolLiteralCacheEntry direct[SYMBOL_LITERAL_DIRECT_SIZE][2];
    SymbolLiteralCacheEntry *entries;
    uint32_t cap;
    uint32_t len;
} SymbolLiteralCache;

static __thread SymbolLiteralCache g_symbol_literal_cache;
static pthread_key_t g_symbol_literal_cache_key;
static pthread_once_t g_symbol_literal_cache_key_once = PTHREAD_ONCE_INIT;

/* Bases are 64-bit words counted from one.  The cursor's all-ones value is
 * the exhausted sentinel; at a billion mints a second it lasts centuries. */
static _Atomic uint64_t g_var_base_counter = 1;
#define VAR_ID_BLOCK_SIZE 4096u

typedef struct {
    uint64_t next;
    uint32_t remaining;
} VarIdBlockCache;

static __thread VarIdBlockCache g_var_base_block_cache = {0};

/* COUNT bases in a row. A block that is too short for them is given up, so
 * that whatever is minted later is above them. */
static bool fresh_var_bases_try(uint32_t count, uint64_t *base_out) {
    if (!base_out)
        return false;

    if (g_var_base_block_cache.remaining >= count) {
        *base_out = g_var_base_block_cache.next;
        g_var_base_block_cache.next += count;
        g_var_base_block_cache.remaining -= count;
        return true;
    }

    for (;;) {
        uint64_t start = atomic_load_explicit(
            &g_var_base_counter, memory_order_relaxed);
        uint64_t available;
        uint64_t block_size;
        uint64_t after;

        /* Base zero means "no variable"; all ones is the exhausted cursor. */
        if (start == 0u || start == UINT64_MAX)
            return false;
        available = UINT64_MAX - start;
        if (available < count)
            return false;
        block_size = count > VAR_ID_BLOCK_SIZE ? count : VAR_ID_BLOCK_SIZE;
        if (available < block_size)
            block_size = available;
        after = start + block_size;
        if (!atomic_compare_exchange_weak_explicit(
                &g_var_base_counter, &start, after,
                memory_order_relaxed, memory_order_relaxed))
            continue;
        g_var_base_block_cache.next = start;
        g_var_base_block_cache.remaining = (uint32_t)block_size;
        return fresh_var_bases_try(count, base_out);
    }
}

static bool fresh_var_base_try(uint64_t *base_out) {
    return fresh_var_bases_try(1u, base_out);
}

uint64_t fresh_var_base_watermark(void) {
    /* A block taken later starts at the counter's value then, which is past
     * the end of every block taken before, this thread's current one too. */
    return g_var_base_block_cache.remaining > 0u
        ? g_var_base_block_cache.next
        : atomic_load_explicit(&g_var_base_counter, memory_order_relaxed);
}

bool fresh_var_id_try(VarId *id_out) {
    uint64_t base;

    if (!id_out || !fresh_var_base_try(&base))
        return false;
    cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_FRESH_VAR_BASE_MINT);
    *id_out = var_id_from_base(base);
    return true;
}

bool fresh_var_ids_try(uint32_t count, VarId *first) {
    uint64_t base;

    if (!first || !fresh_var_bases_try(count, &base))
        return false;
    cetta_runtime_stats_add(CETTA_RUNTIME_COUNTER_FRESH_VAR_BASE_MINT, count);
    *first = var_id_from_base(base);
    return true;
}

VarId fresh_var_id(void) {
    VarId id;

    if (fresh_var_id_try(&id))
        return id;
    fputs("fatal: fresh-variable identity space exhausted\n", stderr);
    abort();
}

#ifdef CETTA_TEST_HOOKS
void fresh_var_id_test_reset(uint64_t next_base) {
    atomic_store_explicit(
        &g_var_base_counter, next_base, memory_order_relaxed);
    g_var_base_block_cache.next = 0u;
    g_var_base_block_cache.remaining = 0u;
}

/* Observations for the arena frame-identity ownership tests.  The record
 * count is the number of distinct full identities the arena currently holds,
 * which is the quantity that must scale with distinct identities rather than
 * with variable occurrences. */
uint32_t arena_frame_identity_count_test(const Arena *a) {
    return a && a->frame_identities ? a->frame_identities->len : 0u;
}

void arena_identity_test_start_fresh_at(uint32_t next) {
    pthread_mutex_lock(&g_arena_names.mutex);
    if (next >= g_arena_names.first && next <= g_arena_names.limit)
        g_arena_names.next_fresh = next;
    pthread_mutex_unlock(&g_arena_names.mutex);
}

uint64_t arena_identity_test_stale_releases(void) {
    return atomic_load_explicit(&g_arena_names.stale_releases,
                                memory_order_relaxed);
}

uint32_t arena_frame_identity_capacity_test(const Arena *a) {
    return a && a->frame_identities ? a->frame_identities->cap : 0u;
}

bool arena_frame_identity_owned_test(const Arena *a,
                                     CettaFrameIdentity identity) {
    return arena_frame_identity_set_find(a ? a->frame_identities : NULL,
                                         identity, NULL);
}
#endif

/* Keep externally linkable definitions for already-compiled callers while
 * source users receive the identical inline definitions from atom.h. */
extern inline uint64_t var_base_id(VarId id);
extern inline CettaFrameIdentity var_epoch_suffix(VarId id);
extern inline VarId var_epoch_id(VarId id, CettaFrameIdentity epoch);

struct VarInternChunk {
    struct VarInternChunk *next;
    VarInternEntry entries[VAR_INTERN_CHUNK_SIZE];
};

bool var_intern_try_init(VarInternTable *t) {
    if (!t) { errno = EINVAL; return false; }
    t->owned_chunks = NULL;
    /* Zeroed pages: each slot holds no chunk until one is made, and the
     * table occupies no page it has not used. */
    t->chunks = calloc(VAR_INTERN_CHUNK_COUNT, sizeof(*t->chunks));
    if (!t->chunks) return false;
    int error = pthread_mutex_init(&t->write_mutex, NULL);
    if (error) {
        free(t->chunks);
        t->chunks = NULL;
        errno = error;
        return false;
    }
    return true;
}

void var_intern_init(VarInternTable *t) {
    if (t && !var_intern_try_init(t)) {
        perror("fatal: variable intern initialization");
        abort();
    }
}

void var_intern_free(VarInternTable *t) {
    if (!t) return;
    while (t->owned_chunks) {
        struct VarInternChunk *chunk = t->owned_chunks;
        t->owned_chunks = chunk->next;
        free(chunk);
    }
    free(t->chunks);
    pthread_mutex_destroy(&t->write_mutex);
    t->chunks = NULL;
}

static VarInternEntry *var_intern_chunk_load(const VarInternTable *t,
                                             SymbolId spelling) {
    if (!t || !t->chunks) return NULL;
    return atomic_load_explicit(&t->chunks[spelling >> VAR_INTERN_CHUNK_BITS],
                                memory_order_acquire);
}

static VarInternEntry *var_intern_ensure_chunk_locked(VarInternTable *t,
                                                      SymbolId spelling) {
    uint32_t chunk_index = spelling >> VAR_INTERN_CHUNK_BITS;
    VarInternEntry *chunk =
        atomic_load_explicit(&t->chunks[chunk_index], memory_order_relaxed);
    if (chunk) return chunk;

    struct VarInternChunk *owner = cetta_malloc(sizeof(*owner));
    if (!owner) return NULL;
    chunk = owner->entries;
    for (uint32_t i = 0; i < VAR_INTERN_CHUNK_SIZE; i++) {
        atomic_init(&chunk[i], 0u);
    }
    owner->next = t->owned_chunks;
    t->owned_chunks = owner;
    atomic_store_explicit(&t->chunks[chunk_index], chunk, memory_order_release);
    return chunk;
}

VarId var_intern(VarInternTable *t, SymbolId spelling) {
    VarInternEntry *chunk;
    uint32_t offset;
    uint64_t base;
    VarId out;

    if (!t || spelling == SYMBOL_ID_NONE) return fresh_var_id();

    offset = spelling & VAR_INTERN_CHUNK_MASK;
    chunk = var_intern_chunk_load(t, spelling);
    if (chunk) {
        base = atomic_load_explicit(&chunk[offset], memory_order_acquire);
        if (base != 0u) return var_id_from_base(base);
    }

    pthread_mutex_lock(&t->write_mutex);
    chunk = var_intern_ensure_chunk_locked(t, spelling);
    if (!chunk) { pthread_mutex_unlock(&t->write_mutex); return VAR_ID_NONE; }
    base = atomic_load_explicit(&chunk[offset], memory_order_relaxed);
    if (base != 0u) {
        out = var_id_from_base(base);
    } else {
        out = fresh_var_id();
        atomic_store_explicit(&chunk[offset], var_base_id(out),
                              memory_order_release);
    }
    pthread_mutex_unlock(&t->write_mutex);
    return out;
}

static void symbol_literal_cache_release(void *entries) {
    free(entries);
}

static void symbol_literal_cache_key_create(void) {
    (void)pthread_key_create(
        &g_symbol_literal_cache_key, symbol_literal_cache_release);
}

static uint32_t symbol_literal_cache_slot(const char *name, uint32_t mask) {
    uint64_t key = (uint64_t)(uintptr_t)name * UINT64_C(0x9e3779b97f4a7c15);
    return (uint32_t)(key >> 32) & mask;
}

static bool symbol_literal_cache_grow(SymbolLiteralCache *cache) {
    uint32_t cap = cache->cap ? cache->cap * 2u : 256u;
    if (cap < cache->cap)
        return false;
    SymbolLiteralCacheEntry *entries = calloc(cap, sizeof(*entries));
    if (!entries)
        return false;
    for (uint32_t i = 0u; i < cache->cap; i++) {
        const char *literal = cache->entries[i].literal;
        if (!literal)
            continue;
        uint32_t slot = symbol_literal_cache_slot(literal, cap - 1u);
        while (entries[slot].literal)
            slot = (slot + 1u) & (cap - 1u);
        entries[slot] = cache->entries[i];
    }
    if (!cache->entries) {
        pthread_once(&g_symbol_literal_cache_key_once,
                     symbol_literal_cache_key_create);
    }
    free(cache->entries);
    cache->entries = entries;
    cache->cap = cap;
    (void)pthread_setspecific(g_symbol_literal_cache_key, entries);
    return true;
}

static SymbolId symbol_cached_literal_slow(const char *name);

static inline SymbolId symbol_cached_literal(const char *name) {
    SymbolLiteralCache *cache = &g_symbol_literal_cache;
    /* Strings have byte alignment; their low address bits distinguish
       nearby literals rather than unused pointer-alignment padding. */
    const SymbolLiteralCacheEntry *direct = cache->direct[
        (uintptr_t)name % SYMBOL_LITERAL_DIRECT_SIZE];
    if (name && cache->table == g_symbols && g_symbols &&
        cache->instance_id == symbol_table_instance_id(g_symbols)) {
        if (direct[0].literal == name)
            return direct[0].id;
        if (direct[1].literal == name)
            return direct[1].id;
    }
    return symbol_cached_literal_slow(name);
}

static __attribute__((noinline)) SymbolId symbol_cached_literal_slow(
        const char *name) {
    if (!g_symbols || !name || !*name) return SYMBOL_ID_NONE;

    SymbolLiteralCache *cache = &g_symbol_literal_cache;
    uint64_t instance_id = symbol_table_instance_id(g_symbols);
    if (cache->table != g_symbols || cache->instance_id != instance_id) {
        memset(cache->direct, 0, sizeof(cache->direct));
        if (cache->entries)
            memset(cache->entries, 0, cache->cap * sizeof(*cache->entries));
        cache->len = 0u;
        cache->table = g_symbols;
        cache->instance_id = instance_id;
    }
    SymbolLiteralCacheEntry *direct = cache->direct[
        (uintptr_t)name % SYMBOL_LITERAL_DIRECT_SIZE];
    if (direct[0].literal == name)
        return direct[0].id;
    if (direct[1].literal == name)
        return direct[1].id;
    if (cache->cap) {
        uint32_t mask = cache->cap - 1u;
        for (uint32_t slot = symbol_literal_cache_slot(name, mask);
             cache->entries[slot].literal; slot = (slot + 1u) & mask) {
            if (cache->entries[slot].literal == name) {
                direct[1] = direct[0];
                direct[0] = cache->entries[slot];
                return direct[0].id;
            }
        }
    }

    SymbolId id = symbol_intern_cstr(g_symbols, name);
    if (id == SYMBOL_ID_NONE)
        return id;
    direct[1] = direct[0];
    direct[0] = (SymbolLiteralCacheEntry){name, id};
    if ((cache->len + 1u) * 2u > cache->cap &&
        !symbol_literal_cache_grow(cache))
        return id;
    uint32_t mask = cache->cap - 1u;
    uint32_t slot = symbol_literal_cache_slot(name, mask);
    while (cache->entries[slot].literal)
        slot = (slot + 1u) & mask;
    cache->entries[slot] = (SymbolLiteralCacheEntry){name, id};
    cache->len++;
    return id;
}

/* ── Arena ──────────────────────────────────────────────────────────────── */

/* A new head block for an allocation that does not fit.  Out of line, so
 * the bump path of arena_alloc stays short whatever claiming involves. */
static __attribute__((noinline)) bool arena_grow(Arena *a, size_t size) {
    ArenaBlock *b = arena_claim_block(a, size, false);
    if (!b) return false;
    b->next = a->head;
    a->head = b;
    return true;
}

static bool arena_prepare_allocation(Arena *a, size_t *size) {
    if (!a || !a->identity || a->identity == ARENA_ID_DEAD) {
        errno = EINVAL;
        return false;
    }
    if (!arena_allocation_size(*size, size)) {
        errno = EOVERFLOW;
        return false;
    }
    if (!*size || (a->head && *size <= a->head->capacity - a->head->used))
        return true;
    ArenaBlock *block = arena_claim_block(a, *size, true);
    if (!block) return false;
    block->next = a->head;
    a->head = block;
    return true;
}

bool arena_try_reserve(Arena *a, size_t size) {
    return arena_prepare_allocation(a, &size);
}

static inline void *arena_commit_allocation(Arena *a, size_t size) {
    void *ptr = arena_take_aligned(a, size);
    arena_runtime_note_alloc(a, size);
    return ptr;
}

void *arena_try_alloc(Arena *a, size_t size) {
    if (!size || !arena_prepare_allocation(a, &size)) return NULL;
    return arena_commit_allocation(a, size);
}

void *arena_try_calloc(Arena *a, size_t count, size_t size) {
    if (!count || !size) return NULL;
    if (count > SIZE_MAX / size) {
        errno = EOVERFLOW;
        return NULL;
    }
    size_t bytes = count * size;
    void *p = arena_try_alloc(a, bytes);
    if (p) memset(p, 0, bytes);
    return p;
}

void *arena_alloc(Arena *a, size_t size) {
    if (!a || !arena_allocation_size(size, &size)) {
        if (cetta_native_memory_recover && cetta_native_memory_recover()) return NULL;
        cetta_oom(size);
    }
    if (!a->head || size > a->head->capacity - a->head->used)
        if (!arena_grow(a, size)) return NULL;
    return arena_commit_allocation(a, size);
}

bool arena_visit_cells(Arena *a, size_t cell_size, ArenaCellVisit visit, void *context) {
    size_t stride;
    if (!a || !a->identity || a->identity == ARENA_ID_DEAD || !visit ||
        !cell_size || !arena_allocation_size(cell_size, &stride))
        return false;

    size_t left = a->live_bytes;
    for (ArenaBlock *b = a->head; b; b = b->next) {
        if (b->used > b->capacity || b->used > left || b->used % stride)
            return false;
        left -= b->used;
    }
    if (left) return false;
    for (ArenaBlock *b = a->head; b; b = b->next)
        for (size_t off = 0; off < b->used; off += stride)
            if (!visit(context, b->data + off))
                return true;
    return true;
}

char *arena_strdup(Arena *a, const char *s) {
    size_t len = strlen(s) + 1;
    char *dst = arena_alloc(a, len);
    if (!dst) return NULL;
    memcpy(dst, s, len);
    return dst;
}

char *cetta_bigint_canonicalize_owned(const char *text) {
    if (!text || !*text)
        return NULL;
    const unsigned char *p = (const unsigned char *)text;
    bool neg = false;
    if (*p == '+' || *p == '-') {
        neg = (*p == '-');
        p++;
    }
    if (!isdigit(*p))
        return NULL;
    while (*p == '0')
        p++;
    const unsigned char *digits = p;
    while (isdigit(*p))
        p++;
    if (*p != '\0')
        return NULL;
    if (digits == p) {
        char *zero = cetta_malloc(2);
        if (!zero) return NULL;
        zero[0] = '0';
        zero[1] = '\0';
        return zero;
    }
    size_t ndigits = (size_t)(p - digits);
    char *out = cetta_malloc(ndigits + (neg ? 2u : 1u));
    if (!out) return NULL;
    size_t pos = 0;
    if (neg)
        out[pos++] = '-';
    memcpy(out + pos, digits, ndigits);
    out[pos + ndigits] = '\0';
    return out;
}

bool cetta_bigint_text_fits_i64(const char *text, int64_t *out) {
    if (!text)
        return false;
    char *endp = NULL;
    errno = 0;
    long long value = strtoll(text, &endp, 10);
    if (errno != 0 || !endp || *endp != '\0')
        return false;
    if (out)
        *out = (int64_t)value;
    return true;
}

#if CETTA_BUILD_WITH_GMP
static mpz_srcptr bigint_ready(const CettaBigInt *big) {
    if (big->has_value)
        return big->value;
    return big->retained
        ? atomic_load_explicit(&big->parsed, memory_order_acquire) : NULL;
}
#endif

/* Integer leaves have already been normalized. Comparing them requires
 * neither a parse of a decimal nor formatting two arithmetic results. */
bool atom_bigint_equal(const Atom *a, const Atom *b) {
    if (!a || !b || a->kind != ATOM_GROUNDED || b->kind != ATOM_GROUNDED ||
        a->ground.gkind != GV_BIGINT || b->ground.gkind != GV_BIGINT ||
        !a->ground.bigint || !b->ground.bigint)
        return false;
#if CETTA_BUILD_WITH_GMP
    mpz_srcptr x = bigint_ready(a->ground.bigint);
    mpz_srcptr y = bigint_ready(b->ground.bigint);
    if (x && y)
        return mpz_cmp(x, y) == 0;
#if CETTA_PACK_NUMERALS
    if (atom_bigint_is_compact(a) || atom_bigint_is_compact(b)) {
        if (a->ground.bigint == b->ground.bigint) return true;
        mpz_t ax, by;
        mpz_inits(ax, by, NULL);
        bool ok = atom_bigint_get_mpz(a, ax) && atom_bigint_get_mpz(b, by) &&
                  mpz_cmp(ax, by) == 0;
        mpz_clears(ax, by, NULL);
        return ok;
    }
#endif
#endif
    const char *left = atom_bigint_cstr(a), *right = atom_bigint_cstr(b);
    return left && right && strcmp(left, right) == 0;
}

int cetta_bigint_compare_cstr(const char *lhs, const char *rhs) {
    char *lc = cetta_bigint_canonicalize_owned(lhs);
    char *rc = cetta_bigint_canonicalize_owned(rhs);
    if (!lc || !rc) {
        const unsigned char *lp = (const unsigned char *)(lhs ? lhs : "");
        const unsigned char *rp = (const unsigned char *)(rhs ? rhs : "");
        while (*lp && *lp == *rp) {
            lp++;
            rp++;
        }
        int result = (*lp > *rp) - (*lp < *rp);
        free(lc);
        free(rc);
        return result;
    }

    bool lneg = lc[0] == '-';
    bool rneg = rc[0] == '-';
    int result = 0;
    if (lneg != rneg) {
        result = lneg ? -1 : 1;
    } else {
        const char *ld = lneg ? lc + 1 : lc;
        const char *rd = rneg ? rc + 1 : rc;
        size_t llen = strlen(ld);
        size_t rlen = strlen(rd);
        if (llen != rlen) {
            result = llen < rlen ? -1 : 1;
        } else {
            int raw = memcmp(ld, rd, llen);
            result = raw;
            if (result < 0)
                result = -1;
            else if (result > 0)
                result = 1;
        }
        if (lneg)
            result = -result;
    }

    free(lc);
    free(rc);
    return result;
}

static void cetta_bigint_clear_arena(void *ptr) {
    CettaBigInt *big = ptr;
    if (!big)
        return;
    free(atomic_load_explicit(&big->text, memory_order_acquire));
    atomic_store_explicit(&big->text, NULL, memory_order_release);
#if CETTA_BUILD_WITH_GMP
    if (big->has_value) {
        mpz_clear(big->value);
        big->has_value = false;
    } else if (big->retained) {
        mpz_ptr number = atomic_load_explicit(&big->parsed, memory_order_acquire);
        if (number) {
            mpz_clear(number);
            free(number);
        }
    }
#endif
}

static void cetta_bigint_storage(const void *raw, CettaStorageCensus *census);
/* For a stored decimal, wait for an arithmetic use before parsing large
 * inputs. A match, a copy or a publication often needs only the spelling. */
enum { BIGINT_RETAIN_TEXT_BYTES = 4096u };

#if CETTA_BUILD_WITH_GMP
/* A mask identifies the nonzero limbs of one group. The magnitude
 * remains the mathematical value of the original little-endian limbs.
 * Only the storage of sufficiently sparse immutable values changes. */
#if CETTA_PACK_NUMERALS
typedef struct {
    mp_size_t length;
    mp_limb_t data[];
} SparseInteger;

static SparseInteger *sparse_integer_new(mpz_srcptr input, size_t *occupied) {
    size_t n = mpz_size(input), span = GMP_NUMB_BITS;
    if (n < span || span > 64 || n > INT32_MAX) return NULL;
    const mp_limb_t *words = mpz_limbs_read(input);
    size_t count = (n - 1u) / span + 1u;
    size_t limit = n - n / 4u;
    for (size_t i = 0; i < n; ++i) {
        count += words[i] != 0u;
        if (count >= limit) return NULL;
    }
    if (count > (SIZE_MAX - sizeof(SparseInteger)) / sizeof(mp_limb_t))
        return NULL;
    size_t bytes = sizeof(SparseInteger) + count * sizeof(mp_limb_t);
    SparseInteger *result = malloc(bytes);
    if (!result) return NULL;
    result->length = mpz_sgn(input) < 0 ? -(mp_size_t)n : (mp_size_t)n;
    mp_limb_t *at = result->data;
    for (size_t i = 0; i < n; i += span) {
        mp_limb_t *mask = at++;
        *mask = 0;
        for (size_t j = 0; j < span && j < n - i; ++j) {
            if (!words[i + j]) continue;
            *mask |= (mp_limb_t)1u << j;
            *at++ = words[i + j];
        }
    }
    assert((size_t)(at - result->data) == count);
    *occupied = bytes;
    return result;
}

static void sparse_integer_read(const SparseInteger *in, mpz_ptr output) {
    mp_size_t n = in->length < 0 ? -in->length : in->length;
    mp_limb_t *base = mpz_limbs_write(output, n);
    memset(base, 0, (size_t)n * sizeof(mp_limb_t));
    const mp_limb_t *at = in->data;
    for (mp_size_t i = 0; i < n; i += GMP_NUMB_BITS) {
        mp_limb_t mask = *at++;
        while (mask) {
            unsigned j = (unsigned)__builtin_ctzll((unsigned long long)mask);
            base[i + j] = *at++;
            mask &= mask - 1u;
        }
    }
    mpz_limbs_finish(output, in->length);
}
#endif

typedef struct RetainedBigInt {
    CettaBigInt big;
    _Atomic(size_t) references;
    size_t bytes;
#if CETTA_PACK_NUMERALS
    SparseInteger *sparse;
    struct RetainedBigInt *high;
    mp_limb_t low;
#endif
} RetainedBigInt;

#if CETTA_PACK_NUMERALS
bool atom_bigint_is_compact(const Atom *a) {
    if (!a || a->kind != ATOM_GROUNDED || a->ground.gkind != GV_BIGINT)
        return false;
    CettaBigInt *big = a->ground.bigint;
    if (!big || !big->retained) return false;
    RetainedBigInt *owner = (RetainedBigInt *)big;
    return owner->sparse || owner->high;
}

static void compact_integer_read(const RetainedBigInt *owner, mpz_ptr output) {
    if (owner->high) {
        mpz_srcptr base = owner->high->big.value;
        mp_size_t n = (mp_size_t)mpz_size(base);
        mp_limb_t *words = mpz_limbs_write(output, n);
        words[0] = owner->low;
        memcpy(words + 1u, mpz_limbs_read(base) + 1u, ((size_t)n - 1u) * sizeof(*words));
        mpz_limbs_finish(output, mpz_sgn(base) < 0 ? -n : n);
    } else sparse_integer_read(owner->sparse, output);
}
#endif

static void bigint_retain(void *p) {
    RetainedBigInt *owner = p;
    size_t before = atomic_fetch_add_explicit(&owner->references, 1u,
                                              memory_order_relaxed);
    if (before == SIZE_MAX)
        abort();
}

static void bigint_release(void *p) {
    RetainedBigInt *owner = p;
    if (atomic_fetch_sub_explicit(&owner->references, 1u, memory_order_acq_rel) == 1u) {
#if CETTA_PACK_NUMERALS
        free(owner->sparse);
        if (owner->high) bigint_release(owner->high);
#endif
        cetta_bigint_clear_arena(&owner->big);
        free(owner);
    }
}

static bool bigint_attach(Arena *a, RetainedBigInt *owner) {
    return arena_retain_owner_sized(a, owner, bigint_retain, bigint_release, owner->bytes);
}

static CettaBigInt *bigint_allocate(Arena *a, bool shared) {
    if (shared) {
        RetainedBigInt *owner = cetta_malloc(sizeof(*owner));
        if (!owner) return NULL;
        atomic_init(&owner->references, 1u);
        owner->big.retained = true;
#if CETTA_PACK_NUMERALS
        owner->sparse = NULL;
        owner->high = NULL;
#endif
        return &owner->big;
    }
    CettaBigInt *big = arena_alloc(a, sizeof(*big));
    if (big) big->retained = false;
    return big;
}
#endif

/* Registration transfers the creator's reference. An arena pays for a
 * large payload once, including any view that can be filled later. */
static CettaBigInt *bigint_register(Arena *a, CettaBigInt *big, size_t bytes) {
#if CETTA_BUILD_WITH_GMP
    if (big->retained) {
        RetainedBigInt *owner = (RetainedBigInt *)big;
        owner->bytes = bytes + sizeof(*owner);
        bool held = bigint_attach(a, owner);
        bigint_release(owner);
        return held ? big : NULL;
    }
#endif
    arena_account_external_bytes(a, bytes);
    if (!arena_register_finalizer(a, cetta_bigint_clear_arena, big)) {
        cetta_bigint_clear_arena(big); return NULL;
    }
    a->finalizers->storage = cetta_bigint_storage;
    a->finalizers->external_owner = true;
    a->finalizers->accounted_payload_bytes = bytes;
    return big;
}

static CettaBigInt *cetta_bigint_new_arena(Arena *a, const char *canonical) {
    size_t length = strlen(canonical);
    size_t bytes = length + 1u;
#if CETTA_BUILD_WITH_GMP
    CettaBigInt *big = bigint_allocate(a, length >= BIGINT_RETAIN_TEXT_BYTES);
#else
    CettaBigInt *big = arena_alloc(a, sizeof(*big));
#endif
    if (!big) return NULL;
    char *text = strdup(canonical);
    if (!text) {
#if CETTA_BUILD_WITH_GMP
        if (big->retained)
            free((RetainedBigInt *)big);
#endif
        if (cetta_native_memory_recover && cetta_native_memory_recover()) return NULL;
        cetta_oom(length + 1u);
    }
    atomic_init(&big->text, text);
#if CETTA_BUILD_WITH_GMP
    big->has_value = !big->retained;
    if (big->retained) {
        atomic_init(&big->parsed, NULL);
        /* Four bits per decimal digit, rounded up to whole limbs. */
        bytes += length / 2u + sizeof(mpz_t) + 2u * sizeof(mp_limb_t);
    } else {
        mpz_init_set_str(big->value, canonical, 10);
        bytes += mpz_size(big->value) * sizeof(mp_limb_t);
    }
#endif
    return bigint_register(a, big, bytes);
}

#if CETTA_BUILD_WITH_GMP
static CettaBigInt *bigint_numeric(Arena *a, mpz_srcptr copy, mpz_ptr take) {
    mpz_srcptr value = take ? take : copy;
    size_t bytes = mpz_size(value) * sizeof(mp_limb_t);
    CettaBigInt *big = bigint_allocate(a, bytes >= CETTA_BIGINT_SHARED_BYTES);
    if (!big) return NULL;
    if (big->retained)
        bytes += mpz_sizeinbase(value, 10) + 2u;
    atomic_init(&big->text, NULL);
    if (take) {
        mpz_init(big->value);
        mpz_swap(big->value, take);
    } else {
        mpz_init_set(big->value, value);
    }
    big->has_value = true;
    return bigint_register(a, big, bytes);
}
#endif

static CettaBigInt *cetta_bigint_new_owned_from_text(const char *canonical) {
    CettaBigInt *big = cetta_malloc(sizeof(CettaBigInt));
    if (!big) return NULL;
    char *text = strdup(canonical);
    if (!text) { free(big); return NULL; }
    atomic_init(&big->text, text);
#if CETTA_BUILD_WITH_GMP
    mpz_init_set_str(big->value, canonical, 10);
    big->has_value = true;
    big->retained = false;
#endif
    return big;
}

#if CETTA_BUILD_WITH_GMP
static CettaBigInt *cetta_bigint_new_owned_from_mpz(const char *canonical,
                                                   const mpz_t value) {
    CettaBigInt *big = cetta_malloc(sizeof(CettaBigInt));
    if (!big) return NULL;
    char *text = canonical ? strdup(canonical) : NULL;
    if (canonical && !text) { free(big); return NULL; }
    atomic_init(&big->text, text);
    mpz_init_set(big->value, value);
    big->has_value = true;
    big->retained = false;
    return big;
}
#endif

static CettaBigInt *cetta_bigint_clone_owned(const CettaBigInt *src) {
    if (!src)
        return NULL;
#if CETTA_BUILD_WITH_GMP
    if (src->has_value) {
        const char *text = atomic_load_explicit(
            &src->text, memory_order_acquire);
        return cetta_bigint_new_owned_from_mpz(text, src->value);
    }
#endif
    const char *text = atomic_load_explicit(
        &src->text, memory_order_acquire);
    return text ? cetta_bigint_new_owned_from_text(text) : NULL;
}

static void cetta_bigint_free_owned(CettaBigInt *big) {
    if (!big)
        return;
#if CETTA_BUILD_WITH_GMP
    if (big->has_value)
        mpz_clear(big->value);
#endif
    free(atomic_load_explicit(&big->text, memory_order_acquire));
    free(big);
}

#if CETTA_BUILD_WITH_GMP
static void gmp_free_string(char *text) {
    if (!text)
        return;
    void (*free_func)(void *, size_t) = NULL;
    mp_get_memory_functions(NULL, NULL, &free_func);
    free_func(text, strlen(text) + 1);
}

static bool mpq_set_canonical_text(mpq_t out, const char *text) {
    const char *slash = text ? strchr(text, '/') : NULL;
    if (!slash || strchr(slash + 1, '/'))
        return false;
    size_t nlen = (size_t)(slash - text);
    size_t dlen = strlen(slash + 1);
    if (nlen == 0 || dlen == 0)
        return false;

    char *num_text = cetta_malloc(nlen + 1);
    char *den_text = cetta_malloc(dlen + 1);
    if (!num_text || !den_text) { free(num_text); free(den_text); return false; }
    memcpy(num_text, text, nlen);
    num_text[nlen] = '\0';
    memcpy(den_text, slash + 1, dlen + 1);

    mpz_t num, den;
    mpz_inits(num, den, NULL);
    bool ok = mpz_set_str(num, num_text, 10) == 0 &&
              mpz_set_str(den, den_text, 10) == 0 &&
              mpz_sgn(den) != 0;
    if (ok) {
        mpq_set_num(out, num);
        mpq_set_den(out, den);
        mpq_canonicalize(out);
    }
    mpz_clears(num, den, NULL);
    free(num_text);
    free(den_text);
    return ok;
}
#endif

char *cetta_rational_canonicalize_owned(const char *text) {
#if CETTA_BUILD_WITH_GMP
    if (!text || !*text)
        return NULL;
    mpq_t q;
    mpq_init(q);
    if (!mpq_set_canonical_text(q, text)) {
        mpq_clear(q);
        return NULL;
    }
    char *num = mpz_get_str(NULL, 10, mpq_numref(q));
    char *den = mpz_get_str(NULL, 10, mpq_denref(q));
    size_t nlen = strlen(num);
    size_t dlen = strlen(den);
    char *out = cetta_malloc(nlen + dlen + 2);
    if (!out) { gmp_free_string(num); gmp_free_string(den); mpq_clear(q); return NULL; }
    memcpy(out, num, nlen);
    out[nlen] = '/';
    memcpy(out + nlen + 1, den, dlen + 1);
    gmp_free_string(num);
    gmp_free_string(den);
    mpq_clear(q);
    return out;
#else
    /* Lowest terms, the denominator positive, on decimal integers. */
    if (!text || !*text)
        return NULL;
    CettaDecRat q;
    cetta_decrat_init(&q);
    char *out = cetta_decrat_set_text(&q, text) ? cetta_decrat_text(&q) : NULL;
    cetta_decrat_free(&q);
    return out;
#endif
}

int cetta_rational_compare_cstr(const char *lhs, const char *rhs) {
    char *lc = cetta_rational_canonicalize_owned(lhs);
    char *rc = cetta_rational_canonicalize_owned(rhs);
    if (!lc || !rc) {
        const unsigned char *lp = (const unsigned char *)(lhs ? lhs : "");
        const unsigned char *rp = (const unsigned char *)(rhs ? rhs : "");
        while (*lp && *lp == *rp) {
            lp++;
            rp++;
        }
        int result = (*lp > *rp) - (*lp < *rp);
        free(lc);
        free(rc);
        return result;
    }
    const unsigned char *lp = (const unsigned char *)lc;
    const unsigned char *rp = (const unsigned char *)rc;
    while (*lp && *lp == *rp) {
        lp++;
        rp++;
    }
    int result = (*lp > *rp) - (*lp < *rp);
    free(lc);
    free(rc);
    return result;
}

#if CETTA_BUILD_WITH_GMP
static void cetta_rational_clear_value(void *ptr) {
    CettaRational *rat = ptr;
    if (rat && rat->has_value) {
        mpq_clear(rat->value);
        rat->has_value = false;
    }
}
#endif

static void cetta_rational_storage(const void *raw, CettaStorageCensus *census) __attribute__((unused));
static CettaRational *cetta_rational_new_arena(Arena *a, const char *canonical)
    __attribute__((unused));
static CettaRational *cetta_rational_new_arena(Arena *a, const char *canonical) {
    CettaRational *rat = arena_alloc(a, sizeof(CettaRational));
    if (!rat) return NULL;
    rat->text = arena_strdup(a, canonical);
    if (!rat->text) return NULL;
#if CETTA_BUILD_WITH_GMP
    mpq_init(rat->value);
    if (!mpq_set_canonical_text(rat->value, canonical)) { mpq_clear(rat->value); return NULL; }
    rat->has_value = true;
    if (!arena_register_finalizer(a, cetta_rational_clear_value, rat)) {
        cetta_rational_clear_value(rat); return NULL;
    }
    a->finalizers->storage = cetta_rational_storage;
    a->finalizers->external_owner = true;
#endif
    return rat;
}

static CettaRational *cetta_rational_new_owned_from_text(const char *canonical) {
    CettaRational *rat = cetta_malloc(sizeof(CettaRational));
    if (!rat) return NULL;
    rat->text = strdup(canonical);
    if (!rat->text) { free(rat); return NULL; }
#if CETTA_BUILD_WITH_GMP
    mpq_init(rat->value);
    if (!mpq_set_canonical_text(rat->value, canonical)) {
        mpq_clear(rat->value); free((void *)rat->text); free(rat); return NULL;
    }
    rat->has_value = true;
#endif
    return rat;
}

#if CETTA_BUILD_WITH_GMP
static CettaRational *cetta_rational_new_owned_from_mpq(const char *canonical,
                                                       const mpq_t value) {
    CettaRational *rat = cetta_malloc(sizeof(CettaRational));
    if (!rat) return NULL;
    rat->text = strdup(canonical);
    if (!rat->text) { free(rat); return NULL; }
    mpq_init(rat->value);
    mpq_set(rat->value, value);
    rat->has_value = true;
    return rat;
}
#endif

static CettaRational *cetta_rational_clone_owned(const CettaRational *src) {
    if (!src)
        return NULL;
#if CETTA_BUILD_WITH_GMP
    if (src->has_value)
        return cetta_rational_new_owned_from_mpq(src->text, src->value);
#endif
    return cetta_rational_new_owned_from_text(src->text);
}

static void cetta_rational_free_owned(CettaRational *rat) {
    if (!rat)
        return;
#if CETTA_BUILD_WITH_GMP
    if (rat->has_value)
        mpq_clear(rat->value);
#endif
    free((void *)rat->text);
    free(rat);
}

/* ── Constructors ───────────────────────────────────────────────────────── */

static bool atom_grounded_default_arena_owned(GroundedKind kind) {
    switch (kind) {
#define CETTA_ARENA_OWNED_GROUNDED_CASE(grounded_kind) \
    case grounded_kind: \
        return true;
        CETTA_GSLT_ARENA_OWNED_GROUNDED_KIND_ROWS(
            CETTA_ARENA_OWNED_GROUNDED_CASE)
#undef CETTA_ARENA_OWNED_GROUNDED_CASE
    default:
        return false;
    }
}

static void arena_symbol_cache_refresh_table(
    ArenaSymbolCache *cache) {
    if (!cache)
        return;
    uint64_t instance = symbol_table_instance_id(g_symbols);
    if (cache->symbol_table_instance == instance)
        return;
    cache->occupied = 0u;
    cache->symbol_table_instance = instance;
}

/* The first slot of the set `sym_id` belongs to; the set's slots follow it. */
static uint32_t arena_symbol_cache_set(SymbolId sym_id) {
    uint32_t mixed = sym_id * UINT32_C(2654435761);
    return (mixed >> (32u - ARENA_SYMBOL_CACHE_LOG2_SETS)) *
        ARENA_SYMBOL_CACHE_WAYS;
}

/* Whether `slot` holds an entry `a` may still answer from: scalar-cache
 * entries live as long as the symbol table, others until the arena resets. */
static bool arena_symbol_cache_live(const Arena *a,
                                    const ArenaSymbolCache *cache,
                                    uint32_t slot) {
    return (cache->occupied & (UINT64_C(1) << slot)) != 0u &&
        (a->scalar_cache || cache->epochs[slot] == a->reset_epoch);
}

/* A slot of `sym_id`'s set without a live entry, or UINT32_MAX. */
static uint32_t arena_symbol_cache_free_slot(const Arena *a,
                                             const ArenaSymbolCache *cache,
                                             SymbolId sym_id) {
    uint32_t first = arena_symbol_cache_set(sym_id);
    for (uint32_t slot = first; slot < first + ARENA_SYMBOL_CACHE_WAYS; slot++) {
        if (!arena_symbol_cache_live(a, cache, slot))
            return slot;
    }
    return UINT32_MAX;
}

static void arena_symbol_cache_mark_recent(ArenaSymbolCache *cache,
                                           uint32_t slot) {
    uint32_t set = slot / ARENA_SYMBOL_CACHE_WAYS;
    if (slot % ARENA_SYMBOL_CACHE_WAYS)
        cache->recent |= UINT32_C(1) << set;
    else
        cache->recent &= ~(UINT32_C(1) << set);
}

static ArenaSymbolCache *arena_symbol_cache_ensure(Arena *a) {
    if (!a)
        return NULL;
    if (!a->symbol_cache) {
        ArenaSymbolCache *cache = cetta_malloc(sizeof(*cache));
        if (!cache) return NULL;
        memset(cache, 0, sizeof(*cache));
        cache->occupied = 0u;
        cache->symbol_table_instance =
            symbol_table_instance_id(g_symbols);
        a->symbol_cache = cache;
        arena_account_persistent_bytes(a, arena_symbol_cache_storage_bytes(cache));
    }
    arena_symbol_cache_refresh_table(a->symbol_cache);
    return a->symbol_cache;
}

static Atom *arena_symbol_cache_get(Arena *a, SymbolId sym_id) {
    if (!a || !a->symbol_cache)
        return NULL;
    ArenaSymbolCache *cache = a->symbol_cache;
    arena_symbol_cache_refresh_table(cache);
    uint32_t first = arena_symbol_cache_set(sym_id);
    for (uint32_t slot = first; slot < first + ARENA_SYMBOL_CACHE_WAYS; slot++) {
        if (!arena_symbol_cache_live(a, cache, slot))
            continue;
        Atom *atom = cache->atoms[slot];
        if (atom && atom->kind == ATOM_SYMBOL && atom->symbol_number == sym_id) {
            arena_symbol_cache_mark_recent(cache, slot);
            return atom;
        }
    }
    return NULL;
}

static bool arena_symbol_cache_is_active(const Arena *a) {
    static __thread bool initialized = false;
    static __thread bool enabled = true;
    if (!initialized) {
        const char *setting = getenv("CETTA_ARENA_SYMBOL_CACHE");
        enabled = !(setting && setting[0] == '0' && setting[1] == '\0');
        initialized = true;
    }
    return enabled && a && !a->hashcons &&
        (a->runtime_kind == CETTA_ARENA_RUNTIME_KIND_EVAL ||
         a->runtime_kind == CETTA_ARENA_RUNTIME_KIND_SURVIVOR ||
         a->scalar_cache);
}

static void arena_symbol_cache_store(
    Arena *a, SymbolId sym_id, Atom *atom) {
    ArenaSymbolCache *cache = arena_symbol_cache_ensure(a);
    if (!cache || !atom)
        return;
    uint32_t slot = arena_symbol_cache_free_slot(a, cache, sym_id);
    if (slot == UINT32_MAX) {
        /* Both ways are live.  A scalar-cache arena keeps its owners, which
         * the never-reset storage holds one atom per slot for; elsewhere the
         * way not used most recently takes the newcomer. */
        if (a->scalar_cache)
            return;
        uint32_t first = arena_symbol_cache_set(sym_id);
        uint32_t set = first / ARENA_SYMBOL_CACHE_WAYS;
        slot = first + ((cache->recent >> set) & 1u ? 0u : 1u);
    }
    cache->atoms[slot] = atom;
    cache->epochs[slot] = a->reset_epoch;
    cache->occupied |= UINT64_C(1) << slot;
    arena_symbol_cache_mark_recent(cache, slot);
}

static Atom *atom_maybe_hashcons(Arena *a, const Atom *temp) {
    if (!a || !a->hashcons || !atom_hashcons_graph_admitted(temp))
        return NULL;
    if (temp->kind == ATOM_GROUNDED &&
        atom_grounded_default_arena_owned(temp->ground.gkind))
        return NULL;
    /* A saturated table may return its input unchanged. Constructors pass
     * temporary headers here; only a separately owned representative can
     * escape. Treat that fallback as a miss and allocate in the arena. */
    Atom *shared = hashcons_intern_admitted(a->hashcons, (Atom *)temp);
    return shared == temp ? NULL : shared;
}

static uint32_t atom_hash_flags_for_eligible_leaf(void) {
    return ATOM_FLAG_HASH_STABLE | ATOM_FLAG_HASHCONS_ELIGIBLE |
           ATOM_FLAG_ARENA_CLOSED;
}

bool atom_grounded_kind_is_term_stable(GroundedKind gkind) {
    switch (gkind) {
    case GV_INT:
    case GV_FLOAT:
    case GV_BOOL:
    case GV_STRING:
    case GV_BIGINT:
    case GV_RATIONAL:
        return true;
    case GV_SPACE:
    case GV_STATE:
    case GV_CAPTURE:
    case GV_BINDINGS:
    case GV_TENSOR:
    case GV_FOREIGN:
    case GV_TERM_GRAPH:
    case GV_PRIME_NEED_CAPABILITY:
    case GV_PRIME_CONTEXT:
    case GV_INTERNAL_TAG:
    case GV_STRUCTURAL:
    case GV_SEAL:
        return false;
    }
    return false;
}

static uint32_t atom_flags_for_grounded_kind(GroundedKind gkind) {
    uint32_t flags = atom_grounded_kind_is_term_stable(gkind)
        ? atom_hash_flags_for_eligible_leaf() : 0u;
    if (gkind == GV_INTERNAL_TAG)
        flags |= ATOM_FLAG_ARENA_CLOSED;
    if (cetta_gslt_identity_bearing_grounded_kind(gkind))
        flags |= ATOM_FLAG_HAS_IDENTITY_GROUNDED |
                 ATOM_FLAG_HAS_THREAD_LOCAL_RESOURCE;
    if (gkind == GV_SEAL)
        flags |= ATOM_FLAG_HAS_IDENTITY_GROUNDED;
    return flags;
}

static uint32_t atom_structural_facts_for_grounded_kind(
        GroundedKind gkind) {
    return ATOM_STRUCTURAL_FACTS_VALID |
           (gkind == GV_INTERNAL_TAG
                ? ATOM_STRUCTURAL_HAS_INTERNAL_TAG : 0u) |
           (gkind == GV_STATE || gkind == GV_TERM_GRAPH
                ? ATOM_STRUCTURAL_HAS_NAN : 0u) |
           (gkind == GV_TERM_GRAPH ? ATOM_STRUCTURAL_HAS_RATIONAL : 0u) |
           (atom_ground_kind_has_exact_key(gkind)
                ? ATOM_STRUCTURAL_EXACT : 0u);
}

/* Lists and nominal callable constructors are immutable structural data.
 * A callable's identity is retained as a child; captures supply their own
 * retention facts. Other machine tags stay out of the hash-cons. */
static uint32_t atom_flags_for_internal_tag(int64_t tag) {
    return cetta_internal_tag_is_term_stable(tag)
        ? atom_hash_flags_for_eligible_leaf()
        : atom_flags_for_grounded_kind(GV_INTERNAL_TAG);
}

static uint32_t atom_structural_facts_for_internal_tag(int64_t tag) {
    return atom_structural_facts_for_grounded_kind(GV_INTERNAL_TAG) |
           (cetta_internal_tag_is_list(tag) ? ATOM_STRUCTURAL_HAS_LIST : 0u) |
           (tag == (int64_t)CETTA_INTERNAL_TAG_LIST_REST
                ? ATOM_STRUCTURAL_HAS_OPEN_LIST : 0u) |
           (tag == (int64_t)CETTA_INTERNAL_TAG_PETTA_OPEN_CONS
                ? ATOM_STRUCTURAL_HAS_LIST_CARRIER : 0u) |
           (cetta_internal_tag_is_callable(tag) ||
            tag == (int64_t)CETTA_INTERNAL_TAG_PETTA_PROLOG_COMPOUND
                ? ATOM_STRUCTURAL_HAS_PETTA_NONLIST : 0u);
}

bool atom_grounded_is_term_stable(const Atom *atom) {
    if (!atom || atom->kind != ATOM_GROUNDED)
        return false;
    if (atom->ground.gkind == GV_INTERNAL_TAG)
        return cetta_internal_tag_is_term_stable(atom->ground.ival);
    return atom_grounded_kind_is_term_stable(atom->ground.gkind);
}

static uint32_t atom_flags_for_symbol(SymbolId sym_id, SymbolSpelling name) {
    uint32_t flags = atom_hash_flags_for_eligible_leaf();
    if (name.bytes[0] == '&')
        flags |= ATOM_FLAG_HAS_REGISTRY_REFS;
    if (cetta_gslt_thread_local_resource_symbol(sym_id, &g_builtin_syms))
        flags |= ATOM_FLAG_HAS_THREAD_LOCAL_RESOURCE;
    return flags;
}

/* Whether an atom's graph is closed across its own arena's generations:
 * closed in its arena, or closed across that arena and its older one. */
static inline bool atom_generation_closed(const Atom *atom) {
    const uint32_t generation = ATOM_STRUCTURAL_FACTS_VALID |
                                ATOM_STRUCTURAL_GENERATION_CLOSED;
    return (atom->flags & ATOM_FLAG_ARENA_CLOSED) != 0u ||
           (atom->structural_facts & generation) == generation;
}

/* Whether arena `arena_id`, whose older generation is `older_id`, may
 * reference `child`: globally owned and closed, or closed across the
 * generations of the arena or of its older one. */
static inline bool atom_generation_admits(uint32_t arena_id,
                                          uint32_t older_id,
                                          const Atom *child) {
    if (child->arena_id == 0u)
        return (child->flags & ATOM_FLAG_ARENA_CLOSED) != 0u;
    return (child->arena_id == arena_id || child->arena_id == older_id) &&
           atom_generation_closed(child);
}

bool atom_graph_is_closed_for_arena(const Arena *arena,
                                    const Atom *atom) {
    return arena && atom &&
           (atom->flags & ATOM_FLAG_ARENA_CLOSED) != 0u &&
           (atom->arena_id == 0u ||
            atom->arena_id == arena->identity);
}

bool atom_graph_is_owner_closed_for_arena(const Arena *arena,
                                          const Atom *atom) {
    return arena && atom_graph_has_owner_closure(atom) &&
           (atom->arena_id == 0u || atom->arena_id == arena->identity);
}

/* The settled test for a copy's inner loop, where both are present and the
 * arena is initialized, so its identity is not zero. */
static inline bool atom_settled_in(const Arena *arena, const Atom *atom) {
    uint32_t id = atom->arena_id;
    /* Without an older generation only what is closed in the arena itself is
     * settled: an atom built while the arena had one may reach into it. */
    if (arena->older_identity == 0u)
        return id == arena->identity &&
               (atom->flags & ATOM_FLAG_ARENA_CLOSED) != 0u;
    return (id == arena->identity || id == arena->older_identity) &&
           atom_generation_closed(atom);
}

bool atom_settled_for_arena(const Arena *arena, const Atom *atom) {
    return arena && atom && arena->identity != 0u &&
           atom_settled_in(arena, atom);
}

bool atom_graph_arena_id_bounds(const Atom *atom,
                                uint32_t *min_id,
                                uint32_t *max_id) {
    if (!atom || !min_id || !max_id)
        return false;
    *min_id = 0u;
    *max_id = 0u;
    const Atom *inline_stack[64];
    const Atom **stack = inline_stack;
    size_t length = 1u;
    size_t capacity = sizeof(inline_stack) / sizeof(inline_stack[0]);
    stack[0] = atom;
    bool complete = true;
    while (complete && length > 0u) {
        const Atom *node = stack[--length];
        if (!node) {
            complete = false;
            break;
        }
        if (node->arena_id != 0u) {
            if (*min_id == 0u || node->arena_id < *min_id)
                *min_id = node->arena_id;
            if (node->arena_id > *max_id)
                *max_id = node->arena_id;
        }
        if (atom_graph_has_owner_closure(node))
            continue;
        size_t additions = 0u;
        if (node->kind == ATOM_EXPR) {
            additions = node->expr.len;
        } else if (node->kind == ATOM_VAR && node->name_key) {
            additions = 1u;
        } else {
            /* A non-closed leaf owns or references storage whose lifetime is
             * not represented by Atom arena identities. */
            complete = false;
            break;
        }
        if (additions > SIZE_MAX - length) {
            complete = false;
            break;
        }
        const size_t needed = length + additions;
        if (needed > capacity) {
            size_t next_capacity = capacity;
            while (next_capacity < needed) {
                if (next_capacity > SIZE_MAX / 2u) {
                    next_capacity = needed;
                    break;
                }
                next_capacity *= 2u;
            }
            if (next_capacity > SIZE_MAX / sizeof(*stack)) {
                complete = false;
                break;
            }
            if (stack == inline_stack) {
                const Atom **grown = cetta_malloc(
                    next_capacity * sizeof(*grown));
                memcpy((void *)grown, inline_stack,
                       length * sizeof(*grown));
                stack = grown;
            } else {
                stack = cetta_realloc(
                    (void *)stack, next_capacity * sizeof(*stack));
            }
            capacity = next_capacity;
        }
        if (node->kind == ATOM_VAR) {
            stack[length++] = node->name_key;
        } else {
            for (CettaExprIndex i = 0u; i < node->expr.len; i++)
                stack[length++] = node->expr.elems[i];
        }
    }
    if (stack != inline_stack)
        free((void *)stack);
    return complete;
}

/* An expression's summary folds its children's flags: the properties it
 * inherits by disjunction, the ones every child must have by conjunction, and
 * arena closure by conjunction over the children closed for its arena.  Its
 * head then adjusts the fold. */
static const uint32_t ATOM_SUMMARY_INHERITED =
    ATOM_FLAG_HAS_VARS |
    ATOM_FLAG_HAS_REGISTRY_REFS |
    ATOM_FLAG_HAS_PRIVATE_VARIANT_VAR |
    ATOM_FLAG_HAS_IDENTITY_GROUNDED |
    ATOM_FLAG_HAS_THREAD_LOCAL_RESOURCE |
    ATOM_FLAG_VAR_BLOOM_MASK;
static const uint32_t ATOM_SUMMARY_REQUIRED =
    ATOM_FLAG_HASH_STABLE |
    ATOM_FLAG_HASHCONS_ELIGIBLE;

/* The symbol `resolve-name` of the current symbol table, looked up once per
 * table: every expression's summary asks whether its head is it. */
static __thread struct {
    const SymbolTable *table;
    uint64_t instance_id;
    SymbolId id;
} g_resolve_name_symbol;

static __attribute__((noinline)) SymbolId atom_resolve_name_symbol_slow(void) {
    SymbolId id = symbol_cached_literal("resolve-name");
    g_resolve_name_symbol.table = g_symbols;
    g_resolve_name_symbol.instance_id =
        g_symbols ? symbol_table_instance_id(g_symbols) : 0u;
    g_resolve_name_symbol.id = id;
    return id;
}

static inline SymbolId atom_resolve_name_symbol(void) {
    if (__builtin_expect(g_symbols != NULL &&
                             g_resolve_name_symbol.table == g_symbols &&
                             g_resolve_name_symbol.instance_id ==
                                 symbol_table_instance_id(g_symbols),
                         1))
        return g_resolve_name_symbol.id;
    return atom_resolve_name_symbol_slow();
}

/* Whether `head` adjusts the summary of the expression it heads. */
static bool atom_summary_head_adjusts(Atom *head) {
    if (!head || head->kind != ATOM_SYMBOL)
        return false;
    SymbolId resolve_name = atom_resolve_name_symbol();
    SymbolId number = atom_symbol_current_id(head);
    return number == resolve_name || number == g_builtin_syms.native_handle;
}

/* The summary `flags` of an expression headed by `head`: a name to resolve
 * carries a registry reference, and a native handle is contextual, so never
 * interned. */
static uint32_t atom_summary_head_adjust(Atom *head, uint32_t flags) {
    if (!head || head->kind != ATOM_SYMBOL)
        return flags;
    SymbolId resolve_name = atom_resolve_name_symbol();
    SymbolId number = atom_symbol_current_id(head);
    if (number == resolve_name)
        flags |= ATOM_FLAG_HAS_REGISTRY_REFS;
    if (number == g_builtin_syms.native_handle)
        flags &= ~ATOM_FLAG_HASHCONS_ELIGIBLE;
    return flags;
}

/* The summary of an expression's children as a fold in progress: the
 * disjunction and conjunction of their flags and of their facts, whether
 * each is closed for the arena the expression is built in, or admitted by
 * its generations, and whether one is missing. */
typedef struct {
    uint32_t any_flags;
    uint32_t all_flags;
    uint32_t any_facts;
    uint32_t all_facts;
    uint32_t arena_id;
    uint32_t older_id;
    bool closed;
    bool owner_closed;
    bool generation_closed;
    bool missing;
} AtomChildrenSummary;

/* The summary fold, in three parts: begin, add each child, finish.  The
 * inherited and required flag sets are disjoint, and each part of the fold
 * is a plain disjunction or conjunction, so one pass over the children and
 * one combination after it compute what folding them one by one computes.
 * `generational` is a constant at each use: an arena without an older
 * generation folds exactly the one-arena summary and pays nothing for the
 * generation bit. */
static inline __attribute__((always_inline)) void atom_summary_begin_ids(
    AtomChildrenSummary *summary, uint32_t arena_id, uint32_t older_id,
    bool generational) {
    *summary = (AtomChildrenSummary){
        .all_flags = UINT32_MAX,
        .all_facts = UINT32_MAX,
        .arena_id = arena_id,
        .older_id = older_id,
        .closed = true,
        .owner_closed = true,
        /* The generation bit folds like the arena bit, over the arena and
         * its older generation. */
        .generation_closed = generational,
    };
}

static inline __attribute__((always_inline)) void atom_summary_add_ids(
    AtomChildrenSummary *summary, bool generational, const Atom *child) {
    if (!child) {
        summary->missing = true;
        return;
    }
    const uint32_t child_flags = child->flags;
    const uint32_t child_facts = child->structural_facts;
    summary->any_flags |= child_flags;
    summary->all_flags &= child_flags;
    summary->any_facts |= child_facts;
    summary->all_facts &= child_facts;
    if ((child_flags & ATOM_FLAG_ARENA_CLOSED) == 0u ||
        (child->arena_id != 0u && child->arena_id != summary->arena_id)) {
        summary->closed = false;
        if (!atom_graph_has_owner_closure(child) ||
            (child->arena_id != 0u && child->arena_id != summary->arena_id))
            summary->owner_closed = false;
        /* A child closed in this arena is admitted by the generation bit
         * too, so only a child that fails the arena bit is asked. */
        if (generational && summary->generation_closed &&
            !atom_generation_admits(summary->arena_id, summary->older_id,
                                    child))
            summary->generation_closed = false;
    }
}

/* The flags and facts of an expression headed by `head` (NULL for none)
 * whose children's summary is complete. */
static inline __attribute__((always_inline)) uint32_t atom_summary_finish(
    const AtomChildrenSummary *summary, bool generational, Atom *head,
    uint32_t *structural_facts_out) {
    const uint32_t inherited = ATOM_SUMMARY_INHERITED;
    const uint32_t required = ATOM_SUMMARY_REQUIRED;
    uint32_t flags = ATOM_FLAG_HASH_STABLE | ATOM_FLAG_HASHCONS_ELIGIBLE |
                     ATOM_FLAG_ARENA_CLOSED;
    flags |= summary->any_flags & inherited;
    flags &= summary->all_flags | ~required;
    if (!summary->closed)
        flags &= ~ATOM_FLAG_ARENA_CLOSED;
    uint32_t structural_facts =
        (summary->all_facts & ATOM_STRUCTURAL_FACTS_VALID)
        ? ATOM_STRUCTURAL_FACTS_VALID |
              (summary->all_facts & ATOM_STRUCTURAL_OF_EVERY_CHILD) |
              (summary->any_facts & ~(ATOM_STRUCTURAL_FACTS_VALID |
                                      ATOM_STRUCTURAL_GENERATION_CLOSED |
                                      ATOM_STRUCTURAL_OWNER_CLOSED |
                                      ATOM_STRUCTURAL_FRONT_SLACK |
                                      ATOM_STRUCTURAL_GROWING |
                                      ATOM_STRUCTURAL_STRING_STORAGE |
                                      ATOM_STRUCTURAL_PETTA_PARTIAL_EVIDENCE |
                                      ATOM_STRUCTURAL_OF_EVERY_CHILD |
                                      ATOM_STRUCTURAL_HE_EVALUATED_THROUGHOUT))
        : 0u;
    bool generation_closed = summary->generation_closed;
    if (summary->missing) {
        flags &= ~(ATOM_FLAG_HASH_STABLE | ATOM_FLAG_HASHCONS_ELIGIBLE |
                   ATOM_FLAG_ARENA_CLOSED);
        structural_facts = 0u;
        generation_closed = false;
    }
    flags = atom_summary_head_adjust(head, flags);
    if (generational && generation_closed &&
        (flags & ATOM_FLAG_ARENA_CLOSED) == 0u &&
        (structural_facts & ATOM_STRUCTURAL_FACTS_VALID) != 0u)
        structural_facts |= ATOM_STRUCTURAL_GENERATION_CLOSED;
    if (!summary->missing && !summary->closed && summary->owner_closed &&
        (structural_facts & ATOM_STRUCTURAL_FACTS_VALID) != 0u)
        structural_facts |= ATOM_STRUCTURAL_OWNER_CLOSED;
    if (structural_facts_out)
        *structural_facts_out = structural_facts;
    return flags;
}

/* The fold of an expression's summary from its children. */
static inline __attribute__((always_inline)) uint32_t atom_flags_fold(
    uint32_t arena_id, uint32_t older_id, bool generational, Atom **elems,
    CettaExprLen len, uint32_t *structural_facts_out) {
    AtomChildrenSummary summary;
    atom_summary_begin_ids(&summary, arena_id, older_id, generational);
    for (CettaExprIndex i = 0; i < len; i++)
        atom_summary_add_ids(&summary, generational, elems ? elems[i] : NULL);
    return atom_summary_finish(&summary, generational,
                               len > 0 && elems ? elems[0] : NULL,
                               structural_facts_out);
}

static inline __attribute__((always_inline)) uint32_t
atom_flags_from_children(uint32_t arena_id, uint32_t older_id, Atom **elems,
                         CettaExprLen len, uint32_t *structural_facts_out) {
    return older_id != 0u
        ? atom_flags_fold(arena_id, older_id, true, elems, len,
                          structural_facts_out)
        : atom_flags_fold(arena_id, 0u, false, elems, len,
                          structural_facts_out);
}

static VarId atom_single_variable_id_from_children(
        Atom **elems, CettaExprLen len) {
    VarId single = VAR_ID_NONE;
    for (CettaExprIndex i = 0u; i < len; i++) {
        const Atom *child = elems ? elems[i] : NULL;
        if (!child || (child->flags & ATOM_FLAG_HAS_VARS) == 0u)
            continue;
        VarId child_single = atom_single_variable_id(child);
        if (var_id_is_none(child_single))
            return VAR_ID_NONE;
        if (var_id_is_none(single))
            single = child_single;
        else if (!var_id_eq(single, child_single))
            return VAR_ID_NONE;
    }
    return single;
}

/* The single variable of an expression whose children's summary is `flags`:
 * none when no child has variables, which the summary already says. */
static inline VarId atom_single_variable_id_of(
        uint32_t flags, Atom **elems, CettaExprLen len) {
    return (flags & ATOM_FLAG_HAS_VARS) != 0u
        ? atom_single_variable_id_from_children(elems, len) : VAR_ID_NONE;
}

/* The never-reset storage of an arena's canonical scalars, or NULL. */
static Arena *arena_scalar_owner(Arena *a) {
    if (!a || !a->scalar_cache || a->hashcons)
        return NULL;
    ArenaSymbolCache *cache = arena_symbol_cache_ensure(a);
    if (!cache)
        return NULL;
    if (!cache->owner_ready) {
        arena_init(&cache->owner);
        cache->owner.resource_scope = a->resource_scope;
        arena_set_hashcons(&cache->owner, NULL);
        arena_set_runtime_kind(&cache->owner, a->runtime_kind);
        cache->owner_ready = true;
    }
    return &cache->owner;
}

void atom_init_symbol(Atom *target, SymbolId sym_id) {
    SymbolSpelling name = symbol_spelling(g_symbols, sym_id);
    *target = (Atom){
        .kind = ATOM_SYMBOL,
        .flags = atom_flags_for_symbol(sym_id, name),
        .var_id = VAR_ID_NONE,
        .symbol_number = sym_id,
        .structural_facts = atom_structural_facts_for_symbol(sym_id, name),
    };
}

void atom_init_expr_view(Atom *target, Atom **elems, CettaExprLen len) {
    uint32_t structural_facts = 0u;
    uint32_t flags = atom_flags_from_children(0u, 0u, elems, len, &structural_facts);
    *target = (Atom){
        .kind = ATOM_EXPR,
        .flags = flags,
        .var_id = atom_single_variable_id_of(flags, elems, len),
        .structural_facts = structural_facts,
        .expr = {.elems = elems, .len = len},
    };
}

Atom *atom_symbol_id(Arena *a, SymbolId sym_id) {
    /* A symbol's admission depends on its id alone, so the canonical atom a
     * hash-cons table already published for the id is the one interning
     * would return. */
    if (a && a->hashcons) {
        Atom *published = hashcons_published_symbol(a->hashcons, sym_id);
        if (published)
            return published;
    }
    if (arena_symbol_cache_is_active(a)) {
        Atom *cached = arena_symbol_cache_get(a, sym_id);
        if (cached)
            return cached;
    }
    Atom temp;
    atom_init_symbol(&temp, sym_id);
    temp.arena_id = a->identity;
    Atom *shared = atom_maybe_hashcons(a, &temp);
    if (shared) return shared;
    /* A canonical symbol goes to the scalar owner only into an empty slot,
     * so a colliding symbol cannot grow the never-reset storage. */
    Arena *owner = NULL;
    if (a->scalar_cache && a->symbol_cache) {
        if (arena_symbol_cache_free_slot(a, a->symbol_cache, sym_id) != UINT32_MAX)
            owner = arena_scalar_owner(a);
    } else if (a->scalar_cache && !a->symbol_cache) {
        owner = arena_scalar_owner(a);
    }
    Arena *home = owner ? owner : a;
    temp.arena_id = home->identity;
    Atom *at = arena_alloc(home, sizeof(Atom));
    if (!at) return NULL;
    *at = temp;
    if (arena_symbol_cache_is_active(a) && (owner || !a->scalar_cache))
        arena_symbol_cache_store(a, sym_id, at);
    return at;
}

/* One atom per symbol of the current table, owned by the table rather than
 * an arena (arena identity 0, as the shared list tags), with its hash fixed
 * when made, so every thread reads it and none writes it.  For symbols that
 * code compiled into a program hands to the terms it builds: those terms may
 * outlive the program. */
Atom *atom_symbol_canonical(SymbolId sym_id) {
    if (!g_symbols || sym_id == SYMBOL_ID_NONE || !symbol_pin(g_symbols, sym_id))
        return NULL;
    Atom *atom = symbol_canonical_atom(g_symbols, sym_id);
    if (atom)
        return atom;
    Atom *made = cetta_malloc(sizeof(*made));
    if (!made) return NULL;
    atom_init_symbol(made, sym_id);
    if (atom_is_hash_stable(made))
        made->hash_cache = atom_hash_compute(made);
    atom = symbol_publish_canonical_atom(g_symbols, sym_id, made);
    if (atom != made)
        free(made);
    return atom;
}

static _Atomic(Atom *) g_atom_unit_canonical;

/* The empty expression's one atom for the process, owned by no arena, as
 * atom_symbol_canonical's are owned by the symbol table. */
Atom *atom_unit_canonical(void) {
    Atom *atom = atomic_load_explicit(&g_atom_unit_canonical,
                                      memory_order_acquire);
    if (atom)
        return atom;
    uint32_t structural_facts = 0u;
    uint32_t flags = atom_flags_from_children(0u, 0u, NULL, 0u,
                                              &structural_facts);
    Atom *made = cetta_malloc(sizeof(*made));
    if (!made) return NULL;
    *made = (Atom){
        .kind = ATOM_EXPR,
        .flags = flags,
        .var_id = VAR_ID_NONE,
        .symbol_number = SYMBOL_ID_NONE,
        .arena_id = 0u,
        .name_key = NULL,
        .structural_facts = structural_facts,
        .expr = {.elems = NULL, .len = 0u},
    };
    if (atom_is_hash_stable(made))
        made->hash_cache = atom_hash_compute(made);
    if (atomic_compare_exchange_strong_explicit(
            &g_atom_unit_canonical, &atom, made,
            memory_order_acq_rel, memory_order_acquire))
        return made;
    free(made);
    return atom;
}

bool atom_process_canonical(const Atom *atom) {
    if (!atom || atom->arena_id != 0u)
        return false;
    if (atom->kind == ATOM_SYMBOL)
        return g_symbols &&
            symbol_canonical_atom(g_symbols, atom_symbol_current_id(atom)) == atom;
    return atom == atomic_load_explicit(&g_atom_unit_canonical,
                                        memory_order_acquire);
}

Atom *atom_symbol(Arena *a, const char *name) {
    return atom_symbol_id(a, symbol_intern_cstr(g_symbols, name));
}

Atom *atom_symbol_data(Arena *a, const char *name) {
    return atom_symbol_data_n(a, name, name ? (uint32_t)strlen(name) : 0u);
}

#if CETTA_MANAGED_SYMBOLS
static Atom *atom_symbol_spelled_new(
        Arena *a, const char *bytes, uint32_t len, uint64_t hash) {
    size_t size = sizeof(Atom) + sizeof(CettaSymbolSpelling) + (size_t)len + 1u;
    Atom *atom = arena_alloc(a, size);
    if (!atom) return NULL;
    *atom = (Atom){.kind = ATOM_SYMBOL, .arena_id = a->identity,
                  .flags = ATOM_FLAG_HASH_STABLE | ATOM_FLAG_ARENA_CLOSED,
                  .structural_facts = ATOM_STRUCTURAL_FACTS_VALID |
                                      ATOM_STRUCTURAL_HAS_SPELLED_SYMBOL |
                                      ATOM_STRUCTURAL_OWNER_CLOSED |
                                      atom_structural_facts_for_spelling(
                                          (SymbolSpelling){bytes, len})};
    CettaSymbolSpelling *text = (CettaSymbolSpelling *)(atom + 1);
    text->hash = hash;
    text->len = len;
    memcpy(text->bytes, bytes, len);
    text->bytes[len] = '\0';
    atom->spelling = text;
    a->managed_symbol_count++;
    a->managed_symbol_bytes += (uint64_t)len + 1u;
    atomic_fetch_add_explicit(&managed_symbol_count, 1u, memory_order_relaxed);
    atomic_fetch_add_explicit(&managed_symbol_bytes, (uint64_t)len + 1u, memory_order_relaxed);
    atomic_fetch_add_explicit(&managed_symbol_allocated_bytes, (uint64_t)len + 1u, memory_order_relaxed);
    if (bytes[0] == '&') atom->flags |= ATOM_FLAG_HAS_REGISTRY_REFS;
    return atom;
}
static Atom *atom_symbol_data_span_hashed(
        Arena *a, const char *bytes, uint32_t len, uint64_t hash) {
    SymbolId known = symbol_lookup_span_hashed(
        g_symbols, (const uint8_t *)bytes, len, hash);
    return known != SYMBOL_ID_NONE ? atom_symbol_id(a, known)
        : atom_symbol_spelled_new(a, bytes, len, hash);
}
#endif

/* Copying a symbol owns its bytes in the receiving arena. It neither
 * registers a callable name nor inserts an index entry. */
Atom *atom_symbol_data_n(Arena *a, const char *bytes, uint32_t len) {
#if CETTA_MANAGED_SYMBOLS
    if (!bytes || !len)
        return atom_symbol_id(a, SYMBOL_ID_NONE);
    return atom_symbol_data_span_hashed(
        a, bytes, len, symbol_hash_span((const uint8_t *)bytes, len));
#else
    return atom_symbol_id(a, symbol_intern_data_bytes(
        g_symbols, (const uint8_t *)bytes, len));
#endif
}

static const Atom *atom_symbol_unforward(const Atom *atom) {
    while (atom && atom->arena_id == ATOM_ARENA_ID_FORWARDED)
        atom = atom->name_key;
    return atom;
}

Atom *atom_symbol_copy(Arena *owner, const Atom *source) {
    source = atom_symbol_unforward(source);
    if (!source || source->kind != ATOM_SYMBOL) return NULL;
#if CETTA_MANAGED_SYMBOLS
    if (atom_symbol_is_spelled(source))
        return atom_symbol_data_span_hashed(
            owner, source->spelling->bytes, source->spelling->len,
            source->spelling->hash);
#endif
#if CETTA_SYMBOL_READ_COVERAGE
    symbol_read_coverage_mark_copy(g_symbols, source->symbol_number);
#endif
    return atom_symbol_id(owner, source->symbol_number);
}

bool atom_symbol_is_spelled(const Atom *atom) {
#if CETTA_MANAGED_SYMBOLS
    atom = atom_symbol_unforward(atom);
    return atom && atom->kind == ATOM_SYMBOL &&
           atom->symbol_number == SYMBOL_ID_NONE && atom->spelling != NULL;
#else
    (void)atom;
    return false;
#endif
}

const char *atom_symbol_bytes(const Atom *atom) {
    atom = atom_symbol_unforward(atom);
    return atom_symbol_is_spelled(atom) ? atom->spelling->bytes
        : symbol_bytes(g_symbols, atom ? atom->symbol_number : SYMBOL_ID_NONE);
}

uint32_t atom_symbol_length(const Atom *atom) {
    atom = atom_symbol_unforward(atom);
    return atom_symbol_is_spelled(atom) ? atom->spelling->len
        : symbol_len(g_symbols, atom ? atom->symbol_number : SYMBOL_ID_NONE);
}

uint64_t atom_symbol_spelling_hash(const Atom *atom) {
    atom = atom_symbol_unforward(atom);
    return atom_symbol_is_spelled(atom) ? atom->spelling->hash
        : symbol_hash_value(g_symbols, atom ? atom->symbol_number : SYMBOL_ID_NONE);
}

SymbolId atom_symbol_lookup_spelling_id(const Atom *atom) {
    atom = atom_symbol_unforward(atom);
    if (!atom_symbol_is_spelled(atom))
        return atom ? atom->symbol_number : SYMBOL_ID_NONE;
    return symbol_lookup_span_hashed(g_symbols,
        (const uint8_t *)atom->spelling->bytes, atom->spelling->len,
        atom->spelling->hash);
}

SymbolId atom_symbol_register_id(const Atom *atom) {
    atom = atom_symbol_unforward(atom);
    if (!atom_symbol_is_spelled(atom))
        return atom ? atom->symbol_number : SYMBOL_ID_NONE;
    return symbol_intern_span_hashed(g_symbols,
        (const uint8_t *)atom->spelling->bytes, atom->spelling->len,
        atom->spelling->hash);
}

bool atom_symbols_equal(const Atom *left, const Atom *right) {
    left = atom_symbol_unforward(left);
    right = atom_symbol_unforward(right);
    if (!left || !right) return left == right;
    if (!atom_symbol_is_spelled(left) && !atom_symbol_is_spelled(right))
        return left->symbol_number == right->symbol_number;
    uint32_t len = atom_symbol_length(left);
    return len == atom_symbol_length(right) &&
        atom_symbol_spelling_hash(left) == atom_symbol_spelling_hash(right) &&
        memcmp(atom_symbol_bytes(left), atom_symbol_bytes(right), len) == 0;
}

bool atom_symbol_equals_cstr(const Atom *atom, const char *text) {
    if (!atom || !text) return false;
    if (!atom_symbol_is_spelled(atom))
        return symbol_eq_cstr(g_symbols, atom_symbol_current_id(atom), text);
    size_t len = strlen(text);
    return len == atom_symbol_length(atom) &&
           memcmp(atom_symbol_bytes(atom), text, len) == 0;
}

static size_t syntax_pointer_slot(const Atom *atom, size_t capacity) {
    uintptr_t bits = (uintptr_t)atom >> 4u;
    bits ^= bits >> 17u;
    bits *= (uintptr_t)UINT64_C(0x9e3779b97f4a7c15);
    return (size_t)(bits ^ (bits >> 29u)) & (capacity - 1u);
}

static bool atom_visit_syntax_symbols_impl(const Atom *root,
        AtomSymbolVisitor visit, void *context, bool register_names) {
    if (!root)
        return true;
    if (!visit)
        return false;
    size_t length = 1u, stack_cap = 64u, seen_cap = 64u, seen_len = 0u;
    const Atom **stack = cetta_malloc(stack_cap * sizeof(*stack));
    const Atom **seen = cetta_malloc(seen_cap * sizeof(*seen));
    memset(seen, 0, seen_cap * sizeof(*seen));
    stack[0] = root;
    bool ok = true;
    while (ok && length) {
        const Atom *node = stack[--length];
        if (!node)
            continue;
        if (seen_len >= seen_cap / 2u) {
            if (seen_cap > SIZE_MAX / 2u / sizeof(*seen))
                cetta_oom(SIZE_MAX);
            size_t cap = seen_cap * 2u;
            const Atom **grown = cetta_malloc(cap * sizeof(*grown));
            memset(grown, 0, cap * sizeof(*grown));
            for (size_t i = 0u; i < seen_cap; i++) {
                if (!seen[i])
                    continue;
                size_t at = syntax_pointer_slot(seen[i], cap);
                while (grown[at])
                    at = (at + 1u) & (cap - 1u);
                grown[at] = seen[i];
            }
            free(seen);
            seen = grown;
            seen_cap = cap;
        }
        size_t at = syntax_pointer_slot(node, seen_cap);
        while (seen[at] && seen[at] != node)
            at = (at + 1u) & (seen_cap - 1u);
        if (seen[at])
            continue;
        seen[at] = node;
        seen_len++;
        if (node->kind == ATOM_SYMBOL || node->kind == ATOM_VAR) {
            SymbolId id = register_names && node->kind == ATOM_SYMBOL
                ? atom_symbol_register_id(node) : atom_symbol_current_id(node);
            if (id != SYMBOL_ID_NONE)
                ok = visit(id, context);
        }
        size_t children = node->kind == ATOM_EXPR ? node->expr.len
            : node->kind == ATOM_VAR && node->name_key ? 1u : 0u;
        if (children > SIZE_MAX - length)
            cetta_oom(SIZE_MAX);
        while (stack_cap < length + children) {
            if (stack_cap > SIZE_MAX / 2u / sizeof(*stack))
                cetta_oom(SIZE_MAX);
            stack_cap *= 2u;
            stack = cetta_realloc(stack, stack_cap * sizeof(*stack));
        }
        if (node->kind == ATOM_EXPR) {
            for (CettaExprIndex i = 0u; i < node->expr.len; i++)
                stack[length++] = node->expr.elems[i];
        } else if (children) {
            stack[length++] = node->name_key;
        }
    }
    free(seen);
    free(stack);
    return ok;
}

bool atom_visit_syntax_symbols(const Atom *root, AtomSymbolVisitor visit,
                               void *context) {
    return atom_visit_syntax_symbols_impl(root, visit, context, false);
}

static bool atom_pin_syntax_symbol(SymbolId id, void *context) {
    SymbolTable *table = context;
    if (symbol_flags(table, id) & CETTA_SYMBOL_FLAG_RUNTIME_DATA)
        (void)symbol_pin(table, id);
    return true;
}

void atom_pin_syntax_symbols(const Atom *root) {
    (void)atom_visit_syntax_symbols_impl(
        root, atom_pin_syntax_symbol, g_symbols, true);
}

SymbolId atom_symbol_literal_id(const char *name) {
    return symbol_cached_literal(name);
}

Atom *atom_symbol_literal(Arena *a, const char *name) {
    return atom_symbol_id(a, symbol_cached_literal(name));
}

Atom *atom_var_with_spelling(Arena *a, SymbolId spelling, VarId id) {
    Atom temp = {0};
    temp.kind = ATOM_VAR;
    temp.var_id = var_id_is_none(id) ? fresh_var_id() : id;
    temp.flags = ATOM_FLAG_HAS_VARS | atom_hash_flags_for_eligible_leaf() |
                 atom_var_bloom_for_id(temp.var_id) |
                 (atom_var_id_is_private_variant(temp.var_id)
                      ? ATOM_FLAG_HAS_PRIVATE_VARIANT_VAR
                      : 0u);
    temp.symbol_number = spelling;
    temp.arena_id = a->identity;
    temp.name_key = NULL;
    temp.hash_cache = 0;
    temp.structural_facts = ATOM_STRUCTURAL_FACTS_VALID;
    Atom *shared = atom_maybe_hashcons(a, &temp);
    if (shared) return shared;
    (void)arena_retain_frame_identity(a, var_epoch_suffix(temp.var_id));
    Atom *at = arena_alloc(a, sizeof(Atom));
    if (!at) return NULL;
    *at = temp;
    return at;
}

static Atom *atom_var_with_spelling_and_name_key(
    Arena *a, SymbolId spelling, Atom *name_key, VarId id) {
    if (!a || !name_key) return NULL;
    Atom temp = {0};
    temp.kind = ATOM_VAR;
    temp.var_id = var_id_is_none(id) ? fresh_var_id() : id;
    temp.flags = ATOM_FLAG_HAS_VARS | atom_hash_flags_for_eligible_leaf() |
                 atom_var_bloom_for_id(temp.var_id) |
                 (atom_var_id_is_private_variant(temp.var_id)
                      ? ATOM_FLAG_HAS_PRIVATE_VARIANT_VAR
                      : 0u);
    if (!atom_graph_is_closed_for_arena(a, name_key))
        temp.flags &= ~ATOM_FLAG_ARENA_CLOSED;
    temp.symbol_number = spelling;
    temp.arena_id = a->identity;
    temp.name_key = name_key;
    temp.hash_cache = 0;
    temp.structural_facts = ATOM_STRUCTURAL_FACTS_VALID;
    Atom *shared = atom_maybe_hashcons(a, &temp);
    if (shared) return shared;
    (void)arena_retain_frame_identity(a, var_epoch_suffix(temp.var_id));
    Atom *at = arena_alloc(a, sizeof(Atom));
    if (!at) return NULL;
    *at = temp;
    return at;
}

Atom *atom_var_with_name_key(Arena *a, Atom *name_key, VarId id) {
    return atom_var_with_spelling_and_name_key(
        a, SYMBOL_ID_NONE, name_key, id);
}

Atom *atom_var_with_presentation(Arena *a, SymbolId spelling,
                                 Atom *name_key, VarId id) {
    if (!name_key)
        return atom_var_with_spelling(a, spelling, id);
    if (CETTA_STRUCTURAL_NAME_TRANSPORT_MUTATION == 1)
        return atom_var_with_spelling(a, SYMBOL_ID_NONE, id);
    Atom *key = atom_deep_copy(a, name_key);
    return key
        ? atom_var_with_spelling_and_name_key(a, spelling, key, id)
        : NULL;
}

Atom *atom_fresh_private_var(Arena *a, CettaFrameIdentityScope *scope,
                             Atom *source) {
    if (!a || !scope || !source || source->kind != ATOM_VAR) return NULL;
    CettaFrameIdentity frame;
    VarId base;
    if (!cetta_frame_identity_scope_try(scope, &frame) ||
        !fresh_var_id_try(&base)) return NULL;
    return atom_var_like(a, source, var_epoch_id(base, frame));
}

Atom *atom_var_like(Arena *a, Atom *source, VarId id) {
    if (!source || source->kind != ATOM_VAR) return NULL;
    return atom_var_with_presentation(
        a, source->symbol_number, source->name_key, id);
}

Atom *atom_var_with_id(Arena *a, const char *name, VarId id) {
    return atom_var_with_spelling(a, symbol_intern_cstr(g_symbols, name), id);
}

Atom *atom_var_with_literal(Arena *a, const char *name, VarId id) {
    return atom_var_with_spelling(a, symbol_cached_literal(name), id);
}

Atom *atom_var(Arena *a, const char *name) {
    SymbolId spelling = symbol_intern_cstr(g_symbols, name);
    VarId id = g_var_intern ? var_intern(g_var_intern, spelling) : fresh_var_id();
    Atom *at = atom_var_with_spelling(a, spelling, id);
    return at;
}

static __attribute__((noinline, cold)) Atom *atom_int_hashcons_slow(
    Arena *a, int64_t val) {
    Atom temp = {
        .kind = ATOM_GROUNDED,
        .flags = atom_flags_for_grounded_kind(GV_INT),
        .var_id = VAR_ID_NONE,
        .arena_id = a->identity,
        .structural_facts = atom_structural_facts_for_grounded_kind(GV_INT),
        .ground = {.gkind = GV_INT, .ival = val},
    };
    Atom *shared = atom_maybe_hashcons(a, &temp);
    if (shared)
        return shared;
    Atom *at = arena_alloc(a, sizeof(Atom));
    if (!at) return NULL;
    *at = temp;
    return at;
}

Atom *atom_int(Arena *a, int64_t val) {
    if (!atom_grounded_default_arena_owned(GV_INT) && a && a->hashcons) {
        Atom *published = hashcons_published_int(a->hashcons, val);
        if (published)
            return published;
        return atom_int_hashcons_slow(a, val);
    }
    bool cached = a && a->scalar_cache && !a->hashcons &&
        val >= ARENA_INT_CACHE_MIN &&
        val < ARENA_INT_CACHE_MIN + ARENA_INT_CACHE_CAPACITY;
    size_t int_slot = cached ? (size_t)(val - ARENA_INT_CACHE_MIN) : 0u;
    if (cached && a->symbol_cache && a->symbol_cache->ints[int_slot])
        return a->symbol_cache->ints[int_slot];
    Arena *owner = cached ? arena_scalar_owner(a) : NULL;
    Arena *home = owner ? owner : a;
    Atom *at = arena_alloc(home, sizeof(Atom));
    if (!at) return NULL;
    *at = (Atom){
        .kind = ATOM_GROUNDED,
        .flags = atom_flags_for_grounded_kind(GV_INT),
        .var_id = VAR_ID_NONE,
        .arena_id = home->identity,
        .structural_facts = atom_structural_facts_for_grounded_kind(GV_INT),
        .ground = {.gkind = GV_INT, .ival = val},
    };
    if (owner)
        a->symbol_cache->ints[int_slot] = at;
    return at;
}

static Atom *atom_native_handle_identifier_with_lifetime(Arena *a, int64_t id,
        void *owner, void *lifetime, void (*retain)(void *),
        void (*release)(void *), CettaStorageVisitor storage,
        size_t (*footprint)(void *)) {
    if (!a || !owner || !lifetime || !retain || !release)
        return NULL;
    static _Thread_local int arena_holds = -1;
    if (arena_holds < 0) {
        const char *reference = getenv("CETTA_NATIVE_HANDLE_HOLDS_REFERENCE");
        arena_holds = !(reference && reference[0] != '\0' && reference[0] != '0');
    }
    bool held = arena_holds &&
        arena_retained_owner_set_find(a->retained_owners, lifetime, release);
    if (arena_holds) {
        if (!arena_retain_owner_with_storage(a, lifetime, retain, release, storage))
            return NULL;
    } else {
        retain(lifetime);
        if (!arena_register_finalizer(a, release, lifetime)) { release(lifetime); return NULL; }
        a->finalizers->storage = storage;
    }
    if (!held) {
        a->finalizers->external_owner = true;
        size_t bytes = footprint ? footprint(owner) : 0u;
        a->finalizers->accounted_payload_bytes = bytes;
        arena_account_external_bytes(a, bytes);
    }
    NativeHandleIdentifier *value = arena_alloc(a, sizeof(*value));
    if (!value) return NULL;
    *value = (NativeHandleIdentifier){
        .atom = {
            .kind = ATOM_GROUNDED,
            /* Context-local ownership cannot enter a global hash-cons table
             * or a pointer-free term encoding as an ordinary integer. */
            .flags = ATOM_FLAG_HAS_REGISTRY_REFS |
                     ATOM_FLAG_HAS_IDENTITY_GROUNDED |
                     ATOM_FLAG_HAS_THREAD_LOCAL_RESOURCE,
            .arena_id = a->identity,
            .structural_facts = ATOM_STRUCTURAL_FACTS_VALID |
                                ATOM_STRUCTURAL_HAS_NATIVE_HANDLE_ID |
                                ATOM_STRUCTURAL_OWNER_CLOSED | ATOM_STRUCTURAL_EXACT,
            .ground = {.gkind = GV_INT, .ival = id},
        },
        .owner = owner,
        .lifetime = lifetime,
        .retain = retain,
        .release = release,
        .storage = storage,
        .footprint = footprint,
    };
    return &value->atom;
}

Atom *atom_native_handle_identifier_with_storage(Arena *a, int64_t id, void *owner,
        void (*retain)(void *), void (*release)(void *), CettaStorageVisitor storage) {
    return atom_native_handle_identifier_with_lifetime(a, id, owner, owner,
        retain, release, storage, NULL);
}

Atom *atom_native_handle_identifier_tracked_with_storage(Arena *a, int64_t id,
        void *owner, void (*retain)(void *), void (*release)(void *),
        CettaStorageVisitor storage, size_t (*footprint)(void *)) {
    return atom_native_handle_identifier_with_lifetime(a, id, owner, owner,
        retain, release, storage, footprint);
}

Atom *atom_native_handle_identifier_tracked(Arena *a, int64_t id, void *owner,
        void (*retain)(void *), void (*release)(void *), size_t (*footprint)(void *)) {
    return atom_native_handle_identifier_tracked_with_storage(a, id, owner,
        retain, release, NULL, footprint);
}

Atom *atom_native_handle_identifier_with_carrier(Arena *a, const Atom *source,
        void *lifetime, void (*retain)(void *), void (*release)(void *),
        CettaStorageVisitor storage) {
    if (!source || source->kind != ATOM_GROUNDED ||
        source->ground.gkind != GV_INT ||
        !(source->structural_facts & ATOM_STRUCTURAL_HAS_NATIVE_HANDLE_ID))
        return NULL;
    const NativeHandleIdentifier *value = (const NativeHandleIdentifier *)source;
    return atom_native_handle_identifier_with_lifetime(a, source->ground.ival,
        value->owner, lifetime, retain, release, storage, value->footprint);
}

Atom *atom_native_handle_identifier(Arena *a, int64_t id, void *owner,
        void (*retain)(void *), void (*release)(void *)) {
    return atom_native_handle_identifier_with_storage(a, id, owner, retain, release, NULL);
}

bool atom_native_handle_identifier_has_owner(const Atom *identifier, const void *owner) {
    return identifier && owner && identifier->kind == ATOM_GROUNDED &&
        identifier->ground.gkind == GV_INT &&
        (identifier->structural_facts & ATOM_STRUCTURAL_HAS_NATIVE_HANDLE_ID) &&
        ((const NativeHandleIdentifier *)identifier)->owner == owner;
}

void *atom_native_handle_identifier_owner(const Atom *atom,
                                           void (*retain)(void *),
                                           void (*release)(void *)) {
    if (!atom || atom->kind != ATOM_GROUNDED || atom->ground.gkind != GV_INT ||
        !(atom->structural_facts & ATOM_STRUCTURAL_HAS_NATIVE_HANDLE_ID))
        return NULL;
    const NativeHandleIdentifier *value = (const NativeHandleIdentifier *)atom;
    return value->retain == retain && value->release == release ? value->owner : NULL;
}

bool atom_native_handle_identifier_matches(const Atom *atom, const void *owner,
                                           void (*retain)(void *),
                                           void (*release)(void *)) {
    return owner && atom_native_handle_identifier_owner(atom, retain, release) == owner;
}

Atom *atom_int_copy(Arena *a, const Atom *source) {
    if (!a || !source || source->kind != ATOM_GROUNDED ||
        source->ground.gkind != GV_INT)
        return NULL;
#ifndef CETTA_NATIVE_HANDLE_COPY_DROP_OWNER_MUTATION
    if (source->structural_facts & ATOM_STRUCTURAL_HAS_NATIVE_HANDLE_ID) {
        /* Within one arena the source precedes this copy: a reset that
         * invalidates the source also invalidates the later use. Reuse its
         * holder; only an escape to another arena acquires a new holder. */
        if (source->arena_id == a->identity)
            return (Atom *)source;
        const NativeHandleIdentifier *value =
            (const NativeHandleIdentifier *)source;
        return atom_native_handle_identifier_with_lifetime(a, source->ground.ival,
            value->owner, value->lifetime, value->retain, value->release, value->storage, value->footprint);
    }
#endif
    return atom_int(a, source->ground.ival);
}

/* A grounded leaf of this kind in this arena with every field written: the
 * fields it does not name are zero, and name_key in particular is NULL, as on
 * every atom but a variable.  A collection reads that field as its mark and
 * as its forwarding copy. */
static inline Atom atom_grounded_leaf(const Arena *a, GroundedKind gkind) {
    return (Atom){
        .kind = ATOM_GROUNDED,
        .flags = atom_flags_for_grounded_kind(gkind),
        .var_id = VAR_ID_NONE,
        .symbol_number = SYMBOL_ID_NONE,
        .arena_id = a->identity,
        .structural_facts = atom_structural_facts_for_grounded_kind(gkind),
        .ground = {.gkind = gkind},
    };
}

/* Only for a canonical GV_BIGINT. The arena owns its copy independently
 * of the input record, including after collection and epoch turnover. */
Atom *atom_bigint_from_record(Arena *a, const char *digits) {
    if (!a || !digits)
        return NULL;
#if defined(CETTA_TEST_HOOKS) && !defined(NDEBUG)
    const char *magnitude = digits + (*digits == '-');
    assert(*magnitude && (*magnitude != '0' || !strcmp(digits, "0")));
    assert(magnitude[strspn(magnitude, "0123456789")] == '\0');
#endif
    Atom *at = arena_alloc(a, sizeof(*at));
    if (!at)
        return NULL;
    *at = atom_grounded_leaf(a, GV_BIGINT);
    at->ground.bigint = cetta_bigint_new_arena(a, digits);
    return at->ground.bigint ? at : NULL;
}

Atom *atom_bigint(Arena *a, const char *val) {
    char *canonical = cetta_bigint_canonicalize_owned(val);
    if (!canonical)
        return NULL;
    int64_t small = 0;
    if (cetta_bigint_text_fits_i64(canonical, &small)) {
        free(canonical);
        return atom_int(a, small);
    }

    Atom temp = {0};
    temp.kind = ATOM_GROUNDED;
    temp.flags = atom_flags_for_grounded_kind(GV_BIGINT);
    temp.var_id = VAR_ID_NONE;
    temp.hash_cache = 0;
    temp.structural_facts =
        atom_structural_facts_for_grounded_kind(GV_BIGINT);
    temp.ground.gkind = GV_BIGINT;
    CettaBigInt temp_big = {0};
    atomic_init(&temp_big.text, canonical);
    temp.ground.bigint = &temp_big;
    Atom *shared = atom_maybe_hashcons(a, &temp);
    if (shared) {
        free(canonical);
        return shared;
    }
    Atom *at = atom_bigint_from_record(a, canonical);
    free(canonical);
    return at;
}

const char *atom_bigint_cstr(const Atom *atom) {
    if (!atom || atom->kind != ATOM_GROUNDED ||
        atom->ground.gkind != GV_BIGINT || !atom->ground.bigint)
        return NULL;
    CettaBigInt *big = atom->ground.bigint;
    char *text = atomic_load_explicit(&big->text, memory_order_acquire);
#if CETTA_BUILD_WITH_GMP
    mpz_srcptr available = big->has_value ? big->value : NULL;
#if CETTA_PACK_NUMERALS
    if (!text && !available && atom_bigint_is_compact(atom))
        available = atom_bigint_mpz_view(atom);
#endif
    if (!text && available) {
        char *raw = mpz_get_str(NULL, 10, available);
        char *materialized = raw ? strdup(raw) : NULL;
        gmp_free_string(raw);
        if (!materialized)
            return NULL;
        char *expected = NULL;
        if (!atomic_compare_exchange_strong_explicit(
                &big->text, &expected, materialized,
                memory_order_acq_rel, memory_order_acquire)) {
            free(materialized);
            text = expected;
        } else {
            text = materialized;
        }
    }
#endif
    return text;
}

Atom *atom_bigint_copy(Arena *a, const Atom *atom) {
    if (!a || !atom || atom->kind != ATOM_GROUNDED ||
        atom->ground.gkind != GV_BIGINT || !atom->ground.bigint)
        return NULL;
#if CETTA_BUILD_WITH_GMP
    CettaBigInt *big = atom->ground.bigint;
    if (big->retained) {
        if (!bigint_attach(a, (RetainedBigInt *)big)) return NULL;
        Atom *at = arena_alloc(a, sizeof(*at));
        if (!at) return NULL;
        *at = atom_grounded_leaf(a, GV_BIGINT);
        at->ground.bigint = big;
        atom_hash_cache_adopt(at, atom_hash_cache_load(atom));
        return at;
    }
    if (big->has_value)
        return atom_bigint_from_mpz(a, big->value);
#endif
    const char *text = atom_bigint_cstr(atom);
    return text ? atom_bigint_from_record(a, text) : NULL;
}

#if CETTA_BUILD_WITH_GMP
bool atom_bigint_get_mpz(const Atom *atom, mpz_t out) {
    if (!atom || atom->kind != ATOM_GROUNDED ||
        atom->ground.gkind != GV_BIGINT || !atom->ground.bigint)
        return false;
#if CETTA_PACK_NUMERALS
    if (atom_bigint_is_compact(atom)) {
        compact_integer_read((RetainedBigInt *)atom->ground.bigint, out);
        return true;
    }
#endif
    mpz_srcptr value = atom_bigint_mpz_view(atom);
    if (value) {
        mpz_set(out, value);
        return true;
    }
    const char *text = atom_bigint_cstr(atom);
    return text && mpz_set_str(out, text, 10) == 0;
}

mpz_srcptr atom_bigint_mpz_view(const Atom *atom) {
    if (!atom || atom->kind != ATOM_GROUNDED ||
        atom->ground.gkind != GV_BIGINT || !atom->ground.bigint)
        return NULL;
    CettaBigInt *big = atom->ground.bigint;
    mpz_srcptr ready = bigint_ready(big);
    if (ready || !big->retained)
        return ready;
    /* Publish a complete number. A racing reader either wins or disposes
     * of its private copy before using the winner. */
    mpz_ptr value = NULL;
    mpz_ptr fresh = cetta_malloc(sizeof(mpz_t));
    if (!fresh)
        return NULL;
#if CETTA_PACK_NUMERALS
    if (atom_bigint_is_compact(atom)) {
        mpz_init(fresh);
        compact_integer_read((RetainedBigInt *)big, fresh);
    } else
#endif
    if (mpz_init_set_str(fresh, atom_bigint_cstr(atom), 10) != 0) {
        mpz_clear(fresh);
        free(fresh);
        return NULL;
    }
    if (atomic_compare_exchange_strong_explicit(
            &big->parsed, &value, fresh, memory_order_acq_rel, memory_order_acquire))
        return fresh;
    mpz_clear(fresh);
    free(fresh);
    return value;
}

#if CETTA_PACK_NUMERALS
/* Sharing never forms a chain. A prior variant proposes its original
 * immutable limb array. Sign, length and every higher limb must agree. */
static RetainedBigInt *same_high_words(const Atom *hint, mpz_srcptr n) {
    if (!hint || hint->kind != ATOM_GROUNDED || hint->ground.gkind != GV_BIGINT ||
        !hint->ground.bigint || !hint->ground.bigint->retained)
        return NULL;
    RetainedBigInt *held = (RetainedBigInt *)hint->ground.bigint;
    if (held->high) held = held->high;
    if (!held->big.has_value) return NULL;
    mpz_srcptr old = held->big.value;
    size_t count = mpz_size(n);
    if (count < 2u || count != mpz_size(old) || mpz_sgn(n) != mpz_sgn(old)) return NULL;
    return memcmp(mpz_limbs_read(n) + 1u, mpz_limbs_read(old) + 1u,
                  (count - 1u) * sizeof(mp_limb_t)) == 0 ? held : NULL;
}

Atom *atom_bigint_try_compact(Arena *a, mpz_srcptr n, const Atom *hint) {
    if (!a || !n || integer_payload_size(n) < CETTA_BIGINT_SHARED_BYTES) return NULL;
    size_t bytes = 0;
    RetainedBigInt *base = same_high_words(hint, n);
    SparseInteger *magnitude = base ? NULL : sparse_integer_new(n, &bytes);
    if (!magnitude && !base) return NULL;
    /* Reserve the largest extent a receiver could require, including
     * an escaped dense view, its spelling and any retained base. */
    if (base) bytes = base->bytes;
    size_t overhead = sizeof(RetainedBigInt) + sizeof(mpz_t) + 2u;
    size_t digits = mpz_sizeinbase(n, 10);
    if (bytes > SIZE_MAX - overhead || digits > SIZE_MAX - overhead - bytes ||
        mpz_size(n) > (SIZE_MAX - overhead - digits - bytes) / sizeof(mp_limb_t)) {
        free(magnitude);
        return NULL;
    }
    CettaBigInt *big = bigint_allocate(a, true);
    if (!big) { free(magnitude); return NULL; }
    RetainedBigInt *owner = (RetainedBigInt *)big;
    owner->sparse = magnitude;
    if (base) {
        bigint_retain(base);
        owner->high = base;
        owner->low = mpz_getlimbn(n, 0);
    }
    atomic_init(&big->text, NULL);
    atomic_init(&big->parsed, NULL);
    big->has_value = false;
    size_t held = bytes + mpz_size(n) * sizeof(mp_limb_t) +
                  digits + 2u + sizeof(mpz_t);
    if (!bigint_register(a, big, held)) return NULL;
    Atom *at = arena_alloc(a, sizeof *at);
    if (!at) return NULL;
    *at = atom_grounded_leaf(a, GV_BIGINT);
    at->ground.bigint = big;
    return at;
}
#endif

Atom *atom_bigint_from_mpz(Arena *a, const mpz_t value) {
    if (!a)
        return NULL;
    if (mpz_fits_slong_p(value)) {
        long small = mpz_get_si(value);
        int64_t narrowed = (int64_t)small;
        if ((long)narrowed == small)
            return atom_int(a, (int64_t)small);
    }
    Atom *at = arena_alloc(a, sizeof(Atom));
    if (!at) return NULL;
    *at = atom_grounded_leaf(a, GV_BIGINT);
    /* Arithmetic values are deliberately not hash-consed.  A growing numeric
     * loop produces unique leaves; interning them forces decimal hashing and
     * retains the entire history. */
    at->ground.bigint = bigint_numeric(a, value, NULL);
    return at->ground.bigint ? at : NULL;
}

/* Consume the limbs, leaving an initialized zero for callers that
 * reuse or clear the source. A small result moves no limbs into the
 * arena, so it must release them here. */
Atom *atom_bigint_take_mpz(Arena *a, mpz_t value) {
    Atom *at = NULL;
    if (!a) goto reset;
    if (mpz_fits_slong_p(value)) {
        long small = mpz_get_si(value);
        int64_t narrowed = (int64_t)small;
        if ((long)narrowed == small) {
            at = atom_int(a, narrowed);
            goto reset;
        }
    }
    at = arena_alloc(a, sizeof(Atom));
    if (!at) goto reset;
    *at = atom_grounded_leaf(a, GV_BIGINT);
    at->ground.bigint = bigint_numeric(a, NULL, value);
    if (at->ground.bigint) return at; /* mpz_swap emptied value */
    at = NULL;
reset:
    mpz_clear(value);
    mpz_init(value);
    return at;
}
#endif

Atom *atom_rational(Arena *a, const char *val) {
#if CETTA_BUILD_WITH_GMP
    if (!a || !val)
        return NULL;
    mpq_t q;
    mpq_init(q);
    bool ok = mpq_set_canonical_text(q, val);
    if (!ok) {
        mpq_clear(q);
        return NULL;
    }
    Atom *out = atom_rational_from_mpq(a, q);
    mpq_clear(q);
    return out;
#else
    /* The rational in lowest terms on decimal integers: an integer when its
     * denominator is 1, as with GMP, else the rational of that text. */
    if (!a || !val)
        return NULL;
    CettaDecRat q;
    cetta_decrat_init(&q);
    if (!cetta_decrat_set_text(&q, val)) {
        cetta_decrat_free(&q);
        return NULL;
    }
    bool integral = q.den.len == 1u && q.den.limb[0] == 1u;
    Atom *out = integral ? cetta_decint_atom(a, &q.num) : NULL;
    char *text = integral ? NULL : cetta_decrat_text(&q);
    cetta_decrat_free(&q);
    if (integral || !text)
        return out;
    Atom temp = {0};
    temp.kind = ATOM_GROUNDED;
    temp.flags = atom_flags_for_grounded_kind(GV_RATIONAL);
    temp.var_id = VAR_ID_NONE;
    temp.hash_cache = 0;
    temp.structural_facts =
        atom_structural_facts_for_grounded_kind(GV_RATIONAL);
    temp.ground.gkind = GV_RATIONAL;
    CettaRational temp_rat = {0};
    temp_rat.text = text;
    temp.ground.rational = &temp_rat;
    Atom *shared = atom_maybe_hashcons(a, &temp);
    if (shared) {
        free(text);
        return shared;
    }
    Atom *at = arena_alloc(a, sizeof(Atom));
    if (!at) {
        free(text);
        return NULL;
    }
    *at = temp;
    at->arena_id = a->identity;
    at->ground.rational = cetta_rational_new_arena(a, text);
    free(text);
    return at->ground.rational ? at : NULL;
#endif
}

const char *atom_rational_cstr(const Atom *atom) {
    if (!atom || atom->kind != ATOM_GROUNDED ||
        atom->ground.gkind != GV_RATIONAL || !atom->ground.rational)
        return NULL;
    return atom->ground.rational->text;
}

#if CETTA_BUILD_WITH_GMP
bool atom_rational_get_mpq(const Atom *atom, mpq_t out) {
    if (!atom || atom->kind != ATOM_GROUNDED ||
        atom->ground.gkind != GV_RATIONAL || !atom->ground.rational)
        return false;
    CettaRational *rat = atom->ground.rational;
    if (rat->has_value) {
        mpq_set(out, rat->value);
        return true;
    }
    return mpq_set_canonical_text(out, rat->text);
}

Atom *atom_rational_from_mpq(Arena *a, const mpq_t value) {
    mpq_t q;
    mpq_init(q);
    mpq_set(q, value);
    mpq_canonicalize(q);
    if (mpz_cmp_ui(mpq_denref(q), 1u) == 0) {
        Atom *out = atom_bigint_from_mpz(a, mpq_numref(q));
        mpq_clear(q);
        return out;
    }

    char *num = mpz_get_str(NULL, 10, mpq_numref(q));
    char *den = mpz_get_str(NULL, 10, mpq_denref(q));
    size_t nlen = strlen(num);
    size_t dlen = strlen(den);
    char *text = cetta_malloc(nlen + dlen + 2);
    if (!text) { gmp_free_string(num); gmp_free_string(den); mpq_clear(q); return NULL; }
    memcpy(text, num, nlen);
    text[nlen] = '/';
    memcpy(text + nlen + 1, den, dlen + 1);

    Atom temp = {0};
    temp.kind = ATOM_GROUNDED;
    temp.flags = atom_flags_for_grounded_kind(GV_RATIONAL);
    temp.var_id = VAR_ID_NONE;
    temp.hash_cache = 0;
    temp.structural_facts =
        atom_structural_facts_for_grounded_kind(GV_RATIONAL);
    temp.ground.gkind = GV_RATIONAL;
    CettaRational temp_rat = {0};
    temp_rat.text = text;
    mpq_init(temp_rat.value);
    mpq_set(temp_rat.value, q);
    temp_rat.has_value = true;
    temp.ground.rational = &temp_rat;

    Atom *shared = atom_maybe_hashcons(a, &temp);
    if (shared) {
        mpq_clear(temp_rat.value);
        free(text);
        gmp_free_string(num);
        gmp_free_string(den);
        mpq_clear(q);
        return shared;
    }

    Atom *at = arena_alloc(a, sizeof(Atom));
    if (!at) { mpq_clear(temp_rat.value); free(text); gmp_free_string(num); gmp_free_string(den); mpq_clear(q); return NULL; }
    *at = temp;
    at->arena_id = a->identity;
    at->ground.rational = cetta_rational_new_arena(a, text);
    if (at->ground.rational) mpq_set(at->ground.rational->value, q);

    mpq_clear(temp_rat.value);
    free(text);
    gmp_free_string(num);
    gmp_free_string(den);
    mpq_clear(q);
    return at->ground.rational ? at : NULL;
}
#endif

Atom *atom_space(Arena *a, void *space_ptr) {
    if (space_retain_in_arena && !space_retain_in_arena(space_ptr, a))
        return NULL;
    if (space_ptr && eval_resource_descriptor_hold &&
        !eval_resource_descriptor_hold(a, GV_SPACE, space_ptr))
        return NULL;
    if (space_atom_hold)
        space_atom_hold(a, space_ptr);
    Atom *at = arena_alloc(a, sizeof(Atom));
    if (!at) return NULL;
    *at = atom_grounded_leaf(a, GV_SPACE);
    at->ground.ptr = space_ptr;
    return at;
}

Atom *atom_state(Arena *a, StateCell *cell) {
    StateCellLease lease = cell && state_cell_lease_into
        ? state_cell_lease_into(a, cell) : STATE_CELL_UNMANAGED;
    if (lease == STATE_CELL_CAPACITY)
        return NULL;
    if (lease == STATE_CELL_UNMANAGED && cell && eval_resource_descriptor_hold &&
        !eval_resource_descriptor_hold(a, GV_STATE, cell))
        return NULL;
    Atom *at = arena_alloc(a, sizeof(Atom));
    if (!at) return NULL;
    *at = atom_grounded_leaf(a, GV_STATE);
    at->ground.ptr = cell;
    return at;
}

Atom *atom_capture(Arena *a, CaptureClosure *closure) {
    if (closure && eval_resource_descriptor_hold &&
        !eval_resource_descriptor_hold(a, GV_CAPTURE, closure))
        return NULL;
    if (closure && space_atom_hold)
        space_atom_hold(a, closure->space_ptr);
    Atom *at = arena_alloc(a, sizeof(Atom));
    if (!at) return NULL;
    *at = atom_grounded_leaf(a, GV_CAPTURE);
    at->ground.ptr = closure;
    return at;
}

/* The arena holds the record once for this atom: a hold registered with the
 * allocation is released by the reset or free that drops the atom. */
static bool arena_hold_foreign(Arena *a, CettaForeignValue *value) {
    const CettaForeignHold *hold = (const CettaForeignHold *)value;
    if (!hold || !hold->retain || !hold->release)
        return true;
    hold->retain(value);
    if (!arena_register_finalizer(a, hold->release, value)) { hold->release(value); return false; }
    a->finalizers->external_owner = true;
    return true;
}

Atom *atom_foreign(Arena *a, CettaForeignValue *value) {
    if (!arena_hold_foreign(a, value)) return NULL;
    Atom *at = arena_alloc(a, sizeof(Atom));
    if (!at) return NULL;
    *at = atom_grounded_leaf(a, GV_FOREIGN);
    at->ground.ptr = value;
    return at;
}

Atom *atom_tensor(Arena *a, CettaDenseTensorV1 *value) {
    if (!a || !value || !cetta_dense_tensor_v1_retain || !cetta_dense_tensor_v1_release ||
        !cetta_dense_tensor_v1_retained_bytes)
        return NULL;
    cetta_dense_tensor_v1_retain(value);
    arena_register_finalizer(a, cetta_dense_tensor_v1_release, value);
    /* Charge each retained view conservatively so allocation pressure cannot
     * hide in external buffers. Shared views may overcount the same storage. */
    arena_account_external_bytes(a, cetta_dense_tensor_v1_retained_bytes(value));
    Atom *at = arena_alloc(a, sizeof(*at));
    *at = (Atom){
        .kind = ATOM_GROUNDED,
        /* The native term store retains this immutable payload through its
         * existing fallback. Do not claim admission to its compact encoding. */
        .flags = ATOM_FLAG_ARENA_CLOSED,
        .arena_id = a->identity,
        .structural_facts = ATOM_STRUCTURAL_FACTS_VALID,
        .ground = {.gkind = GV_TENSOR, .ptr = value},
    };
    return at;
}

Atom *atom_seal(Arena *a, void *object) {
    const CettaSealHold *hold = cetta_seal_hold_of(object);
    if (!a || !hold || !hold->retain || !hold->release ||
        !(hold->footprint
            ? arena_retain_owner_sized_with_storage(a, object, hold->retain,
                  hold->release, hold->footprint(object), hold->storage)
            : arena_retain_owner(a, object, hold->retain, hold->release)))
        return NULL;
    Atom *at = arena_alloc(a, sizeof(Atom));
    if (!at) return NULL;
    *at = atom_grounded_leaf(a, GV_SEAL);
    at->ground.ptr = object;
    return at;
}

void *atom_seal_object(const Atom *atom) {
    return atom_is_seal(atom) ? atom->ground.ptr : NULL;
}

size_t atom_seal_display_text(const Atom *atom, char *buffer,
                              size_t capacity) {
    void *object = atom_seal_object(atom);
    const CettaSealHold *hold = cetta_seal_hold_of(object);
    if (!hold) {
        if (buffer && capacity)
            buffer[0] = '\0';
        return 0u;
    }
    if (hold->display)
        return hold->display(object, buffer, capacity);
    static const char fallback[] = "(Sealed)";
    if (buffer && capacity) {
        size_t n = sizeof(fallback) - 1u < capacity - 1u
            ? sizeof(fallback) - 1u : capacity - 1u;
        memcpy(buffer, fallback, n);
        buffer[n] = '\0';
    }
    return sizeof(fallback) - 1u;
}

uint64_t atom_seal_identity(const Atom *atom) {
    void *object = atom_seal_object(atom);
    const CettaSealHold *hold = cetta_seal_hold_of(object);
    return hold && hold->identity ? hold->identity(object) : 0u;
}

const char *atom_seal_type_name(const Atom *atom) {
    void *object = atom_seal_object(atom);
    const CettaSealHold *hold = cetta_seal_hold_of(object);
    return hold && hold->type_name ? hold->type_name(object) : NULL;
}

Atom *atom_structural(Arena *arena, void *value) {
    const CettaStructuralClass *type = cetta_structural_class(value);
    if (!arena || !type || !type->type_name || !type->retain || !type->release ||
        !type->equal || !type->compare || !type->hash || !type->display ||
        !type->inspect || !type->retained_bytes) return NULL;
    bool held = arena_retained_owner_set_find(arena->retained_owners, value, type->release);
    if (!arena_retain_owner(arena, value, type->retain, type->release)) return NULL;
    if (!held) arena_account_external_bytes(arena, type->retained_bytes(value));
    Atom *atom = arena_alloc(arena, sizeof(*atom));
    if (!atom) return NULL;
    *atom = atom_grounded_leaf(arena, GV_STRUCTURAL);
    atom->ground.ptr = value;
    /* The independent retained owner closes the syntax lifetime. This does
     * not grant admission to scalar codecs, interning or backend transfer. */
    atom->flags |= ATOM_FLAG_ARENA_CLOSED;
    return atom;
}

static const CettaStructuralClass *atom_structural_class(const Atom *atom) {
    return atom_is_structural(atom) ? cetta_structural_class(atom->ground.ptr) : NULL;
}

bool atom_structural_equal(const Atom *left, const Atom *right) {
    const CettaStructuralClass *type = atom_structural_class(left);
    return type && type == atom_structural_class(right) &&
        (left->ground.ptr == right->ground.ptr || type->equal(left->ground.ptr, right->ground.ptr));
}

int atom_structural_compare(const Atom *left, const Atom *right) {
    const CettaStructuralClass *a = atom_structural_class(left), *b = atom_structural_class(right);
    if (!a || !b) return a ? 1 : b ? -1 : 0;
    if (a != b) {
        if (g_symbols) {
            int order = symbol_compare(g_symbols,
                symbol_intern_cstr(g_symbols, a->type_name),
                symbol_intern_cstr(g_symbols, b->type_name));
            if (order) return order < 0 ? -1 : 1;
        }
        return (uintptr_t)a < (uintptr_t)b ? -1 : 1;
    }
    return a->compare(left->ground.ptr, right->ground.ptr);
}

uint64_t atom_structural_hash(const Atom *atom) {
    const CettaStructuralClass *type = atom_structural_class(atom);
    return type ? type->hash(atom->ground.ptr) : 0u;
}

size_t atom_structural_display(const Atom *atom, char *buffer, size_t capacity) {
    const CettaStructuralClass *type = atom_structural_class(atom);
    if (!type) { if (capacity && buffer) buffer[0] = '\0'; return 0u; }
    return type->display(atom->ground.ptr, buffer, capacity);
}

const char *atom_structural_type_name(const Atom *atom) {
    const CettaStructuralClass *type = atom_structural_class(atom);
    return type ? type->type_name : NULL;
}

Atom *atom_structural_inspect(const Atom *atom, Arena *arena) {
    const CettaStructuralClass *type = atom_structural_class(atom);
    return type && arena ? type->inspect(atom->ground.ptr, arena) : NULL;
}

size_t atom_structural_retained_bytes(const Atom *atom) {
    const CettaStructuralClass *type = atom_structural_class(atom);
    return type ? type->retained_bytes(atom->ground.ptr) : 0u;
}

static bool atom_tree_is_seal(const Atom *atom, void *context) {
    (void)context;
    return atom_is_seal(atom);
}

bool atom_contains_seal(const Atom *atom) {
    if (!atom)
        return false;
    /* The inherited identity summary proves absence only for atoms whose
     * constructor computed it; anything else is scanned exactly. */
    if ((atom->structural_facts & ATOM_STRUCTURAL_FACTS_VALID) != 0u &&
        (atom->flags & ATOM_FLAG_HAS_IDENTITY_GROUNDED) == 0u)
        return false;
    return atom_tree_any(atom, atom_tree_is_seal, NULL);
}

Atom *atom_bindings_value(Arena *arena, CettaBindingsValue *value) {
    if (!arena || !value || !value->retain || !value->release ||
        !value->observe ||
        !arena_retain_owner_with_storage(arena, value, value->retain, value->release, value->storage))
        return NULL;
    Atom *atom = arena_alloc(arena, sizeof(*atom));
    if (!atom) return NULL;
    *atom = (Atom){
        .kind = ATOM_GROUNDED,
        /* This opaque leaf retains its independent syntax owner above.
         * Copying it therefore closes the destination's syntax graph; it
         * does not borrow an Atom from the source arena. This says nothing
         * about hash stability or permission to share effects/workers. */
        .flags = atom_flags_for_grounded_kind(GV_BINDINGS) | ATOM_FLAG_ARENA_CLOSED,
        .arena_id = arena->identity,
        .structural_facts = atom_structural_facts_for_grounded_kind(GV_BINDINGS),
        .ground = {.gkind = GV_BINDINGS, .ptr = value},
    };
    return atom;
}

_Atomic bool g_atom_term_graph_built = false;
_Atomic bool g_atom_list_carrier_built = false;

Atom *atom_term_graph(Arena *arena, CettaTermGraph *graph, uint32_t node) {
    const CettaTermGraphRef *ref =
        graph && term_graph_ref ? term_graph_ref(graph, node) : NULL;
    if (!arena || !ref ||
        !arena_retain_owner(arena, graph, term_graph_retain,
                            term_graph_release))
        return NULL;
    Atom *atom = arena_alloc(arena, sizeof(*atom));
    if (!atom) return NULL;
    if (!atomic_load_explicit(&g_atom_term_graph_built, memory_order_relaxed))
        atomic_store_explicit(&g_atom_term_graph_built, true, memory_order_relaxed);
    *atom = (Atom){
        .kind = ATOM_GROUNDED,
        .flags = atom_flags_for_grounded_kind(GV_TERM_GRAPH),
        .var_id = VAR_ID_NONE,
        .symbol_number = SYMBOL_ID_NONE,
        .arena_id = arena->identity,
        .structural_facts =
            atom_structural_facts_for_grounded_kind(GV_TERM_GRAPH),
        .ground = {.gkind = GV_TERM_GRAPH, .ptr = (void *)ref},
    };
    return atom;
}

const CettaTermGraphRef *atom_term_graph_ref(const Atom *atom) {
    return atom && atom->kind == ATOM_GROUNDED &&
           atom->ground.gkind == GV_TERM_GRAPH
        ? atom->ground.ptr : NULL;
}

Atom *atom_rational_open(Arena *arena, Atom *atom) {
    return term_graph_open_value && atom_is_rational_value(atom)
        ? term_graph_open_value(arena, atom) : atom;
}

/* atom_hash_compute of a list tag, as a constant: the tags are shared by every
 * list and owned by no arena, so their hash is fixed at compile time. */
#define ATOM_LIST_TAG_HASH_STEP(h, x) \
    ((uint32_t)((uint32_t)(h) * 33u) ^ (uint32_t)(x))
#define ATOM_LIST_TAG_HASH(tag)                                            \
    ATOM_LIST_TAG_HASH_STEP(                                               \
        ATOM_LIST_TAG_HASH_STEP(                                           \
            ATOM_LIST_TAG_HASH_STEP(5381u, ATOM_GROUNDED), GV_INTERNAL_TAG), \
        (tag))
#define ATOM_LIST_TAG_INIT(tag, facts)                                     \
    {                                                                      \
        .kind = ATOM_GROUNDED,                                             \
        .flags = ATOM_FLAG_HASH_STABLE | ATOM_FLAG_HASHCONS_ELIGIBLE |     \
                 ATOM_FLAG_ARENA_CLOSED,                                   \
        .var_id = VAR_ID_NONE,                                             \
        .symbol_number = SYMBOL_ID_NONE,                                          \
        .arena_id = 0u,                                                    \
        .name_key = NULL,                                                  \
        .hash_cache = ATOM_HASH_SPELL(ATOM_LIST_TAG_HASH(tag)),            \
        .structural_facts = ATOM_STRUCTURAL_FACTS_VALID |                  \
                            ATOM_STRUCTURAL_HAS_INTERNAL_TAG | (facts),    \
        .ground = {.gkind = GV_INTERNAL_TAG, .ival = (tag)},               \
    }

static Atom g_atom_list_tag =
    ATOM_LIST_TAG_INIT(CETTA_INTERNAL_TAG_LIST, ATOM_STRUCTURAL_HAS_LIST);
static Atom g_atom_list_rest_tag =
    ATOM_LIST_TAG_INIT(CETTA_INTERNAL_TAG_LIST_REST,
                       ATOM_STRUCTURAL_HAS_LIST |
                           ATOM_STRUCTURAL_HAS_OPEN_LIST);
/* The braces tag is shared the same way, so a braces node hashes alike in
 * every arena. */
static Atom g_atom_braces_tag =
    ATOM_LIST_TAG_INIT(CETTA_INTERNAL_TAG_PRIME_BRACES, 0u);
static Atom g_atom_own_tag =
    ATOM_LIST_TAG_INIT(CETTA_INTERNAL_TAG_PRIME_OWN, 0u);

/* [] is shared the same way: (LIST), with its hash fixed like the tags'. */
static Atom *g_atom_empty_list_elems[1] = {&g_atom_list_tag};
static Atom g_atom_empty_list = {
    .kind = ATOM_EXPR,
    .flags = ATOM_FLAG_HASH_STABLE | ATOM_FLAG_HASHCONS_ELIGIBLE |
             ATOM_FLAG_ARENA_CLOSED,
    .var_id = VAR_ID_NONE,
    .symbol_number = SYMBOL_ID_NONE,
    .arena_id = 0u,
    .name_key = NULL,
    .hash_cache = ATOM_HASH_SPELL(ATOM_HASH_EXPR_FINISH(ATOM_LIST_TAG_HASH_STEP(
        ATOM_LIST_TAG_HASH_STEP(
            ATOM_LIST_TAG_HASH_STEP(
                ATOM_LIST_TAG_HASH_STEP(5381u, ATOM_EXPR), 1u),
            0u),
        ATOM_HASH_SPELL(ATOM_LIST_TAG_HASH(CETTA_INTERNAL_TAG_LIST))))),
    .structural_facts = ATOM_STRUCTURAL_FACTS_VALID |
                        ATOM_STRUCTURAL_HAS_INTERNAL_TAG |
                        ATOM_STRUCTURAL_HAS_LIST,
    .expr = {.elems = g_atom_empty_list_elems, .len = 1u},
};

Atom *atom_internal_tag(Arena *a, CettaInternalTag tag) {
    if (tag == CETTA_INTERNAL_TAG_LIST)
        return &g_atom_list_tag;
    if (tag == CETTA_INTERNAL_TAG_LIST_REST)
        return &g_atom_list_rest_tag;
    if (tag == CETTA_INTERNAL_TAG_PRIME_BRACES)
        return &g_atom_braces_tag;
    if (tag == CETTA_INTERNAL_TAG_PRIME_OWN)
        return &g_atom_own_tag;
    if (!a || tag == 0)
        return NULL;
    if (tag == CETTA_INTERNAL_TAG_PETTA_OPEN_CONS &&
        !atomic_load_explicit(&g_atom_list_carrier_built, memory_order_relaxed)) {
        atomic_store_explicit(&g_atom_list_carrier_built, true,
                              memory_order_release);
    }
    Atom temp = {
        .kind = ATOM_GROUNDED,
        .flags = atom_flags_for_internal_tag((int64_t)tag),
        .var_id = VAR_ID_NONE,
        .symbol_number = SYMBOL_ID_NONE,
        .arena_id = a->identity,
        .name_key = NULL,
        .hash_cache = 0u,
        .structural_facts = atom_structural_facts_for_internal_tag((int64_t)tag),
        .ground = {.gkind = GV_INTERNAL_TAG, .ival = (int64_t)tag},
    };
    Atom *shared = atom_maybe_hashcons(a, &temp);
    if (shared)
        return shared;
    Atom *at = arena_alloc(a, sizeof(*at));
    if (!at) return NULL;
    *at = temp;
    return at;
}

/* The tag of a partial value carrying the type evidence of the arguments it
 * has taken.  The evidence stands beside the tag, not among the partial's
 * children: no observation of the term sees it, and the tag keeps out of the
 * hash-cons, so no interned term carries one copy's evidence for another. */
Atom *atom_petta_partial_tag_with_evidence(Arena *a, Atom *evidence) {
    if (!a || !evidence)
        return NULL;
    AtomPettaPartialEvidenceTag *record = arena_alloc(a, sizeof(*record));
    if (!record) return NULL;
    Atom *at = &record->atom;
    at->kind = ATOM_GROUNDED;
    at->flags = atom_flags_for_internal_tag(
        (int64_t)CETTA_INTERNAL_TAG_PETTA_PARTIAL);
    at->var_id = VAR_ID_NONE;
    at->symbol_number = SYMBOL_ID_NONE;
    at->arena_id = a->identity;
    at->name_key = NULL;
    at->hash_cache = 0u;
    at->structural_facts = atom_structural_facts_for_internal_tag(
        (int64_t)CETTA_INTERNAL_TAG_PETTA_PARTIAL) |
        ATOM_STRUCTURAL_PETTA_PARTIAL_EVIDENCE;
    at->ground.gkind = GV_INTERNAL_TAG;
    at->ground.slen = 0u;
    at->ground.ival = (int64_t)CETTA_INTERNAL_TAG_PETTA_PARTIAL;
    record->evidence = evidence;
    return at;
}

bool atom_holds_petta_partial_evidence(const Atom *atom) {
    if (!atom || atom->kind != ATOM_EXPR ||
        ((atom->structural_facts & ATOM_STRUCTURAL_FACTS_VALID) != 0u &&
         (atom->structural_facts & ATOM_STRUCTURAL_HAS_PETTA_NONLIST) == 0u))
        return false;
    if (atom_petta_partial_evidence(atom))
        return true;
    for (CettaExprIndex i = 0u; i < atom->expr.len; i++)
        if (atom_holds_petta_partial_evidence(atom->expr.elems[i]))
            return true;
    return false;
}

Atom *atom_petta_no_result(Arena *a) {
    return atom_internal_tag(a, CETTA_INTERNAL_TAG_PETTA_NO_RESULT);
}

bool atom_prime_held_is(const Atom *atom) {
    return atom && atom->kind == ATOM_EXPR && atom->expr.len == 2u &&
           atom_is_internal_tag(atom->expr.elems[0],
                                CETTA_INTERNAL_TAG_PRIME_HELD);
}

Atom *atom_prime_held_payload(Atom *atom) {
    return atom_prime_held_is(atom) ? atom->expr.elems[1] : atom;
}

/* A body keeps a pattern's parts held by holding their variables, so the
 * value substituted for one can be held already, or be a cell.  The image
 * follows atom_prime_held_wrap: one hold around syntax, none around a cell. */
Atom *atom_prime_held_canonical(Atom *atom) {
    if (!atom_prime_held_is(atom)) return atom;
    Atom *payload = atom->expr.elems[1];
    while (atom_prime_held_is(payload)) {
        atom = payload;
        payload = atom->expr.elems[1];
    }
    return atom_prime_need_capability_value(payload) ? payload : atom;
}

/* A process-wide monotone hint, shared by worker-local arenas. The arenas'
 * own handoff protocol still governs publication and lifetime of each atom. */
static _Atomic bool g_atom_prime_held_made = false;

Atom *atom_prime_held_wrap(Arena *a, Atom *atom) {
    if (!a || !atom || atom_prime_held_is(atom)) return atom;
    /* A Need cell is a value the evaluator owes, not syntax: what holds a
     * cell holds the cell itself. */
    if (atom_prime_need_capability_value(atom)) return atom;
    Atom *tag = atom_internal_tag(a, CETTA_INTERNAL_TAG_PRIME_HELD);
    if (tag)
        atomic_store_explicit(&g_atom_prime_held_made, true, memory_order_relaxed);
    return tag ? atom_expr2(a, tag, atom) : NULL;
}

bool atom_prime_held_made(void) {
    return atomic_load_explicit(&g_atom_prime_held_made, memory_order_relaxed);
}

static bool atom_held_query_descends(void *context, Arena *arena, Atom *atom) {
    (void)arena;
    bool *found = context;
    if (*found || !atom || !atom_structural_may_have_internal_tag(atom)) return false;
    if (atom_prime_held_is(atom)) {
        *found = true;
        return false;
    }
    return atom->kind == ATOM_EXPR && atom->expr.len != 0u;
}

static Atom *atom_held_query_build(void *context, Arena *arena, Atom *atom,
                                  Atom **children, bool changed) {
    (void)context; (void)arena; (void)children; (void)changed;
    return atom;
}

bool atom_contains_prime_held(const Atom *atom) {
    if (!atom || !atom_prime_held_made() ||
        !atom_structural_may_have_internal_tag(atom)) return false;
    Arena scratch;
    arena_init_detached(&scratch);
    bool found = false;
    Atom *result = atom_graph_image(&found, &scratch, (Atom *)atom,
        atom_held_query_descends, atom_held_query_build);
    arena_free(&scratch);
    return found || !result;
}

typedef struct {
    Atom *source;
    Atom *image; /* NULL while the selected source is active. */
} AtomGraphImageSlot;

typedef struct {
    AtomGraphImageSlot *slots;
    size_t count, capacity;
} AtomGraphImages;

static AtomGraphImageSlot *atom_graph_image_slot(
    AtomGraphImages *images, Atom *source, bool create) {
    if (create && images->count >= images->capacity / 2u) {
        if (images->capacity > SIZE_MAX / 2u) return NULL;
        size_t capacity = images->capacity ? 2u * images->capacity : 64u;
        if (capacity > SIZE_MAX / sizeof(*images->slots)) return NULL;
        AtomGraphImageSlot *slots = calloc(capacity, sizeof(*slots));
        if (!slots) return NULL;
        for (size_t i = 0u; i < images->capacity; i++) {
            if (!images->slots[i].source) continue;
            size_t at = ((uintptr_t)images->slots[i].source >> 4u) & (capacity - 1u);
            while (slots[at].source) at = (at + 1u) & (capacity - 1u);
            slots[at] = images->slots[i];
        }
        free(images->slots);
        images->slots = slots;
        images->capacity = capacity;
    }
    if (!images->capacity) return NULL;
    size_t at = ((uintptr_t)source >> 4u) & (images->capacity - 1u);
    while (images->slots[at].source && images->slots[at].source != source)
        at = (at + 1u) & (images->capacity - 1u);
    if (!images->slots[at].source) {
        if (!create) return NULL;
        images->slots[at].source = source;
        images->count++;
    }
    return &images->slots[at];
}

typedef struct {
    Atom *node;
    Atom **children;
    CettaExprIndex next;
} AtomGraphImageFrame;

Atom *atom_graph_image(void *context, Arena *arena, Atom *root,
    bool (*descend)(void *, Arena *, Atom *),
    Atom *(*build)(void *, Arena *, Atom *, Atom **, bool)) {
    if (!arena || !root || !descend || !build) return NULL;
    if (!descend(context, arena, root)) return root;
    if (root->kind != ATOM_EXPR) return NULL;
    AtomGraphImages images = {0};
    AtomGraphImageFrame local[32], *frames = local;
    size_t depth = 0u, capacity = sizeof(local) / sizeof(*local);
    Atom *result = NULL;
    if (!atom_graph_image_slot(&images, root, true)) goto done;
    frames[depth++] = (AtomGraphImageFrame){root, NULL, 0u};
    while (depth) {
        AtomGraphImageFrame *frame = &frames[depth - 1u];
        Atom *node = frame->node;
        if (!frame->children) {
            if (!cetta_expr_len_mul_fits_size(node->expr.len, sizeof(*frame->children)))
                goto done;
            size_t bytes = sizeof(*frame->children) * (size_t)node->expr.len;
            frame->children = arena_alloc(arena, bytes ? bytes : sizeof(Atom *));
            if (!frame->children) goto done;
            if (bytes) memcpy(frame->children, node->expr.elems, bytes);
        }
        if (frame->next < node->expr.len) {
            CettaExprIndex index = frame->next++;
            Atom *child = node->expr.elems[index];
            if (!child) goto done;
            if (!descend(context, arena, child)) continue;
            if (child->kind != ATOM_EXPR) goto done;
            AtomGraphImageSlot *known = atom_graph_image_slot(&images, child, false);
            if (known) {
                if (!known->image) goto done; /* A selected cycle. */
                frame->children[index] = known->image;
                continue;
            }
            if (!atom_graph_image_slot(&images, child, true)) goto done;
            if (depth == capacity) {
                if (capacity > SIZE_MAX / 2u ||
                    capacity * 2u > SIZE_MAX / sizeof(*frames)) goto done;
                size_t grown = capacity * 2u;
                AtomGraphImageFrame *replacement = malloc(sizeof(*frames) * grown);
                if (!replacement) goto done;
                memcpy(replacement, frames, sizeof(*frames) * depth);
                if (frames != local) free(frames);
                frames = replacement;
                capacity = grown;
            }
            frames[depth++] = (AtomGraphImageFrame){child, NULL, 0u};
            continue;
        }
        bool changed = false;
        for (CettaExprIndex i = 0u; i < node->expr.len && !changed; i++)
            changed = frame->children[i] != node->expr.elems[i];
        Atom *image = build(context, arena, node, frame->children, changed);
        if (!image) goto done;
        AtomGraphImageSlot *slot = atom_graph_image_slot(&images, node, false);
        if (!slot) goto done;
        slot->image = image;
        depth--;
        if (depth)
            frames[depth - 1u].children[frames[depth - 1u].next - 1u] = image;
        else
            result = image;
    }
done:
    if (frames != local) free(frames);
    free(images.slots);
    return result;
}

static bool atom_held_strip_descends(void *context, Arena *arena, Atom *atom) {
    (void)context; (void)arena;
    return atom && atom->kind == ATOM_EXPR && atom->expr.len != 0u &&
        atom_structural_may_have_internal_tag(atom);
}

static Atom *atom_held_strip_build(void *context, Arena *arena, Atom *atom,
                                  Atom **children, bool changed) {
    (void)context;
    if (atom_prime_held_is(atom)) return children[1];
    return changed ? atom_expr_rebuild(arena, atom, children, atom->expr.len) : atom;
}

Atom *atom_prime_held_strip(Arena *arena, Atom *atom) {
    return atom_prime_held_made()
        ? atom_graph_image(NULL, arena, atom, atom_held_strip_descends,
                           atom_held_strip_build) : atom;
}

Atom *atom_petta_prolog_compound(Arena *a, Atom *body) {
    if (!a || !body || body->kind != ATOM_EXPR ||
        body->expr.len == 0u ||
        body->expr.elems[0]->kind != ATOM_SYMBOL) {
        return NULL;
    }
    Atom *tag = atom_internal_tag(
        a, CETTA_INTERNAL_TAG_PETTA_PROLOG_COMPOUND);
    return tag ? atom_expr2(a, tag, body) : NULL;
}

bool atom_petta_prolog_compound_body(Atom *atom, Atom **body) {
    if (body)
        *body = NULL;
    if (!atom || !body || atom->kind != ATOM_EXPR ||
        atom->expr.len != 2u ||
        atom->expr.elems[0]->kind != ATOM_GROUNDED ||
        atom->expr.elems[0]->ground.gkind != GV_INTERNAL_TAG ||
        atom->expr.elems[0]->ground.ival !=
            (int64_t)CETTA_INTERNAL_TAG_PETTA_PROLOG_COMPOUND) {
        return false;
    }
    *body = atom->expr.elems[1];
    return *body && (*body)->kind == ATOM_EXPR &&
           (*body)->expr.len > 0u &&
           (*body)->expr.elems[0]->kind == ATOM_SYMBOL;
}

/* `prolog:compound` interned once per symbol-table instance: every solve
 * step asks whether its head is a compound carrier, so compare identifiers
 * rather than spellings. */
static SymbolId atom_prolog_compound_symbol(void) {
    static _Thread_local const SymbolTable *table = NULL;
    static _Thread_local uint64_t table_instance_id = 0u;
    static _Thread_local SymbolId symbol = SYMBOL_ID_NONE;
    uint64_t instance = symbol_table_instance_id(g_symbols);
    if (!g_symbols)
        return SYMBOL_ID_NONE;
    if (table != g_symbols || table_instance_id != instance) {
        table = g_symbols;
        table_instance_id = instance;
        symbol = symbol_intern_cstr(g_symbols, "prolog:compound");
    }
    return symbol;
}

bool atom_is_prolog_compound_head(const Atom *head) {
    return head && head->kind == ATOM_SYMBOL &&
           atom_symbol_current_id(head) == atom_prolog_compound_symbol();
}

bool atom_prolog_compound_body(Atom *atom, Atom **body) {
    if (body)
        *body = NULL;
    if (!atom || !body || atom->kind != ATOM_EXPR ||
        atom->expr.len != 2u ||
        atom->expr.elems[0]->kind != ATOM_SYMBOL) {
        return false;
    }
    SymbolId compound = atom_prolog_compound_symbol();
    if (atom_symbol_current_id(atom->expr.elems[0]) != compound) {
        return false;
    }
    *body = atom->expr.elems[1];
    return *body && (*body)->kind == ATOM_EXPR &&
           (*body)->expr.len > 0u &&
           (*body)->expr.elems[0]->kind == ATOM_SYMBOL;
}

Atom *atom_counted_collection(
    Arena *a, int64_t count) {
    if (!a || count < 0)
        return NULL;
    Atom *tag = atom_internal_tag(
        a, CETTA_INTERNAL_TAG_COUNTED_COLLECTION);
    Atom *value = atom_int(a, count);
    return tag && value ? atom_expr2(a, tag, value) : NULL;
}

Atom *atom_list(Arena *a, Atom *const *elems, CettaExprLen len) {
    Atom *tag, *list;
    Atom **parts;
    const CettaExprLen capacity = (CettaExprLen)(SIZE_MAX / sizeof(*parts));
    if (len == 0u)
        return &g_atom_empty_list;
    if (!a || !elems || len >= capacity)
        return NULL;
    tag = atom_internal_tag(a, CETTA_INTERNAL_TAG_LIST);
    if (!tag)
        return NULL;
    parts = cetta_malloc(sizeof(*parts) * (size_t)(len + 1u));
    parts[0] = tag;
    if (len > 0u)
        memcpy(parts + 1, elems, sizeof(*parts) * (size_t)len);
    list = atom_expr(a, parts, len + 1u);
    free(parts);
    return list;
}

Atom *atom_prime_braces(Arena *a, Atom *const *elems, CettaExprLen len) {
    if (!a || (len > 0u && !elems) ||
        !cetta_expr_len_mul_fits_size(len + 1u, sizeof(Atom *)))
        return NULL;
    Atom **parts = cetta_malloc(sizeof(*parts) * (size_t)(len + 1u));
    parts[0] = &g_atom_braces_tag;
    if (len > 0u)
        memcpy(parts + 1, elems, sizeof(*parts) * (size_t)len);
    Atom *braces = atom_expr(a, parts, len + 1u);
    free(parts);
    return braces;
}

Atom *atom_list_with_rest(Arena *a, Atom *const *elems, CettaExprLen len, Atom *rest) {
    Atom *tag, *result;
    Atom **parts;
    CettaExprLen rest_len;
    const CettaExprLen capacity = (CettaExprLen)(SIZE_MAX / sizeof(*parts));
    if (!a || !rest || (!elems && len > 0u) || len > capacity)
        return NULL;
    if (atom_is_list(rest) || atom_is_list_rest(rest)) {
        /* [x... | [y...]] is [x... y...]; [x... | [y... | r]] is [x... y... | r]. */
        rest_len = rest->expr.len - 1u;
        if (rest_len >= capacity || len > capacity - rest_len - 1u)
            return NULL;
        parts = cetta_malloc(sizeof(*parts) * (size_t)(len + rest_len + 1u));
        parts[0] = rest->expr.elems[0];
        if (len > 0u)
            memcpy(parts + 1, elems, sizeof(*parts) * (size_t)len);
        memcpy(parts + 1 + len, rest->expr.elems + 1, sizeof(*parts) * (size_t)rest_len);
        result = atom_expr(a, parts, len + rest_len + 1u);
        free(parts);
        return result;
    }
    if (len == 0u)
        return rest; /* [| r] is r */
    if (len > capacity - 2u)
        return NULL;
    tag = atom_internal_tag(a, CETTA_INTERNAL_TAG_LIST_REST);
    if (!tag)
        return NULL;
    parts = cetta_malloc(sizeof(*parts) * (size_t)(len + 2u));
    parts[0] = tag;
    if (len > 0u)
        memcpy(parts + 1, elems, sizeof(*parts) * (size_t)len);
    parts[len + 1u] = rest;
    result = atom_expr(a, parts, len + 2u);
    free(parts);
    return result;
}

Atom *atom_sequence_like(Arena *a, const Atom *like, Atom *const *elems,
                         CettaExprLen len) {
    if (atom_is_list(like))
        return atom_list(a, elems, len);
    if (!a || (len > 0u && !elems) ||
        !cetta_expr_len_mul_fits_size(len, sizeof(Atom *)))
        return NULL;
    Atom **copy = len ? cetta_malloc(sizeof(*copy) * (size_t)len) : NULL;
    if (len && !copy) return NULL;
    if (len)
        memcpy(copy, elems, sizeof(*copy) * (size_t)len);
    Atom *result = atom_expr(a, copy, len);
    free(copy);
    return result;
}

Atom *atom_sequence_data_view(Arena *arena, Atom *sequence) {
    if (!atom_prime_held_is(sequence)) return sequence;
    Atom *payload = atom_prime_held_payload(sequence);
    Atom *const *items = NULL;
    CettaExprLen count = 0u;
    if (!atom_sequence_view(payload, &items, &count) ||
        !cetta_expr_len_mul_fits_size(count, sizeof(Atom *))) return NULL;
    Atom **values = count ? arena_alloc(arena, sizeof(*values) * (size_t)count) : NULL;
    if (count && !values) return NULL;
    for (CettaExprIndex i = 0u; i < count; i++) {
        values[i] = atom_prime_held_wrap(arena, items[i]);
        if (!values[i]) return NULL;
    }
    return atom_sequence_like(arena, payload, values, count);
}

Atom *atom_sequence_rest(Arena *a, Atom *sequence, Atom *const *elems,
                         CettaExprLen len) {
    if (!sequence || len == 0u) return NULL;
    if (atom_is_list(sequence))
        return atom_sequence_like(a, sequence, elems + 1u, len - 1u);
    /* The whole expression: a view sharing its storage. */
    if (elems == sequence->expr.elems && len == sequence->expr.len)
        return atom_expr_suffix(a, sequence, 1u);
    return atom_sequence_like(a, NULL, elems + 1u, len - 1u);
}

/* Prime's `==`: equal as authored terms.  Equal atoms are; otherwise two
 * expressions are when their authored children are, an elaborated
 * template's own list left out.  Only an expression that holds an internal
 * tag can hold an own list, so any other pair is answered by atom_eq. */
bool atom_prime_authored_eq(Atom *a, Atom *b) {
    if (atom_eq(a, b))
        return true;
    if (!a || !b || a->kind != ATOM_EXPR || b->kind != ATOM_EXPR)
        return false;
    uint32_t tagged = ATOM_STRUCTURAL_FACTS_VALID |
                      ATOM_STRUCTURAL_HAS_INTERNAL_TAG;
    if ((a->structural_facts & tagged) == ATOM_STRUCTURAL_FACTS_VALID &&
        (b->structural_facts & tagged) == ATOM_STRUCTURAL_FACTS_VALID)
        return false;
    CettaExprLen len = atom_authored_len(a);
    if (len != atom_authored_len(b))
        return false;
    for (CettaExprIndex i = 0u; i < len; i++)
        if (!atom_prime_authored_eq(a->expr.elems[i], b->expr.elems[i]))
            return false;
    return true;
}

Atom *atom_list_tail(Arena *a, const Atom *list, CettaExprLen from) {
    if (!atom_is_list(list))
        return NULL;
    if (from > atom_list_len(list))
        from = atom_list_len(list);
    return atom_list(a, atom_list_elems(list) + from, atom_list_len(list) - from);
}

bool atom_counted_collection_count(
    Atom *atom, int64_t *count) {
    if (count)
        *count = 0;
    if (!atom || !count || atom->kind != ATOM_EXPR ||
        atom->expr.len != 2u ||
        atom->expr.elems[0]->kind != ATOM_GROUNDED ||
        atom->expr.elems[0]->ground.gkind != GV_INTERNAL_TAG ||
        atom->expr.elems[0]->ground.ival !=
            (int64_t)CETTA_INTERNAL_TAG_COUNTED_COLLECTION ||
        atom->expr.elems[1]->kind != ATOM_GROUNDED ||
        atom->expr.elems[1]->ground.gkind != GV_INT ||
        atom->expr.elems[1]->ground.ival < 0) {
        return false;
    }
    *count = atom->expr.elems[1]->ground.ival;
    return true;
}

Atom *atom_prime_need_capability_with_rights(
    Arena *a, uint64_t session_id, uint64_t thunk_id,
    uint64_t authority_id, uint32_t rights) {
    if (!a || session_id == 0u || thunk_id == 0u || authority_id == 0u ||
        rights == 0u || (rights & ~CETTA_PRIME_NEED_RIGHT_ALL) != 0u)
        return NULL;
    CettaPrimeNeedCapability *capability =
        arena_alloc(a, sizeof(*capability));
    Atom *at = arena_alloc(a, sizeof(*at));
    if (!at) return NULL;
    if (!capability || !at)
        return NULL;
    capability->session_id = session_id;
    capability->thunk_id = thunk_id;
    capability->authority_id = authority_id;
    capability->rights = rights;
    at->kind = ATOM_GROUNDED;
    at->flags = atom_flags_for_grounded_kind(GV_PRIME_NEED_CAPABILITY) |
                ATOM_FLAG_HAS_REGISTRY_REFS |
                ATOM_FLAG_ARENA_CLOSED;
    at->var_id = VAR_ID_NONE;
    at->symbol_number = SYMBOL_ID_NONE;
    at->arena_id = a->identity;
    at->name_key = NULL;
    at->hash_cache = 0u;
    at->structural_facts = atom_structural_facts_for_grounded_kind(
        GV_PRIME_NEED_CAPABILITY);
    at->ground.gkind = GV_PRIME_NEED_CAPABILITY;
    at->ground.prime_need_capability = capability;
    return at;
}

Atom *atom_prime_need_capability(Arena *a, uint64_t session_id,
                                 uint64_t thunk_id, uint64_t authority_id) {
    return atom_prime_need_capability_with_rights(
        a, session_id, thunk_id, authority_id, CETTA_PRIME_NEED_RIGHT_ALL);
}

const CettaPrimeNeedCapability *atom_prime_need_capability_value(
    const Atom *atom) {
    return atom && atom->kind == ATOM_GROUNDED &&
                   atom->ground.gkind == GV_PRIME_NEED_CAPABILITY
               ? atom->ground.prime_need_capability
               : NULL;
}

static Atom *atom_prime_context_wrap(Arena *a,
                                     CettaPrimeContext *context) {
    if (!a || !context)
        return NULL;
    Atom *at = arena_alloc(a, sizeof(*at));
    if (!at)
        return NULL;
    at->kind = ATOM_GROUNDED;
    at->flags = atom_flags_for_grounded_kind(GV_PRIME_CONTEXT) |
                (context->flags &
                 (ATOM_FLAG_HAS_VARS | ATOM_FLAG_HAS_REGISTRY_REFS |
                  ATOM_FLAG_HAS_IDENTITY_GROUNDED |
                  ATOM_FLAG_HAS_THREAD_LOCAL_RESOURCE));
    at->var_id = VAR_ID_NONE;
    at->symbol_number = SYMBOL_ID_NONE;
    at->arena_id = a->identity;
    at->name_key = NULL;
    at->hash_cache = 0u;
    at->structural_facts =
        atom_structural_facts_for_grounded_kind(GV_PRIME_CONTEXT);
    at->ground.gkind = GV_PRIME_CONTEXT;
    at->ground.prime_context = context;
    return at;
}

Atom *atom_prime_context_bind(Arena *a, const CettaPrimeContext *parent,
                              Atom *key, Atom *value) {
    if (!a || !key || !value ||
        (parent && parent->depth == UINT32_MAX))
        return NULL;
    CettaPrimeContext *frame = arena_alloc(a, sizeof(*frame));
    if (!frame)
        return NULL;
    frame->parent = parent;
    frame->key = key;
    frame->value = value;
    frame->depth = parent ? parent->depth + 1u : 1u;
    frame->flags = (parent ? parent->flags : 0u) |
                   (key->flags &
                    (ATOM_FLAG_HAS_VARS | ATOM_FLAG_HAS_REGISTRY_REFS |
                     ATOM_FLAG_HAS_IDENTITY_GROUNDED |
                     ATOM_FLAG_HAS_THREAD_LOCAL_RESOURCE)) |
                   (value->flags &
                    (ATOM_FLAG_HAS_VARS | ATOM_FLAG_HAS_REGISTRY_REFS |
                     ATOM_FLAG_HAS_IDENTITY_GROUNDED |
                     ATOM_FLAG_HAS_THREAD_LOCAL_RESOURCE));
    return atom_prime_context_wrap(a, frame);
}

const CettaPrimeContext *atom_prime_context_value(const Atom *atom) {
    return atom && atom->kind == ATOM_GROUNDED &&
                   atom->ground.gkind == GV_PRIME_CONTEXT
               ? atom->ground.prime_context
               : NULL;
}

Atom *atom_prime_context_lookup(const CettaPrimeContext *context, Atom *key) {
    if (!key)
        return NULL;
    Atom *oldest = NULL;
    for (const CettaPrimeContext *frame = context; frame;
         frame = frame->parent) {
        if (frame->key && atom_eq(frame->key, key)) {
            if (CETTA_PRIME_CONTEXT_MUTATION == 1) {
                oldest = frame->value;
                continue;
            }
            return frame->value;
        }
    }
    return oldest;
}

uint32_t atom_prime_context_depth(const CettaPrimeContext *context) {
    return context ? context->depth : 0u;
}

static Atom *atom_prime_context_deep_copy(
    Arena *dst, const CettaPrimeContext *context) {
    if (!dst || !context || context->depth == 0u)
        return NULL;
    size_t count = context->depth;
    if (count > SIZE_MAX / sizeof(const CettaPrimeContext *))
        return NULL;
    const CettaPrimeContext **frames = cetta_malloc(
        sizeof(*frames) * count);
    size_t len = 0u;
    for (const CettaPrimeContext *frame = context; frame;
         frame = frame->parent) {
        if (len == count) {
            free(frames);
            return NULL;
        }
        frames[len++] = frame;
    }
    if (len != count) {
        free(frames);
        return NULL;
    }

    CettaPrimeContext *parent = NULL;
    for (size_t i = len; i > 0u; i--) {
        Atom *key = atom_deep_copy(dst, frames[i - 1u]->key);
        Atom *value = atom_deep_copy(dst, frames[i - 1u]->value);
        if (!key || !value) {
            free(frames);
            return NULL;
        }
        CettaPrimeContext *next = arena_alloc(dst, sizeof(*next));
        if (!next) {
            free(frames);
            return NULL;
        }
        next->parent = parent;
        next->key = key;
        next->value = value;
        next->depth = parent ? parent->depth + 1u : 1u;
        next->flags = (parent ? parent->flags : 0u) |
                      (key->flags &
                       (ATOM_FLAG_HAS_VARS | ATOM_FLAG_HAS_REGISTRY_REFS |
                        ATOM_FLAG_HAS_IDENTITY_GROUNDED |
                        ATOM_FLAG_HAS_THREAD_LOCAL_RESOURCE)) |
                      (value->flags &
                       (ATOM_FLAG_HAS_VARS | ATOM_FLAG_HAS_REGISTRY_REFS |
                        ATOM_FLAG_HAS_IDENTITY_GROUNDED |
                        ATOM_FLAG_HAS_THREAD_LOCAL_RESOURCE));
        parent = next;
    }
    free(frames);
    return atom_prime_context_wrap(dst, parent);
}

Atom *atom_float(Arena *a, double val) {
    Atom temp = {0};
    temp.kind = ATOM_GROUNDED;
    temp.flags = atom_flags_for_grounded_kind(GV_FLOAT);
    temp.var_id = VAR_ID_NONE;
    temp.arena_id = a->identity;
    temp.hash_cache = 0;
    temp.structural_facts =
        atom_structural_facts_for_grounded_kind(GV_FLOAT) |
        (isnan(val) ? ATOM_STRUCTURAL_HAS_NAN : 0u);
    temp.ground.gkind = GV_FLOAT;
    temp.ground.fval = val;
    Atom *shared = atom_maybe_hashcons(a, &temp);
    if (shared) return shared;
    Atom *at = arena_alloc(a, sizeof(Atom));
    if (!at) return NULL;
    *at = temp;
    return at;
}

static void atom_scalar_leaf(Atom *out, GroundedKind gkind) {
    *out = (Atom){0};
    out->kind = ATOM_GROUNDED;
    out->flags = atom_flags_for_grounded_kind(gkind);
    out->var_id = VAR_ID_NONE;
    out->structural_facts = atom_structural_facts_for_grounded_kind(gkind);
    out->ground.gkind = gkind;
}

void atom_scalar_leaf_int(Atom *out, int64_t value) {
    atom_scalar_leaf(out, GV_INT);
    out->ground.ival = value;
}

void atom_scalar_leaf_float(Atom *out, double value) {
    atom_scalar_leaf(out, GV_FLOAT);
    if (isnan(value))
        out->structural_facts |= ATOM_STRUCTURAL_HAS_NAN;
    out->ground.fval = value;
}

void atom_scalar_leaf_bool(Atom *out, bool value) {
    atom_scalar_leaf(out, GV_BOOL);
    out->ground.bval = value;
}

static __attribute__((noinline, cold)) Atom *atom_bool_hashcons_slow(
    Arena *a, bool val) {
    Atom temp = {
        .kind = ATOM_GROUNDED,
        .flags = atom_flags_for_grounded_kind(GV_BOOL),
        .var_id = VAR_ID_NONE,
        .arena_id = a->identity,
        .structural_facts = atom_structural_facts_for_grounded_kind(GV_BOOL),
        .ground = {.gkind = GV_BOOL, .bval = val},
    };
    Atom *shared = atom_maybe_hashcons(a, &temp);
    if (shared)
        return shared;
    Atom *at = arena_alloc(a, sizeof(Atom));
    if (!at) return NULL;
    *at = temp;
    return at;
}

Atom *atom_bool(Arena *a, bool val) {
    if (!atom_grounded_default_arena_owned(GV_BOOL) && a && a->hashcons) {
        Atom *published = hashcons_published_bool(a->hashcons, val);
        if (published)
            return published;
        return atom_bool_hashcons_slow(a, val);
    }
    Atom *at = arena_alloc(a, sizeof(Atom));
    if (!at) return NULL;
    *at = (Atom){
        .kind = ATOM_GROUNDED,
        .flags = atom_flags_for_grounded_kind(GV_BOOL),
        .var_id = VAR_ID_NONE,
        .arena_id = a->identity,
        .structural_facts = atom_structural_facts_for_grounded_kind(GV_BOOL),
        .ground = {.gkind = GV_BOOL, .bval = val},
    };
    return at;
}

Atom *atom_string_n(Arena *a, const char *bytes, size_t len) {
    if (len > CETTA_STRING_BYTES_MAX) {
        fprintf(stderr,
                "fatal: a string of %zu bytes exceeds the %u-byte string limit\n",
                len, CETTA_STRING_BYTES_MAX);
        abort();
    }
    Atom temp = {0};
    temp.kind = ATOM_GROUNDED;
    temp.flags = atom_flags_for_grounded_kind(GV_STRING);
    temp.var_id = VAR_ID_NONE;
    temp.arena_id = a->identity;
    temp.hash_cache = 0;
    temp.structural_facts =
        atom_structural_facts_for_grounded_kind(GV_STRING);
    temp.ground.gkind = GV_STRING;
    temp.ground.slen = (uint32_t)len;
    temp.ground.sval = bytes ? bytes : "";
    Atom *shared = atom_maybe_hashcons(a, &temp);
    if (shared) return shared;
    if (len >= CETTA_TEXT_LONG) {
        AtomStringStorage *storage = cetta_malloc(sizeof(*storage) + cetta_text_room(len));
        if (!storage) return NULL;
        atomic_init(&storage->references, 1u);
        storage->length = len;
        memcpy(storage->bytes, bytes, len);
        cetta_text_end(storage->bytes, len);
        Atom *value = atom_string_retain_storage(a, &temp, storage);
        atom_string_storage_release(storage);
        return value;
    }
    Atom *at = arena_alloc(a, sizeof(Atom));
    if (!at) return NULL;
    *at = (Atom){0};
    at->kind = temp.kind;
    at->flags = temp.flags;
    at->var_id = temp.var_id;
    at->symbol_number = SYMBOL_ID_NONE;
    at->arena_id = a->identity;
    at->hash_cache = 0;
    at->structural_facts = temp.structural_facts;
    at->ground.gkind = temp.ground.gkind;
    at->ground.slen = temp.ground.slen;
    at->name_key = NULL;
    char *copy = arena_alloc(a, len + 1u);
    if (!copy) return NULL;
    if (len)
        memcpy(copy, bytes, len);
    copy[len] = '\0';
    at->ground.sval = copy;
    return at;
}

Atom *atom_string(Arena *a, const char *val) {
    return atom_string_n(a, val, val ? strlen(val) : 0u);
}

CettaByteFragment *atom_string_fragment(const Atom *atom) {
    if (!atom || atom->kind != ATOM_GROUNDED || atom->ground.gkind != GV_STRING)
        return NULL;
    if (atom->structural_facts & ATOM_STRUCTURAL_STRING_STORAGE) {
        AtomStringStorage *storage = ((const RetainedStringAtom *)atom)->storage;
        atom_string_storage_retain(storage);
        return cetta_fragment_borrow(atom->ground.sval, atom->ground.slen, storage,
                                     atom_string_storage_release);
    }
    return cetta_fragment_copy(atom->ground.sval, atom->ground.slen);
}

#ifdef CETTA_TEST_HOOKS
size_t atom_string_storage_references_test(const Atom *atom) {
    if (!atom || atom->kind != ATOM_GROUNDED || atom->ground.gkind != GV_STRING ||
        !(atom->structural_facts & ATOM_STRUCTURAL_STRING_STORAGE))
        return 0u;
    return atomic_load_explicit(&((const RetainedStringAtom *)atom)->storage->references,
                                memory_order_acquire);
}
#endif

bool atom_expr_allocation_bound(CettaExprLen length, size_t *bytes_out) {
    if (length > (SIZE_MAX - sizeof(Atom)) / sizeof(Atom *))
        return false;
    return arena_allocation_size(sizeof(Atom) + (size_t)length * sizeof(Atom *), bytes_out);
}

/* A list pattern whose rest is itself a list or a list pattern is the one list
 * they spell together: [x... | [y...]] is [x..., y...].  Construction keeps
 * that normal form, so substitution into a rest never leaves a nested one. */
static bool atom_list_rest_parts_splice(Atom *const *elems, CettaExprLen len,
                                        uint32_t structural_facts) {
    return (structural_facts & ATOM_STRUCTURAL_HAS_OPEN_LIST) != 0u &&
           len >= 3u && elems &&
           atom_is_internal_tag(elems[0], CETTA_INTERNAL_TAG_LIST_REST) &&
           (atom_is_list(elems[len - 1u]) || atom_is_list_rest(elems[len - 1u]));
}

/* An expression in an arena that interns nothing, with its summary. */
#if CETTA_BUILD_WITH_DECODE_EPOCH_CHECKS
/* Report a long-lived arena that receives a decoded copy as a child
 * (term_universe.h: static storage copies such a child instead). */
extern bool term_universe_identity_is_decoded(uint32_t identity)
    __attribute__((weak));
static void atom_decode_epoch_check(const Arena *a, Atom *const *elems,
                                    CettaExprLen len) {
    if (!a || a->runtime_kind != CETTA_ARENA_RUNTIME_KIND_PERSISTENT ||
        !term_universe_identity_is_decoded || !elems)
        return;
    for (CettaExprLen i = 0u; i < len; i++) {
        if (elems[i] && term_universe_identity_is_decoded(elems[i]->arena_id)) {
            static _Atomic unsigned reported;
            if (atomic_fetch_add(&reported, 1u) < 8u) {
                fprintf(stderr, "[decode-epoch-check] persistent atom shares a decoded copy\n");
                void *frames[24];
                int count = backtrace(frames, 24);
                backtrace_symbols_fd(frames, count, 2);
            }
            return;
        }
    }
}
#else
#define atom_decode_epoch_check(a, elems, len) ((void)0)
#endif

static inline __attribute__((always_inline)) Atom *atom_expr_build(
    Arena *a, Atom **elems, CettaExprLen len, uint32_t flags,
    uint32_t structural_facts, VarId var_id) {
    atom_decode_epoch_check(a, elems, len);
    size_t elems_bytes = (size_t)len * sizeof(Atom *);
    if (elems_bytes > SIZE_MAX - sizeof(Atom))
        cetta_oom(SIZE_MAX);
    Atom *at = arena_alloc(a, sizeof(Atom) + elems_bytes);
    if (!at) return NULL;
    *at = (Atom){
        .kind = ATOM_EXPR,
        .flags = flags,
        .var_id = var_id,
        .symbol_number = SYMBOL_ID_NONE,
        .arena_id = a->identity,
        .structural_facts = structural_facts,
        .expr = {
            .len = len,
            .elems = elems_bytes ? (Atom **)(at + 1) : NULL,
        },
    };
    if (elems && elems_bytes > 0) {
        Atom **copy = at->expr.elems;
        if (len <= 4u) {
            for (CettaExprLen i = 0; i < len; i++)
                copy[i] = elems[i];
        } else {
            memcpy(copy, elems, elems_bytes);
        }
    }
    return at;
}

/* atom_expr in an arena that interns nothing, at a constant length: the same
 * fold, with the children's summary kept in registers. GENERATIONAL, a constant
 * too, says whether the arena has an older generation. */
static inline __attribute__((always_inline)) Atom *atom_expr_small(
    Arena *a, Atom **elems, CettaExprLen len, bool generational) {
    uint32_t structural_facts = 0u;
    uint32_t flags = atom_flags_fold(
        a->identity, generational ? a->older_identity : 0u, generational,
        elems, len, &structural_facts);
    if (len >= 2u && atom_list_rest_parts_splice(elems, len, structural_facts))
        return atom_list_with_rest(a, elems + 1, len - 2u, elems[len - 1u]);
    VarId var_id = atom_single_variable_id_of(flags, elems, len);
    return atom_expr_build(a, elems, len, flags, structural_facts, var_id);
}

void atom_expr_head_init(AtomExprHead *out, const Atom *head) {
    *out = (AtomExprHead){
        .flags = head->flags,
        .structural_facts = head->structural_facts,
        .arena_id = head->arena_id,
        .open = (head->flags & ATOM_FLAG_ARENA_CLOSED) == 0u,
        .adjusts = atom_summary_head_adjusts((Atom *)head),
    };
}

/* atom_expr_small with the head's part of the fold given: beginning the fold
 * from the state adding the head leaves (atom_summary_begin_ids then
 * atom_summary_add_ids of the head) and finishing it with no head to adjust
 * computes what atom_expr_small computes for a head that adjusts nothing. */
static inline __attribute__((always_inline)) Atom *atom_expr_headed_small(
    Arena *a, const AtomExprHead *head, Atom **elems, CettaExprLen len,
    bool generational) {
    const uint32_t generation = ATOM_STRUCTURAL_FACTS_VALID |
                                ATOM_STRUCTURAL_GENERATION_CLOSED;
    const bool open = head->open |
        ((head->arena_id != 0u) & (head->arena_id != a->identity));
    AtomChildrenSummary summary = {
        .any_flags = head->flags,
        .all_flags = head->flags,
        .any_facts = head->structural_facts,
        .all_facts = head->structural_facts,
        .arena_id = a->identity,
        .older_id = generational ? a->older_identity : 0u,
        .closed = !open,
        .generation_closed = generational &&
            (!open || ((head->arena_id == a->identity ||
                        head->arena_id == a->older_identity) &&
                       (!head->open ||
                        (head->structural_facts & generation) == generation))),
        .owner_closed = !open ||
            ((head->arena_id == 0u || head->arena_id == a->identity) &&
             (head->structural_facts & (ATOM_STRUCTURAL_FACTS_VALID |
                                       ATOM_STRUCTURAL_OWNER_CLOSED)) ==
                 (ATOM_STRUCTURAL_FACTS_VALID | ATOM_STRUCTURAL_OWNER_CLOSED)),
    };
    for (CettaExprIndex i = 1u; i < len; i++)
        atom_summary_add_ids(&summary, generational, elems[i]);
    uint32_t structural_facts = 0u;
    uint32_t flags = atom_summary_finish(
        &summary, generational, NULL, &structural_facts);
    if (len >= 2u && atom_list_rest_parts_splice(elems, len, structural_facts))
        return atom_list_with_rest(a, elems + 1, len - 2u, elems[len - 1u]);
    VarId var_id = atom_single_variable_id_of(flags, elems, len);
    return atom_expr_build(a, elems, len, flags, structural_facts, var_id);
}

/* atom_expr_headed of elements passed one by one, for the lengths a
 * constructor of up to three arguments has. */
Atom *atom_expr_headed2(Arena *a, const AtomExprHead *head, Atom *head_atom,
                        Atom *first) {
    Atom *elems[2] = {head_atom, first};
    if (!head->adjusts && !a->hashcons)
        return a->older_identity == 0u
            ? atom_expr_headed_small(a, head, elems, 2u, false)
            : atom_expr_headed_small(a, head, elems, 2u, true);
    return atom_expr(a, elems, 2u);
}

Atom *atom_expr_headed3(Arena *a, const AtomExprHead *head, Atom *head_atom,
                        Atom *first, Atom *second) {
    Atom *elems[3] = {head_atom, first, second};
    if (!head->adjusts && !a->hashcons)
        return a->older_identity == 0u
            ? atom_expr_headed_small(a, head, elems, 3u, false)
            : atom_expr_headed_small(a, head, elems, 3u, true);
    return atom_expr(a, elems, 3u);
}

Atom *atom_expr_headed4(Arena *a, const AtomExprHead *head, Atom *head_atom,
                        Atom *first, Atom *second, Atom *third) {
    Atom *elems[4] = {head_atom, first, second, third};
    if (!head->adjusts && !a->hashcons)
        return a->older_identity == 0u
            ? atom_expr_headed_small(a, head, elems, 4u, false)
            : atom_expr_headed_small(a, head, elems, 4u, true);
    return atom_expr(a, elems, 4u);
}

Atom *atom_expr_headed(Arena *a, const AtomExprHead *head, Atom **elems,
                       CettaExprLen len) {
    if (!head->adjusts && !a->hashcons && elems) {
        const bool generational = a->older_identity != 0u;
        switch (len) {
        case 1u:
            return generational ? atom_expr_headed_small(a, head, elems, 1u, true)
                                : atom_expr_headed_small(a, head, elems, 1u, false);
        case 2u:
            return generational ? atom_expr_headed_small(a, head, elems, 2u, true)
                                : atom_expr_headed_small(a, head, elems, 2u, false);
        case 3u:
            return generational ? atom_expr_headed_small(a, head, elems, 3u, true)
                                : atom_expr_headed_small(a, head, elems, 3u, false);
        case 4u:
            return generational ? atom_expr_headed_small(a, head, elems, 4u, true)
                                : atom_expr_headed_small(a, head, elems, 4u, false);
        default:
            break;
        }
    }
    return atom_expr(a, elems, len);
}

bool atom_expr_borrowed_view_init(AtomExprBorrowedView *out,
                                  Atom **elems, CettaExprLen len) {
    if (!out || (len != 0u && !elems))
        return false;
    for (CettaExprIndex index = 0u; index < len; index++)
        if (!elems[index])
            return false;
    uint32_t facts = 0u;
    uint32_t flags = atom_flags_from_children(0u, 0u, elems, len, &facts);
    /* Splicing a LIST/rest representation needs a constructed value. */
    if (atom_list_rest_parts_splice(elems, len, facts))
        return false;
    flags &= ~(ATOM_FLAG_ARENA_CLOSED | ATOM_FLAG_HASHCONS_ELIGIBLE);
    facts &= ~(ATOM_STRUCTURAL_OWNER_CLOSED |
               ATOM_STRUCTURAL_GENERATION_CLOSED | ATOM_STRUCTURAL_FRONT_SLACK |
               ATOM_STRUCTURAL_GROWING);
    out->root = (Atom){
        .kind = ATOM_EXPR, .flags = flags, .structural_facts = facts,
        .var_id = atom_single_variable_id_of(flags, elems, len),
        .symbol_number = SYMBOL_ID_NONE, .expr = {.elems = elems, .len = len},
    };
    return true;
}

/* The origin is written first and the expression built at once after it:
 * an expression this arena places right after the origin is the view, and
 * names the entry; one placed elsewhere (a new block, an interned atom) does
 * not, and the origin's bytes stay unused. */
Atom *atom_expr_with_origin(Arena *a, Atom **elems, CettaExprLen len,
                            const AtomStoredOrigin *origin) {
    AtomStoredOrigin *slot = arena_alloc(a, sizeof(*slot));
    Atom *view = atom_expr(a, elems, len);
    if (view && slot && origin && (void *)(slot + 1) == (void *)view &&
        view->kind == ATOM_EXPR && view->expr.len == len &&
        view->arena_id == a->identity) {
        *slot = *origin;
        view->flags |= ATOM_FLAG_STORED_ORIGIN;
    }
    return view;
}

Atom *atom_expr(Arena *a, Atom **elems, CettaExprLen len) {
    if (!a->hashcons && elems) {
        const bool generational = a->older_identity != 0u;
        switch (len) {
        case 1u:
            return generational ? atom_expr_small(a, elems, 1u, true)
                                : atom_expr_small(a, elems, 1u, false);
        case 2u:
            return generational ? atom_expr_small(a, elems, 2u, true)
                                : atom_expr_small(a, elems, 2u, false);
        case 3u:
            return generational ? atom_expr_small(a, elems, 3u, true)
                                : atom_expr_small(a, elems, 3u, false);
        case 4u:
            return generational ? atom_expr_small(a, elems, 4u, true)
                                : atom_expr_small(a, elems, 4u, false);
        default:
            break;
        }
    }
    size_t elems_bytes = 0;
    if (len > 0 && !cetta_expr_len_mul_fits_size(len, sizeof(Atom *)))
        cetta_oom(SIZE_MAX);
    elems_bytes = (size_t)len * sizeof(Atom *);
    uint32_t structural_facts = 0u;
    uint32_t flags = atom_flags_from_children(
        a->identity, a->older_identity, elems, len, &structural_facts);
    if (len >= 2u && atom_list_rest_parts_splice(elems, len, structural_facts))
        return atom_list_with_rest(a, elems + 1, len - 2u, elems[len - 1u]);
    VarId var_id = atom_single_variable_id_of(flags, elems, len);
    /* An arena that interns nothing takes the expression as built:
     * atom_maybe_hashcons would decline it. */
    if (!a->hashcons)
        return atom_expr_build(a, elems, len, flags, structural_facts, var_id);
    Atom temp = {0};
    temp.kind = ATOM_EXPR;
    temp.flags = flags;
    temp.structural_facts = structural_facts;
    temp.var_id = var_id;
    temp.arena_id = a->identity;
    temp.hash_cache = 0;
    temp.expr.len = len;
    temp.expr.elems = elems;
    Atom *shared = atom_maybe_hashcons(a, &temp);
    if (shared) return shared;
    atom_decode_epoch_check(a, elems, len);
    if (elems_bytes > SIZE_MAX - sizeof(Atom))
        cetta_oom(SIZE_MAX);
    /* The expression header and its immutable child vector have exactly the
     * same arena lifetime.  Keep them in one allocation so construction and
     * copying do not pay two allocator traversals per expression node. */
    Atom *at = arena_alloc(a, sizeof(Atom) + elems_bytes);
    if (!at) return NULL;
    at->kind = temp.kind;
    at->flags = temp.flags;
    at->var_id = temp.var_id;
    at->symbol_number = SYMBOL_ID_NONE;
    at->arena_id = a->identity;
    at->name_key = NULL;
    at->hash_cache = 0;
    at->structural_facts = temp.structural_facts;
    at->expr.len = len;
    at->expr.elems = elems_bytes ? (Atom **)(at + 1) : NULL;
    if (elems && elems_bytes > 0) memcpy(at->expr.elems, elems, elems_bytes);
    return at;
}

/* How far a suffix view looks for its single variable when its list had
 * several (atom_expr_suffix). */
enum { ATOM_SUFFIX_VARIABLE_SCAN = 16u };

/* Whether `child` is closed for arena `arena_id`, as the closure fold asks. */
static bool atom_summary_closed_child(const Atom *child, uint32_t arena_id) {
    return child &&
        (child->flags & ATOM_FLAG_ARENA_CLOSED) != 0u &&
        (child->arena_id == 0u || child->arena_id == arena_id);
}

/* Whether an expression's element vector is storage of the expression's own
 * arena: global storage, a vector allocated with its header, or a buffer
 * with front slack, which only its arena's constructors allocate.  A suffix
 * view shares its list's vector wherever that lives, so a view's header
 * arena says nothing about its vector. */
static bool atom_expr_vector_in_own_arena(const Atom *expression) {
    return expression->arena_id == 0u ||
           expression->expr.elems == (Atom **)(expression + 1) ||
           (expression->structural_facts & ATOM_STRUCTURAL_FRONT_SLACK) != 0u;
}

static Atom *atom_expr_suffix_in(Arena *a, Atom *expression,
                                 CettaExprLen offset, bool kept) {
    if (!a || !expression || expression->kind != ATOM_EXPR ||
        offset > expression->expr.len)
        return NULL;
    CettaExprLen len = expression->expr.len - offset;
    Atom **elems = len > 0u ? expression->expr.elems + offset : NULL;
    /* An arena that interns its expressions takes the interned copy, and
     * storage the suffix could outlive is copied: storage in the arena, in
     * its older generation, never released, or kept by the caller is
     * shared. */
    const bool elsewhere =
        expression->arena_id != a->identity && expression->arena_id != 0u;
    const bool older = elsewhere && a->older_identity != 0u &&
        expression->arena_id == a->older_identity;
    if (len == 0u || a->hashcons || (elsewhere && !older && !kept))
        return atom_expr(a, elems, len);
    Atom *suffix = arena_alloc(a, sizeof(Atom));
    if (!suffix) return NULL;
    *suffix = (Atom){
        .kind = ATOM_EXPR,
        .var_id = VAR_ID_NONE,
        .symbol_number = SYMBOL_ID_NONE,
        .arena_id = a->identity,
        .expr = {
            .elems = elems,
            .len = len,
        },
    };
    /* The suffix's summary is the list's, bit by bit: a bit the departed
     * elements did not hold, or held with every other element, is the
     * list's; a bit a departed element held is the suffix's when a
     * remaining element holds it, and a bit that
     * every element must hold, which a departed element lacked, is the
     * suffix's when no remaining element lacks it.  A scan of the suffix
     * settles only those bits and stops at the first element that settles
     * the last of them, so a walk by suffixes scans each gap between two
     * holders of a bit once.  A list whose own head adjusts its summary, or
     * whose facts are not all known, is folded afresh. */
    uint32_t departed_any = 0u;
    uint32_t departed_lacks = 0u;
    uint32_t departed_facts = 0u;
    uint32_t departed_lacks_facts = 0u;
    bool departed_known = true;
    /* A list of another arena is closed there at most, so its view counts
     * as open here, and is admitted by the generations when the list is
     * closed in the older one.  Neither answer looks at the elements that
     * remain, so one list can be taken apart any number of times. */
    bool closure_inherits = true;
    bool generation_inherits = true;
    bool owner_inherits = true;
    for (CettaExprIndex index = 0u; index < offset; index++) {
        Atom *departed = expression->expr.elems[index];
        if (!departed) {
            departed_known = false;
            break;
        }
        departed_any |= departed->flags;
        departed_lacks |= ~departed->flags;
        departed_facts |= departed->structural_facts;
        departed_lacks_facts |= ~departed->structural_facts;
        closure_inherits = closure_inherits &&
            atom_summary_closed_child(departed, a->identity);
        generation_inherits = generation_inherits &&
            atom_generation_admits(a->identity, a->older_identity, departed);
        owner_inherits = owner_inherits &&
            atom_graph_is_owner_closed_for_arena(a, departed);
    }
    /* A symbolic term is one whose every element is, and so an exact one:
     * a fact the suffix holds when no remaining element lacks it, as a
     * required flag. */
    const uint32_t facts_all = ATOM_STRUCTURAL_OF_EVERY_CHILD;
    const uint32_t facts_any = ~(ATOM_STRUCTURAL_FACTS_VALID |
                                 ATOM_STRUCTURAL_GENERATION_CLOSED |
                                 ATOM_STRUCTURAL_OWNER_CLOSED |
                                 ATOM_STRUCTURAL_FRONT_SLACK |
                                 ATOM_STRUCTURAL_GROWING |
                                 ATOM_STRUCTURAL_HE_EVALUATED_THROUGHOUT |
                                 facts_all);
    const uint32_t owner_evidence = ATOM_STRUCTURAL_FACTS_VALID |
                                    ATOM_STRUCTURAL_OWNER_CLOSED;
    if (departed_known &&
        !atom_summary_head_adjusts(expression->expr.elems[0]) &&
        (expression->structural_facts & ATOM_STRUCTURAL_FACTS_VALID) != 0u) {
        uint32_t flags = expression->flags &
                         ~(ATOM_FLAG_HE_EVALUATED | ATOM_FLAG_STORED_ORIGIN);
        /* A new expression: an evaluated mark is not inherited. */
        uint32_t facts = expression->structural_facts &
                         ~(ATOM_STRUCTURAL_GENERATION_CLOSED |
                           ATOM_STRUCTURAL_OWNER_CLOSED |
                           ATOM_STRUCTURAL_FRONT_SLACK |
                           ATOM_STRUCTURAL_GROWING |
                           ATOM_STRUCTURAL_HE_EVALUATED_THROUGHOUT);
        uint32_t find_any = departed_any & flags & ATOM_SUMMARY_INHERITED;
        uint32_t find_facts = departed_facts & facts & facts_any;
        uint32_t find_all = departed_lacks & ~flags & ATOM_SUMMARY_REQUIRED;
        uint32_t find_all_facts = departed_lacks_facts & ~facts & facts_all;
        for (CettaExprIndex index = 0u;
             (find_any | find_facts | find_all | find_all_facts) != 0u &&
             index < len;
             index++) {
            const Atom *child = elems[index];
            find_any &= ~child->flags;
            find_facts &= ~child->structural_facts;
            find_all &= child->flags;
            find_all_facts &= child->structural_facts;
        }
        flags &= ~find_any;
        facts &= ~find_facts;
        flags |= find_all;
        facts |= find_all_facts;
        flags = atom_summary_head_adjust(elems[0], flags);
        if (elsewhere) {
            flags &= ~ATOM_FLAG_ARENA_CLOSED;
        } else if (!closure_inherits) {
            /* A departed child was open for the arena, so closure is folded
             * afresh, up to the first open child that remains.  Each child
             * ends at most one such fold over a walk by suffixes. */
            flags |= ATOM_FLAG_ARENA_CLOSED;
            for (CettaExprIndex index = 0u; index < len; index++) {
                if (!atom_summary_closed_child(elems[index], a->identity)) {
                    flags &= ~ATOM_FLAG_ARENA_CLOSED;
                    break;
                }
            }
        }
        /* The generation bit asks every child the view keeps to be admitted
         * by the view's arena.  When the departed children are, the
         * parent's answer is the view's: a parent in that arena gives its
         * own, and a parent in the older generation, which has none of its
         * own, is admitted exactly when it is closed there.  Otherwise the
         * bit is folded afresh up to the first child not admitted, as the
         * closure bit is. */
        if (a->older_identity != 0u &&
            (flags & ATOM_FLAG_ARENA_CLOSED) == 0u) {
            bool generation = true;
            if (elsewhere) {
                generation = older &&
                    (expression->flags & ATOM_FLAG_ARENA_CLOSED) != 0u;
            } else if (generation_inherits) {
                generation = expression->arena_id == a->identity
                    ? atom_generation_closed(expression)
                    : (expression->flags & ATOM_FLAG_ARENA_CLOSED) != 0u;
            } else {
                for (CettaExprIndex index = 0u; index < len; index++) {
                    if (!atom_generation_admits(
                            a->identity, a->older_identity, elems[index])) {
                        generation = false;
                        break;
                    }
                }
            }
            if (generation)
                facts |= ATOM_STRUCTURAL_GENERATION_CLOSED;
        }
        /* The view shares its list's element vector, which may belong to
         * the older generation even when the list's header is here: a view
         * of a view keeps borrowing it, and dropping children never moves
         * it.  So the evidence is inherited from a list in this arena and
         * recomputed from the remaining children only when the list's
         * vector is its own arena's storage and a departed child had none:
         * otherwise a remaining child has none either. */
        if ((flags & ATOM_FLAG_ARENA_CLOSED) == 0u && !elsewhere) {
            bool owner_closed =
                (expression->structural_facts & owner_evidence) == owner_evidence;
            if (!owner_closed && !owner_inherits &&
                atom_expr_vector_in_own_arena(expression)) {
                owner_closed = true;
                for (CettaExprIndex index = 0u; index < len; index++) {
                    if (!atom_graph_is_owner_closed_for_arena(a, elems[index])) {
                        owner_closed = false;
                        break;
                    }
                }
            }
            if (owner_closed)
                facts |= ATOM_STRUCTURAL_OWNER_CLOSED;
        }
        suffix->flags = flags;
        suffix->structural_facts = facts;
        /* The suffix's variables are among the list's: the list's single
         * variable is the suffix's when the suffix has one, and a list with
         * several whose departed elements held none leaves several.  Where a
         * departed element held some, the suffix may keep one: a short scan
         * decides it when the suffix is short or shows two variables early,
         * and none otherwise stands for several or unknown, which every
         * reader of the summary treats as a subterm to walk. */
        VarId var_id = VAR_ID_NONE;
        if ((flags & ATOM_FLAG_HAS_VARS) != 0u) {
            var_id = expression->var_id;
            if (var_id_is_none(var_id) &&
                (departed_any & ATOM_FLAG_HAS_VARS) != 0u) {
                VarId single = VAR_ID_NONE;
                bool several = false;
                CettaExprIndex index = 0u;
                for (; index < len && index < ATOM_SUFFIX_VARIABLE_SCAN;
                     index++) {
                    const Atom *child = elems[index];
                    if ((child->flags & ATOM_FLAG_HAS_VARS) == 0u)
                        continue;
                    VarId child_single = atom_single_variable_id(child);
                    if (var_id_is_none(child_single) ||
                        (!var_id_is_none(single) && !var_id_eq(single, child_single))) {
                        several = true;
                        break;
                    }
                    single = child_single;
                }
                var_id = !several && index == len ? single : VAR_ID_NONE;
            }
        }
        suffix->var_id = var_id;
    } else {
        suffix->flags = atom_flags_from_children(
            a->identity, a->older_identity, elems, len,
            &suffix->structural_facts);
        /* The fold sees the children, not the vector they sit in: the
         * evidence stands only where the list vouches for that vector, and
         * closure over another arena's vector only across the generations,
         * as in the inherited summary above. */
        if (elsewhere) {
            const bool admitted = older && atom_generation_closed(suffix);
            suffix->flags &= ~ATOM_FLAG_ARENA_CLOSED;
            suffix->structural_facts &= ~(ATOM_STRUCTURAL_OWNER_CLOSED |
                                          ATOM_STRUCTURAL_GENERATION_CLOSED);
            if (admitted)
                suffix->structural_facts |= ATOM_STRUCTURAL_GENERATION_CLOSED;
        } else if ((expression->structural_facts & owner_evidence) !=
                       owner_evidence &&
                   !atom_expr_vector_in_own_arena(expression)) {
            suffix->structural_facts &= ~ATOM_STRUCTURAL_OWNER_CLOSED;
        }
        suffix->var_id = atom_single_variable_id_of(
            suffix->flags, elems, len);
    }
    return suffix;
}

Atom *atom_expr_suffix(Arena *a, Atom *expression, CettaExprLen offset) {
    return atom_expr_suffix_in(a, expression, offset, false);
}

Atom *atom_expr_suffix_kept(Arena *a, Atom *expression, CettaExprLen offset) {
    return atom_expr_suffix_in(a, expression, offset, true);
}

Atom *atom_expr_view_rehome(Arena *a, const Atom *view, Atom **elems) {
    if (!a || !view || !elems || view->kind != ATOM_EXPR ||
        view->expr.len == 0u || a->hashcons)
        return NULL;
    Atom *header = arena_alloc(a, sizeof(Atom));
    if (!header)
        return NULL;
    *header = (Atom){
        .kind = ATOM_EXPR,
        /* Relocated storage may contain renamed cells. Keep variable
         * support unknown and do not inherit a hash of the old identities. */
        .flags = view->flags &
                 ~(ATOM_FLAG_ARENA_CLOSED | ATOM_FLAG_STORED_ORIGIN),
        .var_id = VAR_ID_NONE,
        .symbol_number = SYMBOL_ID_NONE,
        .arena_id = a->identity,
        .hash_cache = 0u,
        .structural_facts = view->structural_facts &
            ~(ATOM_STRUCTURAL_GENERATION_CLOSED | ATOM_STRUCTURAL_OWNER_CLOSED |
              ATOM_STRUCTURAL_FRONT_SLACK | ATOM_STRUCTURAL_GROWING |
              ATOM_STRUCTURAL_HE_EVALUATED_THROUGHOUT),
        .expr = {
            .elems = elems,
            .len = view->expr.len,
        },
    };
    return header;
}

/* The lowest slot of a buffer with front slack.  It is never free, so a view
 * whose next slot down holds it has no room to claim. */
static const Atom atom_front_slack_floor;

/* The singleton-variable summary of two summaries folded together. */
static VarId atom_single_variable_join(const Atom *left, const Atom *right) {
    bool left_vars = (left->flags & ATOM_FLAG_HAS_VARS) != 0u;
    bool right_vars = (right->flags & ATOM_FLAG_HAS_VARS) != 0u;
    if (!left_vars)
        return right_vars ? atom_single_variable_id(right) : VAR_ID_NONE;
    if (!right_vars)
        return atom_single_variable_id(left);
    VarId single = atom_single_variable_id(left);
    return var_id_eq(single, atom_single_variable_id(right)) ? single : VAR_ID_NONE;
}

/* `older`: the list's buffer lies in an older generation than `a`, whose
 * owner has recorded the free slot that `head` takes. */
static inline __attribute__((always_inline)) Atom *atom_expr_prepend_in(
    Arena *a, Atom *head, Atom *list, const bool older) {
    if (!a || !head || !list || list->kind != ATOM_EXPR)
        return NULL;
    CettaExprLen len = list->expr.len;
    if (len == UINT64_MAX)
        cetta_oom(SIZE_MAX);
    CettaExprLen count = len + 1u;
    if (a->hashcons) {
        /* An interning arena shares expressions, so none has room of its
         * own. */
        if (!cetta_expr_len_mul_fits_size(count, sizeof(Atom *)))
            cetta_oom(SIZE_MAX);
        Atom **joined = cetta_malloc((size_t)count * sizeof(Atom *));
        joined[0] = head;
        if (len > 0u)
            memcpy(joined + 1u, list->expr.elems, (size_t)len * sizeof(Atom *));
        Atom *interned = atom_expr(a, joined, count);
        free(joined);
        return interned;
    }

    /* The list starts at its buffer's front exactly when the slot below it
     * is free (PrefixBuffer.claimable_iff_free_below); claiming it lowers the
     * front, and no view of the buffer ever reads that slot again. */
    Atom **elems = NULL;
    const bool here = list->arena_id == a->identity;
    if (older ||
        ((list->structural_facts & ATOM_STRUCTURAL_FRONT_SLACK) != 0u &&
         here && len > 0u && list->expr.elems[-1] == NULL)) {
        elems = list->expr.elems - 1;
        elems[0] = head;
    } else {
        /* A fresh buffer: the floor, as many free slots as the new list is
         * long, then the new list (PrefixBuffer.fresh_packed). */
        if (count > (UINT64_MAX - 1u) / 2u ||
            !cetta_expr_len_mul_fits_size(2u * count + 1u, sizeof(Atom *)))
            cetta_oom(SIZE_MAX);
        Atom **buffer = arena_alloc(
            a, (size_t)(2u * count + 1u) * sizeof(Atom *));
        buffer[0] = (Atom *)&atom_front_slack_floor;
        memset(buffer + 1u, 0, (size_t)count * sizeof(Atom *));
        elems = buffer + 1u + count;
        elems[0] = head;
        if (len > 0u)
            memcpy(elems + 1u, list->expr.elems, (size_t)len * sizeof(Atom *));
    }

    Atom *at = arena_alloc(a, sizeof(Atom));
    if (!at) return NULL;
    *at = (Atom){
        .kind = ATOM_EXPR,
        .var_id = VAR_ID_NONE,
        .symbol_number = SYMBOL_ID_NONE,
        .arena_id = a->identity,
        .expr = {
            .elems = elems,
            .len = count,
        },
    };
    const uint32_t generation = ATOM_STRUCTURAL_FACTS_VALID |
                                ATOM_STRUCTURAL_GENERATION_CLOSED;
    const uint32_t front = older ? ATOM_STRUCTURAL_GROWING
        : ATOM_STRUCTURAL_FRONT_SLACK |
              (list->structural_facts & ATOM_STRUCTURAL_GROWING);
    /* A list of the older generation is folded as well as one of this
     * arena, except for its closure, which is of that generation. */
    bool list_folded = len > 0u && (here || older) &&
        !atom_summary_head_adjusts(list->expr.elems[0]) &&
        (list->structural_facts & ATOM_STRUCTURAL_FACTS_VALID) != 0u &&
        (head->structural_facts & ATOM_STRUCTURAL_FACTS_VALID) != 0u;
    if (list_folded) {
        /* The list's summary is its fold, since its head adjusts nothing;
         * the new head steps onto it and then adjusts it
         * (TailSummary.summary_prepend). */
        uint32_t flags = list->flags &
                         ~(ATOM_FLAG_HE_EVALUATED | ATOM_FLAG_STORED_ORIGIN);
        /* A new expression: an evaluated mark is not inherited. */
        flags |= head->flags & ATOM_SUMMARY_INHERITED;
        flags &= head->flags | ~ATOM_SUMMARY_REQUIRED;
        bool head_closed = atom_summary_closed_child(head, a->identity);
        if (!head_closed || !here)
            flags &= ~ATOM_FLAG_ARENA_CLOSED;
        flags = atom_summary_head_adjust(head, flags);
        /* The facts are the list's and the head's, as a fold gives them:
         * a string's storage stays with the string, and the term is
         * symbolic, or exact, only when the head and every element of the
         * list are. */
        uint32_t facts =
            (list->structural_facts & ~(ATOM_STRUCTURAL_GENERATION_CLOSED |
                                        ATOM_STRUCTURAL_OWNER_CLOSED |
                                        ATOM_STRUCTURAL_FRONT_SLACK |
                                        ATOM_STRUCTURAL_GROWING |
                                        ATOM_STRUCTURAL_HE_EVALUATED_THROUGHOUT)) |
            (head->structural_facts & ~(ATOM_STRUCTURAL_FACTS_VALID |
                                        ATOM_STRUCTURAL_GENERATION_CLOSED |
                                        ATOM_STRUCTURAL_OWNER_CLOSED |
                                        ATOM_STRUCTURAL_FRONT_SLACK |
                                        ATOM_STRUCTURAL_GROWING |
                                        ATOM_STRUCTURAL_STRING_STORAGE |
                                        ATOM_STRUCTURAL_PETTA_PARTIAL_EVIDENCE |
                                        ATOM_STRUCTURAL_HE_EVALUATED_THROUGHOUT));
        facts &= ~ATOM_STRUCTURAL_OF_EVERY_CHILD |
                 (list->structural_facts & head->structural_facts);
        if ((flags & ATOM_FLAG_ARENA_CLOSED) == 0u &&
            atom_graph_is_owner_closed_for_arena(a, list) &&
            atom_graph_is_owner_closed_for_arena(a, head))
            facts |= ATOM_STRUCTURAL_OWNER_CLOSED;
        /* Every child is admitted by the generations when the list's are,
         * which its closure or its own generation bit says, and the head is
         * too. */
        if (a->older_identity != 0u && here &&
            (flags & ATOM_FLAG_ARENA_CLOSED) == 0u &&
            ((list->flags & ATOM_FLAG_ARENA_CLOSED) != 0u ||
             (list->structural_facts & generation) == generation) &&
            (head_closed ||
             atom_generation_admits(a->identity, a->older_identity, head)))
            facts |= ATOM_STRUCTURAL_GENERATION_CLOSED;
        at->flags = flags;
        at->structural_facts = facts | front;
        at->var_id = atom_single_variable_join(head, list);
    } else {
        uint32_t facts = 0u;
        at->flags = atom_flags_from_children(
            a->identity, a->older_identity, elems, count, &facts);
        at->structural_facts = facts | front;
        at->var_id = atom_single_variable_id_of(at->flags, elems, count);
    }
    return at;
}

Atom *atom_expr_prepend(Arena *a, Atom *head, Atom *list) {
    return atom_expr_prepend_in(a, head, list, false);
}

Atom *atom_expr_prepend_older(Arena *a, Atom *head, Atom *list) {
    return atom_expr_prepend_in(a, head, list, true);
}

Atom *atom_expr_builder_begin(Arena *a, CettaExprLen len) {
    if (!a)
        return NULL;
    if (len > 0 && !cetta_expr_len_mul_fits_size(len, sizeof(Atom *)))
        cetta_oom(SIZE_MAX);
    size_t elems_bytes = (size_t)len * sizeof(Atom *);
    if (elems_bytes > SIZE_MAX - sizeof(Atom))
        cetta_oom(SIZE_MAX);
    Atom *draft = arena_alloc(a, sizeof(Atom) + elems_bytes);
    if (!draft) return NULL;
    *draft = (Atom){
        .kind = ATOM_EXPR,
        .var_id = VAR_ID_NONE,
        .symbol_number = SYMBOL_ID_NONE,
        .arena_id = a->identity,
        .expr = {
            .elems = elems_bytes ? (Atom **)(draft + 1) : NULL,
            .len = len,
        },
    };
    return draft;
}

Atom *atom_expr_builder_finish(Arena *a, Atom *draft) {
    if (!a || !draft || draft->kind != ATOM_EXPR ||
        draft->arena_id != a->identity)
        return NULL;
    draft->flags = atom_flags_from_children(
        a->identity, a->older_identity, draft->expr.elems, draft->expr.len,
        &draft->structural_facts);
    if (atom_list_rest_parts_splice(draft->expr.elems, draft->expr.len,
                                    draft->structural_facts))
        return atom_list_with_rest(a, draft->expr.elems + 1,
                                   draft->expr.len - 2u,
                                   draft->expr.elems[draft->expr.len - 1u]);
    draft->var_id = atom_single_variable_id_of(
        draft->flags, draft->expr.elems, draft->expr.len);
    draft->hash_cache = 0u;
    Atom *shared = atom_maybe_hashcons(a, draft);
    return shared ? shared : draft;
}

struct AtomExprAssembly {
    Arena *arena;
    Atom *draft, *result;
    AtomChildrenSummary summary;
    uint32_t arena_id, older_id;
    uint64_t reset_epoch, symbol_instance;
    CettaExprIndex position;
    VarId single;
    bool variable_conflict, refused, spliced;
};

static bool atom_expr_assembly_current(const AtomExprAssembly *assembly) {
    return assembly && assembly->arena &&
        assembly->arena->identity == assembly->arena_id &&
        assembly->arena->reset_epoch == assembly->reset_epoch &&
        assembly->arena->older_identity == assembly->older_id &&
        !assembly->arena->hashcons &&
        symbol_table_instance_id(g_symbols) == assembly->symbol_instance;
}

AtomExprAssembly *atom_expr_assembly_new(Arena *arena, CettaExprLen len) {
    if (!arena || arena->hashcons) return NULL;
    AtomExprAssembly *assembly = calloc(1u, sizeof(*assembly));
    if (!assembly) return NULL;
    *assembly = (AtomExprAssembly){.arena = arena, .arena_id = arena->identity,
        .older_id = arena->older_identity, .reset_epoch = arena->reset_epoch,
        .symbol_instance = symbol_table_instance_id(g_symbols),
        .single = VAR_ID_NONE};
    atom_summary_begin_ids(&assembly->summary, arena->identity,
                           arena->older_identity, arena->older_identity != 0u);
    assembly->draft = atom_expr_builder_begin(arena, len);
    if (!assembly->draft) { free(assembly); return NULL; }
    return assembly;
}

bool atom_expr_assembly_append(AtomExprAssembly *assembly, Atom *child) {
    if (!assembly || assembly->result || assembly->refused) return false;
    if (!atom_expr_assembly_current(assembly) || !child ||
        assembly->position >= assembly->draft->expr.len) {
        assembly->refused = true;
        return false;
    }
    assembly->draft->expr.elems[assembly->position++] = child;
    atom_summary_add_ids(&assembly->summary, assembly->older_id != 0u, child);
    if (!assembly->variable_conflict && (child->flags & ATOM_FLAG_HAS_VARS)) {
        VarId one = atom_single_variable_id(child);
        if (var_id_is_none(one) || (!var_id_is_none(assembly->single) &&
                                   !var_id_eq(one, assembly->single))) {
            assembly->variable_conflict = true;
            assembly->single = VAR_ID_NONE;
        } else assembly->single = one;
    }
    return true;
}

static Atom *atom_expr_assembly_finish_with_splicing(AtomExprAssembly *assembly,
        bool allow_splicing) {
    if (!assembly || assembly->refused) return NULL;
    if (!atom_expr_assembly_current(assembly)) { assembly->refused = true; return NULL; }
    if (assembly->result) return allow_splicing || !assembly->spliced ? assembly->result : NULL;
    Atom *draft = assembly->draft;
    if (assembly->position != draft->expr.len) return NULL;
    draft->flags = atom_summary_finish(&assembly->summary,
        assembly->older_id != 0u,
        draft->expr.len ? draft->expr.elems[0] : NULL,
        &draft->structural_facts);
    if (atom_list_rest_parts_splice(draft->expr.elems, draft->expr.len,
                                    draft->structural_facts)) {
        if (!allow_splicing) return NULL;
        assembly->result = atom_list_with_rest(assembly->arena, draft->expr.elems + 1u,
            draft->expr.len - 2u, draft->expr.elems[draft->expr.len - 1u]);
        assembly->spliced = assembly->result != NULL;
        return assembly->result;
    }
    draft->var_id = assembly->single;
    draft->hash_cache = 0u;
    assembly->result = draft;
    return draft;
}

Atom *atom_expr_assembly_finish(AtomExprAssembly *assembly) {
    return atom_expr_assembly_finish_with_splicing(assembly, false);
}

Atom *atom_expr_assembly_finish_splicing(AtomExprAssembly *assembly) {
    return atom_expr_assembly_finish_with_splicing(assembly, true);
}

void atom_expr_assembly_free(AtomExprAssembly *assembly) {
    free(assembly);
}

Atom *atom_expr_shared(Arena *a, Atom **elems, CettaExprLen len) {
    return atom_expr(a, elems, len);
}

/* An expression of `elems` carrying HE's evaluated mark.  It is never
 * interned: it is built outside the hash-cons table, interning admits only a
 * node whose flags are exactly those its children determine, which the mark
 * is not, and an interned node's children are global, which a marked node is
 * not.  Its other summaries are its children's, as for any expression. */
static Atom *atom_he_evaluated_build(Arena *a, Atom **elems,
                                     CettaExprLen len) {
    uint32_t structural_facts = 0u;
    uint32_t flags = atom_flags_from_children(
        a->identity, a->older_identity, elems, len, &structural_facts);
    VarId var_id = atom_single_variable_id_of(flags, elems, len);
    if (structural_facts & ATOM_STRUCTURAL_FACTS_VALID) {
        structural_facts |= ATOM_STRUCTURAL_HAS_HE_EVALUATED;
        bool throughout = true;
        for (CettaExprLen i = 0u; throughout && i < len; i++)
            throughout = !elems[i] || elems[i]->kind != ATOM_EXPR ||
                elems[i]->expr.len == 0u ||
                atom_is_he_evaluated_throughout(elems[i]);
        if (throughout)
            structural_facts |= ATOM_STRUCTURAL_HE_EVALUATED_THROUGHOUT;
    }
    return atom_expr_build(a, elems, len, flags | ATOM_FLAG_HE_EVALUATED,
                           structural_facts, var_id);
}

Atom *atom_he_evaluated_expr(Arena *a, Atom **elems, CettaExprLen len) {
    return a && elems && len ? atom_he_evaluated_build(a, elems, len) : NULL;
}

/* Rebuild metadata from the new children while retaining the source's
 * expression role. Storage and explicit evaluation own role erasure. */
Atom *atom_expr_rebuild(Arena *a,const Atom *source,Atom **children,CettaExprLen len) {
    return source && atom_is_he_evaluated(source) && len
        ?atom_he_evaluated_expr(a,children,len):atom_expr(a,children,len);
}

Atom *atom_he_evaluated_copy(Arena *a, Atom *expression) {
    if (!a || !expression || expression->kind != ATOM_EXPR ||
        expression->expr.len == 0u ||
        (expression->flags & ATOM_FLAG_HE_EVALUATED) != 0u)
        return expression;
    return atom_he_evaluated_build(
        a, expression->expr.elems, expression->expr.len);
}

/* A node the deep mark replaces: an unmarked expression with fields. */
static bool atom_he_deep_mark_needed(const Atom *atom) {
    return atom && atom->kind == ATOM_EXPR && atom->expr.len != 0u &&
        (atom->flags & ATOM_FLAG_HE_EVALUATED) == 0u;
}

typedef struct {
    Atom *source;
    Atom **fields;
    CettaExprIndex next;
    bool changed;
} AtomHeDeepFrame;

typedef struct {
    const Atom **keys;
    Atom **values;
    size_t cap, len;
} AtomHeDeepMemo;

static size_t atom_he_deep_slot(const AtomHeDeepMemo *memo, const Atom *key) {
    size_t slot = ((uintptr_t)key >> 4) * UINT64_C(0x9E3779B97F4A7C15) &
        (memo->cap - 1u);
    while (memo->keys[slot] && memo->keys[slot] != key)
        slot = (slot + 1u) & (memo->cap - 1u);
    return slot;
}

static bool atom_he_deep_memo_put(AtomHeDeepMemo *memo, const Atom *key,
                                  Atom *value) {
    if ((memo->len + 1u) * 2u > memo->cap) {
        size_t cap = memo->cap ? memo->cap * 2u : 64u;
        const Atom **keys = calloc(cap, sizeof(*keys));
        Atom **values = calloc(cap, sizeof(*values));
        if (!keys || !values) {
            free(keys);
            free(values);
            return false;
        }
        AtomHeDeepMemo grown = {keys, values, cap, 0u};
        for (size_t i = 0u; i < memo->cap; i++) {
            if (!memo->keys[i])
                continue;
            size_t slot = atom_he_deep_slot(&grown, memo->keys[i]);
            grown.keys[slot] = memo->keys[i];
            grown.values[slot] = memo->values[i];
            grown.len++;
        }
        free(memo->keys);
        free(memo->values);
        *memo = grown;
    }
    size_t slot = atom_he_deep_slot(memo, key);
    if (!memo->keys[slot])
        memo->len++;
    memo->keys[slot] = key;
    memo->values[slot] = value;
    return true;
}

static Atom *atom_he_deep_memo_get(const AtomHeDeepMemo *memo,
                                   const Atom *key) {
    if (!memo->cap)
        return NULL;
    size_t slot = atom_he_deep_slot(memo, key);
    return memo->keys[slot] ? memo->values[slot] : NULL;
}

/* Post-order over the unmarked nodes, with an explicit stack (a value can be
 * a long chain) and a memo (a value can share a subterm along many paths, and
 * each shared node is marked once). */
Atom *atom_he_evaluated_deep_copy(Arena *a, Atom *value) {
    if (!a || !atom_he_deep_mark_needed(value))
        return value;
    AtomHeDeepFrame *stack = NULL;
    size_t len = 0u, cap = 0u;
    AtomHeDeepMemo memo = {0};
    Atom *result = NULL;
#define ATOM_HE_DEEP_PUSH(atom_) do { \
    if (len == cap) { \
        size_t next_cap = cap ? cap * 2u : 32u; \
        AtomHeDeepFrame *grown = realloc(stack, next_cap * sizeof(*stack)); \
        if (!grown) goto fail; \
        stack = grown; \
        cap = next_cap; \
    } \
    stack[len++] = (AtomHeDeepFrame){ .source = (atom_) }; \
} while (0)
    ATOM_HE_DEEP_PUSH(value);
    while (len) {
        AtomHeDeepFrame *top = &stack[len - 1u];
        Atom *source = top->source;
        if (top->next < source->expr.len) {
            Atom *child = source->expr.elems[top->next];
            Atom *replaced = child;
            if (atom_he_deep_mark_needed(child)) {
                replaced = atom_he_deep_memo_get(&memo, child);
                if (!replaced) {
                    ATOM_HE_DEEP_PUSH(child);
                    continue;
                }
            }
            if (replaced != child && !top->fields) {
                top->fields = malloc((size_t)source->expr.len * sizeof(Atom *));
                if (!top->fields)
                    goto fail;
                memcpy(top->fields, source->expr.elems,
                       (size_t)source->expr.len * sizeof(Atom *));
            }
            if (top->fields)
                top->fields[top->next] = replaced;
            top->changed |= replaced != child;
            top->next++;
            continue;
        }
        Atom *built = atom_he_evaluated_build(
            a, top->fields ? top->fields : source->expr.elems, source->expr.len);
        free(top->fields);
        len--;
        if (!built || !atom_he_deep_memo_put(&memo, source, built))
            goto fail;
        if (!len)
            result = built;
    }
#undef ATOM_HE_DEEP_PUSH
    free(stack);
    free(memo.keys);
    free(memo.values);
    return result;
fail:
    for (size_t i = 0u; i < len; i++)
        free(stack[i].fields);
    free(stack);
    free(memo.keys);
    free(memo.values);
    if (cetta_native_memory_recover && cetta_native_memory_recover())
        return NULL;
    cetta_oom(0u);
}

Atom *atom_expr2(Arena *a, Atom *a1, Atom *a2) {
    Atom *elems[2] = {a1, a2};
    return atom_expr(a, elems, 2);
}

Atom *atom_expr3(Arena *a, Atom *a1, Atom *a2, Atom *a3) {
    Atom *elems[3] = {a1, a2, a3};
    return atom_expr(a, elems, 3);
}

/* ── Special atoms ──────────────────────────────────────────────────────── */

Atom *atom_empty(Arena *a) { return atom_symbol_id(a, g_builtin_syms.empty); }
Atom *atom_unit(Arena *a)  { return atom_expr(a, NULL, 0); }
Atom *atom_true(Arena *a)  { return atom_bool(a, true); }
Atom *atom_false(Arena *a) { return atom_bool(a, false); }

/* ── Type system atoms ──────────────────────────────────────────────────── */

Atom *atom_undefined_type(Arena *a) { return atom_symbol_id(a, g_builtin_syms.undefined_type); }
Atom *atom_atom_type(Arena *a)      { return atom_symbol_id(a, g_builtin_syms.atom); }
Atom *atom_symbol_type(Arena *a)    { return atom_symbol_id(a, g_builtin_syms.symbol); }
Atom *atom_variable_type(Arena *a)  { return atom_symbol_id(a, g_builtin_syms.variable); }
Atom *atom_expression_type(Arena *a){ return atom_symbol_id(a, g_builtin_syms.expression); }
Atom *atom_grounded_type(Arena *a)  { return atom_symbol_id(a, g_builtin_syms.grounded); }
Atom *atom_list_type(Arena *a)      { return atom_symbol_id(a, g_builtin_syms.list_type); }

bool atom_is_generated_space_name(const Atom *atom) {
    return atom && atom->kind == ATOM_GROUNDED &&
           atom->ground.gkind == GV_SPACE && space_generated_name &&
           space_generated_name(atom->ground.ptr, NULL);
}

CettaLanguageId eval_current_language_id(void) CETTA_ATOM_OPTIONAL_IMPORT;

bool he_grounded_operation(SymbolId symbol) CETTA_ATOM_OPTIONAL_IMPORT;

/* In HE a word Hyperon's reader builds a grounded atom for is Grounded, not
 * Symbol: the HE tables know upstream's grounded tokens. A word the library
 * defines by equations, such as `if` or `let`, stays a Symbol. */
bool atom_he_grounded_token(const Atom *atom) {
    return atom && atom->kind == ATOM_SYMBOL && he_grounded_operation &&
           eval_current_language_id &&
           eval_current_language_id() == CETTA_LANGUAGE_HE &&
           he_grounded_operation(atom_symbol_current_id(atom));
}

SymbolId atom_meta_type_id(const Atom *atom) {
    switch (atom->kind) {
    case ATOM_SYMBOL:
        return atom_he_grounded_token(atom) ? g_builtin_syms.grounded
                                            : g_builtin_syms.symbol;
    case ATOM_VAR:      return g_builtin_syms.variable;
    case ATOM_GROUNDED: return g_builtin_syms.grounded;
    case ATOM_EXPR:
        return atom_is_list(atom) || atom_is_list_rest(atom)
                   ? g_builtin_syms.list_type : g_builtin_syms.expression;
    }
    return g_builtin_syms.undefined_type;
}

Atom *get_meta_type(Arena *a, Atom *atom) {
    switch (atom->kind) {
    case ATOM_SYMBOL:   return atom_he_grounded_token(atom) ? atom_grounded_type(a) : atom_symbol_type(a);
    case ATOM_VAR:      return atom_variable_type(a);
    case ATOM_GROUNDED:
        return atom_is_generated_space_name(atom)
            ? atom_symbol_type(a) : atom_grounded_type(a);
    case ATOM_EXPR:
        return atom_is_list(atom) || atom_is_list_rest(atom)
                   ? atom_list_type(a) : atom_expression_type(a);
    }
    return atom_undefined_type(a);
}

bool atom_is_meta_type(Atom *type) {
    return atom_is_symbol_id(type, g_builtin_syms.atom) ||
           atom_is_symbol_id(type, g_builtin_syms.symbol) ||
           atom_is_symbol_id(type, g_builtin_syms.variable) ||
           atom_is_symbol_id(type, g_builtin_syms.expression) ||
           atom_is_symbol_id(type, g_builtin_syms.grounded);
}

bool atom_meta_type_accepts(Arena *a, Atom *formal, Atom *actual) {
    if (atom_is_symbol_id(formal, g_builtin_syms.atom))
        return true;
    if (!atom_is_meta_type(formal))
        return false;
    /* The sequence operations read a list as they read an expression, so a
     * list may stand where an Expression is taken.  Not the converse. */
    if (atom_is_symbol_id(formal, g_builtin_syms.expression) &&
        atom_is_list(actual))
        return true;
    return atom_eq(formal, get_meta_type(a, actual));
}

Atom *atom_error(Arena *a, Atom *source, Atom *message) {
    return atom_expr3(a, atom_symbol_id(a, g_builtin_syms.error), source, message);
}

/* ── Predicates ─────────────────────────────────────────────────────────── */

bool atom_is_symbol_named(Atom *a, const char *name) {
    if (!a || a->kind != ATOM_SYMBOL || !name || !g_symbols) return false;
    const char *spelling = atom_symbol_bytes(a);
    if (!spelling || *spelling != *name) return false;
    uint32_t length = atom_symbol_length(a);
    return strlen(name) == length && memcmp(spelling, name, length) == 0;
}

bool atom_is_empty(Atom *a) {
    return atom_is_symbol_id(a, g_builtin_syms.empty);
}

bool atom_is_error(Atom *a) {
    return a->kind == ATOM_EXPR && a->expr.len >= 1 &&
           atom_is_symbol_id(a->expr.elems[0], g_builtin_syms.error);
}

bool atom_is_empty_or_error(Atom *a) {
    return atom_is_empty(a) || atom_is_error(a);
}

bool atom_is_var(Atom *a)  { return a->kind == ATOM_VAR; }
bool atom_is_expr(Atom *a) { return a->kind == ATOM_EXPR; }

const char *atom_name_cstr(Atom *a) {
    if (!a) return "";
    if (a->kind == ATOM_SYMBOL ||
        (a->kind == ATOM_VAR && !a->name_key))
        return atom_symbol_bytes(a);
    return "";
}

static size_t atom_visit_slot(const Atom *atom, size_t cap) {
    uintptr_t key = (uintptr_t)atom;
    key ^= key >> 33u;
    key *= (uintptr_t)UINT64_C(0xff51afd7ed558ccd);
    key ^= key >> 29u;
    return (size_t)key & (cap - 1u);
}

bool atom_visit_set_add(AtomVisitSet *set, const Atom *atom, bool *fault) {
    if (set->len == SIZE_MAX || set->len + 1u > SIZE_MAX / 2u) {
        *fault = true;
        return false;
    }
    if ((set->len + 1u) * 2u > set->cap) {
        if (set->cap > SIZE_MAX / 2u) {
            *fault = true;
            return false;
        }
        size_t cap = set->cap ? set->cap * 2u : 64u;
        if (cap > SIZE_MAX / sizeof(*set->slots)) {
            *fault = true;
            return false;
        }
        const Atom **slots = calloc(cap, sizeof(*slots));
        if (!slots) {
            *fault = true;
            return false;
        }
        for (size_t i = 0u; i < set->cap; i++) {
            if (!set->slots[i])
                continue;
            size_t slot = atom_visit_slot(set->slots[i], cap);
            while (slots[slot])
                slot = (slot + 1u) & (cap - 1u);
            slots[slot] = set->slots[i];
        }
        free((void *)set->slots);
        set->slots = slots;
        set->cap = cap;
    }
    size_t slot = atom_visit_slot(atom, set->cap);
    while (set->slots[slot]) {
        if (set->slots[slot] == atom)
            return false;
        slot = (slot + 1u) & (set->cap - 1u);
    }
    set->slots[slot] = atom;
    set->len++;
    return true;
}

void atom_visit_set_free(AtomVisitSet *set) {
    free((void *)set->slots);
    *set = (AtomVisitSet){0};
}

#include "atom_walk.h"
#include "atom_walk.inc"

static inline __attribute__((always_inline)) bool atom_walk_any(
    const Atom *root, AtomTreePredicate predicate, AtomTreePredicate barrier,
    void *context, bool unique, size_t allowance, bool *complete) {
    if (complete)
        *complete = true;
    if (!root)
        return false;
    if (!predicate) {
        if (complete)
            *complete = false;
        return false;
    }
    if (root->kind != ATOM_EXPR || !root->expr.len) {
        if (barrier && barrier(root, context))
            return false;
        if (complete && !allowance) {
            *complete = false;
            return false;
        }
        return predicate(root, context);
    }
    enum { INLINE_CAPACITY = 64 };
    const Atom *inline_stack[INLINE_CAPACITY];
    const Atom **stack = inline_stack;
    size_t capacity = INLINE_CAPACITY;
    size_t length = 0u;
    AtomVisitSet seen = {0};
    bool fault = false;
    bool found = false;
    bool root_seen = false;
    stack[length++] = root;
    while (length > 0u && !found) {
        const Atom *node = stack[--length];
        if (!node)
            continue;
        /* The root uses one local bit instead of an allocated set entry.
         * A back edge to it still denotes an already visited expression. */
        if (unique && node == root) {
            if (root_seen)
                continue;
            root_seen = true;
        }
        /* Behind a barrier nothing is visited; met again or not, the
         * answer is the same, so the single barrier check comes before the
         * seen set. */
        if (barrier && barrier(node, context))
            continue;
        /* A subexpression met again was answered where it was first met. */
        if (unique && node != root && node->kind == ATOM_EXPR && node->expr.len &&
            !fault && !atom_visit_set_add(&seen, node, &fault) && !fault)
            continue;
        if (fault) {
            if (complete || (cetta_native_memory_recover && cetta_native_memory_recover()))
                goto incomplete;
            /* Exact graph queries cannot fall back to a tree traversal:
             * a non-root cycle would no longer have a termination guard. */
            size_t next = seen.cap > SIZE_MAX / 2u ? SIZE_MAX
                : seen.cap ? seen.cap * 2u : 64u;
            cetta_oom(next > SIZE_MAX / sizeof(*seen.slots)
                ? SIZE_MAX : next * sizeof(*seen.slots));
        }
        if (complete) {
            if (!allowance)
                goto incomplete;
            allowance--;
        }
        if (predicate(node, context)) {
            found = true;
            break;
        }
        if (node->kind != ATOM_EXPR || node->expr.len == 0u)
            continue;
        if (node->expr.len > (CettaExprLen)(SIZE_MAX - length)) {
            if (complete)
                goto incomplete;
            cetta_oom(SIZE_MAX);
        }
        size_t needed = length + (size_t)node->expr.len;
        if (needed > capacity) {
            size_t next_capacity = capacity;
            while (next_capacity < needed) {
                if (next_capacity > SIZE_MAX / 2u) {
                    next_capacity = needed;
                    break;
                }
                next_capacity *= 2u;
            }
            if (next_capacity > SIZE_MAX / sizeof(*stack)) {
                if (complete)
                    goto incomplete;
                cetta_oom(SIZE_MAX);
            }
            if (stack == inline_stack) {
                const Atom **grown = complete
                    ? malloc(next_capacity * sizeof(*grown))
                    : cetta_malloc(next_capacity * sizeof(*grown));
                if (!grown)
                    goto incomplete;
                memcpy((void *)grown, inline_stack,
                       length * sizeof(*grown));
                stack = grown;
            } else {
                const Atom **grown = complete
                    ? realloc((void *)stack, next_capacity * sizeof(*stack))
                    : cetta_realloc((void *)stack, next_capacity * sizeof(*stack));
                if (!grown)
                    goto incomplete;
                stack = grown;
            }
            capacity = next_capacity;
        }
        for (CettaExprIndex i = node->expr.len; i > 0u; i--)
            stack[length++] = node->expr.elems[i - 1u];
    }
    goto finished;
incomplete:
    if (complete)
        *complete = false;
finished:
    if (stack != inline_stack)
        free((void *)stack);
    if (unique)
        atom_visit_set_free(&seen);
    return found;
}


bool atom_tree_any(const Atom *root, AtomTreePredicate predicate, void *context) {
    return atom_walk_any(root, predicate, NULL, context, false, SIZE_MAX, NULL);
}

bool atom_graph_any(const Atom *root, AtomTreePredicate predicate, void *context) {
    return atom_walk_any(root, predicate, NULL, context, true, SIZE_MAX, NULL);
}

bool atom_tree_any_pruned(const Atom *root, AtomTreePredicate predicate,
                          AtomTreePredicate barrier, void *context) {
    return atom_walk_any(root, predicate, barrier, context, false, SIZE_MAX, NULL);
}

bool atom_graph_any_pruned(const Atom *root, AtomTreePredicate predicate,
                           AtomTreePredicate barrier, void *context) {
    return atom_walk_any(root, predicate, barrier, context, true, SIZE_MAX, NULL);
}

bool atom_graph_any_checked(const Atom *root, AtomTreePredicate predicate,
                            AtomTreePredicate barrier, void *context,
                            size_t allowance, bool *complete) {
    assert(complete);
    return atom_walk_any(root, predicate, barrier, context, true, allowance, complete);
}

bool atom_is_closed(const Atom *atom, void *context) {
    (void)context;
    return !atom_has_vars(atom);
}

static bool atom_leaf_may_equal_another(const Atom *atom, void *context) {
    (void)context;
    return atom->kind == ATOM_GROUNDED
        ? atom->ground.gkind != GV_INT && atom->ground.gkind != GV_BOOL &&
              atom->ground.gkind != GV_STRING
        : atom->kind != ATOM_SYMBOL && atom->kind != ATOM_EXPR;
}

bool atom_equals_only_itself(const Atom *atom) {
    return !atom_shared_any(atom, atom_leaf_may_equal_another, NULL, NULL);
}

/* The answer for a term of at most ALLOWANCE elements, read as a tree.  A
 * larger one answers true and leaves no allowance. */
static bool atom_short_any(const Atom *atom, AtomTreePredicate predicate,
                           AtomTreePredicate barrier, void *context,
                           CettaExprLen *allowance) {
    if (!atom || (barrier && barrier(atom, context)))
        return false;
    if (predicate(atom, context))
        return true;
    if (atom->kind != ATOM_EXPR)
        return false;
    if (atom->expr.len > *allowance) {
        *allowance = 0u;
        return true;
    }
    *allowance -= atom->expr.len;
    for (CettaExprIndex index = 0u; index < atom->expr.len; index++) {
        if (atom_short_any(atom->expr.elems[index], predicate, barrier,
                           context, allowance))
            return true;
    }
    return false;
}

static bool atom_tree_exceeds_left(const Atom *atom, uint32_t *left) {
    if (*left == 0u)
        return true;
    --*left;
    if (atom->kind != ATOM_EXPR)
        return false;
    for (CettaExprIndex index = 0u; index < atom->expr.len; index++) {
        if (atom_tree_exceeds_left(atom->expr.elems[index], left))
            return true;
    }
    return false;
}

bool atom_tree_exceeds(const Atom *atom, uint32_t parts) {
    return atom_tree_exceeds_left(atom, &parts);
}

bool atom_shared_any(const Atom *root, AtomTreePredicate predicate,
                     AtomTreePredicate barrier, void *context) {
    CettaExprLen allowance = 64u;
    return atom_short_any(root, predicate, barrier, context, &allowance) &&
        (allowance || atom_walk_any(root, predicate, barrier, context, true,
                                    SIZE_MAX, NULL));
}

/* ── Comparison ─────────────────────────────────────────────────────────── */

CettaLanguageId eval_current_language_id(void) CETTA_ATOM_OPTIONAL_IMPORT;
bool eval_current_uses_rust_he_compat_semantics(void) CETTA_ATOM_OPTIONAL_IMPORT;
struct Space *eval_resolve_space_read(struct Space *space) CETTA_ATOM_OPTIONAL_IMPORT;
bool space_session_he_dtt(void) CETTA_ATOM_OPTIONAL_IMPORT;

/* Hyperon 0.2.10 rounds an integer to a float before comparing it with
 * one, and he-compat keeps that.  he-dtt follows HE-fixed, whose numeric
 * equality and indexed matching are exact, as everywhere else in HE. */
static bool atom_he_rounds_mixed_numbers(void) {
    return eval_current_uses_rust_he_compat_semantics &&
           eval_current_uses_rust_he_compat_semantics() &&
           !(space_session_he_dtt && space_session_he_dtt());
}

/* The HE lane where numbers compare by exact value. */
static bool atom_he_exact_semantics(void) {
    return eval_current_language_id &&
           eval_current_language_id() == CETTA_LANGUAGE_HE &&
           !atom_he_rounds_mixed_numbers();
}

static bool cetta_number_kind_as_float(int kind, int64_t ival, double fval,
                                       double *out) {
    if (!out)
        return false;
    if (kind == GV_INT) {
        *out = (double)ival;
        return true;
    }
    if (kind == GV_FLOAT) {
        *out = fval;
        return true;
    }
    return false;
}

static bool float_is_int64(double value, int64_t integer) {
    if (!(value >= -0x1p63 && value < 0x1p63))
        return false;
    int64_t truncated = (int64_t)value;
    return truncated == integer && (double)truncated == value;
}

bool cetta_he_promoted_kind_equal(int left_kind, int64_t left_int,
                                  double left_float, int right_kind,
                                  int64_t right_int, double right_float) {
    double left, right;
    if (!eval_current_language_id ||
        eval_current_language_id() != CETTA_LANGUAGE_HE ||
        left_kind == right_kind)
        return false;
    if (!cetta_number_kind_as_float(left_kind, left_int, left_float, &left) ||
        !cetta_number_kind_as_float(right_kind, right_int, right_float, &right))
        return false;
    /* Hyperon compares the integer rounded to a float, so it finds
     * 9007199254740993 equal to 9007199254740992.0; he-compat keeps that.
     * Otherwise an integer equals only the float of exactly its value. */
    if (atom_he_rounds_mixed_numbers())
        return left == right;
    return left_kind == GV_INT
        ? float_is_int64(right_float, left_int)
        : float_is_int64(left_float, right_int);
}

static bool atom_numbers_value_eq(Atom *a, Atom *b);

/* Numbers of different kinds, in the HE lane.  Outside he-compat they are
 * equal when their exact values are, whatever the kinds: 1/2 equals 0.5 and
 * a bigint equals the float of its value.  he-compat keeps Hyperon's rule,
 * which knows only integers and floats. */
bool cetta_he_promoted_numbers_equal(const Atom *left, const Atom *right) {
    if (!left || !right ||
        left->kind != ATOM_GROUNDED || right->kind != ATOM_GROUNDED)
        return false;
    if (atom_he_exact_semantics() &&
        atom_is_number(left) && atom_is_number(right))
        return atom_numbers_value_eq((Atom *)left, (Atom *)right);
    return cetta_he_promoted_kind_equal(
        left->ground.gkind, left->ground.ival, left->ground.fval,
        right->ground.gkind, right->ground.ival, right->ground.fval);
}

bool cetta_he_numbers_equal(const Atom *left, const Atom *right, bool exact) {
    if (!left || !right || !atom_is_number(left) || !atom_is_number(right))
        return false;
    GroundedKind kl = left->ground.gkind, kr = right->ground.gkind;
    if (kl == kr) {
        switch (kl) {
        case GV_INT:
            return left->ground.ival == right->ground.ival;
        case GV_FLOAT:
            return left->ground.fval == right->ground.fval;
        case GV_BIGINT:
            return atom_bigint_equal(left, right);
        case GV_RATIONAL:
            return cetta_rational_compare_cstr(atom_rational_cstr(left),
                                               atom_rational_cstr(right)) == 0;
        default:
            return false;
        }
    }
    if (kl == GV_INT && kr == GV_FLOAT)
        return float_is_int64(right->ground.fval, left->ground.ival);
    if (kl == GV_FLOAT && kr == GV_INT)
        return float_is_int64(left->ground.fval, right->ground.ival);
    return exact && atom_numbers_value_eq((Atom *)left, (Atom *)right);
}

bool cetta_he_float_exact_int(double value, int64_t *out) {
    if (!out || !eval_current_language_id ||
        eval_current_language_id() != CETTA_LANGUAGE_HE ||
        !isfinite(value) ||
        value >= 0x1p63 || value < -0x1p63)
        return false;
    int64_t truncated = (int64_t)value;
    if ((double)truncated != value)
        return false;
    *out = truncated;
    return true;
}

CettaHeFloatIntBranches cetta_he_float_int_branches(double value,
                                                    int64_t *out) {
    int64_t exact = 0;
    /* INT64_MAX rounds up to 2^63 as a double.  That query has integer
     * candidates even though the query itself cannot be cast to int64. */
    if (value == 0x1p63 && eval_current_language_id &&
        eval_current_language_id() == CETTA_LANGUAGE_HE) {
        if (out)
            *out = INT64_MAX;
        return CETTA_HE_FLOAT_INTS_SCAN;
    }
    if (!cetta_he_float_exact_int(value, &exact))
        return CETTA_HE_FLOAT_INTS_NONE;
    if (out)
        *out = exact;
    /* At and above 2^53 a finite float is shared by more than one int64. */
    if (fabs(value) >= 0x1p53)
        return CETTA_HE_FLOAT_INTS_SCAN;
    return CETTA_HE_FLOAT_INTS_ONE;
}

static inline size_t atom_pair_slot(AtomPair pair, size_t mask) {
    uint64_t x = pair.left ^ pair.right * UINT64_C(0x9E3779B97F4A7C15) ^
                 pair.left_context * UINT64_C(0xC2B2AE3D27D4EB4F) ^
                 pair.right_context * UINT64_C(0x165667B19E3779F9);
    x *= UINT64_C(0xD6E8FEB86659FD93);
    return (size_t)(x ^ x >> 32) & mask;
}

const AtomPairKept *atom_pair_memory_find(const AtomPairMemory *memory,
                                          AtomPair pair) {
    size_t mask = memory->capacity - 1u, at = atom_pair_slot(pair, mask);
    for (; memory->kept[at].pair.left; at = (at + 1u) & mask) {
        const AtomPair *kept = &memory->kept[at].pair;
        if (kept->left == pair.left && kept->right == pair.right &&
            kept->left_context == pair.left_context &&
            kept->right_context == pair.right_context)
            return &memory->kept[at];
    }
    return NULL;
}

static void atom_pair_put(AtomPairKept *slots, size_t capacity,
                          AtomPairKept finished) {
    size_t at = atom_pair_slot(finished.pair, capacity - 1u);
    while (slots[at].pair.left)
        at = (at + 1u) & (capacity - 1u);
    slots[at] = finished;
}

/* The pair is not among those kept.  False when there is no storage. */
bool atom_pair_memory_keep(AtomPairMemory *memory, AtomPairKept finished) {
    if (memory->used >= memory->capacity / 2u) {
        size_t capacity = memory->capacity ? memory->capacity * 2u : 32u;
        AtomPairKept *slots = capacity > memory->capacity
            ? calloc(capacity, sizeof(*slots)) : NULL;
        if (!slots)
            return false;
        for (size_t i = 0u; i < memory->capacity; i++)
            if (memory->kept[i].pair.left)
                atom_pair_put(slots, capacity, memory->kept[i]);
        free(memory->kept);
        memory->kept = slots;
        memory->capacity = capacity;
    }
    atom_pair_put(memory->kept, memory->capacity, finished);
    memory->used++;
    return true;
}

/* An equality walk stops at the first difference and an expression cannot
 * contain itself, so a pair met again was found equal; its first meeting
 * compares it, so a NaN still differs from itself.  A state cell's value is
 * compared by a walk of its own. */
typedef struct {
    bool all_numbers;
    AtomPairMemory pairs;
} AtomEqWalk;

/* A state cell can hold itself, so two cells compare by the values they
 * hold coinductively: a pair of cells met again on the way down is taken as
 * equal, as cyclic terms compare by their unfolding, and the comparison ends.
 * A cell is equal to itself whatever it holds, as a Hyperon state is, except
 * in the HE lane outside he-compat, where a cell holding a NaN is not. */
typedef struct {
    const StateCell *left;
    const StateCell *right;
} StateCellPair;

static _Thread_local StateCellPair *g_state_cell_pairs;
static _Thread_local uint32_t g_state_cell_pairs_len;
static _Thread_local uint32_t g_state_cell_pairs_cap;
static pthread_key_t g_state_cell_pairs_key;
static pthread_once_t g_state_cell_pairs_key_once = PTHREAD_ONCE_INIT;

static void state_cell_pairs_thread_release(void *unused) {
    (void)unused;
    free(g_state_cell_pairs);
    g_state_cell_pairs = NULL;
    g_state_cell_pairs_len = 0u;
    g_state_cell_pairs_cap = 0u;
}

static void state_cell_pairs_key_create(void) {
    if (pthread_key_create(&g_state_cell_pairs_key,
                           state_cell_pairs_thread_release) != 0)
        abort();
}

static bool atom_numbers_value_eq(Atom *a, Atom *b);
static bool atom_petta_leaf_eq(Atom *a, Atom *b);

/* PeTTa compares floats as Prolog terms, so 0.0 and -0.0 differ and a NaN is
 * itself; HE compares their IEEE values.  The two rules agree except on the
 * two zeros and on a NaN, which alone ask the lane. */
bool atom_float_eq(double x, double y) {
    bool same_bits = memcmp(&x, &y, sizeof(x)) == 0;
    if (same_bits ? x == x : x != y)
        return same_bits;
    return eval_current_language_id &&
            eval_current_language_id() == CETTA_LANGUAGE_PETTA
        ? same_bits : x == y;
}

/* The comparisons equality decides without a walk, with the walk's answer:
 * an atom that holds no NaN is equal to itself in every lane, atoms of
 * different kinds differ, and symbols, variables and integers compare by
 * identity or value.  False when the pair needs the walk. */
static inline __attribute__((always_inline)) bool atom_eq_decided(
    const Atom *a, const Atom *b, bool *equal) {
    if (a == b && !atom_structural_may_have_nan(a)) {
        *equal = true;
        return true;
    }
    if (a->kind != b->kind) {
        /* A rational term is equal to its open forms. */
        if (atom_structural_has_rational(a) ||
            atom_structural_has_rational(b))
            return false;
        *equal = false;
        return true;
    }
    switch (a->kind) {
    case ATOM_SYMBOL:
        *equal = atom_symbols_equal(a, b);
        return true;
    case ATOM_VAR:
        *equal = var_id_eq(a->var_id, b->var_id);
        return true;
    case ATOM_GROUNDED:
        if (a->ground.gkind != GV_INT || b->ground.gkind != GV_INT)
            return false;
        *equal = a->ground.ival == b->ground.ival;
        return true;
    case ATOM_EXPR:
        if (a->expr.len == b->expr.len ||
            atom_structural_has_rational(a) ||
            atom_structural_has_rational(b))
            return false;
        *equal = false;
        return true;
    }
    return false;
}

/* Most comparisons visit only symbols, variables, integers and a few
 * expression levels. Try those with a fixed, bounded stack; unusual leaves,
 * rational views and deeper terms go through the complete heap-framed
 * driver, and so do many expression pairs, which may be a few shared ones met
 * again and again. The trial cannot make a speculative equality decision. */
enum { ATOM_EQ_SMALL_TREE_PAIRS = 1024 };

static int atom_eq_small_tree(Atom *left, Atom *right) {
    typedef struct {
        Atom *left;
        Atom *right;
        CettaExprIndex next;
    } Frame;
    Frame frames[16];
    Frame *top = frames;
    uint32_t pairs = 0u;
    for (;;) {
        if (left != right || atom_structural_may_have_nan(left)) {
            if (left->kind != right->kind) {
                if (atom_structural_has_rational(left) ||
                    atom_structural_has_rational(right))
                    return -1;
                return 0;
            }
            switch (left->kind) {
            case ATOM_SYMBOL:
                if (!atom_symbols_equal(left, right))
                    return 0;
                break;
            case ATOM_VAR:
                if (!var_id_eq(left->var_id, right->var_id))
                    return 0;
                break;
            case ATOM_GROUNDED:
                if (left->ground.gkind != GV_INT || right->ground.gkind != GV_INT)
                    return -1;
                if (left->ground.ival != right->ground.ival)
                    return 0;
                break;
            case ATOM_EXPR:
                if (atom_structural_has_rational(left) ||
                    atom_structural_has_rational(right))
                    return -1;
                if (left->expr.len != right->expr.len)
                    return 0;
                if (top == frames + 16u ||
                    ++pairs > ATOM_EQ_SMALL_TREE_PAIRS)
                    return -1;
                *top++ = (Frame){left, right, 0u};
                break;
            }
        }
        while (top != frames && top[-1].next == top[-1].left->expr.len)
            top--;
        if (top == frames)
            return 1;
        Frame *frame = top - 1;
        CettaExprIndex index = frame->next++;
        left = frame->left->expr.elems[index];
        right = frame->right->expr.elems[index];
    }
}

/* An expression with decidable immediate children needs no saved parent.
 * Declining at a compound or unfamiliar child leaves the full walk authoritative. */
static inline int atom_eq_flat_tree(Atom *left, Atom *right) {
    if (left->kind != ATOM_EXPR || right->kind != ATOM_EXPR ||
        atom_structural_has_rational(left) ||
        atom_structural_has_rational(right))
        return -1;
    if (left->expr.len != right->expr.len)
        return 0;
    for (CettaExprIndex index = 0u; index < left->expr.len; index++) {
        bool equal = false;
        if (!atom_eq_decided(left->expr.elems[index], right->expr.elems[index], &equal))
            return -1;
        if (!equal)
            return 0;
    }
    return 1;
}

/* The ordinary pointer/leaf fast path needs no frame of its own. */
static __attribute__((noinline)) bool atom_eq_walk(Atom *a, Atom *b, AtomCompareMode mode) {
    int small = atom_eq_flat_tree(a, b);
    if (small >= 0)
        return small != 0;
    if ((a->structural_facts & b->structural_facts &
         ATOM_STRUCTURAL_SYMBOLIC) != 0u) {
        uint32_t left_hash = atom_hash_cache_load(a);
        uint32_t right_hash = atom_hash_cache_load(b);
        /* One side's hash is known (a decoded copy starts with its record's):
         * the other's, computed once and kept, decides most unequal pairs
         * without a walk, as interned terms' hashes did. */
        if ((left_hash == 0u) != (right_hash == 0u) && atom_is_hash_stable(a) &&
            atom_is_hash_stable(b)) {
            if (left_hash == 0u)
                left_hash = atom_hash(a);
            else
                right_hash = atom_hash(b);
        }
        if (left_hash != 0u && right_hash != 0u && left_hash != right_hash)
            return false;
    }
    small = atom_eq_small_tree(a, b);
    if (small >= 0)
        return small != 0;
    return atom_compare_driver(a, b, mode, false);
}

bool atom_eq(Atom *a, Atom *b) {
    bool equal = false;
    if (atom_eq_decided(a, b, &equal))
        return equal;
    return atom_eq_walk(a, b, ATOM_COMPARE_STRUCTURAL);
}

bool atom_eq_with_resolved_spaces(Atom *a, Atom *b) {
    bool equal = false;
    if (atom_eq_decided(a, b, &equal))
        return equal;
    return atom_eq_walk(a, b, ATOM_COMPARE_RESOLVED_SPACES);
}

/* The leaves of a rational term's unfolding are atomic, so they compare as
 * atoms. */
static bool atom_eq_leaf(Atom *a, Atom *b) {
    return atom_eq(a, b);
}

typedef enum {
    ATOM_COMPARE_PAIR,
    ATOM_COMPARE_EXPR,
    ATOM_COMPARE_CONTEXT,
    ATOM_COMPARE_STATE_END
} AtomCompareTask;

typedef struct {
    Atom *left;
    Atom *right;
    union {
        const CettaPrimeContext *context_left;
        uint64_t begun;
    };
    const CettaPrimeContext *context_right;
    CettaExprIndex next;
    size_t scope;
    AtomCompareMode mode;
    AtomCompareTask task;
    unsigned stage;
    bool owns_scope;
} AtomCompareFrame;

typedef struct {
    AtomCompareFrame inline_frames[16];
    AtomCompareFrame *frames;
    size_t len;
    size_t capacity;
    AtomEqWalk inline_scopes[16];
    AtomEqWalk *scopes;
    size_t scope_len;
    size_t scope_capacity;
} AtomCompareStack;

static inline __attribute__((always_inline)) void atom_compare_push(
                              AtomCompareStack *work, Atom *left, Atom *right,
                              AtomCompareMode mode, size_t scope,
                              bool fresh_scope) {
    cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_ATOM_COMPARE_PAIR);
    if (fresh_scope) {
        if (work->scope_len == work->scope_capacity) {
            size_t grown = work->scope_capacity * 2u;
            if (grown < work->scope_capacity ||
                grown > SIZE_MAX / sizeof(*work->scopes))
                cetta_oom(SIZE_MAX);
            if (work->scopes == work->inline_scopes) {
                work->scopes = cetta_malloc(grown * sizeof(*work->scopes));
                memcpy(work->scopes, work->inline_scopes,
                       work->scope_len * sizeof(*work->scopes));
            } else {
                work->scopes = cetta_realloc(
                    work->scopes, grown * sizeof(*work->scopes));
            }
            work->scope_capacity = grown;
        }
        scope = work->scope_len++;
        work->scopes[scope] = (AtomEqWalk){0};
    }
    if (work->len == work->capacity) {
        size_t grown = work->capacity * 2u;
        if (grown < work->capacity ||
            grown > SIZE_MAX / sizeof(*work->frames))
            cetta_oom(SIZE_MAX);
        if (work->frames == work->inline_frames) {
            work->frames = cetta_malloc(grown * sizeof(*work->frames));
            memcpy(work->frames, work->inline_frames,
                   work->len * sizeof(*work->frames));
        } else {
            work->frames = cetta_realloc(
                work->frames, grown * sizeof(*work->frames));
        }
        work->capacity = grown;
    }
    work->frames[work->len++] = (AtomCompareFrame){
        .left = left, .right = right, .scope = scope, .mode = mode,
        .task = ATOM_COMPARE_PAIR, .owns_scope = fresh_scope};
}

/* Comparisons and context/state returns share one explicit continuation
 * stack.  A nested state value or context key gets the fresh equality-memo
 * scope that its former atom_eq call had.  Active state pairs remain visible
 * to reentrant grounded callbacks, but are unwound at this call's border. */
static __attribute__((noinline)) Atom *atom_state_observation_value(
        Arena **observations, StateCell *cell) {
    if (!cell)
        return NULL;
    if (!state_cell_snapshot_into || !state_cell_is_managed ||
        !state_cell_is_managed(cell))
        return cell->value;
    if (!*observations) {
        *observations = cetta_malloc(sizeof(**observations));
        arena_init_detached(*observations);
    }
    StateCellSnapshot snapshot = {0};
    StateCellLease lease = state_cell_snapshot_into(*observations, cell, &snapshot);
    if (lease != STATE_CELL_HELD)
        abort();
    return snapshot.value;
}

static __attribute__((noinline)) void atom_state_observations_free(Arena *observations) {
    arena_free(observations);
    free(observations);
}

static bool atom_compare_driver(Atom *left, Atom *right,
                                AtomCompareMode mode, bool all_numbers) {
    AtomCompareStack work;
    work.frames = work.inline_frames;
    work.len = 0u;
    work.capacity = 16u;
    work.scopes = work.inline_scopes;
    work.scope_capacity = 16u;
    work.scope_len = 1u;
    work.scopes[0] = (AtomEqWalk){.all_numbers = all_numbers};
    uint32_t state_base = g_state_cell_pairs_len;
    Arena *state_observations = NULL;
    atom_compare_push(&work, left, right, mode, 0u, false);
    while (work.len) {
        AtomCompareFrame *frame = &work.frames[work.len - 1u];
        Atom *a = frame->left, *b = frame->right;
        if (frame->task == ATOM_COMPARE_EXPR) {
            if (frame->next == a->expr.len) {
                atom_pair_memory_finish(&work.scopes[frame->scope].pairs,
                                      atom_pair(a, b), frame->begun);
                goto completed;
            }
            CettaExprIndex index = frame->next++;
            atom_compare_push(&work, a->expr.elems[index],
                              b->expr.elems[index], frame->mode,
                              frame->scope, false);
            continue;
        }
        if (frame->task == ATOM_COMPARE_CONTEXT) {
            const CettaPrimeContext *ca = frame->context_left;
            const CettaPrimeContext *cb = frame->context_right;
            if (!ca || !cb) {
                if (ca != cb)
                    goto comparison_failed;
                goto completed;
            }
            if (frame->stage == 0u) {
                frame->stage = 1u;
                atom_compare_push(&work, ca->key, cb->key,
                    frame->mode == ATOM_COMPARE_RESOLVED_SPACES
                        ? frame->mode : ATOM_COMPARE_STRUCTURAL, 0u, true);
                continue;
            }
            if (frame->stage == 1u) {
                frame->stage = 2u;
                atom_compare_push(&work, ca->value, cb->value,
                    frame->mode == ATOM_COMPARE_RESOLVED_SPACES
                        ? frame->mode : ATOM_COMPARE_STRUCTURAL, 0u, true);
                continue;
            }
            frame->context_left = ca->parent;
            frame->context_right = cb->parent;
            frame->stage = 0u;
            continue;
        }
        if (frame->task == ATOM_COMPARE_STATE_END)
            goto completed;

        if (frame->mode == ATOM_COMPARE_INTERN) {
            int leaf = atom_intern_leaf_compare(a, b);
            if (leaf >= 0) {
                if (!leaf)
                    goto comparison_failed;
                goto completed;
            }
            if (a->kind != ATOM_EXPR) {
                if (!atom_eq(a, b))
                    goto comparison_failed;
                goto completed;
            }
            if (a->expr.len != b->expr.len)
                goto comparison_failed;
            frame->task = ATOM_COMPARE_EXPR;
            continue;
        }

        if (frame->mode == ATOM_COMPARE_VALUE) {
            if (atom_is_number(a) && atom_is_number(b)) {
                bool equal;
                if (a->ground.gkind == GV_FLOAT &&
                    b->ground.gkind == GV_FLOAT)
                    equal = a->ground.fval == b->ground.fval ||
                            (all_numbers && isnan(a->ground.fval) &&
                             isnan(b->ground.fval));
                else
                    equal = all_numbers ? atom_numbers_value_eq(a, b)
                                        : atom_eq(a, b);
                if (!equal)
                    goto comparison_failed;
                goto completed;
            }
            if (term_graph_value_eq &&
                (atom_structural_has_rational(a) ||
                 atom_structural_has_rational(b))) {
                if (!term_graph_value_eq(a, b, all_numbers
                        ? atom_petta_leaf_eq : atom_eq_leaf))
                    goto comparison_failed;
                goto completed;
            }
            if (a->kind != ATOM_EXPR || b->kind != ATOM_EXPR) {
                if (!atom_eq(a, b))
                    goto comparison_failed;
                goto completed;
            }
            if (a->expr.len != b->expr.len)
                goto comparison_failed;
            if (a == b &&
                (all_numbers || !atom_structural_may_have_nan(a)))
                goto completed;
            if (atom_pair_memory_knows(&work.scopes[frame->scope].pairs,
                                     atom_pair(a, b)))
                goto completed;
            frame->begun = atom_pair_memory_begin(
                &work.scopes[frame->scope].pairs, a->expr.len);
            frame->task = ATOM_COMPARE_EXPR;
            continue;
        }

        bool equal = false;
        if (atom_eq_decided(a, b, &equal)) {
            if (!equal)
                goto comparison_failed;
            goto completed;
        }
        if (a == b &&
            (!atom_structural_may_have_nan(a) || !eval_current_language_id ||
             eval_current_language_id() != CETTA_LANGUAGE_HE))
            goto completed;
        if (term_graph_value_eq &&
            (atom_structural_has_rational(a) ||
             atom_structural_has_rational(b))) {
            if (!term_graph_value_eq(a, b,
                    frame->mode == ATOM_COMPARE_RESOLVED_SPACES
                        ? atom_eq_with_resolved_spaces : atom_eq_leaf))
                goto comparison_failed;
            goto completed;
        }
        if (a->kind != b->kind)
            goto comparison_failed;
        switch (a->kind) {
        case ATOM_SYMBOL:
            equal = atom_symbols_equal(a, b);
            break;
        case ATOM_VAR:
            equal = var_id_eq(a->var_id, b->var_id);
            break;
        case ATOM_EXPR:
            if (a->expr.len != b->expr.len)
                goto comparison_failed;
            if (atom_pair_memory_knows(&work.scopes[frame->scope].pairs,
                                     atom_pair(a, b)))
                goto completed;
            frame->begun = atom_pair_memory_begin(
                &work.scopes[frame->scope].pairs, a->expr.len);
            frame->task = ATOM_COMPARE_EXPR;
            continue;
        case ATOM_GROUNDED:
            if (a->ground.gkind != b->ground.gkind) {
                equal = cetta_he_promoted_numbers_equal(a, b);
                break;
            }
            switch (a->ground.gkind) {
            case GV_INT: equal = a->ground.ival == b->ground.ival; break;
            case GV_FLOAT:
                equal = atom_float_eq(a->ground.fval, b->ground.fval);
                break;
            case GV_BOOL: equal = a->ground.bval == b->ground.bval; break;
            case GV_STRING:
                equal = a->ground.slen == b->ground.slen &&
                        memcmp(a->ground.sval, b->ground.sval,
                               a->ground.slen) == 0;
                break;
            case GV_BIGINT:
                equal = atom_bigint_equal(a, b);
                break;
            case GV_RATIONAL:
                equal = cetta_rational_compare_cstr(atom_rational_cstr(a),
                                                    atom_rational_cstr(b)) == 0;
                break;
            case GV_TENSOR:
                equal = cetta_dense_tensor_v1_equal(a->ground.ptr, b->ground.ptr);
                break;
            case GV_SPACE:
                equal = frame->mode == ATOM_COMPARE_RESOLVED_SPACES &&
                        eval_resolve_space_read
                    ? eval_resolve_space_read(a->ground.ptr) ==
                        eval_resolve_space_read(b->ground.ptr)
                    : a->ground.ptr == b->ground.ptr;
                break;
            case GV_CAPTURE:
            case GV_FOREIGN:
            case GV_TERM_GRAPH:
            case GV_SEAL:
                equal = a->ground.ptr == b->ground.ptr;
                break;
            case GV_STRUCTURAL:
                equal = atom_structural_equal(a, b);
                break;
            case GV_BINDINGS: {
                const CettaBindingsValue *va = a->ground.ptr;
                const CettaBindingsValue *vb = b->ground.ptr;
                equal = va == vb || (va && vb && va->equal &&
                                     va->equal(va, vb));
                break;
            }
            case GV_INTERNAL_TAG:
                equal = a->ground.ival == b->ground.ival;
                break;
            case GV_PRIME_NEED_CAPABILITY: {
                const CettaPrimeNeedCapability *ca =
                    a->ground.prime_need_capability;
                const CettaPrimeNeedCapability *cb =
                    b->ground.prime_need_capability;
                equal = ca && cb && ca->session_id == cb->session_id &&
                        ca->thunk_id == cb->thunk_id &&
                        ca->authority_id == cb->authority_id &&
                        ca->rights == cb->rights;
                break;
            }
            case GV_PRIME_CONTEXT: {
                const CettaPrimeContext *ca = a->ground.prime_context;
                const CettaPrimeContext *cb = b->ground.prime_context;
                if (ca == cb)
                    goto completed;
                if (!ca || !cb || ca->depth != cb->depth)
                    goto comparison_failed;
                frame->context_left = ca;
                frame->context_right = cb;
                frame->stage = 0u;
                frame->task = ATOM_COMPARE_CONTEXT;
                continue;
            }
            case GV_STATE: {
                const StateCell *ca = a->ground.ptr;
                const StateCell *cb = b->ground.ptr;
                if (ca == cb && (!ca || !atom_he_exact_semantics()))
                    goto completed;
                Atom *left_value = atom_state_observation_value(
                    &state_observations, (StateCell *)ca);
                Atom *right_value = ca == cb ? left_value : atom_state_observation_value(
                    &state_observations, (StateCell *)cb);
                if (ca == cb && !atom_structural_may_have_nan(left_value))
                    goto completed;
                if (!ca || !cb)
                    goto comparison_failed;
                for (uint32_t i = 0u; i < g_state_cell_pairs_len; i++) {
                    if (g_state_cell_pairs[i].left == ca &&
                        g_state_cell_pairs[i].right == cb)
                        goto completed;
                }
                if (g_state_cell_pairs_len == g_state_cell_pairs_cap) {
                    if (g_state_cell_pairs_cap == 0u) {
                        pthread_once(&g_state_cell_pairs_key_once,
                                     state_cell_pairs_key_create);
                        if (pthread_setspecific(g_state_cell_pairs_key,
                                                &g_state_cell_pairs) != 0)
                            abort();
                    }
                    uint32_t cap = 8u;
                    size_t bytes;
                    if ((g_state_cell_pairs_cap &&
                         __builtin_mul_overflow(g_state_cell_pairs_cap, 2u,
                                                &cap)) ||
                        __builtin_mul_overflow(cap, sizeof(*g_state_cell_pairs),
                                               &bytes))
                        cetta_oom(SIZE_MAX);
                    g_state_cell_pairs = cetta_realloc(
                        g_state_cell_pairs, bytes);
                    g_state_cell_pairs_cap = cap;
                }
                g_state_cell_pairs[g_state_cell_pairs_len++] =
                    (StateCellPair){ca, cb};
                frame->task = ATOM_COMPARE_STATE_END;
                atom_compare_push(&work, left_value, right_value,
                    frame->mode == ATOM_COMPARE_RESOLVED_SPACES
                        ? frame->mode : ATOM_COMPARE_STRUCTURAL, 0u, true);
                continue;
            }
            }
            break;
        }
        if (!equal)
            goto comparison_failed;
completed:
        if (frame->task == ATOM_COMPARE_STATE_END)
            g_state_cell_pairs_len--;
        if (frame->owns_scope)
            atom_pair_memory_end(&work.scopes[--work.scope_len].pairs);
        work.len--;
    }
    atom_pair_memory_end(&work.scopes[0].pairs);
    g_state_cell_pairs_len = state_base;
    if (work.frames != work.inline_frames)
        free(work.frames);
    if (work.scopes != work.inline_scopes)
        free(work.scopes);
    if (state_observations)
        atom_state_observations_free(state_observations);
    return true;

comparison_failed:
    while (work.scope_len)
        atom_pair_memory_end(&work.scopes[--work.scope_len].pairs);
    g_state_cell_pairs_len = state_base;
    if (work.frames != work.inline_frames)
        free(work.frames);
    if (work.scopes != work.inline_scopes)
        free(work.scopes);
    if (state_observations)
        atom_state_observations_free(state_observations);
    return false;
}

bool atom_is_number(const Atom *atom) {
    if (atom->kind != ATOM_GROUNDED)
        return false;
    switch (atom->ground.gkind) {
    case GV_INT:
    case GV_FLOAT:
    case GV_BIGINT:
    case GV_RATIONAL:
        return true;
    default:
        return false;
    }
}

#if CETTA_BUILD_WITH_GMP
static bool atom_number_get_mpq(const Atom *atom, mpq_t out) {
    switch (atom->ground.gkind) {
    case GV_INT: {
        char text[32];
        snprintf(text, sizeof(text), "%" PRId64, atom->ground.ival);
        return mpq_set_str(out, text, 10) == 0;
    }
    case GV_FLOAT:
        if (!isfinite(atom->ground.fval))
            return false;
        mpq_set_d(out, atom->ground.fval);
        return true;
    case GV_BIGINT: {
        mpz_t integer;
        mpz_init(integer);
        bool ok = atom_bigint_get_mpz(atom, integer);
        if (ok)
            mpq_set_z(out, integer);
        mpz_clear(integer);
        return ok;
    }
    case GV_RATIONAL:
        return atom_rational_get_mpq(atom, out);
    default:
        return false;
    }
}
#endif

/* Numbers of any representation, by exact value.  A NaN equals nothing. */
static bool atom_numbers_value_eq(Atom *a, Atom *b) {
    GroundedKind left = a->ground.gkind;
    GroundedKind right = b->ground.gkind;
    if (left == GV_FLOAT && right == GV_FLOAT)
        return a->ground.fval == b->ground.fval;
    if (left == right)
        return atom_eq(a, b);
    if (left == GV_INT && right == GV_FLOAT)
        return float_is_int64(b->ground.fval, a->ground.ival);
    if (left == GV_FLOAT && right == GV_INT)
        return float_is_int64(a->ground.fval, b->ground.ival);
#if CETTA_BUILD_WITH_GMP
    mpq_t x, y;
    mpq_inits(x, y, NULL);
    bool equal = atom_number_get_mpq(a, x) &&
                 atom_number_get_mpq(b, y) && mpq_equal(x, y);
    mpq_clears(x, y, NULL);
    return equal;
#else
    /* Exact values on decimal rationals; a float's is its own exactly, and
     * a NaN or an infinity equals no exact number. */
    CettaDecRat x, y;
    cetta_decrat_init(&x);
    cetta_decrat_init(&y);
    bool equal =
        (left == GV_FLOAT ? cetta_decrat_set_d(&x, a->ground.fval)
                          : cetta_decrat_set_atom(&x, a)) &&
        (right == GV_FLOAT ? cetta_decrat_set_d(&y, b->ground.fval)
                           : cetta_decrat_set_atom(&y, b)) &&
        cetta_decrat_cmp(&x, &y) == 0;
    cetta_decrat_free(&x);
    cetta_decrat_free(&y);
    return equal;
#endif
}

/* PeTTa's == on two leaves of a term: numbers by value, every NaN one
 * value; any other leaf as itself. */
static bool atom_petta_leaf_eq(Atom *a, Atom *b) {
    if (atom_is_number(a) && atom_is_number(b)) {
        if (a->ground.gkind == GV_FLOAT && b->ground.gkind == GV_FLOAT)
            return a->ground.fval == b->ground.fval ||
                   (isnan(a->ground.fval) && isnan(b->ground.fval));
        return atom_numbers_value_eq(a, b);
    }
    return atom_eq(a, b);
}

/* all_numbers: every representation compares by value, as PeTTa's == does,
 * and every NaN equals every NaN and nothing else (PeTTaLeafEquality).
 * Otherwise numbers compare as the HE lane's atoms do (atom_eq), except that
 * a NaN is never equal to itself. */
static uint32_t value_hash_mix(uint32_t h, uint32_t v) {
    return ((h << 5) + h) ^ v;
}

double cetta_number_value_double(const Atom *atom) {
    double value = 0.0;
    switch (atom->ground.gkind) {
    case GV_INT:
        value = (double)atom->ground.ival;
        break;
    case GV_FLOAT:
        value = atom->ground.fval;
        break;
    case GV_BIGINT:
#if CETTA_BUILD_WITH_GMP
        {
            mpz_srcptr big = atom_bigint_mpz_view(atom);
            if (big) {
                value = mpz_get_d(big);
                break;
            }
        }
#endif
        value = strtod(atom_bigint_cstr(atom), NULL);
        break;
    case GV_RATIONAL:
#if CETTA_BUILD_WITH_GMP
        if (atom->ground.rational && atom->ground.rational->has_value) {
            value = mpq_get_d(atom->ground.rational->value);
            break;
        }
        {
            mpq_t q;
            mpq_init(q);
            value = atom_rational_get_mpq(atom, q) ? mpq_get_d(q) : 0.0;
            mpq_clear(q);
        }
#else
        {
            /* Rounded toward zero as mpq_get_d rounds: a rational equal to
             * a float hashes as that float. */
            CettaDecRat q;
            cetta_decrat_init(&q);
            value = cetta_decrat_set_atom(&q, atom) ? cetta_decrat_get_d(&q) : 0.0;
            cetta_decrat_free(&q);
        }
#endif
        break;
    default:
        break;
    }
    return value;
}

/* Whether NUMBER, no float itself, equals VALUE, the double it converts to. */
static bool atom_number_is_double(const Atom *number, double value) {
    if (number->ground.gkind == GV_INT)
        return float_is_int64(value, number->ground.ival);
#if CETTA_BUILD_WITH_GMP
    if (number->ground.gkind == GV_BIGINT && isfinite(value)) {
        mpz_srcptr integer = atom_bigint_mpz_view(number);
        if (integer)
            return mpz_cmp_d(integer, value) == 0;
    }
#endif
    Atom nearest;
    atom_scalar_leaf_float(&nearest, value);
    return atom_numbers_value_eq((Atom *)number, &nearest);
}

/* A number hashed by its value as a double, with the two zeros folded.  Two
 * numbers of equal value always convert to the same double, whatever their
 * kinds, so they hash alike.  A number that no float equals goes by its own
 * digits, or all long integers with one nearest float would collide; where
 * numbers of different kinds compare after rounding, they have to. */
static uint32_t atom_number_value_hash(const Atom *atom) {
    if (!atom_is_number(atom))
        return atom_hash((Atom *)atom);
    double value = cetta_number_value_double(atom);
    if (atom->ground.gkind != GV_FLOAT && !atom_he_rounds_mixed_numbers() &&
        !atom_number_is_double(atom, value))
        return atom_hash((Atom *)atom);
    uint32_t h = value_hash_mix(5381u, (uint32_t)ATOM_GROUNDED);
    if (isnan(value))
        return value_hash_mix(h, 3u);
    if (value == 0.0)
        value = 0.0;
    uint64_t bits = 0;
    memcpy(&bits, &value, sizeof(bits));
    return value_hash_mix(value_hash_mix(h, (uint32_t)bits),
                          (uint32_t)(bits >> 32));
}

char *cetta_he_float_exact_key_text(double value) {
#if CETTA_BUILD_WITH_GMP
    if (!atom_he_exact_semantics() || !isfinite(value) ||
        (value >= -0x1p63 && value < 0x1p63 &&
         (double)(int64_t)value == value))
        return NULL;
    mpq_t exact;
    mpq_init(exact);
    mpq_set_d(exact, value);
    char *text = mpq_get_str(NULL, 10, exact);
    mpq_clear(exact);
    size_t length = strlen(text);
    char *copy = cetta_malloc(length + 1u);
    memcpy(copy, text, length + 1u);
    gmp_free_string(text);
    return copy;
#else
    (void)value;
    return NULL;
#endif
}

uint32_t atom_value_hash(Atom *a) {
    return atom_hash_fold(a, true, false);
}

uint32_t atom_lane_hash(Atom *a) {
    if (!a)
        return 0u;
    return eval_current_language_id &&
           eval_current_language_id() == CETTA_LANGUAGE_PETTA
        ? atom_hash(a) : atom_value_hash(a);
}

static __attribute__((noinline)) bool atom_value_eq_walk(
    Atom *a, Atom *b, bool all_numbers) {
    return atom_compare_driver(a, b, ATOM_COMPARE_VALUE, all_numbers);
}

bool atom_value_eq(Atom *a, Atom *b) {
    /* Two integers are equal exactly when their values are, in every lane;
     * so is an atom that holds no NaN to itself, and in PeTTa, where every
     * NaN equals every NaN, any atom to itself. */
    if (a == b && !atom_structural_may_have_nan(a))
        return true;
    if (a->kind == ATOM_GROUNDED && b->kind == ATOM_GROUNDED &&
        a->ground.gkind == GV_INT && b->ground.gkind == GV_INT)
        return a->ground.ival == b->ground.ival;
    CettaLanguageId language = eval_current_language_id
        ? eval_current_language_id() : CETTA_LANGUAGE_HE;
    if (language != CETTA_LANGUAGE_PETTA && language != CETTA_LANGUAGE_HE)
        return atom_eq(a, b);
    if (a == b && language == CETTA_LANGUAGE_PETTA)
        return true;
    return atom_value_eq_walk(a, b, language == CETTA_LANGUAGE_PETTA);
}

typedef struct {
    Atom *left, *right;
    bool complete;
} AtomDataEqualityEntry;

typedef struct {
    AtomDataEqualityEntry *entries;
    size_t count, capacity;
} AtomDataEqualityMemo;

static size_t atom_data_equality_hash(Atom *left, Atom *right) {
    uint64_t h = hashcons_index_mix((uint64_t)(uintptr_t)left,
                                   (uint64_t)(uintptr_t)right);
    return (size_t)hashcons_index_finalize(h);
}

static AtomDataEqualityEntry *atom_data_equality_find(
    AtomDataEqualityMemo *memo, Atom *left, Atom *right) {
    size_t slot = atom_data_equality_hash(left, right) & (memo->capacity - 1u);
    while (memo->entries[slot].left &&
           (memo->entries[slot].left != left || memo->entries[slot].right != right))
        slot = (slot + 1u) & (memo->capacity - 1u);
    return &memo->entries[slot];
}

static bool atom_data_equality_grow(AtomDataEqualityMemo *memo, bool recoverable) {
    if (memo->capacity > SIZE_MAX / 2u / sizeof(*memo->entries))
        return false;
    size_t next = memo->capacity * 2u;
    AtomDataEqualityMemo grown = {.count = memo->count, .capacity = next};
    grown.entries = recoverable ? malloc(next * sizeof(*grown.entries))
                                : cetta_malloc(next * sizeof(*grown.entries));
    if (!grown.entries) return false;
    memset(grown.entries, 0, next * sizeof(*grown.entries));
    for (size_t i = 0u; i < memo->capacity; ++i) {
        AtomDataEqualityEntry entry = memo->entries[i];
        if (entry.left)
            *atom_data_equality_find(&grown, entry.left, entry.right) = entry;
    }
    if (memo->capacity > 64u)
        free(memo->entries);
    *memo = grown;
    return true;
}

static bool atom_scalar_data(const Atom *atom) {
    if (atom->kind == ATOM_SYMBOL || atom->kind == ATOM_VAR)
        return true;
    if (atom->kind != ATOM_GROUNDED)
        return false;
    switch (atom->ground.gkind) {
    case GV_INT: case GV_FLOAT: case GV_BOOL: case GV_STRING:
    case GV_BIGINT: case GV_RATIONAL:
        return true;
    default:
        return false;
    }
}

typedef struct {
    Atom *left, *right;
    CettaExprIndex next_child;
    bool entered;
    bool context_pair;
} AtomDataEqualityFrame;

static bool atom_data_leaf_identical(Atom *left, Atom *right) {
    if (left->kind == ATOM_VAR)
        return var_id_eq(left->var_id, right->var_id) &&
               atom_symbols_equal(left, right);
    if (left->kind == ATOM_GROUNDED) {
        if (left->ground.gkind != right->ground.gkind)
            return false;
        if (left->ground.gkind == GV_FLOAT)
            return memcmp(&left->ground.fval, &right->ground.fval,
                          sizeof(left->ground.fval)) == 0;
        if (left->ground.gkind == GV_INTERNAL_TAG)
            return left->ground.ival == right->ground.ival;
    }
    return atom_eq(left, right);
}

static bool atom_capture_leaf_identical(Atom *left, Atom *right) {
    if (left->kind != ATOM_GROUNDED) return atom_data_leaf_identical(left, right);
    if (left->ground.gkind != right->ground.gkind) return false;
    if (left->ground.gkind == GV_INT &&
        (left->structural_facts & ATOM_STRUCTURAL_HAS_NATIVE_HANDLE_ID)) {
        const NativeHandleIdentifier *a = (const void *)left, *b = (const void *)right;
        return left->ground.ival == right->ground.ival && a->owner == b->owner &&
            a->lifetime == b->lifetime && a->retain == b->retain &&
            a->release == b->release && a->storage == b->storage;
    }
    if (atom_scalar_data(left) || left->ground.gkind == GV_INTERNAL_TAG)
        return atom_data_leaf_identical(left, right);
    if (left->ground.gkind == GV_PRIME_NEED_CAPABILITY) {
        const CettaPrimeNeedCapability *a = atom_prime_need_capability_value(left);
        const CettaPrimeNeedCapability *b = atom_prime_need_capability_value(right);
        return a && b && a->session_id == b->session_id && a->thunk_id == b->thunk_id &&
            a->authority_id == b->authority_id && a->rights == b->rights;
    }
    if (left->ground.gkind == GV_TERM_GRAPH) {
        const CettaTermGraphRef *a = left->ground.ptr, *b = right->ground.ptr;
        return a && b && a->graph == b->graph && a->node == b->node;
    }
    return left->ground.ptr && left->ground.ptr == right->ground.ptr;
}

static CettaMatchCompletion atom_data_equal_impl(Atom *left, Atom *right, bool validated,
                                                bool exact, bool capture) {
    if (!left || !right)
        return CETTA_MATCH_INCOMPLETE;
    if (validated && left == right)
        return CETTA_MATCH_MATCHED;
    AtomDataEqualityEntry inline_entries[64] = {0};
    AtomDataEqualityMemo memo = {.capacity = 64u, .entries = inline_entries};
    size_t count = 1u, capacity = 32u;
    AtomDataEqualityFrame inline_frames[32];
    AtomDataEqualityFrame *frames = inline_frames;
    frames[0] = (AtomDataEqualityFrame){.left = left, .right = right};
    CettaMatchCompletion result = CETTA_MATCH_REFUTED;
    while (count) {
        AtomDataEqualityFrame *frame = &frames[count - 1u];
        Atom *a = frame->left, *b = frame->right;
        const CettaPrimeContext *ca = frame->context_pair ? (const void *)a : NULL;
        const CettaPrimeContext *cb = frame->context_pair ? (const void *)b : NULL;
        if (frame->context_pair) {
            if (!ca || !cb) {
                if (ca != cb) goto done;
                count--;
                continue;
            }
            if (ca->depth != cb->depth || ca->flags != cb->flags) goto done;
        } else {
            if (validated && a == b) {
                count--;
                continue;
            }
            if (!a || !b || a->kind != b->kind) goto done;
            if (capture && ((a->flags ^ b->flags) & ATOM_FLAG_HE_EVALUATED)) goto done;
            if (exact && ((a->structural_facts | b->structural_facts) &
                          ATOM_STRUCTURAL_HAS_NATIVE_HANDLE_ID)) {
                if (!capture || ((a->structural_facts ^ b->structural_facts) &
                                 ATOM_STRUCTURAL_HAS_NATIVE_HANDLE_ID)) goto done;
            }
            if (capture && a->kind == ATOM_GROUNDED &&
                a->ground.gkind == GV_PRIME_CONTEXT && b->ground.gkind == GV_PRIME_CONTEXT) {
                frame->left = (Atom *)a->ground.prime_context;
                frame->right = (Atom *)b->ground.prime_context;
                frame->context_pair = true;
                continue;
            }
        }
        bool named = !frame->context_pair && exact && a->kind == ATOM_VAR &&
                     (a->name_key || b->name_key);
        if (named && (!var_id_eq(a->var_id, b->var_id) || !a->name_key || !b->name_key))
            goto done;
        if (!frame->context_pair && a->kind != ATOM_EXPR && !named) {
            bool data_a = atom_scalar_data(a) ||
                (exact && a->kind == ATOM_GROUNDED && a->ground.gkind == GV_INTERNAL_TAG);
            bool data_b = atom_scalar_data(b) ||
                (exact && b->kind == ATOM_GROUNDED && b->ground.gkind == GV_INTERNAL_TAG);
            if (capture ? !atom_capture_leaf_identical(a, b) :
                (!data_a || !data_b ||
                 !(exact ? atom_data_leaf_identical(a, b) : atom_eq(a, b)))) goto done;
            count--;
            continue;
        }
        if (!frame->context_pair && !named && a->expr.len != b->expr.len) goto done;
        if (!frame->entered) {
            if (memo.count >= memo.capacity / 2u && !atom_data_equality_grow(&memo, capture))
                goto incomplete;
            AtomDataEqualityEntry *entry = atom_data_equality_find(&memo, a, b);
            if (entry->left) {
                if (!entry->complete) /* Active pair: a cyclic comparison. */
                    goto incomplete;
                count--;
                continue;
            }
            *entry = (AtomDataEqualityEntry){.left = a, .right = b};
            memo.count++;
            frame->entered = true;
        }
        CettaExprIndex children = frame->context_pair ? 3u : named ? 1u : a->expr.len;
        if (frame->next_child < children) {
            CettaExprIndex index = frame->next_child++;
            AtomDataEqualityFrame child = {0};
            if (frame->context_pair) {
                child.left = index == 0u ? ca->key : index == 1u ? ca->value : (Atom *)ca->parent;
                child.right = index == 0u ? cb->key : index == 1u ? cb->value : (Atom *)cb->parent;
                child.context_pair = index == 2u;
            } else {
                child.left = named ? a->name_key : a->expr.elems[index];
                child.right = named ? b->name_key : b->expr.elems[index];
            }
            if (count == capacity) {
                if (capacity > SIZE_MAX / 2u / sizeof(*frames))
                    goto incomplete;
                size_t next_capacity = capacity * 2u;
                AtomDataEqualityFrame *next;
                if (frames == inline_frames) {
                    next = capture ? malloc(next_capacity * sizeof(*frames))
                                   : cetta_malloc(next_capacity * sizeof(*frames));
                    if (!next) goto incomplete;
                    memcpy(next, inline_frames, count * sizeof(*frames));
                } else
                    next = capture ? realloc(frames, next_capacity * sizeof(*frames))
                                   : cetta_realloc(frames, next_capacity * sizeof(*frames));
                if (!next) goto incomplete;
                frames = next;
                capacity = next_capacity;
            }
            frames[count++] = child;
        } else {
            atom_data_equality_find(&memo, a, b)->complete = true;
            count--;
        }
    }
    result = CETTA_MATCH_MATCHED;
    goto done;
incomplete:
    result = CETTA_MATCH_INCOMPLETE;
done:
    if (frames != inline_frames)
        free(frames);
    if (memo.entries != inline_entries)
        free(memo.entries);
    return result;
}

bool atom_data_equal(Atom *left, Atom *right) {
    return atom_data_equal_impl(left, right, false, false, false) == CETTA_MATCH_MATCHED;
}

bool atom_data_equal_validated(Atom *left, Atom *right) {
    return atom_data_equal_impl(left, right, true, false, false) == CETTA_MATCH_MATCHED;
}

bool atom_data_identical(Atom *left, Atom *right) {
    return atom_data_equal_impl(left, right, false, true, false) == CETTA_MATCH_MATCHED;
}

bool atom_capture_identical(Atom *left, Atom *right) {
    return atom_capture_identical_checked(left, right) == CETTA_MATCH_MATCHED;
}

CettaMatchCompletion atom_capture_identical_checked(Atom *left, Atom *right) {
    return atom_data_equal_impl(left, right, false, true, true);
}

/* ── Printing ───────────────────────────────────────────────────────────── */

/* ── Deep copy ──────────────────────────────────────────────────────────── */

/* GlobalDomainInspectionV2 counts these service sites, not elapsed CPU
 * or allocator internals. Every variable-length loop and hash probe below
 * spends before reading/writing its slot. Ordinary copying has no meter. */
static bool atom_deep_copy_inspect(AtomDeepCopyGlobalInspection *inspection,
        size_t limit,size_t indexes,size_t analyses) {
    if(!inspection)return true;
    if(inspection->index_visits>limit ||
        inspection->analysis_steps>limit-inspection->index_visits)return false;
    size_t remaining=limit-inspection->index_visits-inspection->analysis_steps;
    if(indexes>remaining || analyses>remaining-indexes)return false;
    inspection->index_visits+=indexes;inspection->analysis_steps+=analyses;
    return true;
}
static bool atom_deep_copy_memo_clear_inspected(AtomDeepCopyMemoSlot *slots,
        size_t cap,AtomDeepCopyGlobalInspection *inspection,size_t limit) {
    for(size_t i=0u;i<cap;i++) {
        if(!atom_deep_copy_inspect(inspection,limit,1u,0u))return false;
        slots[i].src=NULL;slots[i].dst=NULL;
    }
    return true;
}

/* A multi-root copy can later be asked for any suffix. Nearby source
 * addresses share a directory entry. The full address is reconstructed
 * by a block, a slot and a byte offset. A different offset in an occupied
 * slot uses the ordinary table, as does a refused page allocation. */
enum {
    COPY_PAGE_WIDTH = 64, COPY_SLOT_BYTES = 64,
    COPY_PAGE_BYTES = COPY_PAGE_WIDTH * COPY_SLOT_BYTES,
    COPY_PAGE_HINTS = 8, COPY_PAGE_BATCH = 256,
    COPY_PAGE_INITIAL = 16, COPY_PAGE_PRICE = 24
};

typedef struct {
    uintptr_t block;
    uint8_t offsets[COPY_PAGE_WIDTH];
    Atom *images[COPY_PAGE_WIDTH];
} AtomCopyPage;

typedef struct AtomCopyPages {
    CettaU64Index index;
    uintptr_t previous;
    AtomCopyPage **batches;
    AtomCopyPage *hints[COPY_PAGE_HINTS];
    uint32_t count;
    size_t capacity;
    uint64_t credit;
} AtomCopyPages;

static void atom_copy_pages_start(AtomDeepCopySession *session) {
    if (session->region.pages || !cetta_u64_index_init || !cetta_u64_index_free ||
        !cetta_u64_index_find || !cetta_u64_index_insert || !cetta_u64_index_bytes)
        return;
    AtomCopyPages *d = calloc(1, sizeof(*d));
    if (!d)
        return;
    cetta_runtime_stats_add(CETTA_RUNTIME_COUNTER_ATOM_TRANSPORT_METADATA_ALLOC_BYTES,
                            sizeof(*d));
    cetta_u64_index_init(&d->index);
    d->credit = COPY_PAGE_INITIAL * COPY_PAGE_PRICE;
    session->region.pages = d;
    session->memo.region = &session->region;
}

static void atom_copy_pages_free(AtomCopyPages *d) {
    if (!d)
        return;
    for (uint32_t i = 0; i < d->count / COPY_PAGE_BATCH + (d->count % COPY_PAGE_BATCH != 0); ++i) {
        cetta_runtime_stats_add(CETTA_RUNTIME_COUNTER_ATOM_TRANSPORT_METADATA_FREE_BYTES,
                                COPY_PAGE_BATCH * sizeof(AtomCopyPage));
        free(d->batches[i]);
    }
    cetta_runtime_stats_add(CETTA_RUNTIME_COUNTER_ATOM_TRANSPORT_METADATA_FREE_BYTES,
                            sizeof(*d) + d->capacity * sizeof(*d->batches) +
                            cetta_u64_index_bytes(&d->index));
    cetta_u64_index_free(&d->index);
    free(d->batches);
    free(d);
}

/* Each distinct direct entry contributes one unit. Beyond the first
 * 16 pages each new page costs the credit of 24 entries. Only the
 * occupied rows of a batch are initialized. Addresses without a page
 * still have the ordinary index. */
static AtomCopyPage *atom_copy_add_page(AtomCopyPages *d, uintptr_t block) {
    if (d->credit < COPY_PAGE_PRICE || d->count == UINT32_MAX)
        return NULL;
    if (d->previous != block) {
        d->previous = block;
        return NULL;
    }
    size_t batch = d->count / COPY_PAGE_BATCH;
    uint32_t row = d->count % COPY_PAGE_BATCH;
    if (batch == d->capacity) {
        size_t next = d->capacity ? 2 * d->capacity : 8;
        if (next <= d->capacity || next > SIZE_MAX / sizeof(*d->batches))
            return NULL;
        AtomCopyPage **more = realloc(d->batches, next * sizeof(*more));
        if (!more)
            return NULL;
        cetta_runtime_stats_add(CETTA_RUNTIME_COUNTER_ATOM_TRANSPORT_METADATA_ALLOC_BYTES,
                                (next - d->capacity) * sizeof(*more));
        d->batches = more;
        d->capacity = next;
    }
    AtomCopyPage *rows = row ? d->batches[batch] : malloc(COPY_PAGE_BATCH * sizeof(*rows));
    if (!rows)
        return NULL;
    bool measure = cetta_runtime_stats_is_enabled();
    size_t before = measure ? cetta_u64_index_bytes(&d->index) : 0;
    CettaGsltU32IndexInsertResultV1 status = cetta_u64_index_insert(&d->index, block, d->count);
    if (measure) {
        size_t after = cetta_u64_index_bytes(&d->index);
        if (after > before)
            cetta_runtime_stats_add(CETTA_RUNTIME_COUNTER_ATOM_TRANSPORT_METADATA_ALLOC_BYTES,
                                    after - before);
        else
            cetta_runtime_stats_add(CETTA_RUNTIME_COUNTER_ATOM_TRANSPORT_METADATA_FREE_BYTES,
                                    before - after);
    }
    if (status != CETTA_GSLT_U32_INDEX_INSERTED_V1) {
        if (!row)
            free(rows);
        return NULL;
    }
    if (!row) {
        d->batches[batch] = rows;
        cetta_runtime_stats_add(CETTA_RUNTIME_COUNTER_ATOM_TRANSPORT_METADATA_ALLOC_BYTES,
                                COPY_PAGE_BATCH * sizeof(*rows));
    }
    rows[row] = (AtomCopyPage){.block = block};
    ++d->count;
    d->credit -= COPY_PAGE_PRICE;
    return &rows[row];
}

static inline AtomCopyPage *atom_copy_page(AtomCopyPages *d, uintptr_t address, bool create) {
    uintptr_t block = address / COPY_PAGE_BYTES;
    AtomCopyPage **hint = &d->hints[block % COPY_PAGE_HINTS];
    if (*hint && (*hint)->block == block)
        return *hint;
    uint32_t i;
    if (cetta_u64_index_find(&d->index, block, &i))
        return *hint = &d->batches[i / COPY_PAGE_BATCH][i % COPY_PAGE_BATCH];
    if (!create)
        return NULL;
    return *hint = atom_copy_add_page(d, block);
}

static void atom_deep_copy_memo_clear(AtomDeepCopyMemoSlot *slots,
                                      size_t cap) {
    (void)atom_deep_copy_memo_clear_inspected(slots,cap,NULL,0u);
}

static void atom_deep_copy_memo_init(AtomDeepCopyMemo *memo) {
    if (!memo)
        return;
    /* The first record opens the slots within the memo. */
    memo->slots = memo->inline_slots;
    memo->cap = 0u;
    memo->used = 0;
    memo->buffers = NULL;
    memo->buffer_cap = 0u;
    memo->buffer_used = 0u;
    memo->region = NULL;
    memo->arenas = NULL;
    memo->arena_count = 0u;
    memo->arena_capacity = 0u;
    memo->arena_symbol_table = 0u;
    memo->snapshot = false;
    memo->snapshot_unsupported = false;
    memo->snapshot_identity = 0u;
    memo->snapshot_epoch = 0u;
    memo->global_owner = NULL;
    memo->global_instance = memo->global_symbols = 0u;
    memo->global_count = 0u;
    memo->global_symbol_count = 0u;
    memo->global_unit = NULL;
    memo->global_nodes = NULL;
    memo->strip_he_marks = g_atom_deep_copy_strip_he_marks != 0u;
    memo->loan_arenas = NULL;
    memo->loan_arena_count = 0u;
}

static void atom_deep_copy_memo_free(AtomDeepCopyMemo *memo) {
    if (!memo)
        return;
    if (memo->slots != memo->inline_slots) {
        cetta_runtime_stats_add(CETTA_RUNTIME_COUNTER_ATOM_TRANSPORT_METADATA_FREE_BYTES,
            memo->cap * sizeof(*memo->slots));
        free(memo->slots);
    }
    cetta_runtime_stats_add(CETTA_RUNTIME_COUNTER_ATOM_TRANSPORT_METADATA_FREE_BYTES,
        memo->buffer_cap * sizeof(*memo->buffers));
    free(memo->buffers);
    if (memo->global_nodes) {
        atom_deep_copy_memo_free(memo->global_nodes);
        free(memo->global_nodes);
        memo->global_nodes = NULL;
    }
    free(memo->arenas);
    memo->arenas = NULL;
    memo->arena_count = 0u;
    memo->arena_capacity = 0u;
    memo->buffers = NULL;
    memo->buffer_cap = 0u;
    memo->buffer_used = 0u;
    memo->slots = memo->inline_slots;
    memo->cap = 0u;
    memo->used = 0;
}

static size_t atom_deep_copy_memo_hash(const void *src) {
    uint64_t x = (uint64_t)(uintptr_t)src;
    x >>= 4;
    x ^= x >> 33;
    x *= UINT64_C(0xff51afd7ed558ccd);
    x ^= x >> 33;
    return (size_t)x;
}

/* Prefix-buffer views have distinct Atom headers but a common end of their
 * element storage. Forwarding headers alone expands all retained prefixes
 * quadratically during a collection. This table keeps the copied extent;
 * a longer prefix extends it geometrically and a shorter one shares it.
 * Source storage is immutable for the lifetime of a copy session. */
static AtomDeepCopyBufferSlot *atom_deep_copy_buffer_lookup(
    AtomDeepCopyMemo *memo, Atom **source_end) {
    if (!memo->buffer_cap)
        return NULL;
    size_t mask = memo->buffer_cap - 1u;
    size_t pos = atom_deep_copy_memo_hash(source_end) & mask;
    while (memo->buffers[pos].source_end) {
        if (memo->buffers[pos].source_end == source_end)
            return &memo->buffers[pos];
        pos = (pos + 1u) & mask;
    }
    return NULL;
}

static bool atom_deep_copy_buffer_store(
    AtomDeepCopyMemo *memo, Atom *source, Atom *copy) {
    Atom **end = source->expr.elems + source->expr.len;
    AtomDeepCopyBufferSlot *known = atom_deep_copy_buffer_lookup(memo, end);
    if (known) {
        if (copy->expr.len > known->longest->expr.len)
            known->longest = copy;
        known->recent = copy;
        return true;
    }
    if ((memo->buffer_used + 1u) * 4u >= memo->buffer_cap * 3u) {
        size_t cap = memo->buffer_cap ? memo->buffer_cap * 2u : 16u;
        bool fallible=memo->arenas || memo->snapshot;
        if (cap < memo->buffer_cap || cap > SIZE_MAX / sizeof(*memo->buffers)) {
            if(fallible)return false;
            cetta_oom(SIZE_MAX);
        }
        AtomDeepCopyBufferSlot *slots = fallible ? malloc(cap * sizeof(*slots))
            : cetta_malloc(cap * sizeof(*slots));
        if(!slots)return false;
        cetta_runtime_stats_add(CETTA_RUNTIME_COUNTER_ATOM_TRANSPORT_METADATA_ALLOC_BYTES,
            cap * sizeof(*slots));
        memset(slots, 0, cap * sizeof(*slots));
        for (size_t i = 0u; i < memo->buffer_cap; i++) {
            AtomDeepCopyBufferSlot old = memo->buffers[i];
            if (!old.source_end)
                continue;
            size_t pos = atom_deep_copy_memo_hash(old.source_end) & (cap - 1u);
            while (slots[pos].source_end)
                pos = (pos + 1u) & (cap - 1u);
            slots[pos] = old;
        }
        cetta_runtime_stats_add(CETTA_RUNTIME_COUNTER_ATOM_TRANSPORT_METADATA_FREE_BYTES,
            memo->buffer_cap * sizeof(*memo->buffers));
        free(memo->buffers);
        memo->buffers = slots;
        memo->buffer_cap = cap;
    }
    size_t pos = atom_deep_copy_memo_hash(end) & (memo->buffer_cap - 1u);
    while (memo->buffers[pos].source_end)
        pos = (pos + 1u) & (memo->buffer_cap - 1u);
    memo->buffers[pos] = (AtomDeepCopyBufferSlot){end, copy, copy};
    memo->buffer_used++;
    return true;
}

static bool atom_deep_copy_buffer_enabled(
    const Arena *dst, const Atom *source, bool share, const AtomDeepCopyMemo *memo) {
    return !memo->snapshot && !share &&
        (!dst->hashcons || (memo->arenas && memo->global_nodes)) && source->expr.len > 0u &&
        (memo->arenas ||
         (source->structural_facts & ATOM_STRUCTURAL_FRONT_SLACK) != 0u);
}

static Atom *atom_deep_copy_buffer_view(
    Arena *dst, Atom *source, bool share, AtomDeepCopyMemo *memo) {
    if (!atom_deep_copy_buffer_enabled(dst, source, share, memo))
        return NULL;
    AtomDeepCopyBufferSlot *slot = atom_deep_copy_buffer_lookup(
        memo, source->expr.elems + source->expr.len);
    if (!slot || slot->longest->expr.len < source->expr.len)
        return NULL;
    Atom *parent = slot->recent->expr.len >= source->expr.len
        ? slot->recent : slot->longest;
    if (memo->arenas) {
        /* A mapped parent may still be filling its cells. Its captured
         * summary and known backing extent suffice; do not inspect them. */
        Atom *view = arena_alloc(dst, sizeof(*view));
        *view = *source;
        view->arena_id = dst->identity;
        view->expr.elems = parent->expr.elems + parent->expr.len - source->expr.len;
        slot->recent = view;
        return view;
    }
    Atom *view = atom_expr_suffix(
        dst, parent, parent->expr.len - source->expr.len);
    /* The copied buffer has a floor, so inspecting the preceding slot is
     * safe for every nonempty view, even when that slot is already used. */
    view->structural_facts |= ATOM_STRUCTURAL_FRONT_SLACK;
    slot->recent = view;
    return view;
}

static Atom *atom_deep_copy_memo_lookup_inspected(const AtomDeepCopyMemo *memo,
        const Atom *src,AtomDeepCopyGlobalInspection *inspection,size_t limit) {
    if(!memo||!src||!memo->cap)return NULL;
    size_t mask=memo->cap-1u,pos=atom_deep_copy_memo_hash(src)&mask;
    for(;;) {
        if(!atom_deep_copy_inspect(inspection,limit,1u,0u))return NULL;
        const AtomDeepCopyMemoSlot *slot=&memo->slots[pos];
        if(!slot->src)return NULL;
        if(slot->src==src)return slot->dst;
        pos=(pos+1u)&mask;
    }
}

static Atom *atom_deep_copy_memo_lookup(const AtomDeepCopyMemo *memo,
                                        const Atom *src) {
    return atom_deep_copy_memo_lookup_inspected(memo,src,NULL,0u);
}

static bool atom_deep_copy_memo_grow_inspected(AtomDeepCopyMemo *memo,
        AtomDeepCopyGlobalInspection *inspection,size_t limit) {
    if(!memo||memo->cap>SIZE_MAX/2u)return false;
    size_t old_cap=memo->cap;
    if(!old_cap) {
        /* The first record opens the slots within the memo. */
        if(!atom_deep_copy_memo_clear_inspected(memo->slots,
                CETTA_ATOM_DEEP_COPY_MEMO_INLINE_CAP,inspection,limit))return false;
        memo->cap=CETTA_ATOM_DEEP_COPY_MEMO_INLINE_CAP;
        return true;
    }
    size_t new_cap=old_cap*2u;
    if(new_cap>SIZE_MAX/sizeof(AtomDeepCopyMemoSlot)||
        !atom_deep_copy_inspect(inspection,limit,0u,1u))return false;
    AtomDeepCopyMemoSlot *old_slots=memo->slots;
    /* Metered and mapped graph preparation can return allocation refusal.
     * Ordinary copying retains its existing allocation service. */
    AtomDeepCopyMemoSlot *new_slots=(inspection || memo->arenas || memo->snapshot)?
        malloc(sizeof(*new_slots)*new_cap):cetta_malloc(sizeof(*new_slots)*new_cap);
    if(!new_slots)return false;
    cetta_runtime_stats_add(CETTA_RUNTIME_COUNTER_ATOM_TRANSPORT_METADATA_ALLOC_BYTES,
        sizeof(*new_slots)*new_cap);
    if(!atom_deep_copy_memo_clear_inspected(new_slots,new_cap,inspection,limit))goto fail;
    size_t used=0u;
    for(size_t i=0u;i<old_cap;i++) {
        if(!atom_deep_copy_inspect(inspection,limit,1u,0u))goto fail;
        const Atom *src=old_slots[i].src;
        Atom *dst=old_slots[i].dst;
        if(!src)continue;
        size_t mask=new_cap-1u,pos=atom_deep_copy_memo_hash(src)&mask;
        for(;;) {
            if(!atom_deep_copy_inspect(inspection,limit,1u,0u))goto fail;
            if(!new_slots[pos].src)break;
            pos=(pos+1u)&mask;
        }
        new_slots[pos].src=src;new_slots[pos].dst=dst;used++;
    }
    memo->slots=new_slots;memo->cap=new_cap;memo->used=used;
    if(old_slots!=memo->inline_slots) {
        cetta_runtime_stats_add(CETTA_RUNTIME_COUNTER_ATOM_TRANSPORT_METADATA_FREE_BYTES,
            sizeof(*old_slots)*old_cap);
        free(old_slots);
    }
    return true;
fail:
    cetta_runtime_stats_add(CETTA_RUNTIME_COUNTER_ATOM_TRANSPORT_METADATA_FREE_BYTES,
        sizeof(*new_slots)*new_cap);
    free(new_slots);return false;
}

static bool atom_deep_copy_memo_grow(AtomDeepCopyMemo *memo) {
    return atom_deep_copy_memo_grow_inspected(memo,NULL,0u);
}

static bool atom_deep_copy_memo_store_inspected(AtomDeepCopyMemo *memo,
        const Atom *src,Atom *dst,AtomDeepCopyGlobalInspection *inspection,size_t limit) {
    if(!memo||!src||!dst)return true;
    if((memo->used+1u)*4u>=memo->cap*3u &&
        !(inspection?atom_deep_copy_memo_grow_inspected(memo,inspection,limit):
            atom_deep_copy_memo_grow(memo)))return false;
    size_t mask=memo->cap-1u,pos=atom_deep_copy_memo_hash(src)&mask;
    for(;;) {
        if(!atom_deep_copy_inspect(inspection,limit,1u,0u))return false;
        AtomDeepCopyMemoSlot *slot=&memo->slots[pos];
        if(!slot->src) {
            slot->src=src;slot->dst=dst;memo->used++;return true;
        }
        if(slot->src==src) {slot->dst=dst;return true;}
        pos=(pos+1u)&mask;
    }
}

static bool atom_deep_copy_memo_store(AtomDeepCopyMemo *memo,
                                      const Atom *src,Atom *dst) {
    return atom_deep_copy_memo_store_inspected(memo,src,dst,NULL,0u);
}

static inline bool atom_deep_copy_region_dying(
    const AtomDeepCopyRegion *region, const Atom *atom) {
    for (uint32_t a = 0u; a < region->len; a++) {
        const AtomDeepCopyDyingArena *dying = &region->arenas[a];
        if (atom->arena_id != dying->identity)
            continue;
        uintptr_t address = (uintptr_t)atom;
        for (uint32_t i = 0u; i < dying->kept_len; i++) {
            if (address >= dying->kept[2u * i] &&
                address < dying->kept[2u * i + 1u])
                return false;
        }
        return true;
    }
    return false;
}

/* Pages are optional even within one session. A lookup can still
 * find a mapping installed before the directory opened. */
static __attribute__((noinline)) Atom *atom_copy_page_lookup(
        const AtomDeepCopyMemo *memo, const Atom *src) {
    uintptr_t key = (uintptr_t)src;
    const AtomCopyPage *page = atom_copy_page(memo->region->pages, key, false);
    size_t i = key / COPY_SLOT_BYTES % COPY_PAGE_WIDTH;
    if (page && page->offsets[i] == key % COPY_SLOT_BYTES && page->images[i])
        return page->images[i];
    return atom_deep_copy_memo_lookup(memo, src);
}

static __attribute__((noinline)) bool atom_copy_page_record(
        AtomDeepCopyMemo *memo, Atom *src, Atom *dst) {
    cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_ATOM_DEEP_COPY_RECORDED_IN_TABLE);
    uintptr_t key = (uintptr_t)src;
    AtomCopyPages *pages = memo->region->pages;
    AtomCopyPage *page = atom_copy_page(pages, key, true);
    size_t i = key / COPY_SLOT_BYTES % COPY_PAGE_WIDTH;
    if (page && (!page->images[i] || page->offsets[i] == key % COPY_SLOT_BYTES)) {
        pages->credit += !page->images[i];
        page->offsets[i] = key % COPY_SLOT_BYTES;
        page->images[i] = dst;
        return true;
    }
    return atom_deep_copy_memo_store(memo, src, dst);
}

/* The copy already made of `src` in this episode, or NULL. */
static inline __attribute__((always_inline)) Atom *atom_deep_copy_lookup(
    const AtomDeepCopyMemo *memo, Atom *src) {
    const AtomDeepCopyRegion *region = memo->region;
    if (region) {
        if (__builtin_expect(region->pages != NULL, 0))
            return atom_copy_page_lookup(memo, src);
        if (src->arena_id == ATOM_ARENA_ID_FORWARDED)
            return src->name_key;
        if (atom_deep_copy_region_dying(region, src))
            return NULL;
    }
    return atom_deep_copy_memo_lookup(memo, src);
}

/* Record `dst` as the copy of `src`: in place when `src` dies with the
 * episode's region, otherwise in the table. */
static inline bool atom_deep_copy_record(AtomDeepCopyMemo *memo, Atom *src,
                                         Atom *dst) {
    const AtomDeepCopyRegion *region = memo->region;
    if (region && src && dst) {
        if (__builtin_expect(region->pages != NULL, 0))
            return atom_copy_page_record(memo, src, dst);
        if (atom_deep_copy_region_dying(region, src)) {
            src->arena_id = ATOM_ARENA_ID_FORWARDED;
            src->name_key = dst;
            cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_ATOM_DEEP_COPY_RECORDED_IN_PLACE);
            return true;
        }
    }
    cetta_runtime_stats_inc(
        CETTA_RUNTIME_COUNTER_ATOM_DEEP_COPY_RECORDED_IN_TABLE);
    if (!atom_deep_copy_memo_store(memo, src, dst)) return false;
    if (memo->arenas && src == dst && src && src->kind == ATOM_EXPR &&
        src->expr.len)
        return atom_deep_copy_buffer_store(memo, src, dst);
    return true;
}

/* SHARE: the copy takes its numbers and texts from DST's own table.  A table keeps
 * what it holds as long as it lives, so an arena without one, whose copies come and
 * go, has its own leaves and puts none into the program's table. */
static Atom *atom_deep_copy_leaf(Arena *dst, Atom *src, bool share) {
    HashConsTable *table = share && g_hashcons ? dst->hashcons : NULL;
    Atom *out = NULL;

    switch (src->kind) {
    case ATOM_SYMBOL:
        /* A symbol carries nothing a copy could own, so a copy takes the
         * table's one atom for it.  An arena that interns takes its
         * published atom instead, which the terms it interns are made of;
         * one with a symbol cache already holds one atom per symbol; and
         * one may keep symbols of its own. */
        out = dst->hashcons || dst->own_symbols ||
                arena_symbol_cache_is_active(dst)
            ? NULL : atom_symbol_canonical(atom_symbol_current_id(src));
        if (!out)
            out = atom_symbol_copy(dst, src);
        break;
    case ATOM_VAR:
        out = atom_var_like(dst, src, src->var_id);
        break;
    case ATOM_GROUNDED:
        switch (src->ground.gkind) {
        case GV_INT:
            out = atom_int_copy(dst, src);
            if (table)
                out = hashcons_get(table, out);
            break;
        case GV_FLOAT:
            out = table ? hashcons_get(table, atom_float(dst, src->ground.fval))
                        : atom_float(dst, src->ground.fval);
            break;
        case GV_BOOL:
            out = table ? hashcons_get(table, atom_bool(dst, src->ground.bval))
                        : atom_bool(dst, src->ground.bval);
            break;
        case GV_STRING:
            if (!dst->hashcons &&
                (src->structural_facts & ATOM_STRUCTURAL_STRING_STORAGE)) {
                out = atom_string_retain_storage(dst, src,
                    ((const RetainedStringAtom *)src)->storage);
                break;
            }
            out = table
                ? hashcons_get(table,
                               atom_string_n(dst, src->ground.sval,
                                             src->ground.slen))
                : atom_string_n(dst, src->ground.sval, src->ground.slen);
            break;
        case GV_BIGINT:
            out = atom_bigint_copy(dst, src);
            break;
        case GV_RATIONAL:
            out = table ? hashcons_get(table, atom_rational(dst, atom_rational_cstr(src)))
                        : atom_rational(dst, atom_rational_cstr(src));
            break;
        case GV_SPACE:
            out = atom_space(dst, src->ground.ptr);
            break;
        case GV_STATE:
            out = atom_state(dst, (StateCell *)src->ground.ptr);
            break;
        case GV_CAPTURE:
            out = atom_capture(dst, (CaptureClosure *)src->ground.ptr);
            break;
        case GV_BINDINGS:
            out = atom_bindings_value(dst, src->ground.ptr);
            break;
        case GV_FOREIGN:
            out = atom_foreign(dst, (CettaForeignValue *)src->ground.ptr);
            break;
        case GV_TENSOR:
            out = atom_tensor(dst, src->ground.ptr);
            break;
        case GV_STRUCTURAL:
            out = atom_structural(dst, src->ground.ptr);
            break;
        case GV_SEAL:
            /* A copied reference keeps the object's identity. */
            out = atom_seal(dst, src->ground.ptr);
            break;
        case GV_TERM_GRAPH: {
            /* The graph is immutable: the copy shares it. */
            const CettaTermGraphRef *ref = src->ground.ptr;
            out = atom_term_graph(dst, ref->graph, ref->node);
            break;
        }
        case GV_INTERNAL_TAG:
            out = atom_internal_tag(
                dst, (CettaInternalTag)src->ground.ival);
            break;
        case GV_PRIME_NEED_CAPABILITY: {
            const CettaPrimeNeedCapability *capability =
                src->ground.prime_need_capability;
            out = capability
                      ? atom_prime_need_capability_with_rights(
                            dst, capability->session_id,
                            capability->thunk_id, capability->authority_id,
                            capability->rights)
                      : NULL;
            break;
        }
        case GV_PRIME_CONTEXT:
            out = atom_prime_context_deep_copy(
                dst, src->ground.prime_context);
            break;
        }
        break;
    case ATOM_EXPR:
        break;
    }
    return out;
}

typedef struct {
    Atom *src;
    Arena *destination;
    CettaExprIndex next;
    CettaExprLen prefix_len;
    union {
        struct {
            Atom *memo_source;
            Atom **elems;
            Atom *target; /* a buffer tail or an unpublished destination draft */
        };
        Atom *local[3];
    };
} AtomDeepCopyFrame;

/* A short plain expression is its own memo key and needs no tail.
 * Those three pointer slots can hold its children until construction.
 * Recompute their address after any growth of the pending stack. */
static inline bool atom_deep_copy_local_children(const Atom *a, bool direct) {
    return direct && a->kind == ATOM_EXPR && a->expr.len <= 3u && a->expr.len != 0u &&
           !(a->structural_facts & ATOM_STRUCTURAL_FRONT_SLACK);
}

static Arena *atom_deep_copy_destination(
        const AtomDeepCopyMemo *memo, Arena *fallback, const Atom *source) {
    if (!memo->arenas) return fallback;
    for (size_t i = 0u; i < memo->arena_count; i++)
        if (memo->arenas[i].source_identity == source->arena_id)
            return memo->arenas[i].pair.source == memo->arenas[i].pair.destination
                ? NULL : memo->arenas[i].pair.destination;
    return NULL;
}

static bool atom_deep_copy_named_variable(
        const AtomDeepCopyMemo *memo, const Atom *source) {
    return (memo->arenas || memo->snapshot) && source->kind == ATOM_VAR && source->name_key;
}

static bool atom_deep_copy_retained(
        const AtomDeepCopyMemo *memo, const Atom *source) {
    if (memo->snapshot || !memo->arenas || !(source->flags & ATOM_FLAG_ARENA_CLOSED)) return false;
    if (!source->arena_id)
        return !memo->global_nodes ||
            atom_deep_copy_memo_lookup(memo->global_nodes, source) == source;
    for (size_t i = 0u; i < memo->arena_count; i++)
        if (memo->arenas[i].source_identity == source->arena_id)
            return memo->arenas[i].pair.source == memo->arenas[i].pair.destination;
    return false;
}

/* The runtime map preserves private occurrences even when later ordinary
 * allocation uses the shared canonical service. The variable frame remains
 * held by its actual arena lifetime, independently of the copied Atom node. */
static Atom *atom_deep_copy_private_variable(Arena *destination,
        const Atom *source, Atom *name_key) {
    if (!arena_retain_frame_identity(destination,var_epoch_suffix(source->var_id)))
        return NULL;
    Atom *image=arena_alloc(destination,sizeof(*image));
    atom_header_copy(image, source);
    image->arena_id=destination->identity;
    image->name_key=name_key;
    return image;
}

/* Relocation preserves identity even for equal scalar nodes. Canonical cache
 * entries are installed separately from their actual captured slot contents. */
static Atom *atom_deep_copy_mapped_leaf(Arena *dst, Atom *source,
        bool share, AtomDeepCopyMemo *memo) {
    if (!memo->arenas && !memo->snapshot)
        return atom_deep_copy_leaf(dst, source, share);
    if (memo->global_nodes && dst->hashcons && source->kind == ATOM_VAR)
        return atom_deep_copy_private_variable(dst,source,source->name_key);
    if (memo->global_nodes && dst->hashcons && source->kind == ATOM_GROUNDED &&
        source->ground.gkind == GV_STRING) {
        size_t length=source->ground.slen;
        if (length > CETTA_STRING_BYTES_MAX || (length && !source->ground.sval))
            return NULL;
        Atom *copy=arena_alloc(dst,sizeof(*copy));
        char *bytes=arena_alloc(dst,length+1u);
        if(length)memcpy(bytes,source->ground.sval,length);
        bytes[length]='\0';
        atom_header_copy(copy, source);
        copy->arena_id=dst->identity;copy->ground.sval=bytes;
        return copy;
    }
    if (memo->snapshot && source->kind == ATOM_GROUNDED) {
        switch (source->ground.gkind) {
        case GV_INT:
            if (source->structural_facts & ATOM_STRUCTURAL_HAS_NATIVE_HANDLE_ID) {
                memo->snapshot_unsupported = true;
                return NULL;
            }
            break;
        case GV_FLOAT: case GV_BOOL: case GV_STRING: case GV_BIGINT:
        case GV_RATIONAL: case GV_INTERNAL_TAG:
            break;
        default: memo->snapshot_unsupported = true; return NULL;
        }
    }
    bool plain = source->kind == ATOM_SYMBOL ||
        (source->kind == ATOM_GROUNDED &&
         ((source->ground.gkind == GV_INT &&
           !(source->structural_facts & ATOM_STRUCTURAL_HAS_NATIVE_HANDLE_ID)) ||
          source->ground.gkind == GV_FLOAT || source->ground.gkind == GV_BOOL ||
          source->ground.gkind == GV_INTERNAL_TAG));
    Atom *copy;
    if (plain) {
#if CETTA_MANAGED_SYMBOLS
        if (source->kind == ATOM_SYMBOL && atom_symbol_is_spelled(source)) {
            /* Relocation must preserve a private node's identity while owning
             * its spelling after the source arena is retired. A header copy
             * alone retains a dangling spelling pointer. */
            copy = atom_symbol_spelled_new(dst, source->spelling->bytes,
                source->spelling->len, source->spelling->hash);
            const CettaSymbolSpelling *spelling = copy->spelling;
            atom_header_copy(copy, source);
            copy->spelling = spelling;
            copy->arena_id = dst->identity;
        } else
#endif
        {
            copy = arena_alloc(dst, sizeof(*copy));
            atom_header_copy(copy, source);
            copy->arena_id = dst->identity;
        }
    } else {
        /* A Prime context has a further independently owned syntax graph;
         * its existing opaque copy does not use this enclosing memo. */
        if (source->kind == ATOM_GROUNDED &&
            source->ground.gkind == GV_PRIME_CONTEXT) return NULL;
        copy = atom_deep_copy_leaf(dst, source, false);
    }
    if (copy) {
        copy->flags = source->flags;
        copy->structural_facts = source->structural_facts;
        copy->hash_cache = atom_hash_cache_load(source);
    }
    return copy;
}

static void atom_deep_copy_stack_free(AtomDeepCopyFrame *stack, size_t capacity) {
    cetta_runtime_stats_add(CETTA_RUNTIME_COUNTER_ATOM_TRANSPORT_METADATA_FREE_BYTES,
        capacity * sizeof(*stack));
    free(stack);
}

/* One unpublished root of the existing graph copier. The session owns the
 * continuation storage; its caller holds the source, destination and import
 * context stable until completion or cancellation. */
struct AtomDeepCopyCursor {
    AtomDeepCopyFrame *stack;
    const AtomDeepCopyFrame *first;  /* the first STACK, where its caller keeps that */
    size_t stack_len, stack_cap;
    Arena *destination;
    Atom *source, *result;
    uint32_t destination_identity;
    uint64_t destination_epoch, symbol_context;
    const HashConsTable *global, *destination_hashcons;
    const void *variable_context;
    uint64_t global_instance;
    uint32_t destination_older;
    bool started, session_root, destination_scalar_cache;
};

static void atom_deep_copy_cursor_free(AtomDeepCopyCursor *cursor) {
    if (!cursor) return;
    atom_deep_copy_stack_free(cursor->stack,cursor->stack_cap);
    cetta_runtime_stats_add(CETTA_RUNTIME_COUNTER_ATOM_TRANSPORT_METADATA_FREE_BYTES,
        sizeof(*cursor));
    free(cursor);
}

/* Both callers use this body. Inlining specializes away traversal accounting
 * for the synchronous caller's constant NULL debit, as in the owned sequencer. */
static inline __attribute__((always_inline)) AtomDeepCopyStep atom_deep_copy_run(
    Arena *dst, Atom *src, bool share, AtomDeepCopyMemo *memo,
    AtomDeepCopyResolver resolver, void *resolver_context,
    AtomDeepCopyLeafMap map, void *map_context,
    AtomDeepCopyNodeView view, void *view_context,
    AtomDeepCopyCursor *cursor, uint64_t allowance, uint64_t *used) {
    AtomDeepCopyFrame *stack = cursor->stack;
    size_t stack_len = cursor->stack_len;
    size_t stack_cap = cursor->stack_cap;
    Atom *result = NULL;
    Atom *memoized;
    uint64_t spent=0u;

#define COPY_SAVE() do { \
    cursor->stack = stack; cursor->stack_len = stack_len; \
    cursor->stack_cap = stack_cap; cursor->destination = dst; \
    if (used) *used=spent; \
} while (0)
#define COPY_COMPLETE(value) do { \
    Atom *completed_copy = (value); \
    if (!completed_copy) goto failed; \
    cursor->result = completed_copy; COPY_SAVE(); \
    return ATOM_DEEP_COPY_COMPLETE; \
} while (0)
#define COPY_DEBIT() do { \
    if (used) { \
        if (spent == allowance) { COPY_SAVE(); return ATOM_DEEP_COPY_PAUSED; } \
        ++spent; \
    } \
} while (0)

    Atom *memo_source = src;
    if (!cursor->started) {
        COPY_DEBIT();
        cursor->started = true;
        if (!dst || !src)
            goto failed;
        if (resolver && !(src = resolver(resolver_context, src)))
            goto failed;
        memoized = atom_deep_copy_lookup(memo, src);
        if (memoized)
            COPY_COMPLETE(memoized);
        if (!resolver && !map && !view && memo->loan_arena_count && atom_deep_copy_may_loan(memo, src))
            COPY_COMPLETE(atom_deep_copy_record(memo, src, src) ? src : NULL);
        if (cursor->session_root && atom_settled_for_arena(dst,src)) {
            if (!atom_deep_copy_memo_store(memo,src,src)) goto failed;
            provenance_assert_settled(src,"atom_deep_copy_session_advance.destination-closed",dst);
            COPY_COMPLETE(src);
        }
        cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_ATOM_TRANSPORT_NODE);
        memo_source = src;
        bool complete = false;
        if (view && (!view(dst, src, &src, &complete, view_context) || !src))
            goto failed;
        if (complete)
            COPY_COMPLETE(atom_deep_copy_record(memo, memo_source, src) ? src : NULL);
        if (atom_deep_copy_retained(memo, src))
            COPY_COMPLETE(atom_deep_copy_record(memo, memo_source, src) ? src : NULL);
        dst = atom_deep_copy_destination(memo, dst, src);
        if (!dst) goto failed;
        if (src->kind != ATOM_EXPR && !atom_deep_copy_named_variable(memo, src) &&
            !atom_petta_partial_tag_evidence(src)) {
            result = map ? map(dst, src, map_context)
                         : atom_deep_copy_mapped_leaf(dst, src, share, memo);
            if (!result || !atom_deep_copy_record(memo, memo_source, result))
                goto failed;
            COPY_COMPLETE(result);
        }
        result = !view && src->kind == ATOM_EXPR &&
                 atom_deep_copy_may_share(memo, src)
            ? atom_deep_copy_buffer_view(dst, src, share, memo) : NULL;
        if (result) {
            if ((memo->arenas || memo->snapshot)) {
                result->flags = src->flags;
                result->structural_facts = src->structural_facts;
                result->hash_cache = atom_hash_cache_load(src);
            }
            if (!atom_deep_copy_record(memo, src, result))
                goto failed;
            COPY_COMPLETE(result);
        }

    } else {
        dst = cursor->destination;
    }

    /* Use the frame for short vectors and an unpublished draft for
     * longer ones. Keep separate storage for views, callbacks and
     * forwarding regions. Only a finished expression enters the memo. */
    const bool direct = !dst->hashcons && !share && !view && !resolver && !map &&
                        !memo->arenas && !memo->snapshot &&
                        (!memo->region || !memo->region->len);
#define PUSH_COPY_FRAME(source_atom, memo_atom) do { \
    Atom *copy_source = (source_atom); \
    Arena *copy_destination = atom_deep_copy_destination(memo, dst, copy_source); \
    if (!copy_destination) { goto failed; } \
    Atom *copy_tail = NULL; \
    CettaExprLen child_count = copy_source->kind == ATOM_EXPR \
        ? copy_source->expr.len : 1u; \
    bool buffered = !view && !(memo->arenas || memo->snapshot) && copy_source->kind == ATOM_EXPR && \
        atom_deep_copy_may_share(memo, copy_source) && \
        atom_deep_copy_buffer_enabled(copy_destination, copy_source, share, memo); \
    if (buffered) { \
        AtomDeepCopyBufferSlot *buffer = atom_deep_copy_buffer_lookup( \
            memo, copy_source->expr.elems + copy_source->expr.len); \
        if (buffer && buffer->longest->expr.len < copy_source->expr.len) \
            copy_tail = buffer->longest; \
    } \
    CettaExprLen prefix_len = child_count - \
        (copy_tail ? copy_tail->expr.len : 0u); \
    if (child_count > 0 && \
        !cetta_expr_len_mul_fits_size(child_count, sizeof(Atom *))) \
        cetta_oom(SIZE_MAX); \
    Atom **copy_elems = NULL; \
    if ((memo->arenas || memo->snapshot) && copy_source->kind == ATOM_EXPR) { \
        if (child_count > (SIZE_MAX - sizeof(Atom) - sizeof(Atom *)) / sizeof(Atom *)) \
            cetta_oom(SIZE_MAX); \
        copy_tail = arena_alloc(copy_destination, \
            sizeof(Atom) + ((size_t)child_count + 1u) * sizeof(Atom *)); \
        atom_header_copy(copy_tail, copy_source); \
        copy_tail->arena_id = copy_destination->identity; \
        Atom **storage = (Atom **)(copy_tail + 1); \
        memset(storage, 0, ((size_t)child_count + 1u) * sizeof(Atom *)); \
        storage[0] = (Atom *)&atom_front_slack_floor; \
        copy_elems = child_count ? storage + 1u : NULL; \
        copy_tail->expr.elems = copy_elems; \
        if (!atom_deep_copy_record(memo, copy_source, copy_tail)) { \
            goto failed; \
        } \
        if (child_count && !atom_deep_copy_buffer_store(memo, copy_source, copy_tail)) { \
            goto failed; \
        } \
    } else if (prefix_len && !atom_deep_copy_local_children(copy_source, direct)) { \
        if (direct && copy_source->kind == ATOM_EXPR && !buffered && \
            !atom_deep_copy_keeps_he_mark(memo, copy_source)) { \
            copy_tail = atom_expr_builder_begin(copy_destination, prefix_len); \
            if (copy_tail) copy_elems = copy_tail->expr.elems; \
        } else { \
            copy_elems = arena_alloc(copy_destination, (size_t)prefix_len * sizeof(Atom *)); \
        } \
    } \
    if (stack_len == stack_cap) { \
        AtomDeepCopyFrame *own_stack = stack == cursor->first ? NULL : stack; \
        size_t next_cap = own_stack ? stack_cap * 2u : 64u; \
        if (next_cap < stack_cap || \
            next_cap > SIZE_MAX / sizeof(AtomDeepCopyFrame)) \
            cetta_oom(SIZE_MAX); \
        AtomDeepCopyFrame *grown_stack=(memo->arenas || memo->snapshot) \
            ? realloc(own_stack,next_cap*sizeof(*stack)) \
            : cetta_realloc(own_stack,next_cap*sizeof(*stack)); \
        if(!grown_stack) { goto failed; } \
        if (!own_stack && stack_len) \
            memcpy(grown_stack, stack, stack_len * sizeof(*stack)); \
        cetta_runtime_stats_add(CETTA_RUNTIME_COUNTER_ATOM_TRANSPORT_METADATA_ALLOC_BYTES, \
            next_cap * sizeof(AtomDeepCopyFrame)); \
        cetta_runtime_stats_add(CETTA_RUNTIME_COUNTER_ATOM_TRANSPORT_METADATA_FREE_BYTES, \
            own_stack ? stack_cap * sizeof(AtomDeepCopyFrame) : 0u); \
        stack=grown_stack; \
        stack_cap = next_cap; \
    } \
    AtomDeepCopyFrame *pending = &stack[stack_len++]; \
    pending->src = copy_source; \
    pending->destination = copy_destination; \
    pending->next = 0u; \
    pending->prefix_len = prefix_len; \
    if (atom_deep_copy_local_children(copy_source, direct)) break; \
    pending->memo_source = (memo_atom); \
    pending->target = copy_tail; \
    pending->elems = copy_elems; \
    if (prefix_len && !pending->elems) { \
        goto failed; \
    } \
} while (0)

    if (!stack_len) PUSH_COPY_FRAME(src, memo_source);
    while (stack_len > 0) {
        COPY_DEBIT();
        AtomDeepCopyFrame *frame = &stack[stack_len - 1u];

        bool local = atom_deep_copy_local_children(frame->src, direct);
        Atom **fields = local ? frame->local : frame->elems;
        if (frame->next < frame->prefix_len) {
            cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_ATOM_TRANSPORT_EDGE_VISIT);
            /* Evidence is an owned edge of the tag. Visit it in the same
             * resumable copy so its allocation and work follow the parent. */
            Atom *child = frame->src->kind == ATOM_VAR ? frame->src->name_key
                : frame->src->kind == ATOM_EXPR ? frame->src->expr.elems[frame->next]
                : atom_petta_partial_tag_evidence(frame->src);
            if (!child)
                goto failed;
            if (resolver &&
                !(child = resolver(resolver_context, child))) {
                goto failed;
            }
            Atom *child_copy = atom_deep_copy_lookup(memo, child);

            if (child_copy) {
                fields[frame->next++] = child_copy;
                continue;
            }
            if (!resolver && !map && !view && memo->loan_arena_count && atom_deep_copy_may_loan(memo, child)) {
                if (!atom_deep_copy_record(memo, child, child)) goto failed;
                fields[frame->next++] = child;
                continue;
            }
            bool retained = atom_deep_copy_retained(memo, child);
            if (retained ||
                (!map && !view && !(memo->arenas || memo->snapshot) &&
                 !(memo->strip_he_marks && atom_may_hold_he_mark(child)) &&
                 atom_settled_in(dst, child))) {
                if (!atom_deep_copy_record(memo, child, child)) {
                    goto failed;
                }
                if (!retained)
                    provenance_assert_settled(
                        child,
                        "atom_deep_copy_impl.destination-closed-child",
                        dst);
                frame = &stack[stack_len - 1u];
                fields[frame->next++] = child;
                continue;
            }
            cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_ATOM_TRANSPORT_NODE);
            Atom *memo_child = child;
            bool child_complete = false;
            if (view && (!view(dst, child, &child, &child_complete, view_context) || !child)) {
                goto failed;
            }
            if (child_complete) {
                if (!atom_deep_copy_record(memo, memo_child, child)) {
                    goto failed;
                }
                fields[frame->next++] = child;
                continue;
            }
            Arena *child_destination = atom_deep_copy_destination(memo, dst, child);
            if (!child_destination) { goto failed; }
            if (child->kind == ATOM_EXPR || atom_deep_copy_named_variable(memo, child) ||
                atom_petta_partial_tag_evidence(child)) {
                child_copy = !view && child->kind == ATOM_EXPR &&
                             atom_deep_copy_may_share(memo, child)
                    ? atom_deep_copy_buffer_view(child_destination, child, share, memo) : NULL;
                if (child_copy) {
                    if ((memo->arenas || memo->snapshot)) {
                        child_copy->flags = child->flags;
                        child_copy->structural_facts = child->structural_facts;
                        child_copy->hash_cache = atom_hash_cache_load(child);
                    }
                    if (!atom_deep_copy_record(memo, child,
                                               child_copy)) {
                        goto failed;
                    }
                    fields[frame->next++] = child_copy;
                    continue;
                }
                PUSH_COPY_FRAME(child, memo_child);
                continue;
            }
            child_copy = map ? map(child_destination, child, map_context)
                : atom_deep_copy_mapped_leaf(child_destination, child, share, memo);
            if (!child_copy || !atom_deep_copy_record(memo, memo_child, child_copy)) {
                goto failed;
            }
            frame = &stack[stack_len - 1u];
            fields[frame->next++] = child_copy;
            continue;
        }

        Arena *home = frame->destination;
        if (atom_petta_partial_tag_evidence(frame->src)) {
            result = atom_petta_partial_tag_with_evidence(home, frame->elems[0]);
        } else if (frame->src->kind == ATOM_VAR) {
            result = memo->global_nodes && home->hashcons
                ? atom_deep_copy_private_variable(home,frame->src,frame->elems[0])
                : atom_var_with_spelling_and_name_key(home, atom_symbol_current_id(frame->src),
                    frame->elems[0], frame->src->var_id);
        } else if ((memo->arenas || memo->snapshot)) {
            /* The reserved backing was filled in place, so a nested suffix
             * already names this same extent. The floor is physical space,
             * not additional FRONT_SLACK evidence for future execution. */
            result = frame->target;
        } else if (atom_deep_copy_keeps_he_mark(memo, frame->src)) {
            result = atom_he_evaluated_build(
                home, fields, frame->src->expr.len);
        } else if (!view && atom_deep_copy_may_share(memo, frame->src) &&
                   atom_deep_copy_buffer_enabled(home, frame->src, share, memo)) {
            if (frame->target) {
                result = frame->target;
                for (CettaExprLen i = frame->prefix_len; result && i > 0u; i--)
                    result = atom_expr_prepend(home, fields[i - 1u], result);
            } else {
                Atom *tail = atom_expr(home, fields + 1u,
                                       frame->prefix_len - 1u);
                result = tail ? atom_expr_prepend(home, fields[0], tail) : NULL;
            }
            if (!result || !atom_deep_copy_buffer_store(memo, frame->src, result))
                goto failed;
        } else if (!local && frame->target) {
            result = atom_expr_builder_finish(home, frame->target);
        } else {
            result = share
                ? atom_expr_shared(home, fields, frame->src->expr.len)
                : atom_expr(home, fields, frame->src->expr.len);
        }
        if ((memo->arenas || memo->snapshot) && result) {
            result->flags = frame->src->flags;
            result->structural_facts = frame->src->structural_facts;
            result->hash_cache = atom_hash_cache_load(frame->src);
        }
        Atom *key = local ? frame->src : frame->memo_source;
        if (!result || !atom_deep_copy_record(memo, key, result)) {
            goto failed;
        }
        stack_len--;
        if (stack_len > 0) {
            frame = &stack[stack_len - 1u];
            fields = atom_deep_copy_local_children(frame->src, direct) ? frame->local : frame->elems;
            fields[frame->next++] = result;
        }
    }
    COPY_COMPLETE(result);
failed:
    COPY_SAVE();
    return ATOM_DEEP_COPY_REFUSED;
#undef PUSH_COPY_FRAME
#undef COPY_DEBIT
#undef COPY_COMPLETE
#undef COPY_SAVE
}

static Atom *atom_deep_copy_impl(
    Arena *dst, Atom *src, bool share, AtomDeepCopyMemo *memo,
    AtomDeepCopyResolver resolver, void *resolver_context,
    AtomDeepCopyLeafMap map, void *map_context,
    AtomDeepCopyNodeView view, void *view_context) {
    /* Most atoms are not deep, and ask for no memory to be copied. */
    AtomDeepCopyFrame first[8];
    AtomDeepCopyCursor cursor = {
        .stack = first, .first = first, .stack_cap = sizeof(first) / sizeof(first[0])};
    AtomDeepCopyStep step = atom_deep_copy_run(dst, src, share, memo,
        resolver, resolver_context, map, map_context, view, view_context,
        &cursor, 0u, NULL);
    if (cursor.stack != first)
        atom_deep_copy_stack_free(cursor.stack, cursor.stack_cap);
    return step == ATOM_DEEP_COPY_COMPLETE ? cursor.result : NULL;
}

/* A term whose copy in DST has its summary, apart from who owns the nodes.  What
 * can be interned consists of leaves a copy owns.  An arena that interns, one with
 * an older generation and one whose scalars lie elsewhere have rules of their own,
 * and so has an evaluated mark. */
static bool atom_deep_copy_keeps_summary(const Arena *dst, const Atom *src) {
    const uint32_t flags = ATOM_FLAG_HASH_STABLE | ATOM_FLAG_HASHCONS_ELIGIBLE;
    const uint32_t facts = ATOM_STRUCTURAL_FACTS_VALID | ATOM_STRUCTURAL_HAS_HE_EVALUATED;
    return src->kind == ATOM_EXPR && (src->flags & flags) == flags &&
        (src->structural_facts & facts) == ATOM_STRUCTURAL_FACTS_VALID &&
        !dst->hashcons && !dst->older_identity && !dst->scalar_cache;
}

/* The one copy that MEMO has of a leaf. */
static Atom *atom_deep_copy_leaf_once(Arena *dst, Atom *src, AtomDeepCopyMemo *memo) {
    if (atom_petta_partial_tag_evidence(src))
        return atom_deep_copy_impl(dst, src, false, memo, NULL, NULL, NULL, NULL, NULL, NULL);
    if ((memo->used + 1u) * 4u >= memo->cap * 3u && !atom_deep_copy_memo_grow(memo))
        return NULL;
    size_t mask = memo->cap - 1u;
    size_t pos = atom_deep_copy_memo_hash(src) & mask;
    while (memo->slots[pos].src && memo->slots[pos].src != src)
        pos = (pos + 1u) & mask;
    AtomDeepCopyMemoSlot *slot = &memo->slots[pos];
    if (slot->src)
        return slot->dst;
    cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_ATOM_TRANSPORT_NODE);
    Atom *copy = atom_deep_copy_leaf(dst, src, false);
    if (!copy)
        return NULL;
    cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_ATOM_DEEP_COPY_RECORDED_IN_TABLE);
    *slot = (AtomDeepCopyMemoSlot){src, copy};
    memo->used++;
    return copy;
}

/* The last copies made of numbers and truth values, each at a place that its source
 * gives. They are small and have no parts, so one that comes back after another has
 * taken its place can be copied again. */
typedef struct {
    bool ready;
    AtomDeepCopyMemoSlot last[64];
} AtomDeepCopyScalars;
static inline Atom *atom_deep_copy_scalar(Arena *dst, Atom *src, AtomDeepCopyScalars *known) {
    if (!known->ready) {
        atom_deep_copy_memo_clear(known->last, sizeof(known->last) / sizeof(*known->last));
        known->ready = true;
    }
    const uintptr_t place = (uintptr_t)src / sizeof(Atom);
    AtomDeepCopyMemoSlot *slot =
        &known->last[(place ^ place >> 6) % (sizeof(known->last) / sizeof(*known->last))];
    if (slot->src == src)
        return slot->dst;
    cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_ATOM_TRANSPORT_NODE);
    Atom *copy = arena_alloc(dst, sizeof(*copy));
    if (!copy)
        return NULL;
    *copy = (Atom){
        .kind = ATOM_GROUNDED,
        .flags = src->flags,
        .var_id = VAR_ID_NONE,
        .symbol_number = SYMBOL_ID_NONE,
        .arena_id = dst->identity,
        .structural_facts = src->structural_facts,
        .ground = src->ground,
    };
    *slot = (AtomDeepCopyMemoSlot){src, copy};
    return copy;
}
static inline bool atom_is_deep_copy_scalar(const Atom *atom) {
    return atom->kind == ATOM_GROUNDED &&
        (atom->ground.gkind == GV_INT || atom->ground.gkind == GV_FLOAT ||
         atom->ground.gkind == GV_BOOL) &&
        !(atom->structural_facts & ATOM_STRUCTURAL_HAS_NATIVE_HANDLE_ID);
}

/* An expression whose copy goes to SLOT. */
typedef struct {
    Atom *src;
    Atom **slot;
} AtomDeepCopyPending;

/* The copy of an expression for which atom_deep_copy_keeps_summary holds.  Each
 * node takes the summary of its source, so it can be written before its children.
 * A chain then needs no stack.  A node can be met again only from an expression
 * that waits while it is entered, or from one of those entered since, so any other
 * goes unrecorded.  *OPEN is set and there is no copy if DST turns out not to own
 * a leaf. */
static Atom *atom_deep_copy_downwards(
        Arena *dst, Atom *src, AtomDeepCopyMemo *memo, bool *open) {
    AtomDeepCopyPending inline_pending[16];
    AtomDeepCopyPending *pending = inline_pending;
    size_t count = 0u, capacity = sizeof(inline_pending) / sizeof(*inline_pending);
    const bool canonical = !dst->own_symbols && !arena_symbol_cache_is_active(dst);
    AtomDeepCopyScalars scalars;
    scalars.ready = false;
    const Atom *symbol = NULL;
    Atom *symbol_copy = NULL, *result = NULL, **slot = &result;
    bool recorded = false;
    for (;;) {
        Atom *copy = recorded ? atom_deep_copy_memo_lookup(memo, src) : NULL;
        if (!copy && (src->structural_facts & ATOM_STRUCTURAL_FRONT_SLACK)) {
            /* The views of one buffer share its copy. */
            copy = atom_deep_copy_impl(dst, src, false, memo, NULL, NULL, NULL, NULL, NULL, NULL);
            if (!copy)
                goto refused;
            recorded = true;
        } else if (!copy) {
            const CettaExprLen len = src->expr.len;
            cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_ATOM_TRANSPORT_NODE);
            copy = arena_alloc(dst, sizeof(*copy) + (size_t)len * sizeof(Atom *));
            if (!copy)
                goto refused;
            Atom **elems = len ? (Atom **)(copy + 1) : NULL;
            *copy = (Atom){
                .kind = ATOM_EXPR,
                .flags = (src->flags & ~ATOM_FLAG_STORED_ORIGIN) | ATOM_FLAG_ARENA_CLOSED,
                .var_id = src->var_id,
                .symbol_number = SYMBOL_ID_NONE,
                .arena_id = dst->identity,
                .structural_facts = src->structural_facts &
                    ~(ATOM_STRUCTURAL_GENERATION_CLOSED | ATOM_STRUCTURAL_OWNER_CLOSED |
                      ATOM_STRUCTURAL_FRONT_SLACK | ATOM_STRUCTURAL_GROWING),
                .expr = {.len = len, .elems = elems},
            };
            if (count) {
                if (!atom_deep_copy_record(memo, src, copy))
                    goto refused;
                recorded = true;
            }
            /* The last expression is entered last, when nothing else waits. */
            for (CettaExprIndex i = len; i-- > 0u;) {
                cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_ATOM_TRANSPORT_EDGE_VISIT);
                Atom *child = src->expr.elems[i];
                if (atom_settled_in(dst, child)) {
                    provenance_assert_settled(
                        child, "atom_deep_copy_downwards.destination-closed-child", dst);
                    elems[i] = child;
                    continue;
                }
                if (child->kind == ATOM_EXPR) {
                    if (count == capacity) {
                        if (capacity > SIZE_MAX / 2u / sizeof(*pending))
                            cetta_oom(SIZE_MAX);
                        const size_t bytes = capacity * sizeof(*pending);
                        AtomDeepCopyPending *grown = pending == inline_pending
                            ? cetta_malloc(2u * bytes) : cetta_realloc(pending, 2u * bytes);
                        if (!grown)
                            goto refused;
                        if (pending == inline_pending)
                            memcpy(grown, pending, bytes);
                        else
                            cetta_runtime_stats_add(
                                CETTA_RUNTIME_COUNTER_ATOM_TRANSPORT_METADATA_FREE_BYTES, bytes);
                        cetta_runtime_stats_add(
                            CETTA_RUNTIME_COUNTER_ATOM_TRANSPORT_METADATA_ALLOC_BYTES, 2u * bytes);
                        pending = grown;
                        capacity *= 2u;
                    }
                    pending[count++] = (AtomDeepCopyPending){child, &elems[i]};
                    continue;
                }
                Atom *leaf;
                if (atom_is_deep_copy_scalar(child)) {
                    if (!(elems[i] = atom_deep_copy_scalar(dst, child, &scalars)))
                        goto refused;
                    continue;
                }
                if (canonical && child->kind == ATOM_SYMBOL) {
                    if (child != symbol) {
                        symbol = child;
                        symbol_copy = atom_deep_copy_leaf(dst, child, false);
                    }
                    leaf = symbol_copy;
                } else {
                    leaf = atom_deep_copy_leaf_once(dst, child, memo);
                }
                if (!leaf)
                    goto refused;
                if (!atom_graph_is_closed_for_arena(dst, leaf)) {
                    *open = true;
                    goto refused;
                }
                elems[i] = leaf;
            }
        }
        *slot = copy;
        if (!count)
            break;
        src = pending[--count].src;
        slot = pending[count].slot;
    }
    goto done;
refused:
    result = NULL;
done:
    if (pending != inline_pending) {
        cetta_runtime_stats_add(CETTA_RUNTIME_COUNTER_ATOM_TRANSPORT_METADATA_FREE_BYTES,
                                capacity * sizeof(*pending));
        free(pending);
    }
    return result;
}

Atom *atom_deep_copy_mapped(Arena *dst, Atom *src,
                           AtomDeepCopyLeafMap map, void *context) {
    AtomDeepCopyMemo memo;
    atom_deep_copy_memo_init(&memo);
    Atom *out = atom_deep_copy_impl(dst, src, false, &memo, NULL, NULL,
                                    map, context, NULL, NULL);
    atom_deep_copy_memo_free(&memo);
    return out;
}

typedef struct {
    AtomDeepCopyLeafMap map;
    void *context;
} AtomSyntaxView;

static bool atom_syntax_view_node(Arena *dst, Atom *src, Atom **view,
                                  bool *complete, void *context) {
    if (src->kind == ATOM_EXPR)
        return true;
    const AtomSyntaxView *syntax = context;
    *complete = true;
    *view = syntax->map(dst, src, syntax->context);
    return *view != NULL;
}

Atom *atom_map_syntax_view(Arena *dst, Atom *src, AtomDeepCopyLeafMap map, void *context) {
    if (!dst || !src || !map)
        return NULL;
    AtomDeepCopyMemo memo;
    atom_deep_copy_memo_init(&memo);
    memo.strip_he_marks = true;
    AtomSyntaxView syntax = {map, context};
    Atom *out = atom_deep_copy_impl(dst, src, false, &memo, NULL, NULL,
                                    NULL, NULL, atom_syntax_view_node, &syntax);
    atom_deep_copy_memo_free(&memo);
    return out;
}

Atom *atom_deep_copy_observed(Arena *dst, Atom *src,
                             AtomDeepCopyNodeView view, void *context) {
    if (!dst || !src || !view)
        return NULL;
    AtomDeepCopyMemo memo;
    atom_deep_copy_memo_init(&memo);
    Atom *out = atom_deep_copy_impl(dst, src, false, &memo, NULL, NULL,
                                   NULL, NULL, view, context);
    atom_deep_copy_memo_free(&memo);
    return out;
}

Atom *atom_deep_copy(Arena *dst, Atom *src) {
    if (!dst || !src)
        return NULL;
    if (src->kind != ATOM_EXPR && !atom_petta_partial_tag_evidence(src))
        return atom_deep_copy_leaf(dst, src, false);
    AtomDeepCopyMemo memo;
    atom_deep_copy_memo_init(&memo);
    if (atom_deep_copy_keeps_summary(dst, src)) {
        bool open = false;
        Atom *copy = atom_deep_copy_downwards(dst, src, &memo, &open);
        atom_deep_copy_memo_free(&memo);
        if (!open)
            return copy;
        atom_deep_copy_memo_init(&memo);
    }
    Atom *out = atom_deep_copy_impl(
        dst, src, false, &memo, NULL, NULL, NULL, NULL, NULL, NULL);
    atom_deep_copy_memo_free(&memo);
    return out;
}

/* A bounded cache of possible source representatives for one copy.
 * A collision or eviction can only cost a missed opportunity. Both
 * terms remain live during the call, and only the ordinary forwarding
 * table owns the relation to newly allocated destination terms. */
typedef struct {
    Atom *recent[128];
} AtomCopyValues;

static Atom *atom_copy_representative(void *context, Atom *a) {
    if (a->kind != ATOM_EXPR || a->expr.len == 0u)
        return a;
    AtomCopyValues *values = context;
    uint32_t hash = atom_hash(a);
    size_t mask = sizeof(values->recent) / sizeof(values->recent[0]) - 1u;
    Atom **slot = &values->recent[hash & mask];
    Atom *candidate = *slot;
    if (a == candidate ||
        (candidate && atom_hash(candidate) == hash && atom_eq(candidate, a)))
        return candidate;
    *slot = a;
    return a;
}

Atom *atom_copy_value(Arena *dst, Atom *src) {
    if (!dst || !atom_is_exact_data(src) || src->kind != ATOM_EXPR ||
        src->expr.len < 2u || dst->hashcons)
        return atom_deep_copy(dst, src);
    AtomCopyValues values = {0};
    AtomDeepCopyMemo memo;
    atom_deep_copy_memo_init(&memo);
    Atom *result = atom_deep_copy_impl(dst, src, false, &memo,
        atom_copy_representative, &values, NULL, NULL, NULL, NULL);
    atom_deep_copy_memo_free(&memo);
    return result;
}

Atom *atom_deep_copy_single(Arena *dst, Atom *src) {
    if (!dst || !src)
        return NULL;
    if (atom_settled_for_arena(dst, src)) {
        provenance_assert_settled(
            src, "atom_deep_copy_single.destination-closed", dst);
        return src;
    }
    return atom_deep_copy(dst, src);
}

static void atom_deep_copy_session_init(AtomDeepCopySession *session, Arena *dst) {
    session->dst = dst;
    session->destination_scope = NULL;
    session->objects_by_source = NULL;
    session->objects_by_image = NULL;
    session->object_count = session->object_capacity = 0u;
    session->resolver = NULL;
    session->resolver_context = NULL;
    session->map = NULL;
    session->map_context = NULL;
    session->failed = false;
    session->started = false;
    session->region = (AtomDeepCopyRegion){0};
    session->inventories = NULL;
    session->cursor = NULL;
    atom_deep_copy_memo_init(&session->memo);
}

AtomDeepCopySession *atom_deep_copy_session_new(Arena *dst) {
    if (!dst)
        return NULL;
    AtomDeepCopySession *session = cetta_malloc(sizeof(*session));
    if (!session) return NULL;
    cetta_runtime_stats_add(CETTA_RUNTIME_COUNTER_ATOM_TRANSPORT_METADATA_ALLOC_BYTES,
        sizeof(*session));
    atom_deep_copy_session_init(session, dst);
    return session;
}

static bool atom_deep_copy_arena_map_current(const AtomDeepCopySession *session) {
    const AtomDeepCopyMemo *memo = &session->memo;
    if (memo->global_nodes &&
        (!memo->arenas || memo->global_owner != g_hashcons ||
         memo->global_instance != hashcons_instance_id(memo->global_owner) ||
         memo->global_symbols != symbol_table_instance_id(g_symbols))) return false;
    if (memo->snapshot)
        return !memo->arenas && !memo->region && !session->resolver &&
            !session->resolver_context && !session->destination_scope &&
            session->dst->identity == memo->snapshot_identity &&
            session->dst->reset_epoch == memo->snapshot_epoch &&
            !session->dst->hashcons && !session->dst->scalar_cache &&
            !session->dst->older_identity &&
            memo->arena_symbol_table == symbol_table_instance_id(g_symbols);
    if (!memo->arenas) return true;
    if (session->resolver || session->resolver_context || memo->region ||
        memo->arena_symbol_table != symbol_table_instance_id(g_symbols)) return false;
    for (size_t i = 0u; i < memo->arena_count; i++) {
        const AtomDeepCopyArenaState *state = &memo->arenas[i];
        const Arena *source = state->pair.source;
        const Arena *destination = state->pair.destination;
        if (source->identity != state->source_identity ||
            destination->identity != state->destination_identity ||
            source->reset_epoch != state->source_epoch ||
            destination->reset_epoch != state->destination_epoch ||
            source->older_identity != state->source_older ||
            destination->older_identity != state->destination_older ||
            source->hashcons != state->hashcons ||
            destination->hashcons != state->hashcons ||
            source->scalar_cache != state->scalar_cache ||
            destination->scalar_cache != state->scalar_cache ||
            source->block_capacity != state->block_capacity ||
            destination->block_capacity != state->block_capacity ||
            source->block_growth != state->block_growth ||
            destination->block_growth != state->block_growth ||
            source->runtime_kind != state->runtime_kind ||
            destination->runtime_kind != state->runtime_kind) return false;
    }
    return true;
}


static Atom *const atom_checkpoint_static_roots[] = {
    &g_atom_list_tag, &g_atom_list_rest_tag, &g_atom_empty_list,
    &g_atom_braces_tag, &g_atom_own_tag,
};

/* Build from actual held table keys before reading any child header. The
 * service is serial here: table growth may occur between calls, never during
 * this validation. Header caches are not an immutable-cell equality claim. */
typedef struct {
    AtomDeepCopyMemo *nodes;
    AtomDeepCopyGlobalInspection *inspection;
    size_t limit;
} AtomGlobalSymbolCapture;

static bool atom_deep_copy_global_symbol(void *raw, void *context) {
    AtomGlobalSymbolCapture *capture=context;
    Atom *atom=raw;
    return atom && atom_deep_copy_memo_store_inspected(capture->nodes,atom,atom,
        capture->inspection,capture->limit);
}

static bool atom_deep_copy_global_capture(const HashConsTable *owner,
        uint64_t instance, uint64_t symbols, size_t inspection_limit,
        AtomDeepCopyGlobalInspection *inspection, AtomDeepCopyMemo **result,
        uint32_t *captured_count, uint32_t *captured_symbols,
        const Atom **captured_unit) {
    if(!instance || owner!=g_hashcons || instance!=hashcons_instance_id(owner))return false;
    uint32_t count=owner->used, size=owner->size;
    Atom **table=owner->table;
    uint32_t canonical_count=symbol_canonical_count(g_symbols);
    Atom *unit=atomic_load_explicit(&g_atom_unit_canonical,memory_order_acquire);
    if(!atom_deep_copy_inspect(inspection,inspection_limit,0u,1u))return false;
    AtomDeepCopyMemo *nodes=malloc(sizeof(*nodes));
    if (!nodes) return false;
    /* Initialization clears exactly the fixed inline extent. Reserve
     * those writes before the existing initializer can touch it. */
    if(!atom_deep_copy_inspect(inspection,inspection_limit,
        CETTA_ATOM_DEEP_COPY_MEMO_INLINE_CAP,0u)) {free(nodes);return false;}
    atom_deep_copy_memo_init(nodes);
    size_t observed=0u;
    bool ready=false;
    for (size_t i=0u;i<sizeof(atom_checkpoint_static_roots)/sizeof(*atom_checkpoint_static_roots);i++)
        if (!atom_deep_copy_memo_store_inspected(nodes,atom_checkpoint_static_roots[i],
            atom_checkpoint_static_roots[i],inspection,inspection_limit)) goto done;
    AtomGlobalSymbolCapture capture={nodes,inspection,inspection_limit};
    if (!symbol_canonical_visit(g_symbols,symbols,canonical_count,
            atom_deep_copy_global_symbol,&capture)) goto done;
    if (unit && !atom_deep_copy_memo_store_inspected(nodes,unit,unit,
            inspection,inspection_limit)) goto done;
    for (uint32_t i=0u;i<size;i++) {
        if (!atom_deep_copy_inspect(inspection,inspection_limit,1u,0u)) goto done;
        Atom *atom=table[i];
        if (!atom) continue;
        observed++;
        if (!atom_deep_copy_memo_store_inspected(nodes,atom,atom,inspection,inspection_limit)) goto done;
    }
    if (observed!=count) goto done;
    for (size_t i=0u;i<nodes->cap;i++) {
        if (!atom_deep_copy_inspect(inspection,inspection_limit,1u,0u)) goto done;
        const Atom *atom=nodes->slots[i].src;
        if (!atom) continue;
        if (!atom_deep_copy_inspect(inspection,inspection_limit,0u,1u)) goto done;
        if (atom->arena_id || !(atom->flags&ATOM_FLAG_ARENA_CLOSED)) goto done;
        if (atom->kind==ATOM_EXPR) {
            if (atom->expr.len&&!atom->expr.elems) goto done;
            for (CettaExprIndex j=0u;j<atom->expr.len;j++) {
                if (!atom_deep_copy_inspect(inspection,inspection_limit,1u,0u)) goto done;
                if (!atom_deep_copy_memo_lookup_inspected(nodes,atom->expr.elems[j],inspection,inspection_limit)) goto done;
            }
        } else if (atom->kind==ATOM_VAR&&atom->name_key) {
            if (!atom_deep_copy_inspect(inspection,inspection_limit,1u,0u)) goto done;
            if (!atom_deep_copy_memo_lookup_inspected(nodes,atom->name_key,inspection,inspection_limit)) goto done;
        }
    }
    ready=owner==g_hashcons&&instance==hashcons_instance_id(owner)&&
        symbols==symbol_table_instance_id(g_symbols)&&
        symbol_canonical_count(g_symbols)==canonical_count&&
        atomic_load_explicit(&g_atom_unit_canonical,memory_order_acquire)==unit&&owner->table==table&&
        owner->size==size&&owner->used==count;
done:
    if (!ready) { atom_deep_copy_memo_free(nodes);free(nodes);return false; }
    *result=nodes;*captured_count=count;*captured_symbols=canonical_count;
    *captured_unit=unit;return true;
}

bool atom_deep_copy_session_restrict_globals(AtomDeepCopySession *session,
        const HashConsTable *owner, size_t inspection_limit,
        AtomDeepCopyGlobalInspection *inspection) {
    if (!inspection) return false;
    *inspection=(AtomDeepCopyGlobalInspection){0};
    if (!session||session->failed||session->cursor||session->map||!session->dst||session->memo.arenas||session->memo.used||
        session->object_count||session->memo.global_nodes||session->memo.snapshot||
        session->memo.buffer_used||session->destination_scope||session->memo.region||
        session->resolver||session->resolver_context||!owner||
        owner!=g_hashcons||!owner->table||!owner->size||
        owner->used>owner->size||!g_symbols||!inspection_limit) return false;
    uint64_t instance=hashcons_instance_id(owner),symbols=symbol_table_instance_id(g_symbols);
    if (!instance||instance==UINT64_MAX||!symbols) return false;
    AtomDeepCopyMemo *nodes=NULL;uint32_t count=0u,canonical_count=0u;const Atom *unit=NULL;
    if (!atom_deep_copy_global_capture(owner,instance,symbols,inspection_limit,inspection,
            &nodes,&count,&canonical_count,&unit))
        return false;
    session->memo.global_owner=owner;session->memo.global_instance=instance;
    session->memo.global_symbols=symbols;session->memo.global_count=count;
    session->memo.global_symbol_count=canonical_count;session->memo.global_unit=unit;
    session->memo.global_nodes=nodes;return true;
}

bool atom_deep_copy_session_global_extension_budget(const AtomDeepCopySession *session,
        const HashConsTable *owner, size_t node_limit, size_t *bytes, size_t *work) {
    if (!bytes||!work) return false;
    *bytes=0u;*work=0u;
    if (!session||session->failed||!session->dst||session->map||session->resolver||
        session->destination_scope||session->memo.region||session->memo.snapshot||
        !session->memo.global_nodes||!owner||owner!=g_hashcons||
        session->memo.global_owner!=owner||!owner->table||!owner->size||
        owner->used>owner->size||owner->used>node_limit||owner->used<session->memo.global_count||
        !session->memo.global_instance||session->memo.global_instance==UINT64_MAX||
        session->memo.global_instance!=hashcons_instance_id(owner)||!g_symbols||
        session->memo.global_symbols!=symbol_table_instance_id(g_symbols)||
        (session->memo.arenas&&!atom_deep_copy_arena_map_current(session))) return false;
    /* Same-owner allocation is append-only until reclamation. A rehash
     * changes bucket storage, not these held immutable logical cells. */
    uint32_t canonical_count=symbol_canonical_count(g_symbols);
    const Atom *unit=atomic_load_explicit(&g_atom_unit_canonical,memory_order_acquire);
    if (owner->used==session->memo.global_count&&
        canonical_count==session->memo.global_symbol_count&&unit==session->memo.global_unit) return true;
    if (!atom_checkpoint_global_budget(owner,node_limit,bytes,work)||
        session->memo.global_nodes->cap>SIZE_MAX-*work) return false;
    *work+=session->memo.global_nodes->cap;return true;
}

bool atom_deep_copy_session_extend_globals(AtomDeepCopySession *session,
        const HashConsTable *owner, size_t node_limit, size_t inspection_limit,
        size_t additional_bytes, AtomDeepCopyGlobalInspection *inspection) {
    if (!inspection) return false;
    *inspection=(AtomDeepCopyGlobalInspection){0};
    size_t bytes=0u,work=0u;
    if (!atom_deep_copy_session_global_extension_budget(session,owner,node_limit,&bytes,&work)||
        bytes>additional_bytes) return false;
    if (!bytes) return true;
    AtomDeepCopyMemo *old=session->memo.global_nodes,*nodes=NULL;
    uint32_t count=0u,canonical_count=0u;const Atom *unit=NULL;
    if (!atom_deep_copy_global_capture(owner,session->memo.global_instance,
        session->memo.global_symbols,inspection_limit,inspection,&nodes,&count,
        &canonical_count,&unit)) return false;
    bool ready=false;
    for (size_t i=0u;i<old->cap;i++) {
        if (!atom_deep_copy_inspect(inspection,inspection_limit,1u,0u)) goto done;
        const Atom *atom=old->slots[i].src;
        /* Old keys are compared by address; a dropped key is never read. */
        if (atom&&atom_deep_copy_memo_lookup_inspected(nodes,atom,inspection,inspection_limit)!=atom) goto done;
    }
    ready=owner==g_hashcons&&session->memo.global_instance==hashcons_instance_id(owner)&&
        session->memo.global_symbols==symbol_table_instance_id(g_symbols)&&owner->used==count&&
        symbol_canonical_count(g_symbols)==canonical_count&&
        atomic_load_explicit(&g_atom_unit_canonical,memory_order_acquire)==unit&&
        (!session->memo.arenas||atom_deep_copy_arena_map_current(session));
done:
    if (!ready) {atom_deep_copy_memo_free(nodes);free(nodes);return false;}
    /* Only the membership carrier changes. All Atom, buffer and object
     * forwarding, mapped arena authority and source keys stay untouched. */
    session->memo.global_nodes=nodes;session->memo.global_count=count;
    session->memo.global_symbol_count=canonical_count;session->memo.global_unit=unit;
    atom_deep_copy_memo_free(old);free(old);return true;
}

bool atom_deep_copy_session_set_snapshot(AtomDeepCopySession *session) {
    if (!session || session->failed || session->cursor || session->map || !session->dst || !session->dst->identity ||
        session->dst->hashcons || session->dst->scalar_cache ||
        session->dst->older_identity || session->memo.used ||
        session->memo.buffer_used || session->memo.arenas ||
        session->memo.snapshot || session->memo.global_nodes || session->memo.region ||
        session->object_count || session->inventories || session->destination_scope ||
        session->resolver || session->resolver_context)
        return false;
    session->memo.snapshot = true;
    session->memo.snapshot_identity = session->dst->identity;
    session->memo.snapshot_epoch = session->dst->reset_epoch;
    session->memo.arena_symbol_table = symbol_table_instance_id(g_symbols);
    return true;
}

bool atom_deep_copy_session_snapshot_unsupported(const AtomDeepCopySession *session) {
    return session && session->memo.snapshot && session->memo.snapshot_unsupported;
}

Atom *atom_deep_copy_session_snapshot_image(const AtomDeepCopySession *session,
        const Arena *destination, const Atom *source) {
    if (!session || !source || session->failed || !session->memo.snapshot ||
        session->memo.snapshot_unsupported || session->dst != destination ||
        !atom_deep_copy_arena_map_current(session)) return NULL;
    return atom_deep_copy_lookup(&session->memo, (Atom *)source);
}

bool atom_deep_copy_session_maps_arena(const AtomDeepCopySession *session,
        const Arena *source, const Arena *destination) {
    if (!session || !source || !destination ||
        !atom_deep_copy_arena_map_current(session)) return false;
    for (size_t i = 0u; i < session->memo.arena_count; i++)
        if (session->memo.arenas[i].pair.source == source &&
            session->memo.arenas[i].pair.destination == destination) return true;
    return false;
}

static bool atom_deep_copy_arena_policy(const AtomDeepCopySession *session,
        const Arena *source, const Arena *destination, bool runtime_globals) {
    if (!source->hashcons && !destination->hashcons) return true;
    return runtime_globals && session->memo.global_nodes &&
        source->hashcons == session->memo.global_owner &&
        destination->hashcons == session->memo.global_owner;
}

static bool atom_deep_copy_session_set_arena_map_impl(AtomDeepCopySession *session,
        const AtomDeepCopyArenaPair *pairs, size_t count, bool runtime_globals) {
    if (runtime_globals && (!session || !session->memo.global_nodes ||
        session->memo.global_owner != g_hashcons ||
        session->memo.global_instance != hashcons_instance_id(session->memo.global_owner) ||
        session->memo.global_symbols != symbol_table_instance_id(g_symbols))) return false;
    if (!session || session->failed || session->cursor || session->map || !pairs || !count || session->memo.used ||
        session->object_count || session->inventories || session->destination_scope ||
        session->memo.buffer_used || session->memo.arenas || session->memo.snapshot || session->resolver ||
        session->resolver_context || session->memo.region ||
        count > SIZE_MAX / 2u / sizeof(AtomDeepCopyArenaState)) return false;
    bool primary = false;
    for (size_t i = 0u; i < count; i++) {
        const Arena *source = pairs[i].source;
        const Arena *destination = pairs[i].destination;
        if (!source || !destination || !source->identity || !destination->identity ||
            !atom_deep_copy_arena_policy(session,source,destination,runtime_globals) ||
            (source != destination && destination->symbol_cache) ||
            source->runtime_kind != destination->runtime_kind ||
            source->scalar_cache != destination->scalar_cache ||
            source->block_capacity != destination->block_capacity ||
            source->block_growth != destination->block_growth) return false;
        primary |= destination == session->dst;
        for (size_t j = 0u; j < count; j++) {
            if (!pairs[j].source || !pairs[j].destination ||
                (source->identity == pairs[j].destination->identity &&
                 !(i == j && source == destination)) ||
                (i != j && (source->identity == pairs[j].source->identity ||
                 destination->identity == pairs[j].destination->identity))) return false;
        }
    }
    if (!primary) return false;
    AtomDeepCopyArenaState *states = calloc(count * 2u, sizeof(*states));
    if (!states) return false;
    size_t total = count;
    for (size_t i = 0u; i < count; i++) {
        states[i].pair = pairs[i];
        const ArenaSymbolCache *cache = pairs[i].source->symbol_cache;
        if (cache && cache->owner_ready) {
            Arena *owner = arena_scalar_owner(pairs[i].destination);
            if (!owner) { free(states); return false; }
            states[total++].pair = (AtomDeepCopyArenaPair){&cache->owner, owner};
        }
    }
    for (size_t i = 0u; i < total; i++) {
        const Arena *source = states[i].pair.source;
        const Arena *destination = states[i].pair.destination;
        uint32_t older_image = 0u;
        for (size_t j = 0u; j < total; j++) {
            if (i != j && (source->identity == states[j].pair.source->identity ||
                destination->identity == states[j].pair.destination->identity)) {
                free(states); return false;
            }
            if (source->identity == states[j].pair.destination->identity &&
                !(i == j && source == destination)) {
                free(states); return false;
            }
            if (source->older_identity == states[j].pair.source->identity)
                older_image = states[j].pair.destination->identity;
        }
        if ((source->older_identity && !older_image) ||
            destination->older_identity != older_image ||
            !atom_deep_copy_arena_policy(session,source,destination,runtime_globals) || source->scalar_cache != destination->scalar_cache ||
            source->runtime_kind != destination->runtime_kind ||
            source->block_capacity != destination->block_capacity ||
            source->block_growth != destination->block_growth) {
            free(states); return false;
        }
        states[i].source_identity = source->identity;
        states[i].destination_identity = destination->identity;
        states[i].source_epoch = source->reset_epoch;
        states[i].destination_epoch = destination->reset_epoch;
        states[i].source_older = source->older_identity;
        states[i].destination_older = destination->older_identity;
        states[i].runtime_kind = source->runtime_kind;
        states[i].scalar_cache = source->scalar_cache;
        states[i].block_capacity = source->block_capacity;
        states[i].block_growth = source->block_growth;
        states[i].hashcons = source->hashcons;
    }
    session->memo.arenas = states;
    session->memo.arena_count = total;
    session->memo.arena_capacity = count * 2u;
    session->memo.arena_symbol_table = symbol_table_instance_id(g_symbols);
    /* Cache hits are part of later allocation behavior, including empty and
     * colliding slots. Copy only live source entries, never stale pointers. */
    for (size_t i = 0u; i < count; i++) {
        const Arena *source = pairs[i].source;
        /* An identity pair retains this external owner. It must neither
         * allocate into it nor replace its captured canonical cache slots. */
        if (source == pairs[i].destination) continue;
        const ArenaSymbolCache *cache = source->symbol_cache;
        if (!cache) continue;
        Arena *destination = pairs[i].destination;
        ArenaSymbolCache *image = arena_symbol_cache_ensure(destination);
        if (cache->symbol_table_instance == session->memo.arena_symbol_table) {
            for (size_t slot = 0u; slot < ARENA_SYMBOL_CACHE_CAPACITY; slot++) {
                if (!(cache->occupied & (UINT64_C(1) << slot)) ||
                    (!source->scalar_cache && cache->epochs[slot] != source->reset_epoch))
                    continue;
                Atom *value = cache->atoms[slot];
                if (!value || value->kind != ATOM_SYMBOL) return false;
                Atom *copy = atom_deep_copy_session_copy(session, value);
                if (!copy) return false;
                image->atoms[slot] = copy;
                image->epochs[slot] = destination->reset_epoch;
                image->occupied |= UINT64_C(1) << slot;
            }
        }
        for (size_t slot = 0u; slot < ARENA_INT_CACHE_CAPACITY; slot++) {
            if (!cache->ints[slot]) continue;
            Atom *copy = atom_deep_copy_session_copy(session, cache->ints[slot]);
            if (!copy) return false;
            image->ints[slot] = copy;
        }
    }
    return true;
}
bool atom_deep_copy_session_set_arena_map(AtomDeepCopySession *session,
        const AtomDeepCopyArenaPair *pairs, size_t count) {
    return atom_deep_copy_session_set_arena_map_impl(session,pairs,count,false);
}

bool atom_deep_copy_session_set_runtime_arena_map(AtomDeepCopySession *session,
        const AtomDeepCopyArenaPair *pairs, size_t count) {
    return atom_deep_copy_session_set_arena_map_impl(session,pairs,count,true);
}


static bool atom_deep_copy_private_destination(const AtomDeepCopySession *session,
                                               const Arena *dst) {
    if (!session || !dst || !session->memo.arenas ||
        !atom_deep_copy_arena_map_current(session))
        return false;
    for (size_t i = 0u; i < session->memo.arena_count; i++) {
        AtomDeepCopyArenaPair pair = session->memo.arenas[i].pair;
        if (pair.destination == dst)
            return pair.source != pair.destination;
    }
    return false;
}

bool atom_deep_copy_session_targets(const AtomDeepCopySession *session,
                                    const Arena *dst) {
    return session && dst && session->dst == dst &&
        (!session->memo.arenas || atom_deep_copy_private_destination(session, dst));
}

bool atom_deep_copy_session_private_destination(const AtomDeepCopySession *session) {
    return session && !session->failed && atom_deep_copy_arena_map_current(session) &&
        atom_deep_copy_session_targets(session, session->dst);
}

bool atom_deep_copy_destination_enter(AtomDeepCopySession *session,
    Arena *destination, AtomDeepCopyDestinationScope *scope) {
    if (!scope || scope->active ||
        !atom_deep_copy_private_destination(session, destination))
        return false;
    *scope = (AtomDeepCopyDestinationScope){session, session->dst,
        destination, session->destination_scope, true};
    session->dst = destination;
    session->destination_scope = scope;
    return true;
}

bool atom_deep_copy_destination_leave(AtomDeepCopyDestinationScope *scope) {
    if (!scope) return false;
    if (!scope->active) return true;
    AtomDeepCopySession *session = scope->session;
    if (!session || session->destination_scope != scope ||
        session->dst != scope->selected)
        return false;
    session->dst = scope->previous;
    session->destination_scope = scope->parent;
    *scope = (AtomDeepCopyDestinationScope){0};
    return true;
}

static size_t atom_deep_copy_object_slot(const AtomDeepCopyObjectSlot *slots,
    size_t capacity, const void *kind, const void *key, bool image) {
    size_t mask = capacity - 1u;
    size_t slot = (atom_deep_copy_memo_hash(key) ^
                  atom_deep_copy_memo_hash(kind)) & mask;
    while (slots[slot].source && !(slots[slot].kind == kind &&
            (image ? slots[slot].image : slots[slot].source) == key))
        slot = (slot + 1u) & mask;
    return slot;
}

static bool atom_deep_copy_object_current(const AtomDeepCopyObjectSlot *entry) {
    return !entry->retain || (entry->destination &&
        entry->destination->identity == entry->destination_identity &&
        entry->destination->reset_epoch == entry->destination_epoch);
}

bool atom_deep_copy_session_object_current(const AtomDeepCopySession *session,
    const void *kind, const void *object) {
    if (!session || !kind || !object ||
        !atom_deep_copy_arena_map_current(session)) return false;
    if (!session->object_capacity) return true;
    size_t slot = atom_deep_copy_object_slot(session->objects_by_source,
        session->object_capacity, kind, object, false);
    if (!atom_deep_copy_object_current(&session->objects_by_source[slot]))
        return false;
    slot = atom_deep_copy_object_slot(session->objects_by_image,
        session->object_capacity, kind, object, true);
    return atom_deep_copy_object_current(&session->objects_by_image[slot]);
}

void *atom_deep_copy_session_object_forwarded(const AtomDeepCopySession *session,
    const void *kind, const void *source, size_t bytes) {
    if (!session || !kind || !source || !session->object_capacity ||
        !atom_deep_copy_arena_map_current(session)) return NULL;
    size_t slot = atom_deep_copy_object_slot(session->objects_by_source,
        session->object_capacity, kind, source, false);
    const AtomDeepCopyObjectSlot *entry = &session->objects_by_source[slot];
    return entry->bytes == bytes && atom_deep_copy_object_current(entry)
        ? entry->image : NULL;
}

const void *atom_deep_copy_session_object_original(const AtomDeepCopySession *session,
    const void *kind, const void *image, size_t bytes) {
    if (!session || !kind || !image || !session->object_capacity ||
        !atom_deep_copy_arena_map_current(session)) return NULL;
    size_t slot = atom_deep_copy_object_slot(session->objects_by_image,
        session->object_capacity, kind, image, true);
    const AtomDeepCopyObjectSlot *entry = &session->objects_by_image[slot];
    return entry->bytes == bytes && atom_deep_copy_object_current(entry)
        ? entry->source : NULL;
}

static bool atom_deep_copy_session_object_record_impl(AtomDeepCopySession *session,
    const void *kind, const void *source, void *image, size_t bytes,
    AtomDeepCopyObjectLifetime retain, AtomDeepCopyObjectLifetime release) {
    if (!session || !kind || !source || !image || !bytes ||
        (retain && !session->dst) ||
        !atom_deep_copy_arena_map_current(session)) return false;
    if (session->object_capacity) {
        size_t slot = atom_deep_copy_object_slot(session->objects_by_source,
            session->object_capacity, kind, source, false);
        if (session->objects_by_source[slot].source)
            return session->objects_by_source[slot].image == image &&
                   session->objects_by_source[slot].bytes == bytes &&
                   session->objects_by_source[slot].retain == retain &&
                   session->objects_by_source[slot].release == release &&
                   atom_deep_copy_object_current(&session->objects_by_source[slot]);
        slot = atom_deep_copy_object_slot(session->objects_by_image,
            session->object_capacity, kind, image, true);
        if (session->objects_by_image[slot].source) return false;
    }
    if (session->object_count >= session->object_capacity / 2u) {
        size_t capacity = session->object_capacity;
        if (capacity > SIZE_MAX / 2u) return false;
        capacity = capacity ? capacity * 2u : 64u;
        if (capacity > SIZE_MAX / sizeof(AtomDeepCopyObjectSlot)) return false;
        AtomDeepCopyObjectSlot *sources = calloc(capacity, sizeof(*sources));
        AtomDeepCopyObjectSlot *images = calloc(capacity, sizeof(*images));
        if (!sources || !images) { free(sources); free(images); return false; }
        for (size_t i = 0u; i < session->object_capacity; i++) {
            AtomDeepCopyObjectSlot entry = session->objects_by_source[i];
            if (!entry.source) continue;
            size_t slot = atom_deep_copy_object_slot(sources, capacity,
                entry.kind, entry.source, false);
            sources[slot] = entry;
            slot = atom_deep_copy_object_slot(images, capacity,
                entry.kind, entry.image, true);
            images[slot] = entry;
        }
        free(session->objects_by_source); free(session->objects_by_image);
        session->objects_by_source = sources; session->objects_by_image = images;
        session->object_capacity = capacity;
    }
    AtomDeepCopyObjectSlot entry = {
        .kind = kind, .source = source, .image = image, .bytes = bytes,
        .retain = retain, .release = release,
        .destination = retain ? session->dst : NULL,
        .destination_identity = retain ? session->dst->identity : 0u,
        .destination_epoch = retain ? session->dst->reset_epoch : 0u,
    };
    if (retain) {
        retain(source);
        retain(image);
    }
    size_t slot = atom_deep_copy_object_slot(session->objects_by_source,
        session->object_capacity, kind, source, false);
    session->objects_by_source[slot] = entry;
    slot = atom_deep_copy_object_slot(session->objects_by_image,
        session->object_capacity, kind, image, true);
    session->objects_by_image[slot] = entry;
    session->object_count++;
    return true;
}

bool atom_deep_copy_session_object_record(AtomDeepCopySession *session,
    const void *kind, const void *source, void *image, size_t bytes) {
    return atom_deep_copy_session_object_record_impl(
        session, kind, source, image, bytes, NULL, NULL);
}

bool atom_deep_copy_session_object_record_retained(AtomDeepCopySession *session,
    const void *kind, const void *source, void *image, size_t bytes,
    AtomDeepCopyObjectLifetime retain, AtomDeepCopyObjectLifetime release) {
    return retain && release && atom_deep_copy_session_object_record_impl(
        session, kind, source, image, bytes, retain, release);
}

bool atom_deep_copy_session_destination_for_owner(
    const AtomDeepCopySession *session, const Arena *source, Arena **image) {
    if (!session || !source || !image || !session->dst ||
        !atom_deep_copy_arena_map_current(session)) return false;
    if (!session->memo.arenas) { *image = session->dst; return true; }
    for (size_t i = 0u; i < session->memo.arena_count; i++) {
        if (session->memo.arenas[i].pair.source == source) {
            *image = session->memo.arenas[i].pair.destination;
            return true;
        }
    }
    return false;
}

bool atom_deep_copy_session_owner_of_span(const AtomDeepCopySession *session,
    const void *source, size_t bytes, const Arena *fallback,
    const Arena **source_owner, Arena **image_owner) {
    if (!session || !source_owner || !image_owner || !session->dst ||
        !atom_deep_copy_arena_map_current(session)) return false;
    if (!session->memo.arenas) {
        if (!arena_has_live_span(fallback, source, bytes)) return false;
        *source_owner = fallback; *image_owner = session->dst;
        return true;
    }
    for (size_t i = 0u; i < session->memo.arena_count; i++) {
        AtomDeepCopyArenaPair pair = session->memo.arenas[i].pair;
        if (arena_has_live_span(pair.source, source, bytes)) {
            *source_owner = pair.source; *image_owner = pair.destination;
            return true;
        }
    }
    return false;
}

/* A directory is an accelerator for an ordinary non-destructive copy.
 * Cloning and relocation enumerate the complete forwarding relation,
 * including suffixes stored outside the fallback hash table. */
static bool atom_copy_pages_into(AtomDeepCopyMemo *memo, const AtomCopyPages *pages) {
    for (uint32_t row = 0; row < pages->count; row++) {
        const AtomCopyPage *page = &pages->batches[row / COPY_PAGE_BATCH][row % COPY_PAGE_BATCH];
        for (size_t i = 0u; i < COPY_PAGE_WIDTH; ++i) {
            if (!page->images[i]) continue;
            uintptr_t key = page->block * COPY_PAGE_BYTES + i * COPY_SLOT_BYTES + page->offsets[i];
            if (!atom_deep_copy_memo_store(memo, (const Atom *)key, page->images[i]))
                return false;
        }
    }
    return true;
}

AtomDeepCopySession *atom_deep_copy_session_clone(
        const AtomDeepCopySession *source) {
    if (!source || source->failed || source->cursor || source->map || !source->dst || source->resolver ||
        source->memo.arenas || source->memo.snapshot || source->memo.global_nodes || source->object_count || source->inventories ||
        source->resolver_context || source->region.len ||
        (source->memo.region && !source->region.pages) ||
        !source->memo.slots || source->memo.used > source->memo.cap ||
        source->memo.cap < CETTA_ATOM_DEEP_COPY_MEMO_INLINE_CAP ||
        source->memo.cap > SIZE_MAX / sizeof(*source->memo.slots) ||
        source->memo.buffer_used > source->memo.buffer_cap ||
        source->memo.buffer_cap > SIZE_MAX / sizeof(*source->memo.buffers) ||
        (source->memo.buffer_cap && !source->memo.buffers))
        return NULL;
    AtomDeepCopySession *copy = malloc(sizeof(*copy));
    if (!copy) return NULL;
    *copy = (AtomDeepCopySession){.dst = source->dst};
    atom_deep_copy_memo_init(&copy->memo);
    if (source->memo.cap > CETTA_ATOM_DEEP_COPY_MEMO_INLINE_CAP) {
        copy->memo.slots = malloc(source->memo.cap * sizeof(*copy->memo.slots));
        if (!copy->memo.slots) {
            copy->memo.slots = copy->memo.inline_slots;
            atom_deep_copy_session_free(copy);
            return NULL;
        }
    }
    copy->memo.cap = source->memo.cap;
    copy->memo.used = source->memo.used;
    memcpy(copy->memo.slots, source->memo.slots,
           source->memo.cap * sizeof(*copy->memo.slots));
    if (source->memo.buffer_cap) {
        copy->memo.buffers = malloc(
            source->memo.buffer_cap * sizeof(*copy->memo.buffers));
        if (!copy->memo.buffers) {
            atom_deep_copy_session_free(copy);
            return NULL;
        }
        memcpy(copy->memo.buffers, source->memo.buffers,
               source->memo.buffer_cap * sizeof(*copy->memo.buffers));
    }
    copy->memo.buffer_cap = source->memo.buffer_cap;
    copy->memo.buffer_used = source->memo.buffer_used;
    if (source->region.pages && !atom_copy_pages_into(&copy->memo, source->region.pages)) {
        atom_deep_copy_session_free(copy);
        return NULL;
    }
    return copy;
}

bool atom_deep_copy_session_relocation_targets(
        const AtomDeepCopySession *session, const Arena *destination) {
    return atom_deep_copy_session_targets(session, destination) &&
        !destination->hashcons && !session->resolver &&
        !session->resolver_context && (!session->memo.region || session->region.pages) &&
        !session->region.len && atom_deep_copy_arena_map_current(session);
}

static bool atom_deep_copy_observe_header(AtomDeepCopyMemo *views, Atom *header) {
    if (!header) return false;
    if (header->kind != ATOM_EXPR || !header->expr.len) return true;
    if (!header->expr.elems ||
        !cetta_expr_len_mul_fits_size(header->expr.len, sizeof(Atom *)))
        return false;
    return atom_deep_copy_buffer_store(views, header, header);
}

static bool atom_deep_copy_header_image_agrees(
        AtomDeepCopyMemo *views, const Atom *header, const Atom *image) {
    if (!header || !image) return false;
    if (header->kind != ATOM_EXPR || !header->expr.len) return true;
    AtomDeepCopyBufferSlot *view = atom_deep_copy_buffer_lookup(
        views, header->expr.elems + header->expr.len);
    return view && image->kind == ATOM_EXPR &&
        image->expr.len == header->expr.len && image->expr.elems &&
        image->expr.elems + image->expr.len ==
            view->recent->expr.elems + view->recent->expr.len;
}

AtomDeepCopySession *atom_deep_copy_session_relocate(
        const AtomDeepCopySession *source, AtomDeepCopySession *relocation) {
    if (!source || !relocation || relocation->cursor || source == relocation ||
        !atom_deep_copy_session_relocation_targets(relocation, relocation->dst))
        return NULL;
    if (source->region.pages) {
        AtomDeepCopySession *plain = atom_deep_copy_session_clone(source);
        if (!plain) return NULL;
        AtomDeepCopySession *moved = atom_deep_copy_session_relocate(plain, relocation);
        atom_deep_copy_session_free(plain);
        return moved;
    }
    AtomDeepCopySession *copy = atom_deep_copy_session_clone(source);
    if (!copy) return NULL;
    AtomDeepCopyMemo views, image_ends;
    atom_deep_copy_memo_init(&views);
    atom_deep_copy_memo_init(&image_ends);
    copy->dst = relocation->dst;
    if (relocation->memo.arenas) {
        copy->dst = NULL;
        for (size_t i = 0u; i < relocation->memo.arena_count; i++)
            if (relocation->memo.arenas[i].pair.source == source->dst)
                copy->dst = relocation->memo.arenas[i].pair.destination;
        if (!copy->dst) goto fail;
    }
    atom_deep_copy_memo_clear(copy->memo.slots, copy->memo.cap);
    copy->memo.used = 0u;
    if (copy->memo.buffer_cap)
        memset(copy->memo.buffers, 0,
               copy->memo.buffer_cap * sizeof(*copy->memo.buffers));
    copy->memo.buffer_used = 0u;

    /* The observed domain includes cached values and saved buffer headers,
     * not only memo keys. Equal element lists do not establish buffer aliasing.
     * Preparation uses the largest actual extent of each observed end class;
     * it cannot repair images already fractured by an enclosing copy. */
    for (size_t i = 0u; i < source->memo.cap; i++) {
        const AtomDeepCopyMemoSlot *slot = &source->memo.slots[i];
        if (!slot->src) continue;
        if (!atom_deep_copy_observe_header(&views, (Atom *)slot->src) ||
            !atom_deep_copy_observe_header(&views, slot->dst)) goto fail;
    }
    for (size_t i = 0u; i < source->memo.buffer_cap; i++) {
        const AtomDeepCopyBufferSlot *buffer = &source->memo.buffers[i];
        if (!buffer->source_end) continue;
        if (!atom_deep_copy_observe_header(&views, buffer->longest) ||
            !atom_deep_copy_observe_header(&views, buffer->recent)) goto fail;
    }
    for (size_t i = 0u; i < views.buffer_cap; i++) {
        AtomDeepCopyBufferSlot *view = &views.buffers[i];
        if (!view->source_end) continue;
        Atom *image = atom_deep_copy_session_copy(relocation, view->longest);
        if (!image || image->kind != ATOM_EXPR || !image->expr.elems ||
            image->expr.len != view->longest->expr.len) goto fail;
        Atom **end = image->expr.elems + image->expr.len;
        /* Different backing ends must not coalesce either. */
        if (atom_deep_copy_buffer_lookup(&image_ends, end)) goto fail;
        if(!atom_deep_copy_buffer_store(&image_ends, image, view->longest))goto fail;
        view->recent = image;
    }
    for (size_t i = 0u; i < source->memo.cap; i++) {
        const AtomDeepCopyMemoSlot *slot = &source->memo.slots[i];
        if (!slot->src) continue;
        if (!slot->dst) goto fail;
        Atom *key = atom_deep_copy_session_copy(relocation, (Atom *)slot->src);
        Atom *value = atom_deep_copy_session_copy(relocation, slot->dst);
        /* Distinct old keys cannot collapse into one destination key, even
         * if their cached values happen to compare equal. */
        if (!atom_deep_copy_header_image_agrees(&views, slot->src, key) ||
            !atom_deep_copy_header_image_agrees(&views, slot->dst, value) ||
            atom_deep_copy_memo_lookup(&copy->memo, key) ||
            !atom_deep_copy_memo_store(&copy->memo, key, value)) goto fail;
    }
    if (copy->memo.used != source->memo.used) goto fail;
    for (size_t i = 0u; i < source->memo.buffer_cap; i++) {
        const AtomDeepCopyBufferSlot *buffer = &source->memo.buffers[i];
        if (!buffer->source_end) continue;
        AtomDeepCopyBufferSlot *view = atom_deep_copy_buffer_lookup(
            &views, buffer->source_end);
        if (!view) goto fail;
        Atom **end = view->recent->expr.elems + view->recent->expr.len;
        if (!buffer->longest || !buffer->recent ||
            atom_deep_copy_buffer_lookup(&copy->memo, end)) goto fail;
        Atom *longest = atom_deep_copy_session_copy(relocation, buffer->longest);
        Atom *recent = atom_deep_copy_session_copy(relocation, buffer->recent);
        if (!atom_deep_copy_header_image_agrees(&views, buffer->longest, longest) ||
            !atom_deep_copy_header_image_agrees(&views, buffer->recent, recent) ||
            longest->kind != ATOM_EXPR || recent->kind != ATOM_EXPR ||
            recent->expr.len > longest->expr.len)
            goto fail;
        size_t pos = atom_deep_copy_memo_hash(end) & (copy->memo.buffer_cap - 1u);
        while (copy->memo.buffers[pos].source_end)
            pos = (pos + 1u) & (copy->memo.buffer_cap - 1u);
        copy->memo.buffers[pos] = (AtomDeepCopyBufferSlot){end, longest, recent};
        copy->memo.buffer_used++;
    }
    if (copy->memo.buffer_used != source->memo.buffer_used) goto fail;
    atom_deep_copy_memo_free(&image_ends);
    atom_deep_copy_memo_free(&views);
    return copy;
fail:
    atom_deep_copy_memo_free(&image_ends);
    atom_deep_copy_memo_free(&views);
    atom_deep_copy_session_free(copy);
    return NULL;
}

bool atom_deep_copy_session_loan_arenas(AtomDeepCopySession *session,
        const uint32_t *identities, size_t count) {
    if (!session || session->failed || session->started || session->resolver ||
        session->map || (count && !identities))
        return false;
    for (size_t index = 0u; index < count; index++) {
        if (!identities[index] || identities[index] == ARENA_ID_DEAD)
            return false;
        for (uint32_t region = 0u; region < session->region.len; region++)
            if (identities[index] == session->region.arenas[region].identity)
                return false;
    }
    session->memo.loan_arenas = identities;
    session->memo.loan_arena_count = count;
    return true;
}

AtomDeepCopySession *atom_deep_copy_session_new_mapped(
        Arena *dst, AtomDeepCopyLeafMap map, void *context) {
    if (!map)
        return NULL;
    AtomDeepCopySession *session = atom_deep_copy_session_new(dst);
    if (session) {
        session->map = map;
        session->map_context = context;
    }
    return session;
}

/* Add `arena`'s storage above `mark` to the storage dying with the session
 * (a null mark: the whole arena).  An arena already dying keeps its first
 * mark. */
bool atom_deep_copy_session_forward_region(AtomDeepCopySession *session,
                                           const Arena *arena,
                                           ArenaMark mark) {
    if (!session || session->cursor || session->map || !arena || arena->identity == 0u || session->memo.arenas || session->memo.snapshot)
        return false;
    for (size_t index = 0u; index < session->memo.loan_arena_count; index++)
        if (session->memo.loan_arenas[index] == arena->identity)
            return false;
    AtomDeepCopyRegion *region = &session->region;
    if (region->pages) {
        if (!atom_copy_pages_into(&session->memo, region->pages)) return false;
        atom_copy_pages_free(region->pages);
        region->pages = NULL;
        session->memo.region = NULL;
    }
    for (uint32_t a = 0u; a < region->len; a++) {
        if (region->arenas[a].identity == arena->identity)
            return false;
    }
    uint32_t kept_len = 0u;
    if (mark.head) {
        kept_len = 1u;
        for (const ArenaBlock *block = mark.head->next; block;
             block = block->next) {
            if (kept_len == UINT32_MAX)
                return false;
            kept_len++;
        }
    }
    uintptr_t *kept = NULL;
    if (kept_len) {
        if (SIZE_MAX / (size_t)kept_len < 2u * sizeof(*kept))
            return false;
        kept = malloc((size_t)kept_len * 2u * sizeof(*kept));
        if (!kept)
            return false;
        kept[0] = (uintptr_t)mark.head->data;
        kept[1] = (uintptr_t)mark.head->data + mark.used;
        uint32_t i = 1u;
        for (const ArenaBlock *block = mark.head->next; block;
             block = block->next, i++) {
            kept[2u * i] = (uintptr_t)block->data;
            kept[2u * i + 1u] = (uintptr_t)block->data + block->used;
        }
    }
    if (region->len == region->cap) {
        uint32_t cap = region->cap ? region->cap * 2u : 2u;
        AtomDeepCopyDyingArena *grown = cap > region->cap
            ? realloc(region->arenas, (size_t)cap * sizeof(*grown)) : NULL;
        if (!grown) {
            free(kept);
            return false;
        }
        region->arenas = grown;
        region->cap = cap;
    }
    region->arenas[region->len++] = (AtomDeepCopyDyingArena){
        .identity = arena->identity, .kept_len = kept_len, .kept = kept,
    };
    session->memo.region = region;
    return true;
}

void atom_deep_copy_session_set_resolver(
    AtomDeepCopySession *session, AtomDeepCopyResolver resolver,
    void *context) {
    if (!session || session->map || session->cursor ||
        (session->memo.loan_arena_count && session->started))
        return;
    session->memo.loan_arenas = NULL;
    session->memo.loan_arena_count = 0u;
    session->resolver = resolver;
    session->resolver_context = context;
}

/* A chain of ternary expressions sharing one constructor can keep
 * just the source and its copied payload pending. The scalar guard
 * excludes reentry through a child, and the general copier handles
 * any remaining tail. The order of completion is innermost first.
 * Only completed parents enter the session's forwarding map. */
static inline bool atom_copy_link(const Atom *a, const Atom *op) {
    return a->kind == ATOM_EXPR && a->expr.len == 3 && a->expr.elems[0] == op &&
           !(a->structural_facts & ATOM_STRUCTURAL_FRONT_SLACK) &&
           (a->expr.elems[1]->kind == ATOM_SYMBOL || atom_is_plain_integer(a->expr.elems[1]));
}

enum { COPY_LINK_MIN = 32, COPY_LINK_PAGES = 2048 };
static bool atom_copy_long_chain(const Atom *a) {
    if (a->expr.len != 3 || a->expr.elems[0]->kind != ATOM_SYMBOL)
        return false;
    const Atom *op = a->expr.elems[0];
    for (unsigned i = 0; i < COPY_LINK_MIN; ++i) {
        if (!atom_copy_link(a, op))
            return false;
        a = a->expr.elems[2];
    }
    return true;
}

static Atom *atom_copy_chain(AtomDeepCopySession *session, Atom *src) {
    typedef struct { Atom *source, *item; } Link;
    Arena *dst = session->dst;
    AtomDeepCopyMemo *memo = &session->memo;
    Atom *op = src->expr.elems[0];
    Atom *constructor = atom_deep_copy_session_copy(session, op);
    if (!constructor)
        return NULL;
    Link local[COPY_LINK_MIN], *path = local;
    size_t n = 0, cap = COPY_LINK_MIN;
    Atom *end;
    do {
        if (n == COPY_LINK_PAGES)
            atom_copy_pages_start(session);
        Atom *item = atom_deep_copy_session_copy(session, src->expr.elems[1]);
        if (!item)
            goto failed;
        if (n == cap) {
            if (cap > SIZE_MAX / 2 / sizeof(*path))
                goto failed;
            size_t bytes = cap * sizeof(*path);
            Link *more = path == local ? cetta_malloc(2 * bytes) : cetta_realloc(path, 2 * bytes);
            if (!more)
                goto failed;
            if (path == local)
                memcpy(more, local, bytes);
            else
                cetta_runtime_stats_add(CETTA_RUNTIME_COUNTER_ATOM_TRANSPORT_METADATA_FREE_BYTES,
                                        bytes);
            cetta_runtime_stats_add(CETTA_RUNTIME_COUNTER_ATOM_TRANSPORT_METADATA_ALLOC_BYTES,
                                    2 * bytes);
            cap *= 2;
            path = more;
        }
        path[n++] = (Link){src, item};
        cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_ATOM_TRANSPORT_NODE);
        cetta_runtime_stats_add(CETTA_RUNTIME_COUNTER_ATOM_TRANSPORT_EDGE_VISIT, 3);
        src = src->expr.elems[2];
        end = atom_deep_copy_lookup(memo, src);
    } while (!end && !atom_settled_in(dst, src) && atom_copy_link(src, op));
    if (!end) {
        end = atom_settled_in(dst, src)
            ? atom_deep_copy_session_copy(session, src)
            : atom_deep_copy_impl(dst, src, false, memo, NULL, NULL, NULL, NULL, NULL, NULL);
        if (!end)
            goto failed;
    }
    while (n) {
        Link link = path[--n];
        end = atom_expr3(dst, constructor, link.item, end);
        if (!end || !atom_deep_copy_record(memo, link.source, end))
            goto failed;
    }
    goto done;
failed:
    end = NULL;
done:
    if (path != local) {
        cetta_runtime_stats_add(CETTA_RUNTIME_COUNTER_ATOM_TRANSPORT_METADATA_FREE_BYTES,
                                cap * sizeof(*path));
        free(path);
    }
    return end;
}

Atom *atom_deep_copy_session_copy(AtomDeepCopySession *session, Atom *src) {
    if (!session || !session->dst || session->failed || session->cursor)
        return NULL;
    if (!src || !atom_deep_copy_arena_map_current(session)) {
        session->failed = true;
        return NULL;
    }
    session->started = true;
    if (session->resolver &&
        !(src = session->resolver(session->resolver_context, src))) {
        session->failed = true;
        return NULL;
    }
    Atom *forwarded = atom_deep_copy_lookup(&session->memo, src);
    if (forwarded)
        return forwarded;
    if (!session->resolver && !session->map && session->memo.loan_arena_count &&
        atom_deep_copy_may_loan(&session->memo, src))
        return atom_deep_copy_memo_store(&session->memo, src, src) ? src : NULL;
    /*
     * Arena ownership proves where the root allocation lives, not where its
     * transitive children live.  A destination-owned expression can still
     * reference a temporary-arena child.  Elision therefore additionally
     * requires the compositional arena-closure proof established by atom
     * constructors.  The per-episode forwarding table remains authoritative
     * for every graph copied during this episode.
     */
    if (!session->map && !session->memo.arenas && !session->memo.snapshot &&
        atom_settled_for_arena(session->dst, src)) {
        if (!atom_deep_copy_memo_store(&session->memo, src, src))
            return NULL;
        provenance_assert_settled(
            src, "atom_deep_copy_session_copy.destination-closed",
            session->dst);
        return src;
    }
    Atom *out;
    if (!session->resolver && !session->map && !session->region.len &&
        !session->memo.arenas && !session->memo.snapshot && !session->memo.global_nodes &&
        !session->memo.loan_arena_count && atom_deep_copy_keeps_summary(session->dst, src) &&
        atom_copy_long_chain(src))
        out = atom_copy_chain(session, src);
    else
        out = atom_deep_copy_impl(
            session->dst, src, false, &session->memo,
            session->resolver, session->resolver_context,
            session->map, session->map_context, NULL, NULL);
    if (!out)
        session->failed = true;
    return out;
}

bool atom_deep_copy_session_pending(const AtomDeepCopySession *session) {
    return session && session->cursor;
}

AtomDeepCopyStep atom_deep_copy_session_advance(AtomDeepCopySession *session,
    Atom *src, uint64_t allowance, Atom **out, uint64_t *used) {
    if (out) *out = NULL;
    if (used) *used = 0u;
    if (!session || !src || !out || !used || !session->dst || session->failed ||
        session->map || session->resolver || session->memo.arenas ||
        session->memo.snapshot || session->memo.global_nodes || session->memo.region ||
        session->destination_scope)
        return ATOM_DEEP_COPY_REFUSED;
    AtomDeepCopyCursor *cursor = session->cursor;
    if (cursor && cursor->source != src)
        return ATOM_DEEP_COPY_REFUSED;
    if (!allowance)
        return ATOM_DEEP_COPY_PAUSED;
    if (!cursor) {
        cursor = calloc(1u, sizeof(*cursor));
        if (!cursor) return ATOM_DEEP_COPY_REFUSED;
        cetta_runtime_stats_add(CETTA_RUNTIME_COUNTER_ATOM_TRANSPORT_METADATA_ALLOC_BYTES,
            sizeof(*cursor));
        cursor->source = src;
        cursor->session_root = true;
        cursor->destination_identity = session->dst->identity;
        cursor->destination_epoch = session->dst->reset_epoch;
        cursor->destination_hashcons = session->dst->hashcons;
        cursor->destination_older = session->dst->older_identity;
        cursor->destination_scalar_cache = session->dst->scalar_cache;
        cursor->symbol_context = symbol_table_instance_id(g_symbols);
        cursor->variable_context = g_var_intern;
        cursor->global = g_hashcons;
        cursor->global_instance = g_hashcons?hashcons_instance_id(g_hashcons):0u;
        session->cursor = cursor;
    }
    AtomDeepCopyStep step = ATOM_DEEP_COPY_REFUSED;
    if (cursor->destination_identity == session->dst->identity &&
        cursor->destination_epoch == session->dst->reset_epoch &&
        cursor->destination_hashcons == session->dst->hashcons &&
        cursor->destination_older == session->dst->older_identity &&
        cursor->destination_scalar_cache == session->dst->scalar_cache &&
        cursor->symbol_context == symbol_table_instance_id(g_symbols) &&
        cursor->variable_context == g_var_intern && cursor->global == g_hashcons &&
        cursor->global_instance == (g_hashcons?hashcons_instance_id(g_hashcons):0u))
        step = atom_deep_copy_run(session->dst, src, false, &session->memo,
            NULL, NULL, NULL, NULL, NULL, NULL, cursor, allowance, used);
    if (step == ATOM_DEEP_COPY_PAUSED)
        return step;
    if (step == ATOM_DEEP_COPY_COMPLETE) *out = cursor->result;
    else session->failed = true;
    atom_deep_copy_cursor_free(cursor);
    session->cursor = NULL;
    return step;
}

Atom *atom_deep_copy_session_forwarded(
    const AtomDeepCopySession *session, const Atom *src) {
    if (!session || !src || session->failed || session->cursor)
        return NULL;
    return atom_deep_copy_lookup(&session->memo, (Atom *)src);
}

bool atom_deep_copy_session_settled(
    const AtomDeepCopySession *session, const Atom *atom) {
    return session && atom && !session->failed && !session->memo.snapshot &&
           !session->resolver && !session->map &&
           atom_settled_for_arena(session->dst, atom);
}

void *atom_deep_copy_session_inventory(const AtomDeepCopySession *session,
                                      const void *kind) {
    if (!session || session->failed || !atom_deep_copy_arena_map_current(session))
        return NULL;
    for (AtomDeepCopyInventory *entry = session->inventories;
         entry; entry = entry->next)
        if (entry->kind == kind) return entry->value;
    return NULL;
}

bool atom_deep_copy_session_failed(const AtomDeepCopySession *session) {
    return !session || session->failed;
}

bool atom_deep_copy_session_install_inventory(AtomDeepCopySession *session,
    const void *kind, void *inventory, AtomDeepCopyInventoryRelease release,
    CettaStorageVisitor storage) {
    if (!session || session->failed || !kind || !inventory || !release ||
        !atom_deep_copy_arena_map_current(session) ||
        atom_deep_copy_session_inventory(session, kind))
        return false;
    AtomDeepCopyInventory *entry = malloc(sizeof(*entry));
    if (!entry) return false;
    cetta_runtime_stats_add(CETTA_RUNTIME_COUNTER_ATOM_TRANSPORT_METADATA_ALLOC_BYTES,
                           sizeof(*entry));
    *entry = (AtomDeepCopyInventory){.kind = kind, .value = inventory,
        .release = release, .storage = storage, .next = session->inventories};
    session->inventories = entry;
    return true;
}

static void atom_deep_copy_session_dispose(AtomDeepCopySession *session) {
    assert(!session->destination_scope);
    if (session->cursor) {
        AtomDeepCopyCursor *cursor=session->cursor;
        session->cursor=NULL;
        atom_deep_copy_cursor_free(cursor);
    }
    while (session->inventories) {
        AtomDeepCopyInventory *entry = session->inventories;
        session->inventories = entry->next;
        entry->release(entry->value);
        cetta_runtime_stats_add(CETTA_RUNTIME_COUNTER_ATOM_TRANSPORT_METADATA_FREE_BYTES,
                               sizeof(*entry));
        free(entry);
    }
    for (size_t i = 0u; i < session->object_capacity; i++) {
        const AtomDeepCopyObjectSlot *entry = &session->objects_by_source[i];
        if (entry->source && entry->release) {
            entry->release(entry->source);
            entry->release(entry->image);
        }
    }
    free(session->objects_by_source);
    free(session->objects_by_image);
    for (uint32_t a = 0u; a < session->region.len; a++)
        free(session->region.arenas[a].kept);
    free(session->region.arenas);
    atom_copy_pages_free(session->region.pages);
    atom_deep_copy_memo_free(&session->memo);
}

void atom_deep_copy_session_free(AtomDeepCopySession *session) {
    if (!session)
        return;
    atom_deep_copy_session_dispose(session);
    cetta_runtime_stats_add(CETTA_RUNTIME_COUNTER_ATOM_TRANSPORT_METADATA_FREE_BYTES,
        sizeof(*session));
    free(session);
}

bool atom_deep_copy_terms_mapped(Arena *dst, Atom *const *sources, Atom **images,
    size_t count, AtomDeepCopyLeafMap map, void *context) {
    if (!dst || !map || (count && (!sources || !images)) ||
        count > SIZE_MAX / sizeof(*images))
        return false;
    if (!count)
        return true;
    AtomDeepCopySession session;
    atom_deep_copy_session_init(&session, dst);
    session.map = map;
    session.map_context = context;
    bool ok = true;
    for (size_t i = 0u; ok && i < count; i++) {
        images[i] = atom_deep_copy_session_copy(&session, sources[i]);
        ok = images[i] != NULL;
    }
    atom_deep_copy_session_dispose(&session);
    return ok;
}

void atom_deep_copy_session_storage_census(const AtomDeepCopySession *session,
        CettaStorageCensus *census) {
    if (!session || !cetta_storage_object(census,session,sizeof(*session),CETTA_STORAGE_BLOCK))
        return;
    for (const AtomDeepCopyInventory *entry = session->inventories; entry; entry = entry->next) {
        if (!cetta_storage_object(census, entry, sizeof(*entry), CETTA_STORAGE_BLOCK)) continue;
        if (entry->value) {
            if (entry->storage) entry->storage(entry->value, census);
            else cetta_storage_refuse(census, "OpaqueCopySessionInventory");
        }
    }
    arena_storage_census(session->dst,census);
    if (session->cursor) {
        cetta_storage_object(census,session->cursor,sizeof(*session->cursor),CETTA_STORAGE_BLOCK);
        cetta_storage_array(census,session->cursor->stack,session->cursor->stack_cap,
            sizeof(*session->cursor->stack),0u);
    }
    const AtomDeepCopyMemo *memo = &session->memo;
    if (memo->global_nodes) {
        cetta_storage_object(census,memo->global_nodes,sizeof(*memo->global_nodes),CETTA_STORAGE_BLOCK);
        if (memo->global_nodes->slots != memo->global_nodes->inline_slots)
            cetta_storage_array(census,memo->global_nodes->slots,
                memo->global_nodes->cap,sizeof(*memo->global_nodes->slots),0u);
    }
    const AtomCopyPages *pages = session->region.pages;
    if (pages && cetta_storage_object(census, pages, sizeof(*pages), CETTA_STORAGE_BLOCK)) {
        cetta_storage_array(census, pages->batches, pages->capacity, sizeof(*pages->batches), 0u);
        for (size_t i = 0u; i < pages->count / COPY_PAGE_BATCH + (pages->count % COPY_PAGE_BATCH != 0); i++)
            cetta_storage_array(census, pages->batches[i], COPY_PAGE_BATCH, sizeof(AtomCopyPage), 0u);
        cetta_storage_object(census, &pages->index, cetta_u64_index_bytes(&pages->index), CETTA_STORAGE_BLOCK);
    }
    cetta_storage_array(census,session->objects_by_source,session->object_capacity,
        sizeof(*session->objects_by_source),0u);
    cetta_storage_array(census,session->objects_by_image,session->object_capacity,
        sizeof(*session->objects_by_image),0u);
    if (session->memo.slots != session->memo.inline_slots)
        cetta_storage_array(census,session->memo.slots,session->memo.cap,
            sizeof(*session->memo.slots),0u);
    cetta_storage_array(census,session->memo.buffers,session->memo.buffer_cap,
        sizeof(*session->memo.buffers),0u);
    cetta_storage_array(census,session->memo.arenas,session->memo.arena_capacity,
        sizeof(*session->memo.arenas),0u);
    for (size_t i = 0u; i < session->memo.arena_count; i++) {
        arena_storage_census(session->memo.arenas[i].pair.source, census);
        arena_storage_census(session->memo.arenas[i].pair.destination, census);
    }
    if (session->resolver_context)
        cetta_storage_refuse(census,"ExternalCopyResolver");
}

Atom *atom_deep_copy_shared(Arena *dst, Atom *src) {
    if (!dst || !src)
        return NULL;
    if (src->kind != ATOM_EXPR && !atom_petta_partial_tag_evidence(src))
        return atom_deep_copy_leaf(dst, src, true);
    AtomDeepCopyMemo memo;
    atom_deep_copy_memo_init(&memo);
    Atom *out = atom_deep_copy_impl(
        dst, src, true, &memo, NULL, NULL, NULL, NULL, NULL, NULL);
    atom_deep_copy_memo_free(&memo);
    return out;
}

/* ── Printing ───────────────────────────────────────────────────────────── */

static _Thread_local bool g_host_display;

bool eval_current_profile_enables_cetta_extensions(void) __attribute__((weak));
static int cetta_format_float_he(char *buf, size_t size, double value);

int cetta_format_float(char *buf, size_t size, double value) {
    if (!g_host_display && eval_current_language_id &&
        eval_current_language_id() == CETTA_LANGUAGE_HE &&
        !(eval_current_profile_enables_cetta_extensions &&
          eval_current_profile_enables_cetta_extensions()))
        return cetta_format_float_he(buf, size, value);
    if (isnan(value)) {
        return snprintf(buf, size, "NaN");
    } else if (isinf(value)) {
        return snprintf(buf, size, "%s", signbit(value) ? "-inf" : "inf");
    } else if (g_host_display) {
        char text[64];
        snprintf(text, sizeof(text), "%.17g", value);
        char *exponent = strchr(text, 'e');
        if (!strchr(text, '.')) {
            size_t at = exponent ? (size_t)(exponent - text) : strlen(text);
            memmove(text + at + 2u, text + at, strlen(text + at) + 1u);
            text[at] = '.'; text[at + 1u] = '0';
        }
        return snprintf(buf, size, "%s", text);
    } else if (isfinite(value) && floor(value) == value &&
               fabs(value) < 9007199254740992.0) {
        return snprintf(buf, size, "%.1f", value);
    } else {
        /* The shortest digits that read back to the same double: a fixed
           %.16g is not always enough (1.9999999999999998 would print as
           2, which reads back as the integer 2).  The text always has a
           point (1.0e+20, 1.0e-07, 9007199254740992.0), so it reads back
           as a float and never as an integer. */
        char text[48];
        for (int precision = 1; precision <= 17; precision++) {
            snprintf(text, sizeof(text), "%.*g", precision, value);
            if (strtod(text, NULL) == value)
                break;
        }
        if (!strchr(text, '.')) {
            char *exponent = strchr(text, 'e');
            size_t at = exponent ? (size_t)(exponent - text) : strlen(text);
            memmove(text + at + 2u, text + at, strlen(text + at) + 1u);
            text[at] = '.';
            text[at + 1u] = '0';
        }
        return snprintf(buf, size, "%s", text);
    }
}

static void atom_print_float(double value, FILE *out) {
    char buf[64];
    int printed = cetta_format_float(buf, sizeof(buf), value);
    if (printed > 0)
        fputs(buf, out);
}

typedef struct {
    VarId variable;
    size_t ordinal;
    bool occupied;
} PettaPrintVariableSlot;

typedef struct {
    PettaPrintVariableSlot *slots;
    size_t capacity;
    size_t length;
} PettaPrintVariables;

static size_t petta_print_variable_hash(VarId variable) {
    uint64_t mixed = var_id_mix(variable);
    mixed ^= mixed >> 30u;
    mixed *= UINT64_C(0xbf58476d1ce4e5b9);
    mixed ^= mixed >> 27u;
    mixed *= UINT64_C(0x94d049bb133111eb);
    mixed ^= mixed >> 31u;
    return (size_t)mixed;
}

static void petta_print_variables_grow(
    PettaPrintVariables *variables) {
    size_t previous_capacity = variables->capacity;
    size_t next_capacity =
        previous_capacity ? previous_capacity * 2u : 16u;
    if (next_capacity <= previous_capacity ||
        next_capacity >
            SIZE_MAX / sizeof(PettaPrintVariableSlot)) {
        cetta_oom(SIZE_MAX);
    }
    PettaPrintVariableSlot *next = cetta_malloc(
        sizeof(*next) * next_capacity);
    memset(next, 0, sizeof(*next) * next_capacity);
    for (size_t index = 0u;
         index < previous_capacity; index++) {
        PettaPrintVariableSlot slot = variables->slots[index];
        if (!slot.occupied)
            continue;
        size_t target =
            petta_print_variable_hash(slot.variable) &
            (next_capacity - 1u);
        while (next[target].occupied)
            target = (target + 1u) & (next_capacity - 1u);
        next[target] = slot;
    }
    free(variables->slots);
    variables->slots = next;
    variables->capacity = next_capacity;
}

static size_t petta_print_variable_ordinal(
    PettaPrintVariables *variables, VarId variable) {
    if (variables->capacity == 0u ||
        variables->length >= variables->capacity / 2u) {
        petta_print_variables_grow(variables);
    }
    size_t slot =
        petta_print_variable_hash(variable) &
        (variables->capacity - 1u);
    while (variables->slots[slot].occupied) {
        if (var_id_eq(variables->slots[slot].variable, variable))
            return variables->slots[slot].ordinal;
        slot = (slot + 1u) & (variables->capacity - 1u);
    }
    size_t ordinal = variables->length++;
    variables->slots[slot] = (PettaPrintVariableSlot){
        .variable = variable,
        .ordinal = ordinal,
        .occupied = true,
    };
    return ordinal;
}

typedef enum {
    ATOM_PRINT_ACTION_ATOM = 0,
    ATOM_PRINT_ACTION_CHAR,
    ATOM_PRINT_ACTION_STATE_END,
} AtomPrintActionKind;

typedef struct {
    AtomPrintActionKind kind;
    Atom *atom;
    int character;
    uint32_t state_index;
} AtomPrintAction;

/* The pending parts of one print: the printer's own frame holds the
 * first ATOM_PRINT_INLINE, the heap any beyond. */
#define ATOM_PRINT_INLINE 32u

typedef struct {
    AtomPrintAction *items;
    size_t length;
    size_t capacity;
    AtomPrintAction inline_items[ATOM_PRINT_INLINE];
} AtomPrintStack;

typedef struct {
    StateCell *cell;
    Atom *value;
    bool active;
} AtomPrintStateEntry;

typedef struct {
    CettaU64Index index;
    AtomPrintStateEntry *entries;
    uint32_t length, capacity;
    Arena *observations;
    bool indexed;
} AtomPrintStates;

/* Grounded projections can reenter the printer. They belong to the same
 * observation and active State path as the expression that requested them. */
static _Thread_local AtomPrintStates *g_atom_print_states;

static void atom_print_states_init(AtomPrintStates *states) {
    *states = (AtomPrintStates){0};
    states->indexed = cetta_u64_index_init && cetta_u64_index_free &&
        cetta_u64_index_find && cetta_u64_index_insert;
    if (states->indexed)
        cetta_u64_index_init(&states->index);
}

static void atom_print_states_free(AtomPrintStates *states) {
    if (states->indexed)
        cetta_u64_index_free(&states->index);
    free(states->entries);
    if (states->observations)
        atom_state_observations_free(states->observations);
}

static uint32_t atom_print_state_index(AtomPrintStates *states, StateCell *cell) {
    uint32_t index = 0u;
    if (states->indexed) {
        if (cetta_u64_index_find(&states->index, (uintptr_t)cell, &index))
            return index;
    } else {
        /* Minimal standalone Atom link units omit the State/index backend.
         * The complete runtime always uses the bounded u64 index above. */
        for (; index < states->length; index++)
            if (states->entries[index].cell == cell)
                return index;
    }
    if (states->length == UINT32_MAX)
        cetta_oom(SIZE_MAX);
    if (states->length == states->capacity) {
        uint32_t next = states->capacity > UINT32_MAX / 2u ? UINT32_MAX
            : states->capacity ? 2u * states->capacity : 16u;
        if ((uint64_t)next * sizeof(*states->entries) > SIZE_MAX)
            cetta_oom(SIZE_MAX);
        states->entries = cetta_realloc(states->entries,
            (size_t)next * sizeof(*states->entries));
        states->capacity = next;
    }
    index = states->length++;
    if (states->indexed && cetta_u64_index_insert(&states->index,
            (uintptr_t)cell, index) != CETTA_GSLT_U32_INDEX_INSERTED_V1)
        cetta_oom(SIZE_MAX);
    Atom *value = atom_state_observation_value(&states->observations, cell);
    if (!value)
        abort();
    states->entries[index] = (AtomPrintStateEntry){.cell = cell, .value = value};
    return index;
}

static void atom_print_stack_init(AtomPrintStack *stack) {
    stack->items = stack->inline_items;
    stack->length = 0u;
    stack->capacity = ATOM_PRINT_INLINE;
}

static void atom_print_stack_free(AtomPrintStack *stack) {
    if (stack->items != stack->inline_items)
        free(stack->items);
}

static void atom_print_stack_push(
    AtomPrintStack *stack, AtomPrintAction action) {
    if (stack->length == stack->capacity) {
        size_t next_capacity = stack->capacity * 2u;
        if (next_capacity <= stack->capacity ||
            next_capacity > SIZE_MAX / sizeof(*stack->items)) {
            cetta_oom(SIZE_MAX);
        }
        if (stack->items == stack->inline_items) {
            AtomPrintAction *items =
                cetta_malloc(sizeof(*items) * next_capacity);
            memcpy(items, stack->inline_items,
                   sizeof(*items) * stack->length);
            stack->items = items;
        } else {
            stack->items = cetta_realloc(
                stack->items,
                sizeof(*stack->items) * next_capacity);
        }
        stack->capacity = next_capacity;
    }
    stack->items[stack->length++] = action;
}

static void atom_print_stack_push_atom(
    AtomPrintStack *stack, Atom *atom) {
    atom_print_stack_push(
        stack,
        (AtomPrintAction){
            .kind = ATOM_PRINT_ACTION_ATOM,
            .atom = atom,
        });
}

static void atom_print_stack_push_char(
    AtomPrintStack *stack, int character) {
    atom_print_stack_push(
        stack,
        (AtomPrintAction){
            .kind = ATOM_PRINT_ACTION_CHAR,
            .character = character,
        });
}

static pthread_once_t petta_output_locale_once = PTHREAD_ONCE_INIT;
static locale_t petta_output_locale;

static void petta_output_locale_init(void) {
    petta_output_locale = newlocale(LC_NUMERIC_MASK, "C", (locale_t)0);
}

static bool petta_float_same_bits(double left, double right) {
    uint64_t left_bits = 0u;
    uint64_t right_bits = 0u;
    memcpy(&left_bits, &left, sizeof(left_bits));
    memcpy(&right_bits, &right, sizeof(right_bits));
    return left_bits == right_bits;
}

/* Hyperon prints a float as Rust's `{:?}` does: the shortest digits that
 * read back to the same bits, in exponent form below 1e-4 and from 1e16 up
 * (`1e16`, `9e-5`, `1.5e20`), and otherwise in decimal form with at least one
 * fractional digit (`100.0`, `0.30000000000000004`). */
static int cetta_format_float_he(char *buf, size_t size, double value) {
    if (isnan(value))
        return snprintf(buf, size, "NaN");
    if (isinf(value))
        return snprintf(buf, size, "%s", signbit(value) ? "-inf" : "inf");
    if (value == 0.0)
        return snprintf(buf, size, "%s", signbit(value) ? "-0.0" : "0.0");
    pthread_once(&petta_output_locale_once, petta_output_locale_init);
    locale_t previous = petta_output_locale ? uselocale(petta_output_locale) : (locale_t)0;
    char scientific[48];
    int length = -1;
    for (int fractional = 0; fractional <= 16; fractional++) {
        length = snprintf(scientific, sizeof(scientific), "%.*e", fractional, value);
        if (length > 0 && (size_t)length < sizeof(scientific) &&
            petta_float_same_bits(strtod(scientific, NULL), value))
            break;
    }
    if (previous)
        (void)uselocale(previous);
    const char *exponent_text = strchr(scientific, 'e');
    if (length <= 0 || !exponent_text)
        return snprintf(buf, size, "%.17g", value);
    char digits[24];
    size_t count = 0u;
    for (const char *cursor = scientific; cursor < exponent_text; cursor++)
        if (*cursor >= '0' && *cursor <= '9' && count + 1u < sizeof(digits))
            digits[count++] = *cursor;
    while (count > 1u && digits[count - 1u] == '0')
        count--;
    digits[count] = '\0';
    long exponent = strtol(exponent_text + 1, NULL, 10);
    const char *sign = value < 0.0 ? "-" : "";
    double magnitude = fabs(value);
    if (magnitude < 1e-4 || magnitude >= 1e16) {
        return count > 1u
            ? snprintf(buf, size, "%s%c.%se%ld", sign, digits[0], digits + 1, exponent)
            : snprintf(buf, size, "%s%ce%ld", sign, digits[0], exponent);
    }
    char text[64];
    size_t at = 0u;
    if (exponent < 0) {
        text[at++] = '0';
        text[at++] = '.';
        for (long zeros = -exponent - 1; zeros > 0; zeros--)
            text[at++] = '0';
        for (size_t i = 0u; i < count; i++)
            text[at++] = digits[i];
    } else {
        size_t whole = (size_t)exponent + 1u;
        for (size_t i = 0u; i < whole; i++)
            text[at++] = i < count ? digits[i] : '0';
        text[at++] = '.';
        if (count > whole) {
            for (size_t i = whole; i < count; i++)
                text[at++] = digits[i];
        } else {
            text[at++] = '0';
        }
    }
    text[at] = '\0';
    return snprintf(buf, size, "%s%s", sign, text);
}

int cetta_petta_number_format_float(
    char *buffer, size_t size, double value) {
    if (!buffer || size == 0u)
        return -1;
    if (isnan(value))
        return snprintf(buffer, size, "1.5NaN");
    if (isinf(value))
        return snprintf(
            buffer, size, "%s", signbit(value) ? "-1.0Inf" : "1.0Inf");

    pthread_once(&petta_output_locale_once, petta_output_locale_init);
    if (!petta_output_locale)
        return -1;
    locale_t previous = uselocale(petta_output_locale);
    /* The shortest significant digits that read back to the same bits. */
    char scientific[64];
    int scientific_length = -1;
    for (int fractional = 0; fractional <= 16; fractional++) {
        int length = snprintf(
            scientific, sizeof(scientific), "%.*e", fractional, value);
        if (length <= 0 || (size_t)length >= sizeof(scientific))
            continue;
        char *end = NULL;
        double parsed = strtod_l(scientific, &end, petta_output_locale);
        if (end && *end == '\0' && petta_float_same_bits(parsed, value)) {
            scientific_length = length;
            break;
        }
    }
    if (scientific_length < 0)
        scientific_length = snprintf(
            scientific, sizeof(scientific), "%.16e", value);
    (void)uselocale(previous);
    char *exponent_text = scientific_length > 0
        ? strchr(scientific, 'e') : NULL;
    if (!exponent_text)
        return -1;

    bool negative = scientific[0] == '-';
    char digits[32];
    size_t digit_count = 0u;
    for (const char *cursor = scientific + (negative ? 1 : 0);
         cursor < exponent_text; cursor++) {
        if (*cursor >= '0' && *cursor <= '9' &&
            digit_count + 1u < sizeof(digits))
            digits[digit_count++] = *cursor;
    }
    while (digit_count > 1u && digits[digit_count - 1u] == '0')
        digit_count--;
    digits[digit_count] = '\0';
    int point = atoi(exponent_text + 1) + 1;

    /* SWI-Prolog's layout: positional unless it needs four or more zeros
     * of padding between the digits and the decimal point. */
    const char *sign = negative ? "-" : "";
    int count = (int)digit_count;
    if (point <= 0 && point >= -3) {
        return snprintf(buffer, size, "%s0.%.*s%s",
                        sign, -point, "000", digits);
    }
    if (point > 0 && count > point) {
        return snprintf(buffer, size, "%s%.*s.%s",
                        sign, point, digits, digits + point);
    }
    if (point > 0 && point - count <= 3) {
        return snprintf(buffer, size, "%s%s%.*s.0",
                        sign, digits, point - count, "000");
    }
    return snprintf(buffer, size, "%s%c.%se%c%02d",
                    sign, digits[0],
                    count > 1 ? digits + 1 : "0",
                    point - 1 < 0 ? '-' : '+',
                    abs(point - 1));
}

bool cetta_petta_number_format_fraction(
    char *buffer, size_t size, double value, size_t precision) {
    if (!buffer || size == 0u || !isfinite(value) ||
        precision >= size || precision > (size_t)INT_MAX ||
        precision > SIZE_MAX - 4u) {
        return false;
    }
    if (precision == 0u) {
        buffer[0] = '\0';
        return true;
    }
    pthread_once(&petta_output_locale_once, petta_output_locale_init);
    if (!petta_output_locale)
        return false;
    char *rendered = malloc(precision + 4u);
    if (!rendered)
        return false;
    double integral = 0.0;
    double fractional = fabs(modf(value, &integral));
    locale_t previous = uselocale(petta_output_locale);
    int written = snprintf(
        rendered, precision + 4u, "%.*f",
        (int)precision, fractional);
    (void)uselocale(previous);
    char *point = strchr(rendered, '.');
    bool valid = written > 0 && point &&
        strlen(point + 1u) == precision;
    if (valid) {
        memcpy(buffer, point + 1u, precision);
        buffer[precision] = '\0';
    }
    free(rendered);
    return valid;
}

bool cetta_petta_number_print(const Atom *atom, FILE *output) {
    if (!atom || !output || atom->kind != ATOM_GROUNDED)
        return false;
    switch (atom->ground.gkind) {
    case GV_INT:
        fprintf(output, "%" PRId64, atom->ground.ival);
        return true;
    case GV_BIGINT:
        fputs(atom_bigint_cstr(atom), output);
        return true;
    case GV_RATIONAL: {
        const char *text = atom_rational_cstr(atom);
        for (; text && *text; text++)
            fputc(*text == '/' ? 'r' : *text, output);
        return text != NULL;
    }
    case GV_FLOAT: {
        char buffer[128];
        int written = cetta_petta_number_format_float(
            buffer, sizeof(buffer), atom->ground.fval);
        if (written <= 0)
            return false;
        fputs(buffer, output);
        return true;
    }
    default:
        return false;
    }
}

char *cetta_petta_number_to_string(Arena *arena, const Atom *atom) {
    if (!arena || !atom || atom->kind != ATOM_GROUNDED)
        return NULL;
    switch (atom->ground.gkind) {
    case GV_INT: {
        char buffer[64];
        int written = snprintf(
            buffer, sizeof(buffer), "%" PRId64, atom->ground.ival);
        return written > 0 && (size_t)written < sizeof(buffer)
            ? arena_strdup(arena, buffer) : NULL;
    }
    case GV_BIGINT:
        return arena_strdup(arena, atom_bigint_cstr(atom));
    case GV_RATIONAL: {
        const char *text = atom_rational_cstr(atom);
        if (!text)
            return NULL;
        char *result = arena_strdup(arena, text);
        char *separator = strchr(result, '/');
        if (separator)
            *separator = 'r';
        return result;
    }
    case GV_FLOAT: {
        char buffer[128];
        int written = cetta_petta_number_format_float(
            buffer, sizeof(buffer), atom->ground.fval);
        return written > 0 && (size_t)written < sizeof(buffer)
            ? arena_strdup(arena, buffer) : NULL;
    }
    default:
        return NULL;
    }
}

static bool g_atom_print_raw_string_bytes = false;
static _Thread_local bool g_atom_print_c_text = false;

void atom_print_set_raw_string_bytes(bool raw) {
    g_atom_print_raw_string_bytes = raw;
}

bool atom_print_raw_string_bytes(void) {
    return g_atom_print_raw_string_bytes;
}

bool atom_print_set_c_text(bool on) {
    bool previous = g_atom_print_c_text;
    g_atom_print_c_text = on;
    return previous;
}

static void atom_print_emit_file(void *context, const char *bytes,
                                 size_t len) {
    fwrite(bytes, 1, len, (FILE *)context);
}

static void atom_print_string_bytes(FILE *out, const char *text, size_t len,
                                    bool petta) {
    CettaStringLiteralBytes mode =
        (g_host_display || !(petta || g_atom_print_raw_string_bytes)) ? CETTA_STRING_LITERAL_ESCAPED
        : g_atom_print_c_text ? CETTA_STRING_LITERAL_RAW_TEXT
                              : CETTA_STRING_LITERAL_RAW;
    cetta_string_literal_escape(text, len, mode, petta, atom_print_emit_file,
                                out);
}

static void atom_print_mode(
    Atom *root, FILE *out, bool petta,
    PettaPrintVariables *variables) {
    AtomPrintStack stack;
    atom_print_stack_init(&stack);
    AtomPrintStates local_states;
    AtomPrintStates *states = g_atom_print_states;
    bool owns_states = false;
    atom_print_stack_push_atom(&stack, root);

    while (stack.length > 0u) {
        AtomPrintAction action = stack.items[--stack.length];
        if (action.kind == ATOM_PRINT_ACTION_CHAR) {
            fputc(action.character, out);
            continue;
        }
        if (action.kind == ATOM_PRINT_ACTION_STATE_END) {
            assert(states && action.state_index < states->length);
            states->entries[action.state_index].active = false;
            continue;
        }

        Atom *a = action.atom;
        if (atom_prime_held_is(a)) {
            /* A held value prints as its payload. */
            atom_print_stack_push_atom(&stack, a->expr.elems[1]);
            continue;
        }
        switch (a->kind) {
    case ATOM_SYMBOL:
        fputs(atom_name_cstr(a), out);
        break;
    case ATOM_VAR:
        if (petta && variables) {
            fprintf(
                out, "$V%zu",
                petta_print_variable_ordinal(
                    variables, a->var_id));
        } else if (a->name_key &&
                   a->name_key->kind == ATOM_GROUNDED &&
                   a->name_key->ground.gkind == GV_INTERNAL_TAG &&
                   a->name_key->ground.ival ==
                       (int64_t)CETTA_INTERNAL_TAG_PRIME_LEXICAL_SLOT) {
            fprintf(out, "$%s", a->symbol_number == SYMBOL_ID_NONE
                ? "__prime_let" : symbol_bytes(g_symbols, a->symbol_number));
        } else if (a->name_key) {
            fputs("$@", out);
            atom_print_stack_push_atom(&stack, a->name_key);
        } else {
            fprintf(out, "$%s", atom_name_cstr(a));
        }
        if (!petta) {
            CettaFrameIdentity epoch = var_epoch_suffix(a->var_id);
            if (!cetta_frame_identity_is_none(epoch))
                fprintf(out, "#%" PRIu64, epoch.word);
        }
        break;
    case ATOM_GROUNDED:
        switch (a->ground.gkind) {
        case GV_INT:    fprintf(out, "%ld", (long)a->ground.ival); break;
        case GV_FLOAT:
            if (petta) {
                (void)cetta_petta_number_print(a, out);
            } else {
                atom_print_float(a->ground.fval, out);
            }
            break;
        case GV_BOOL:   fputs(a->ground.bval ? "True" : "False", out); break;
        case GV_BIGINT:
            if (petta)
                (void)cetta_petta_number_print(a, out);
            else
                fputs(atom_bigint_cstr(a), out);
            break;
        case GV_RATIONAL:
            if (petta)
                (void)cetta_petta_number_print(a, out);
            else
                fputs(atom_rational_cstr(a), out);
            break;
        case GV_STRING: {
            /* PeTTa's swrite escapes only quotes and backslashes; its
             * strings keep their newlines, and its reader takes them back. */
            fputc('"', out);
            atom_print_string_bytes(out, a->ground.sval, a->ground.slen,
                                    petta);
            fputc('"', out);
            break;
        }
        case GV_SPACE: {
            /* An HE module space prints by its name, as upstream's does, a
             * space new-space made in PeTTa by its generated name, and any
             * other by the token the program bound to it.  A space no name
             * reaches prints by the number it was first printed with,
             * <space N>, never by its address. */
            const char *module_name = space_module_display_name
                ? space_module_display_name(a->ground.ptr) : NULL;
            CettaGeneratedName name = {0};
            char spelling[CETTA_GENERATED_NAME_SPELLING_MAX];
            size_t spelled = !module_name && space_generated_name &&
                    space_generated_name(a->ground.ptr, &name)
                ? cetta_generated_name_spell(CETTA_NAME_KIND_SPACE, name,
                                             spelling, sizeof(spelling))
                : 0u;
            const char *token = !module_name && !spelled &&
                    space_token_display_name
                ? space_token_display_name(a->ground.ptr) : NULL;
            if (module_name)
                fprintf(out, "ModuleSpace(GroundingSpace-%s)", module_name);
            else if (spelled)
                fwrite(spelling, 1u, spelled, out);
            else if (token)
                fputs(token, out);
            else if (space_print_ordinal)
                fprintf(out, "<space %" PRIu64 ">",
                        space_print_ordinal(a->ground.ptr));
            else
                fputs("<space>", out);
            break;
        }
        case GV_STATE: {
            StateCell *cell = (StateCell *)a->ground.ptr;
            if (!states) {
                atom_print_states_init(&local_states);
                states = &local_states;
                g_atom_print_states = states;
                owns_states = true;
            }
            uint32_t index = atom_print_state_index(states, cell);
            if (states->entries[index].active) {
                fputs("...", out);
                break;
            }
            states->entries[index].active = true;
            fputs("(State ", out);
            atom_print_stack_push(&stack, (AtomPrintAction){
                .kind = ATOM_PRINT_ACTION_STATE_END, .state_index = index});
            atom_print_stack_push_char(&stack, ')');
            atom_print_stack_push_atom(&stack, states->entries[index].value);
            break;
        }
        case GV_CAPTURE:
            fputs("capture", out);
            break;
        case GV_BINDINGS: {
            CettaBindingsValue *value = a->ground.ptr;
            Arena observation;
            arena_init_detached(&observation);
            Atom *projection = value->observe(&observation, value);
            if (projection)
                atom_print_mode(projection, out, petta, variables);
            arena_free(&observation);
            break;
        }
        case GV_TERM_GRAPH:
            if (term_graph_print)
                term_graph_print(a->ground.ptr, out, petta);
            break;
        case GV_TENSOR:
            cetta_dense_tensor_v1_print(a->ground.ptr, out);
            break;
        case GV_FOREIGN: {
            const CettaForeignHold *hold = a->ground.ptr;
            if (petta && hold && hold->print_petta)
                hold->print_petta(a->ground.ptr, out);
            else
                fprintf(out, "<foreign %p>", a->ground.ptr);
            break;
        }
        case GV_STRUCTURAL: {
            char text[256];
            size_t length = atom_structural_display(a, text, sizeof(text));
            if (length < sizeof(text)) fputs(text, out);
            else {
                char *long_text = cetta_malloc(length + 1u);
                atom_structural_display(a, long_text, length + 1u);
                fputs(long_text, out);
                free(long_text);
            }
            break;
        }
        case GV_SEAL: {
            /* `(Sealed NICK)` and the like: no address, counter or payload. */
            char text[256];
            size_t length = atom_seal_display_text(a, text, sizeof(text));
            if (length < sizeof(text)) {
                fputs(text, out);
            } else {
                char *long_text = cetta_malloc(length + 1u);
                atom_seal_display_text(a, long_text, length + 1u);
                fputs(long_text, out);
                free(long_text);
            }
            break;
        }
        case GV_INTERNAL_TAG:
            fprintf(out, "<internal-tag %ld>", (long)a->ground.ival);
            break;
        case GV_PRIME_NEED_CAPABILITY:
            fputs("<prime-need-capability>", out);
            break;
        case GV_PRIME_CONTEXT:
            fprintf(out, "<context %u>",
                    atom_prime_context_depth(a->ground.prime_context));
            break;
        }
        break;
    case ATOM_EXPR:
        if (petta) {
            PettaCallableIdentity identity;
            char spelling[CETTA_GENERATED_NAME_SPELLING_MAX];
            size_t spelled = atom_petta_callable_identity(a, &identity)
                ? petta_callable_identity_spell(identity, spelling,
                                                sizeof(spelling))
                : 0u;
            if (spelled) {
                fwrite(spelling, 1u, spelled, out);
                break;
            }
        }
        if (a->expr.len == 3u &&
            atom_is_internal_tag(a->expr.elems[0],
                                 CETTA_INTERNAL_TAG_PETTA_OPEN_CONS)) {
            /* A cell whose tail is no list prints as SWI-PeTTa prints [H|T]:
             * (cons H T).  Read back, that text is data, an expression. */
            fputs("(cons ", out);
            atom_print_stack_push_char(&stack, ')');
            atom_print_stack_push_atom(&stack, a->expr.elems[2]);
            atom_print_stack_push_char(&stack, ' ');
            atom_print_stack_push_atom(&stack, a->expr.elems[1]);
            break;
        }
        if (atom_is_petta_partial(a)) {
            fputs("(partial ", out);
            atom_print_stack_push_char(&stack, ')');
            atom_print_stack_push_atom(&stack, a->expr.elems[2]);
            atom_print_stack_push_char(&stack, ' ');
            atom_print_stack_push_atom(&stack, a->expr.elems[1]);
            break;
        }
        if (atom_is_prime_meta(a)) {
            /* T[...] and T{...}: the meta-argument touches the term. */
            atom_print_stack_push_atom(&stack, a->expr.elems[2]);
            atom_print_stack_push_atom(&stack, a->expr.elems[1]);
            break;
        }
        if (atom_is_prime_braces(a)) {
            /* {x1 x2 ... xn} */
            fputc('{', out);
            atom_print_stack_push_char(&stack, '}');
            for (CettaExprIndex i = a->expr.len; i > 1u; i--) {
                atom_print_stack_push_atom(&stack, a->expr.elems[i - 1u]);
                if (i > 2u)
                    atom_print_stack_push_char(&stack, ' ');
            }
            break;
        }
        if (atom_is_prime_own_list(a)) {
            /* An own list, which no observer of an authored term meets,
             * shows its names, ($y ...), if it is ever printed alone. */
            fputc('(', out);
            atom_print_stack_push_char(&stack, ')');
            for (CettaExprIndex i = a->expr.len; i > 2u; i--) {
                atom_print_stack_push_atom(&stack, a->expr.elems[i - 1u]);
                if (i > 3u)
                    atom_print_stack_push_char(&stack, ' ');
            }
            break;
        }
        if (atom_is_list(a) || atom_is_list_rest(a)) {
            /* [x1 x2 ... xn] and [x1 ... xk | rest] */
            bool rest = atom_is_list_rest(a);
            fputc('[', out);
            atom_print_stack_push_char(&stack, ']');
            for (CettaExprIndex i = a->expr.len; i > 1u; i--) {
                atom_print_stack_push_atom(&stack, a->expr.elems[i - 1u]);
                if (i > 2u) {
                    if (rest && i == a->expr.len) {
                        atom_print_stack_push_char(&stack, ' ');
                        atom_print_stack_push_char(&stack, '|');
                        atom_print_stack_push_char(&stack, ' ');
                    } else {
                        atom_print_stack_push_char(&stack, ' ');
                    }
                }
            }
            break;
        }
        if (petta) {
            Atom *compound_body = NULL;
            if (atom_petta_prolog_compound_body(
                    a, &compound_body)) {
                atom_print_stack_push_atom(
                    &stack, compound_body);
                break;
            }
        }
        /* A text for another program (a C string) keeps the expression. */
        if (!g_atom_print_c_text && atom_is_named_region &&
            atom_is_named_region(a, !(petta && variables))) {
            const char *name = atom_name_cstr(a->expr.elems[0]);
            const Atom *body = a->expr.elems[1];
            fprintf(out, "%s\"", name);
            fwrite(body->ground.sval, 1u, atom_string_len(body), out);
            fprintf(out, "\"%s", strchr(name, '#'));
            break;
        }
        fputc('(', out);
        atom_print_stack_push_char(&stack, ')');
        /* The own list of an elaborated Prime lambda or template is
         * inferred ownership, not authored syntax: it is left out. */
        CettaExprLen shown = a->expr.len;
        if (atom_prime_template_own_hidden(a))
            shown--;
        for (CettaExprIndex i = shown; i > 0u; i--) {
            atom_print_stack_push_atom(
                &stack, a->expr.elems[i - 1u]);
            if (i > 1u)
                atom_print_stack_push_char(&stack, ' ');
        }
        break;
        }
    }
    atom_print_stack_free(&stack);
    if (owns_states) {
        g_atom_print_states = NULL;
        atom_print_states_free(states);
    }
}

bool atom_is_prime_own_list(const Atom *atom) {
    if (!atom || atom->kind != ATOM_EXPR || atom->expr.len < 2u ||
        !atom_is_internal_tag(atom->expr.elems[0],
                              CETTA_INTERNAL_TAG_PRIME_OWN) ||
        !atom->expr.elems[1] || atom->expr.elems[1]->kind != ATOM_SYMBOL)
        return false;
    for (CettaExprIndex i = 2u; i < atom->expr.len; i++)
        if (!atom->expr.elems[i] || atom->expr.elems[i]->kind != ATOM_VAR)
            return false;
    return true;
}

void atom_print(Atom *a, FILE *out) {
    atom_print_mode(a, out, false, NULL);
}

void atom_print_petta(Atom *a, FILE *out) {
    PettaPrintVariables variables = {0};
    atom_print_mode(a, out, true, &variables);
    free(variables.slots);
}

/* The printed text of an atom and its length.  As a C string (`c_text`) it
 * cannot hold NUL, so NUL a lane writes raw is written \x00 there.  Without
 * memory for the whole text the process ends, or an embedding takes note. */
static char *atom_print_to_text(Arena *a, Atom *atom, bool petta, bool c_text,
                                bool source_names, size_t *len_out) {
    char *buffer = NULL;
    size_t length = 0u;
    FILE *memory = cetta_open_memstream_v1(&buffer, &length, NULL);
    if (len_out)
        *len_out = 0u;
    bool whole = false;
    if (memory) {
        bool previous = atom_print_set_c_text(c_text);
        if (source_names)
            atom_print_mode(atom, memory, petta, NULL);
        else if (petta)
            atom_print_petta(atom, memory);
        else
            atom_print(atom, memory);
        whole = !fclose(memory) && length != SIZE_MAX && arena_try_reserve(a, length + 1u);
        atom_print_set_c_text(previous);
    }
    if (!whole) {
        free(buffer);
        if (!(cetta_native_memory_recover && cetta_native_memory_recover())) cetta_oom(length);
        return NULL;
    }
    char *result = arena_alloc(a, length + 1u);
    if (length)
        memcpy(result, buffer, length);
    result[length] = '\0';
    free(buffer);
    if (len_out)
        *len_out = length;
    return result;
}

char *atom_to_parseable_string(Arena *a, Atom *atom) {
    return atom_print_to_text(a, atom, false, true, false, NULL);
}

char *atom_to_parseable_string_petta(Arena *a, Atom *atom) {
    return atom_print_to_text(a, atom, true, true, false, NULL);
}

char *atom_to_parseable_bytes(Arena *a, Atom *atom, bool petta,
                              size_t *len_out) {
    return atom_print_to_text(a, atom, petta, false, false, len_out);
}

char *atom_to_source_bytes(Arena *a, Atom *atom, bool petta,
                          size_t *len_out) {
    return atom_print_to_text(a, atom, petta, false, true, len_out);
}

char *atom_to_host_bytes(Arena *a, Atom *atom, size_t *len_out) {
    bool previous = g_host_display;
    g_host_display = true;
    char *text = atom_print_to_text(a, atom, false, true, true, len_out);
    g_host_display = previous;
    return text;
}

char *atom_to_string(Arena *a, Atom *atom) {
    if (atom && atom->kind == ATOM_GROUNDED && atom->ground.gkind == GV_STRING) {
        size_t len = atom->ground.slen;
        char *copy = arena_alloc(a, len + 1u);
        if (len)
            memcpy(copy, atom->ground.sval, len);
        copy[len] = '\0';
        return copy;
    }
    return atom_to_parseable_string(a, atom);
}


static void arena_storage_visit(const void *raw, CettaStorageCensus *census);
void arena_storage_census(const Arena *arena, CettaStorageCensus *census) {
    cetta_storage_schedule(census, arena, arena_storage_visit);
}
static void arena_storage_visit(const void *raw, CettaStorageCensus *census) {
    const Arena *arena = raw;
    size_t external = arena ? arena->external_bytes : 0u;
    if (arena && arena->persistent_bytes > SIZE_MAX - external) external = SIZE_MAX;
    else if (arena) external += arena->persistent_bytes;
    if (arena) for (const ArenaFinalizer *node = arena->finalizers; node; node = node->next) {
        if (node->accounted_payload_bytes > external) {
            cetta_storage_invalidate(census, "ExternalAccountingMismatch");
            break;
        }
        external -= node->accounted_payload_bytes;
    }
    if (!arena || !census || !cetta_storage_object_dual(census, arena,
            arena_accounted_live_bytes(arena), external, CETTA_STORAGE_ARENA))
        return;
    if (arena_accounted_live_bytes(arena) == SIZE_MAX || external == SIZE_MAX)
        census->overflow = true;
    const ArenaBlock *lists[] = {arena->head, arena->spare};
    for (size_t i = 0; i < 2u; i++) {
        for (const ArenaBlock *block = lists[i]; block; block = block->next) {
            size_t header = sizeof(ArenaBlock) - ARENA_BLOCK_SIZE;
            if (block->capacity > SIZE_MAX - header) {
                census->overflow = true;
                cetta_storage_refuse(census, "ArenaBlockSizeOverflow");
                break;
            }
            if (!cetta_storage_object_dual(census, block, 0u, header + block->capacity, CETTA_STORAGE_BLOCK)) break;
        }
    }
    if (arena->frame_identities)
        arena_storage_census(arena->frame_identities->older_owner, census);
    if (arena->symbol_cache && arena->symbol_cache->owner_ready)
        arena_storage_census(&arena->symbol_cache->owner, census);
    for (const ArenaFinalizer *node = arena->finalizers; node; node = node->next) {
        if (!node->external_owner ||
            arena_retained_owner_set_find(arena->retained_owners, node->ptr, node->fn))
            continue;
        if (node->storage) node->storage(node->ptr, census);
        else cetta_storage_refuse(census, "OpaqueNativeHandleOwner");
    }
    /* Newest first, as the holds are released. */
    const ArenaRetainedOwnerSet *owners = arena->retained_owners;
    for (uint32_t i = owners ? owners->len : 0u; i-- > 0u;) {
        const ArenaFinalizer *held = owners->holds[i];
        if (held->storage)
            held->storage(held->ptr, census);
        else
            cetta_storage_refuse(census, "OpaqueRetainedOwner");
    }
}


#if CETTA_BUILD_WITH_GMP
static void cetta_mpz_storage(mpz_srcptr number, CettaStorageCensus *census) {
    if (number->_mp_alloc < 0 || (size_t)number->_mp_alloc > SIZE_MAX / sizeof(mp_limb_t)) {
        cetta_storage_refuse(census, "NumericCapacity"); return;
    }
    if (number->_mp_alloc)
        cetta_storage_object_dual(census, number->_mp_d, 0u,
            (size_t)number->_mp_alloc * sizeof(mp_limb_t), CETTA_STORAGE_BLOCK);
}
#endif

static void cetta_bigint_storage(const void *raw, CettaStorageCensus *census) {
    const CettaBigInt *big = raw;
    const char *text = atomic_load_explicit(&big->text, memory_order_acquire);
    if (text) cetta_storage_object_dual(census, text, 0u, strlen(text) + 1u, CETTA_STORAGE_BLOCK);
#if CETTA_BUILD_WITH_GMP
    if (big->has_value) cetta_mpz_storage(big->value, census);
#endif
}

static void cetta_rational_storage(const void *raw, CettaStorageCensus *census) {
#if CETTA_BUILD_WITH_GMP
    const CettaRational *rat = raw;
    if (rat->has_value) {
        cetta_mpz_storage(mpq_numref(rat->value), census);
        cetta_mpz_storage(mpq_denref(rat->value), census);
    }
#else
    (void)raw; (void)census;
#endif
}

void hashcons_storage_census(const HashConsTable *hc, CettaStorageCensus *census) {
    if (!hc || !cetta_storage_object(census, hc, 0u, CETTA_STORAGE_VISITED)) return;
    cetta_storage_array(census, hc->table, hc->size, sizeof(*hc->table), 0u);
    cetta_storage_array(census, hc->symbol_cache, hc->symbol_cache_size, sizeof(*hc->symbol_cache), 0u);
    cetta_storage_array(census, hc->small_int_cache, HASHCONS_SMALL_INT_COUNT, sizeof(*hc->small_int_cache), 0u);
    if (hc->frame_identities.identities != hc->frame_identities.inline_identities)
        cetta_storage_array(census, hc->frame_identities.identities, hc->frame_identities.cap,
            sizeof(*hc->frame_identities.identities), 0u);
    for (uint32_t i = 0u; hc->table && i < hc->size; i++) {
        const Atom *atom = hc->table[i];
        if (!atom || !cetta_storage_object(census, atom, sizeof(*atom), CETTA_STORAGE_BLOCK)) continue;
        if (atom->kind == ATOM_EXPR)
            cetta_storage_array(census, atom->expr.elems, atom->expr.len, sizeof(*atom->expr.elems), 0u);
        if (atom->kind != ATOM_GROUNDED) continue;
        if (atom->ground.gkind == GV_STRING)
            cetta_storage_array(census, atom->ground.sval, atom->ground.slen + 1u, 1u, 0u);
        if (atom->ground.gkind == GV_BIGINT) {
            const CettaBigInt *big = atom->ground.bigint;
            if (cetta_storage_object(census, big, sizeof(*big), CETTA_STORAGE_BLOCK)) {
                const char *text = atomic_load_explicit(&big->text, memory_order_acquire);
                if (text) cetta_storage_array(census, text, strlen(text) + 1u, 1u, 0u);
#if CETTA_BUILD_WITH_GMP
                if (big->has_value) cetta_mpz_storage(big->value, census);
#endif
            }
        }
        if (atom->ground.gkind == GV_RATIONAL) {
            const CettaRational *rat = atom->ground.rational;
            if (cetta_storage_object(census, rat, sizeof(*rat), CETTA_STORAGE_BLOCK)) {
                if (rat->text) cetta_storage_array(census, rat->text, strlen(rat->text) + 1u, 1u, 0u);
                cetta_rational_storage(rat, census);
            }
        }
    }
}

/* These borrowed views never intern, hash, copy, synchronize a cache or
 * acquire a frame identity. The caller holds the admitted native owners. */
bool atom_checkpoint_global_budget(const HashConsTable *owner,size_t limit,
    size_t *bytes,size_t *work) {
    const size_t statics=sizeof(atom_checkpoint_static_roots)/sizeof(*atom_checkpoint_static_roots);
    uint32_t canonical_count=symbol_canonical_count(g_symbols);
    Atom *unit=atomic_load_explicit(&g_atom_unit_canonical,memory_order_acquire);
    if(!bytes||!work||!owner||owner!=g_hashcons||!g_symbols||!hashcons_instance_id(owner)||owner->used>owner->size||
        owner->used>limit||
        owner->used>SIZE_MAX-statics||canonical_count>SIZE_MAX-statics-owner->used)return false;
    size_t n=(size_t)owner->used+statics+canonical_count+(unit?1u:0u);
    if(n>SIZE_MAX/(8u*sizeof(AtomDeepCopyMemoSlot)))return false;
    size_t arrays=n*8u*sizeof(AtomDeepCopyMemoSlot);
    size_t fixed=sizeof(AtomDeepCopySession)+sizeof(AtomDeepCopyMemo);
    if(arrays>SIZE_MAX-fixed)return false;
    /* Two half-full power-of-two memo arrays can coexist during growth.
     * Work is a checked reservation ceiling, not a graph-size theorem:
     * arbitrary edge multiplicity may require more. The service stops
     * at its supplied allowance and returns the actual metered prefix. */
    if(n>SIZE_MAX/n||n*n>SIZE_MAX/16u||owner->size>SIZE_MAX-n*n*16u)return false;
    if(canonical_count>SIZE_MAX-(size_t)owner->size-n*n*16u)return false;
    *bytes=fixed+arrays;*work=(size_t)owner->size+canonical_count+n*n*16u;return true;
}
bool atom_checkpoint_global_contains(const AtomDeepCopySession *domain,
    const Atom *atom,const CettaCheckpointCompare *read) {
    if(!domain||!atom||!cetta_checkpoint_compare_valid(read))return false;
    const AtomDeepCopyMemo *memo=&domain->memo,*nodes=memo->global_nodes;
    if(!nodes||memo->global_owner!=g_hashcons||
        memo->global_instance!=hashcons_instance_id(memo->global_owner)||
        memo->global_symbols!=symbol_table_instance_id(g_symbols)||
        !nodes->cap||!nodes->slots||nodes->used>=nodes->cap||
        !read->service(read->context,"atom.global_membership",nodes->cap,0u))return false;
    /* The domain was populated from a held actual runtime table. Lookup
     * examines pointer keys before the unknown candidate is dereferenced. */
    return atom_deep_copy_memo_lookup(nodes,atom)==atom;
}

bool arena_checkpoint_span(const Arena *arena,const void *pointer,size_t bytes,
    const CettaCheckpointCompare *read,bool right) {
    if(!arena||!pointer||!bytes||!cetta_checkpoint_compare_valid(read))return false;
    uintptr_t address=(uintptr_t)pointer;
    for(const ArenaBlock *block=arena->head;block;block=block->next) {
        if(!read->physical(read->context,"arena.span_probe",right?0u:1u,right?1u:0u)||
            block->used>block->capacity)return false;
        uintptr_t start=(uintptr_t)block->data;
        if(address>=start&&address-start<=block->used&&
            bytes<=block->used-(address-start))return true;
    }
    return false;
}

/* Register the stable scalar owner without invoking arena_scalar_owner,
 * which would allocate it. Stale symbol-cache pointer bytes stay unread. */
bool arena_checkpoint_cache_compare(const Arena *a,const Arena *b,
    const CettaCheckpointCompare *read) {
    if(!a||!b||!cetta_checkpoint_compare_valid(read))return false;
    const ArenaSymbolCache *x=a->symbol_cache,*y=b->symbol_cache;
    if(!read->physical(read->context,"arena.cache_storage",(uintptr_t)x,(uintptr_t)y))return false;
    bool xr=x&&x->owner_ready,yr=y&&y->owner_ready;
    if(xr!=yr||!read->scalar(read->context,"arena.cache_owner_ready",xr,yr))return false;
    if(xr&&!read->arena(read->context,"arena.cache_owner",&x->owner,&y->owner))return false;
    uint64_t symbols=symbol_table_instance_id(g_symbols);
    if(!symbols)return false;
    for(size_t i=0u;i<ARENA_SYMBOL_CACHE_CAPACITY;i++) {
        if(!read->scalar(read->context,"arena.symbol_slot",i,i))return false;
        bool xp=x&&x->symbol_table_instance==symbols&&
            (x->occupied&(UINT64_C(1)<<i))&&(a->scalar_cache||x->epochs[i]==a->reset_epoch);
        bool yp=y&&y->symbol_table_instance==symbols&&
            (y->occupied&(UINT64_C(1)<<i))&&(b->scalar_cache||y->epochs[i]==b->reset_epoch);
        if(xp!=yp||!read->scalar(read->context,"arena.symbol_current",xp,yp))return false;
        if(xp&&(!x->atoms[i]||!y->atoms[i]||
            !read->atom(read->context,"arena.symbol_value",x->atoms[i],y->atoms[i])))return false;
    }
    for(size_t i=0u;i<ARENA_INT_CACHE_CAPACITY;i++) {
        if(!read->scalar(read->context,"arena.int_slot",i,i)||
            !read->atom(read->context,"arena.int_value",x?x->ints[i]:NULL,y?y->ints[i]:NULL))return false;
    }
    return true;
}

/* Frame-set storage can differ after a copy. Validate each actual table and
 * report its whole initialized inventory; live variable reads additionally
 * require their actual owning arena to retain the full generation. */
bool arena_checkpoint_frame_holds(const Arena *arena,const CettaCheckpointCompare *read,
    bool right) {
    if(!arena||!cetta_checkpoint_compare_valid(read))return false;
    const ArenaFrameIdentitySet *set=arena->frame_identities;
#define AF_PH(n,v) do { uint64_t value=(uint64_t)(v); if(!read->physical(read->context,n,right?0u:value,right?value:0u))return false; } while(0)
    AF_PH("arena.frame_set",(uintptr_t)set);
    if(!set)return true;
    AF_PH("arena.frame_older",(uintptr_t)set->older_owner);
    AF_PH("arena.frame_count",set->len);AF_PH("arena.frame_capacity",set->cap);
    AF_PH("arena.frame_slot_capacity",set->slot_cap);AF_PH("arena.frame_slot_mask",set->slot_mask);
    if(set->len>set->cap||(set->len&&(!set->identities||!set->index))||
        (set->slot_cap&&(!set->slots||(set->slot_cap&(set->slot_cap-1u))||
            set->slot_mask!=set->slot_cap-1u||set->len>=set->slot_cap))||
        (!set->slot_cap&&set->len))return false;
    for(uint32_t i=0u;i<set->len;i++) {
        uint32_t extent=0u;
        AF_PH("arena.frame_id",set->identities[i].word);AF_PH("arena.frame_slot",set->index[i]);
        if(cetta_frame_identity_is_none(set->identities[i])||
            !cetta_frame_identity_slot_count(set->identities[i],&extent)||
            set->index[i]>=set->slot_cap||set->slots[set->index[i]]!=i+1u)return false;
        AF_PH("arena.frame_extent",extent);
        uint32_t slot=arena_frame_identity_index_slot(set,set->identities[i]);
        bool found=false;
        for(uint32_t probes=0u;probes<set->slot_cap;probes++,slot=(slot+1u)&set->slot_mask) {
            AF_PH("arena.frame_probe",1u);
            uint32_t entry=set->slots[slot];
            if(!entry||entry>set->len)return false;
            if(cetta_frame_identity_eq(set->identities[entry-1u],set->identities[i])) {
                if(entry!=i+1u)return false;
                found=true;break;
            }
        }
        if(!found)return false;
    }
    size_t occupied=0u;
    for(uint32_t i=0u;i<set->slot_cap;i++) {
        AF_PH("arena.frame_index",set->slots[i]);
        if(set->slots[i]) {
            if(set->slots[i]>set->len||set->index[set->slots[i]-1u]!=i)return false;
            occupied++;
        }
    }
    return occupied==set->len;
#undef AF_PH
}

bool arena_checkpoint_holds_frame(const Arena *arena,CettaFrameIdentity identity,
    const CettaCheckpointCompare *read,bool right) {
    if(cetta_frame_identity_is_none(identity))return true;
    if(!arena||!cetta_checkpoint_compare_valid(read))return false;
    const ArenaFrameIdentitySet *set=arena->frame_identities;
    if(!set)return false;
    for(uint32_t i=0u;i<set->len;i++) {
        if(!read->physical(read->context,"arena.frame_hold_probe",right?0u:1u,right?1u:0u))return false;
        if(cetta_frame_identity_eq(set->identities[i],identity))return true;
    }
    /* An actual older-owner edge is followed only under the arena's held
     * generational lifetime contract and the declared one-level shape. */
    const Arena *older=set->older_owner;
    if(!older||older->identity!=arena->older_identity||older->older_identity)return false;
    set=older->frame_identities;if(!set)return false;
    for(uint32_t i=0u;i<set->len;i++) {
        if(!read->physical(read->context,"arena.older_frame_hold_probe",right?0u:1u,right?1u:0u))return false;
        if(cetta_frame_identity_eq(set->identities[i],identity))return true;
    }
    return false;
}

bool atom_checkpoint_payload_admitted(const Atom *atom,const Arena *owner,
    bool global,const CettaCheckpointCompare *read,bool right) {
    if(!atom||!cetta_checkpoint_compare_valid(read))return false;
    if(atom->kind!=ATOM_GROUNDED)return true;
    if(global)return true; /* Actual published global constructor ownership. */
    switch(atom->ground.gkind) {
    case GV_STRING:
        return arena_checkpoint_span(owner,atom->ground.sval,(size_t)atom->ground.slen+1u,read,right);
    case GV_PRIME_NEED_CAPABILITY:
        return arena_checkpoint_span(owner,atom->ground.prime_need_capability,
            sizeof(*atom->ground.prime_need_capability),read,right);
    case GV_BIGINT:case GV_RATIONAL: {
        const void *payload=atom->ground.gkind==GV_BIGINT?(const void *)atom->ground.bigint:
            (const void *)atom->ground.rational;
        size_t extent=atom->ground.gkind==GV_BIGINT?sizeof(CettaBigInt):sizeof(CettaRational);
        if(!arena_checkpoint_span(owner,payload,extent,read,right))return false;
        void (*release)(void *)=cetta_bigint_clear_arena;
#if CETTA_BUILD_WITH_GMP
        if(atom->ground.gkind==GV_RATIONAL)release=cetta_rational_clear_value;
#else
        if(atom->ground.gkind==GV_RATIONAL)return false;
#endif
        for(const ArenaFinalizer *f=owner->finalizers;f;f=f->next) {
            if(!read->physical(read->context,"atom.payload_finalizer_probe",right?0u:1u,right?1u:0u))return false;
            if(f->ptr==payload&&f->fn==release&&f->external_owner) {
                CettaStorageVisitor storage=atom->ground.gkind==GV_BIGINT?cetta_bigint_storage:cetta_rational_storage;
                if(f->storage!=storage)return false;
                return read->physical(read->context,"atom.payload_owner_edge",right?0u:1u,right?1u:0u);
            }
        }
        return false;
    }
    default:return true;
    }
}

/* This comparison is called only for nonexecuting registry attachments.
 * The owner cell is an opaque, rigid external service reference. Its mutable
 * resource is neither followed nor represented as an independent image. */
static bool atom_checkpoint_native_reference_edge(const NativeHandleIdentifier *value,
    const Arena *owner,const CettaCheckpointCompare *read,bool right) {
    if(!read->scalar(read->context,"atom.native_owner_present",value->owner!=NULL,1u)||
        !read->scalar(read->context,"atom.native_lifetime_present",value->lifetime!=NULL,1u)||
        !read->scalar(read->context,"atom.native_retain_present",value->retain!=NULL,1u)||
        !read->scalar(read->context,"atom.native_release_present",value->release!=NULL,1u)||
        !read->scalar(read->context,"atom.native_storage_present",value->storage!=NULL,1u))return false;
    for(const ArenaFinalizer *f=owner->finalizers;f;f=f->next) {
        if(!read->physical(read->context,"atom.native_finalizer_probe",right?0u:1u,right?1u:0u))return false;
        if(f->ptr==value->lifetime&&f->fn==value->release&&f->storage==value->storage&&f->external_owner)
            return read->physical(read->context,"atom.native_owner_edge",right?0u:1u,right?1u:0u);
    }
    return false;
}
bool atom_checkpoint_native_reference_compare(const Atom *a,const Arena *ao,
    const Atom *b,const Arena *bo,const CettaCheckpointCompare *read) {
    if(!cetta_checkpoint_compare_valid(read)||
        !read->physical(read->context,"atom.native_reference_admission",1u,1u))return false;
    if(!a||!b||!ao||!bo||
        a->kind!=ATOM_GROUNDED||b->kind!=ATOM_GROUNDED||
        a->ground.gkind!=GV_INT||b->ground.gkind!=GV_INT||
        !(a->structural_facts&ATOM_STRUCTURAL_HAS_NATIVE_HANDLE_ID)||
        !(b->structural_facts&ATOM_STRUCTURAL_HAS_NATIVE_HANDLE_ID)||
        !arena_checkpoint_span(ao,a,sizeof(NativeHandleIdentifier),read,false)||
        !arena_checkpoint_span(bo,b,sizeof(NativeHandleIdentifier),read,true))return false;
    const NativeHandleIdentifier *x=(const NativeHandleIdentifier *)a,*y=(const NativeHandleIdentifier *)b;
    /* Read each actual initialized callback representation, including
     * failed comparisons. Function-pointer bytes are rigid within this
     * declared same-process/compiler ABI; they are never data pointers. */
    return read->scalar(read->context,"atom.native_identifier",a->ground.ival,b->ground.ival)&&
        read->scalar(read->context,"atom.native_owner_same",x->owner==y->owner,1u)&&
        read->address(read->context,"atom.native_owner",x->owner,y->owner)&&
        read->scalar(read->context,"atom.native_lifetime_same",x->lifetime==y->lifetime,1u)&&
        read->address(read->context,"atom.native_lifetime",x->lifetime,y->lifetime)&&
        read->bytes(read->context,"atom.native_retain",&x->retain,sizeof(x->retain),&y->retain,sizeof(y->retain))&&
        read->bytes(read->context,"atom.native_release",&x->release,sizeof(x->release),&y->release,sizeof(y->release))&&
        read->bytes(read->context,"atom.native_storage",&x->storage,sizeof(x->storage),&y->storage,sizeof(y->storage))&&
        atom_checkpoint_native_reference_edge(x,ao,read,false)&&
        atom_checkpoint_native_reference_edge(y,bo,read,true);
}

bool atom_checkpoint_internal_tag_admitted(int64_t tag) {
    switch(tag) {
    case CETTA_INTERNAL_TAG_PETTA_PROLOG_COMPOUND:
    case CETTA_INTERNAL_TAG_COUNTED_COLLECTION:
    case CETTA_INTERNAL_TAG_PRIME_LEXICAL_SLOT:
    case CETTA_INTERNAL_TAG_PRIME_LEVEL_PARAMETER:
    case CETTA_INTERNAL_TAG_PETTA_OPEN_CONS:
    case CETTA_INTERNAL_TAG_LIST:
    case CETTA_INTERNAL_TAG_LIST_REST:
    case CETTA_INTERNAL_TAG_PETTA_NO_RESULT:
    case CETTA_INTERNAL_TAG_RATIONAL:
    case CETTA_INTERNAL_TAG_PETTA_PARTIAL:
    case CETTA_INTERNAL_TAG_PETTA_CALLABLE_IDENTITY:
    case CETTA_INTERNAL_TAG_PETTA_NULLARY_CALLABLE:
    case CETTA_INTERNAL_TAG_PRIME_HELD:
    case CETTA_INTERNAL_TAG_PRIME_BRACES:
    case CETTA_INTERNAL_TAG_PRIME_OWN:
    case CETTA_INTERNAL_TAG_PRIME_CODE_BINDER:
    case CETTA_INTERNAL_TAG_HE_DTT_TAKES:
    case CETTA_INTERNAL_TAG_HE_DTT_AT_VALUES:
    case CETTA_INTERNAL_TAG_HE_DTT_RESULT_AT_VALUES:
    case CETTA_INTERNAL_TAG_PETTA_TYPE_EVIDENCE:
    case CETTA_INTERNAL_TAG_TCALC_LAMBDA:
    case CETTA_INTERNAL_TAG_TCALC_BOUND:
    case CETTA_INTERNAL_TAG_TCALC_NAME:
    case CETTA_INTERNAL_TAG_TCALC_APPLY:
    case CETTA_INTERNAL_TAG_TCALC_QUOTE:
    case CETTA_INTERNAL_TAG_TCALC_ACTIVATE:return true;
    default:return false;
    }
}

/* Numerical owners are held by the actual Atom's arena finalizer. Read
 * initialized representations only; do not materialize their text cache. */
bool atom_checkpoint_leaf_compare(const Atom *a,const Atom *b,
    const CettaCheckpointCompare *read) {
    if(!a||!b||!cetta_checkpoint_compare_valid(read)||a->kind!=ATOM_GROUNDED||
        b->kind!=ATOM_GROUNDED||a->ground.gkind!=b->ground.gkind)return false;
#define AL_S(n,x,y) do { if(!read->scalar(read->context,n,(uint64_t)(x),(uint64_t)(y)))return false; } while(0)
#define AL_P(n,x,y) do { if(!read->address(read->context,n,x,y))return false; } while(0)
    AL_S("atom.grounded_kind",a->ground.gkind,b->ground.gkind);
    switch(a->ground.gkind) {
    case GV_INT:AL_S("atom.integer",a->ground.ival,b->ground.ival);return true;
    case GV_INTERNAL_TAG:
        if(!atom_checkpoint_internal_tag_admitted(a->ground.ival)||
           !atom_checkpoint_internal_tag_admitted(b->ground.ival))return false;
        AL_S("atom.internal_tag",a->ground.ival,b->ground.ival);return true;
    case GV_FLOAT: {
        /* Exact retained bits: signed zero and distinct NaN payloads are
         * deliberately different observations. No floating operation runs. */
        _Static_assert(sizeof(double)==sizeof(uint64_t),"64-bit floating checkpoint profile");
        uint64_t x,y;memcpy(&x,&a->ground.fval,sizeof(x));memcpy(&y,&b->ground.fval,sizeof(y));
        AL_S("atom.float_bits",x,y);return true;
    }
    case GV_BOOL:AL_S("atom.boolean",a->ground.bval,b->ground.bval);return true;
    case GV_STRING:
        AL_S("atom.string_length",a->ground.slen,b->ground.slen);
        AL_P("atom.string_storage",a->ground.sval,b->ground.sval);
        return read->bytes(read->context,"atom.string",a->ground.sval,a->ground.slen,
            b->ground.sval,b->ground.slen);
    case GV_BIGINT: {
        const CettaBigInt *x=a->ground.bigint,*y=b->ground.bigint;
        AL_P("atom.bigint",x,y);if(!x||!y)return false;
        const char *xt=atomic_load_explicit(&x->text,memory_order_relaxed);
        const char *yt=atomic_load_explicit(&y->text,memory_order_relaxed);
        AL_S("atom.bigint_text_present",xt!=NULL,yt!=NULL);
        if((!xt)!=(!yt))return false;
        /* String length is obtained by the bounded visitor, one byte at a
         * time. SIZE_MAX names a NUL-terminated provider-owned string. */
        if(xt&&!read->bytes(read->context,"atom.bigint_text",xt,SIZE_MAX,yt,SIZE_MAX))return false;
#if CETTA_BUILD_WITH_GMP
        AL_S("atom.bigint_has_value",x->has_value,y->has_value);
        if(x->has_value!=y->has_value)return false;
        if(x->has_value) {
            AL_S("atom.bigint_sign_size",x->value[0]._mp_size,y->value[0]._mp_size);
            if(x->value[0]._mp_size!=y->value[0]._mp_size||x->value[0]._mp_size==INT_MIN)return false;
            size_t n=(size_t)(x->value[0]._mp_size<0?-x->value[0]._mp_size:x->value[0]._mp_size);
            if(n>SIZE_MAX/sizeof(mp_limb_t)||x->value[0]._mp_alloc<0||y->value[0]._mp_alloc<0||
                n>(size_t)x->value[0]._mp_alloc||n>(size_t)y->value[0]._mp_alloc)return false;
            AL_P("atom.bigint_limbs",x->value[0]._mp_d,y->value[0]._mp_d);
            if(!read->bytes(read->context,"atom.bigint_value",x->value[0]._mp_d,n*sizeof(mp_limb_t),
                y->value[0]._mp_d,n*sizeof(mp_limb_t)))return false;
        }
#endif
        return true;
    }
    case GV_RATIONAL: {
        const CettaRational *x=a->ground.rational,*y=b->ground.rational;
        AL_P("atom.rational",x,y);if(!x||!y)return false;
        AL_S("atom.rational_text_present",x->text!=NULL,y->text!=NULL);
        if((!x->text)!=(!y->text))return false;
        if(x->text&&!read->bytes(read->context,"atom.rational_text",x->text,SIZE_MAX,y->text,SIZE_MAX))return false;
#if CETTA_BUILD_WITH_GMP
        AL_S("atom.rational_has_value",x->has_value,y->has_value);
        if(x->has_value!=y->has_value)return false;
        if(x->has_value)for(size_t i=0u;i<2u;i++) {
            const __mpz_struct *p=i?mpq_denref(x->value):mpq_numref(x->value);
            const __mpz_struct *q=i?mpq_denref(y->value):mpq_numref(y->value);
            AL_S("atom.rational_coordinate",i,i);AL_S("atom.rational_sign_size",p->_mp_size,q->_mp_size);
            if(p->_mp_size!=q->_mp_size||p->_mp_size==INT_MIN)return false;
            size_t n=(size_t)(p->_mp_size<0?-p->_mp_size:p->_mp_size);
            if(n>SIZE_MAX/sizeof(mp_limb_t)||p->_mp_alloc<0||q->_mp_alloc<0||
                n>(size_t)p->_mp_alloc||n>(size_t)q->_mp_alloc)return false;
            AL_P("atom.rational_limbs",p->_mp_d,q->_mp_d);
            if(!read->bytes(read->context,"atom.rational_value",p->_mp_d,n*sizeof(mp_limb_t),
                q->_mp_d,n*sizeof(mp_limb_t)))return false;
        }
#endif
        return true;
    }
    case GV_PRIME_NEED_CAPABILITY: {
        const CettaPrimeNeedCapability *x=a->ground.prime_need_capability,*y=b->ground.prime_need_capability;
        AL_P("atom.need_capability",x,y);if(!x||!y)return false;
        AL_S("atom.need_rights",x->rights,y->rights);
        return read->identity(read->context,"atom.need_session",CETTA_CHECKPOINT_NEED_SESSION,x->session_id,y->session_id)&&
            read->identity(read->context,"atom.need_thunk",CETTA_CHECKPOINT_NEED_THUNK,x->thunk_id,y->thunk_id)&&
            read->identity(read->context,"atom.need_authority",CETTA_CHECKPOINT_NEED_AUTHORITY,x->authority_id,y->authority_id);
    }
    default:return false;
    }
#undef AL_S
#undef AL_P
}
