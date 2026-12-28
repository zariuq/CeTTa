#include "term_universe.h"
#include "integer_payload.h"
#include "match.h"
#include "stats.h"
#include "term_canon.h"
#include "string_literal.h"

#include <inttypes.h>
#include <errno.h>
#include <limits.h>
#include <math.h>
#include <pthread.h>
#include <stdarg.h>
#include <stdatomic.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* ── Concurrent use ──────────────────────────────────────────────────────
 *
 * TU_SECTION brackets an operation that adds to the universe, decodes into
 * it, or searches its tables: inside a concurrent scope it holds the
 * universe's leaf lock (re-entered at no cost by the universe's own nested
 * calls), elsewhere it is one thread-local load.  Lock-free readers of
 * stored terms read the entries, the record pool and the decoded pages with
 * TU_LOAD; arrays grown while a concurrent scope is active are kept in
 * `retired` until no scope is active. */
#define TU_SECTION(universe)                                              \
    CETTA_SCOPED_LEAF_RW(tu_section,                                      \
        (universe) ? &((TermUniverse *)(universe))->concurrent : NULL,     \
        CETTA_GUARD_WRITE, CETTA_LEAF_RANK_UNIVERSE)
#define TU_LOAD(word) __atomic_load_n(&(word), __ATOMIC_ACQUIRE)
#define TU_PUBLISH(word, value) __atomic_store_n(&(word), (value), __ATOMIC_RELEASE)

/* Keep a replaced reader-visible array until no thread is in a concurrent
 * scope. */
static void term_universe_retire(TermUniverse *universe, void *old) {
    if (!old)
        return;
    if (!cetta_shared_transition_any_scope_active()) {
        for (size_t i = 0u; i < universe->retired_len; i++)
            free(universe->retired[i]);
        universe->retired_len = 0u;
        free(old);
        return;
    }
    if (universe->retired_len == universe->retired_cap) {
        size_t cap = universe->retired_cap ? universe->retired_cap * 2u : 8u;
        void **grown = realloc(universe->retired, cap * sizeof(*grown));
        if (!grown) {
            fputs("fatal: CeTTa term universe could not keep a retired array\n",
                  stderr);
            abort();
        }
        universe->retired = grown;
        universe->retired_cap = cap;
    }
    universe->retired[universe->retired_len++] = old;
}

/* A grown copy of `old` (`old_bytes` of it kept), the old one retired:
 * realloc outside a concurrent scope. */
static void *term_universe_grow_published(TermUniverse *universe, void *old,
                                          size_t old_bytes, size_t new_bytes) {
    if (!cetta_shared_transition_scope_active())
        return cetta_realloc(old, new_bytes);
    void *next = cetta_malloc(new_bytes);
    if (!next)
        return NULL;
    if (old && old_bytes)
        memcpy(next, old, old_bytes < new_bytes ? old_bytes : new_bytes);
    term_universe_retire(universe, old);
    return next;
}

#if CETTA_BUILD_WITH_TERM_UNIVERSE_COLLECTION_CHECKS
#include <execinfo.h>

#endif

typedef struct TermUniverseCountedRoots {
    TermUniverse *universe;
    /* Distinct uncounted roots protected until this sweep ends. */
    size_t *listed;
    size_t listed_len, listed_cap;
    uint64_t roots, invalid_roots;
    bool failed;
    struct TermUniverseCountedRoots *previous;
} TermUniverseCountedRoots;
static _Thread_local TermUniverseCountedRoots *g_term_universe_counted_roots;
static void term_universe_counted_admit_provider(
    TermUniverse *, TermUniverseRootProvider, void *);

#if CETTA_BUILD_WITH_TERM_UNIVERSE_COLLECTION_CHECKS
/* A checked trace is a current ownership oracle, not a snapshot that survives
 * callbacks which change roots. Contexts stack for nested different TUs. */
typedef struct TermUniverseCheckedTrace {
    TermUniverse *universe;
    uint64_t *live;
    size_t words;
    const size_t *protected_roots;
    size_t protected_count;
    bool dirty, tracing;
    struct TermUniverseCheckedTrace *previous;
} TermUniverseCheckedTrace;
static _Thread_local TermUniverseCheckedTrace *g_term_universe_checked_trace;
#ifdef CETTA_TU_CHECKED_TRACE_DIAGNOSTICS
uint64_t cetta_test_checked_trace_refreshes;
#endif
static TermUniverseCheckedTrace *term_universe_checked_context(const TermUniverse *u) {
    for (TermUniverseCheckedTrace *t = g_term_universe_checked_trace; t; t = t->previous)
        if (t->universe == u) return t;
    return NULL;
}
static void term_universe_checked_roots_changed(TermUniverse *u) {
    TermUniverseCheckedTrace *t = term_universe_checked_context(u);
    if (!t) return;
    if (t->tracing) {
        fputs("CeTTa: a checked root enumerator changes ownership while tracing\n", stderr);
        abort();
    }
    t->dirty = true;
}
#endif

#define CETTA_TERM_UNIVERSE_COPY_MEMO_INLINE_CAP 64u
#define CETTA_TERM_UNIVERSE_SOURCE_MEMO_CAP (1u << 16)
#define CETTA_TERM_VARIABLE_SUPPORT_BLOCK_SIZE 64u
enum { TERM_DECODED_PAGE_BITS = 12u };
#define TERM_DECODED_PAGE_ENTRIES ((size_t)1u << TERM_DECODED_PAGE_BITS)

typedef struct CettaTermVariableSupportBlock {
    _Atomic(CettaTermVariableSupport *)
        slots[CETTA_TERM_VARIABLE_SUPPORT_BLOCK_SIZE];
} CettaTermVariableSupportBlock;

typedef struct TermUniverseResourceEdge TermUniverseResourceEdge;
static const TermEntry *term_universe_entry(const TermUniverse *, AtomId);
static bool term_universe_atom_id_to_physical_index(
    const TermUniverse *, AtomId, size_t *);
/* Held readers (TU_PUBLISHED_WORD): for operations that hold the section. */
static const TermEntry *term_universe_entry_held(const TermUniverse *, AtomId);
static bool term_universe_atom_id_to_physical_index_held(
    const TermUniverse *, AtomId, size_t *);
static const uint8_t *term_universe_entry_bytes_held(const TermUniverse *,
                                                     AtomId);
static const uint8_t *term_universe_payload_held(const TermUniverse *, AtomId);
static inline const CettaTermHdr *tu_hdr_held(const TermUniverse *universe,
                                              AtomId id) {
    return tu_hdr_read(universe, id, true);
}
static inline const CettaTermHdr *tu_hdr_stored_held(
    const TermUniverse *universe, AtomId id) {
    return tu_hdr_stored_read(universe, id, true);
}

struct TermUniverseResourceOwner {
    void *context;
    TermUniverseResourceEdge **buckets;
    size_t capacity, length;
};

typedef struct TermUniverseFallbackImage {
    _Atomic uint64_t references;
    Arena syntax;
    Atom *root;
    /* The legacy unscoped getter promises persistent syntax. Only that
     * getter pins the image for the persistent arena's lifetime. */
    Atom *persistent;
    size_t bytes;
    AtomId id;
    uint64_t owned_references;
    TermUniverseResourceEdge *owners;
} TermUniverseFallbackImage;

struct TermUniverseResourceEdge {
    TermUniverseResourceOwner *owner;
    TermUniverseFallbackImage *image;
    uint64_t references;
    TermUniverseResourceEdge *bucket_next, *image_next;
    TermUniverseResourceEdge **image_link;
};

static size_t term_universe_resource_bucket(
        const TermUniverseResourceOwner *owner, const void *image) {
    uint64_t key = (uint64_t)(uintptr_t)image;
    key ^= key >> 30;
    key *= UINT64_C(0xbf58476d1ce4e5b9);
    key ^= key >> 27;
    key *= UINT64_C(0x94d049bb133111eb);
    key ^= key >> 31;
    return (size_t)key & (owner->capacity - 1u);
}

static void term_universe_resource_edge_free(TermUniverseResourceEdge *edge) {
    TermUniverseResourceOwner *owner = edge->owner;
    size_t slot = term_universe_resource_bucket(owner, edge->image);
    TermUniverseResourceEdge **link = &owner->buckets[slot];
    while (*link != edge)
        link = &(*link)->bucket_next;
    *link = edge->bucket_next;
    *edge->image_link = edge->image_next;
    if (edge->image_next)
        edge->image_next->image_link = edge->image_link;
    edge->image->owned_references -= edge->references;
    owner->length--;
    free(edge);
}

typedef struct {
    TermUniverseFallbackImage *image;
    uint32_t next;
} TermUniverseFallbackSlot;

typedef struct TermUniverseFallbackSlots {
    TermUniverseFallbackSlot *slots;
    uint32_t len, cap, free;
    /* A negative test for arenas that cannot own any fallback root.
     * Collisions and retired images merely allow an extra probe. */
    uint64_t root_arenas;
#if CETTA_PACK_NUMERALS
    uint32_t integers[64]; /* weak indices, checked before each use */
#endif
} TermUniverseFallbackSlots;

static inline uint64_t term_universe_arena_bit(uint32_t arena_id) {
    return UINT64_C(1) << (arena_id & 63u);
}

static TermUniverseFallbackImage *term_universe_resource_image(
        const TermUniverse *universe, AtomId id) {
    if (!universe || !universe->fallbacks)
        return NULL;
    const TermEntry *entry = term_universe_entry_held(universe, id);
    if (!entry || entry->record != CETTA_TERM_ENTRY_BLOB_NONE ||
        !entry->coordinate || entry->coordinate > universe->fallbacks->len)
        return NULL;
    return universe->fallbacks->slots[entry->coordinate - 1u].image;
}

void term_universe_resource_hold(TermUniverse *universe, AtomId id,
        TermUniverseResourceOwner **token, void *context) {
    TU_SECTION(universe);
    TermUniverseFallbackImage *image = term_universe_resource_image(universe, id);
    if (!image || !image->syntax.retained_owners)
        return;
    if (!*token) {
        *token = cetta_malloc(sizeof(**token));
        **token = (TermUniverseResourceOwner){.context = context};
    }
    TermUniverseResourceOwner *owner = *token;
    if (!owner->capacity || owner->length >= owner->capacity) {
        size_t capacity = owner->capacity ? 2u * owner->capacity : 4u;
        if (capacity < owner->capacity ||
            capacity > SIZE_MAX / sizeof(*owner->buckets))
            abort();
        TermUniverseResourceEdge **buckets = calloc(capacity, sizeof(*buckets));
        if (!buckets)
            cetta_oom(capacity * sizeof(*buckets));
        TermUniverseResourceOwner grown = {.capacity = capacity};
        for (size_t i = 0u; i < owner->capacity; i++) {
            TermUniverseResourceEdge *edge = owner->buckets[i];
            while (edge) {
                TermUniverseResourceEdge *next = edge->bucket_next;
                size_t slot = term_universe_resource_bucket(&grown, edge->image);
                edge->bucket_next = buckets[slot];
                buckets[slot] = edge;
                edge = next;
            }
        }
        free(owner->buckets);
        owner->buckets = buckets;
        owner->capacity = capacity;
    }
    size_t slot = term_universe_resource_bucket(owner, image);
    TermUniverseResourceEdge *edge = owner->buckets[slot];
    while (edge && edge->image != image)
        edge = edge->bucket_next;
    if (!edge) {
        edge = cetta_malloc(sizeof(*edge));
        *edge = (TermUniverseResourceEdge){.owner = owner, .image = image,
            .bucket_next = owner->buckets[slot], .image_next = image->owners,
            .image_link = &image->owners};
        if (image->owners)
            image->owners->image_link = &edge->image_next;
        image->owners = edge;
        owner->buckets[slot] = edge;
        owner->length++;
    }
    if (edge->references == UINT64_MAX || image->owned_references == UINT64_MAX)
        abort();
    edge->references++;
    image->owned_references++;
}

void term_universe_resource_release(TermUniverse *universe, AtomId id,
                                     TermUniverseResourceOwner *owner) {
    TU_SECTION(universe);
    if (!owner || !owner->length)
        return;
    TermUniverseFallbackImage *image = term_universe_resource_image(universe, id);
    if (!image)
        return;
    size_t slot = term_universe_resource_bucket(owner, image);
    for (TermUniverseResourceEdge *edge = owner->buckets[slot]; edge;
         edge = edge->bucket_next) {
        if (edge->image != image)
            continue;
        if (edge->references == 1u) {
            term_universe_resource_edge_free(edge);
        } else {
            edge->references--;
            image->owned_references--;
        }
        return;
    }
}

void term_universe_resource_owner_move(TermUniverseResourceOwner *owner,
                                       void *context) {
    if (owner)
        owner->context = context;
}

void term_universe_resource_owner_free(TermUniverseResourceOwner *owner) {
    if (!owner)
        return;
    for (size_t i = 0u; i < owner->capacity; i++)
        while (owner->buckets[i])
            term_universe_resource_edge_free(owner->buckets[i]);
    free(owner->buckets);
    free(owner);
}

void term_universe_visit_resource_images(const TermUniverse *universe,
        TermUniverseResourceImageVisit visit, void *context) {
    TU_SECTION(universe);
    const TermUniverseFallbackSlots *slots = universe ? universe->fallbacks : NULL;
    if (!slots || !visit)
        return;
    for (uint32_t i = 0u; i < slots->len; i++) {
        TermUniverseFallbackImage *image = slots->slots[i].image;
        size_t index = 0u;
        if (image && image->syntax.retained_owners &&
            term_universe_atom_id_to_physical_index_held(universe, image->id, &index))
            visit(context, image->id, image, &image->syntax,
                atomic_load_explicit(&image->references, memory_order_acquire) - 1u,
                image->owned_references,
                universe->counting ? universe->counts[index] : UINT16_MAX);
    }
}

void term_universe_visit_resource_image_owners(void *opaque,
        TermUniverseResourceOwnerVisit visit, void *context) {
    TermUniverseFallbackImage *image = opaque;
    if (!image || !visit)
        return;
    for (TermUniverseResourceEdge *edge = image->owners; edge;
         edge = edge->image_next)
        visit(context, edge->owner->context);
}

static void term_universe_fallback_retain(void *owner) {
    TermUniverseFallbackImage *image = owner;
    uint64_t before = atomic_fetch_add_explicit(
        &image->references, 1u, memory_order_relaxed);
    if (before == 0u || before == UINT64_MAX)
        abort();
}

static void term_universe_fallback_release(void *owner) {
    TermUniverseFallbackImage *image = owner;
    uint64_t before = atomic_fetch_sub_explicit(&image->references, 1u,
                                               memory_order_acq_rel);
    if (before == 0u)
        abort();
    if (before == 1u) {
        while (image->owners)
            term_universe_resource_edge_free(image->owners);
        arena_free(&image->syntax);
        free(image);
    }
}

static void term_universe_fallback_storage(const void *raw,
                                           CettaStorageCensus *census) {
    const TermUniverseFallbackImage *image = raw;
    if (!image || !cetta_storage_object(census, image, sizeof(*image),
                                        CETTA_STORAGE_BLOCK))
        return;
    for (const TermUniverseResourceEdge *edge = image->owners; edge;
         edge = edge->image_next)
        (void)cetta_storage_object(census, edge, sizeof(*edge),
                                   CETTA_STORAGE_BLOCK);
    arena_storage_census(&image->syntax, census);
}

bool term_universe_resource_image_owner_view(void *owner,
        void (*release)(void *), TermUniverseResourceImageView *out) {
    if (out)
        *out = (TermUniverseResourceImageView){0};
    if (!owner || !out || release != term_universe_fallback_release)
        return false;
    TermUniverseFallbackImage *image = owner;
    uint64_t references = atomic_load_explicit(&image->references, memory_order_acquire);
    if (!references)
        return false;
    *out = (TermUniverseResourceImageView){.image = image,
        .syntax = &image->syntax, .references = references,
        .bytes = image->bytes >= image->syntax.retained_resource_bytes
            ? image->bytes - image->syntax.retained_resource_bytes : SIZE_MAX};
    return true;
}

static TermUniverseFallbackImage *term_universe_fallback_at(
    const TermUniverse *universe, size_t index) {
    const TermEntry *entry = tu_entry_at(universe, index);
    uint32_t slot = entry->coordinate;
    return entry->record == CETTA_TERM_ENTRY_BLOB_NONE && slot &&
            universe->fallbacks && slot <= universe->fallbacks->len
        ? universe->fallbacks->slots[slot - 1u].image : NULL;
}

static uint32_t term_universe_fallback_insert(
    TermUniverse *universe, TermUniverseFallbackImage *image) {
    if (!universe->fallbacks) {
        TU_PUBLISH(universe->fallbacks,
                   calloc(1u, sizeof(*universe->fallbacks)));
        if (!universe->fallbacks)
            return 0u;
    }
    TermUniverseFallbackSlots *slots = universe->fallbacks;
    uint32_t slot = slots->free;
    if (slot) {
        slots->free = slots->slots[slot - 1u].next;
    } else {
        if (slots->len == slots->cap) {
            uint32_t cap = slots->cap ? slots->cap * 2u : 16u;
            if (cap <= slots->cap ||
                (uint64_t)cap * sizeof(*slots->slots) > SIZE_MAX)
                return 0u;
            TermUniverseFallbackSlot *grown = realloc(
                slots->slots, (size_t)cap * sizeof(*grown));
            if (!grown)
                return 0u;
            slots->slots = grown;
            slots->cap = cap;
        }
        slot = ++slots->len;
    }
    slots->slots[slot - 1u] = (TermUniverseFallbackSlot){.image = image};
    slots->root_arenas |= term_universe_arena_bit(image->root->arena_id);
    universe->fallback_bytes += image->bytes;
    return slot;
}

static void term_universe_fallback_remove(TermUniverse *universe,
                                           uint32_t slot) {
    TermUniverseFallbackSlots *slots = universe->fallbacks;
    TermUniverseFallbackSlot *entry = &slots->slots[slot - 1u];
    TermUniverseFallbackImage *image = entry->image;
    *entry = (TermUniverseFallbackSlot){.next = slots->free};
    slots->free = slot;
    universe->fallback_bytes -= image->bytes;
    term_universe_fallback_release(image);
}

static void term_universe_fallback_clear(TermUniverse *universe) {
    TermUniverseFallbackSlots *slots = universe->fallbacks;
    if (slots) {
        for (uint32_t i = 0u; i < slots->len; i++)
            if (slots->slots[i].image)
                term_universe_fallback_release(slots->slots[i].image);
        free(slots->slots);
        free(slots);
    }
    universe->fallbacks = NULL;
    universe->fallback_bytes = 0u;
}

/* A page goes dense when an insertion finds DENSE_AT live values, and back
 * to sparse when a removal leaves fewer than SPARSE_BELOW. */
enum { TERM_UNIVERSE_INTEGER_PAGE_BITS = 9,
       TERM_UNIVERSE_INTEGER_PAGE_SIZE = 1u << TERM_UNIVERSE_INTEGER_PAGE_BITS,
       TERM_UNIVERSE_INTEGER_DENSE_AT = 128u,
       TERM_UNIVERSE_INTEGER_SPARSE_BELOW = 32u };

typedef struct {
    size_t physical_plus_one;
    uint16_t offset;
} CettaIntegerPageEntry;

/* A page of 512 consecutive values: `len` live values in either form, as a
 * sorted array of `cap` entries or, dense, one position per value. */
typedef struct {
    uint16_t len, cap;
    bool dense;
    union {
        CettaIntegerPageEntry *sparse;
        size_t *positions;
    } data;
} CettaIntegerInternPage;

typedef struct CettaIntegerInternSlot {
    uint64_t prefix;
    CettaIntegerInternPage *page;
} CettaIntegerInternSlot;

static void term_universe_integer_free(TermUniverse *universe) {
    if (universe->integer_slots) {
        for (size_t i = 0u; i <= universe->integer_mask; i++) {
            CettaIntegerInternPage *page = universe->integer_slots[i].page;
            if (!page)
                continue;
            if (page->dense)
                free(page->data.positions);
            else
                free(page->data.sparse);
            free(page);
        }
    }
    free(universe->integer_slots);
}

static _Atomic uint64_t g_term_universe_next_instance_id = 1u;

static uint64_t term_universe_fresh_instance_id(void) {
    uint64_t id = atomic_fetch_add_explicit(
        &g_term_universe_next_instance_id, 1u, memory_order_relaxed);
    if (id == 0u || id == UINT64_MAX) {
        fputs("CeTTa: exhausted process-local TermUniverse identities\n",
              stderr);
        abort();
    }
    return id;
}

static bool term_universe_intern_reserve(TermUniverse *universe,
                                         size_t min_slots);
static bool term_universe_ptr_reserve(TermUniverse *universe,
                                      size_t min_slots);
static bool term_universe_insert_stable_id(TermUniverse *universe, AtomId id);
static bool term_universe_insert_ptr_id(TermUniverse *universe, AtomId id,
                                         Atom *atom);
static AtomId term_universe_lookup_stable_id(const TermUniverse *universe,
                                             Atom *src);
static AtomId term_universe_stable_atom_id_iterative(
    TermUniverse *universe, Atom *src, bool insert, bool *out_stable);
static AtomId term_universe_lookup_ptr_id(const TermUniverse *universe,
                                          Atom *src);
static const TermEntry *term_universe_entry(const TermUniverse *universe,
                                            AtomId id);
static Atom *term_universe_decoded_at(const TermUniverse *universe,
                                      size_t index);
static Atom *term_universe_decoded_at_held(const TermUniverse *universe,
                                           size_t index);
static Atom *term_universe_decoded_atom_at_held(const TermUniverse *universe,
                                                AtomId id);
static bool term_universe_migrate_store_format_locked(
    TermUniverse *universe, TermUniverseStoreFormat format);
static AtomId tu_intern_symbol_locked(TermUniverse *universe, SymbolId sym_id);
static AtomId tu_intern_var_locked(TermUniverse *universe, SymbolId sym_id,
                                   VarId var_id);
static AtomId tu_intern_named_var_locked(TermUniverse *universe,
                                         AtomId name_key_id, VarId var_id);
static AtomId tu_intern_int_locked(TermUniverse *universe, int64_t value);
static AtomId tu_expr_from_ids_locked(TermUniverse *universe,
                                      const AtomId *child_ids,
                                      CettaExprLen arity);
static AtomId tu_var_name_key_id_locked(const TermUniverse *universe,
                                        AtomId id);
static Atom *term_universe_get_atom_at(TermUniverse *universe, AtomId id,
                                       uint32_t depth);
static Atom *term_universe_peek_atom_locked(const TermUniverse *universe,
                                            AtomId id);
static Atom *term_universe_copy_atom_locked(const TermUniverse *universe,
                                            Arena *dst, AtomId id);
static inline AtomId term_universe_view_origin_held(
    const TermUniverse *universe, const Atom *atom);
static AtomId term_universe_lookup_atom_id_locked(const TermUniverse *universe,
                                                  Atom *src);
static AtomId term_universe_store_atom_id_impl(
    TermUniverse *universe, Arena *fallback, const Arena *source_arena,
    Atom *src, bool preserve_scope);
static bool term_universe_set_decoded_at(TermUniverse *universe, size_t index,
                                         Atom *atom);
static void term_universe_decode_log_slot(TermUniverse *universe, size_t index);
static Atom *term_universe_read_at(TermUniverse *universe, AtomId id);
static void term_universe_free_decoded(TermUniverse *universe);
static void term_universe_disable_decode_epochs(TermUniverse *universe);
static void term_universe_decode_forget_slots(TermUniverse *universe);
static bool term_universe_entry_has_blob(const TermEntry *entry);
static uint64_t term_universe_logical_atom_id_base(
    const TermUniverse *universe);
static AtomId term_universe_physical_index_to_atom_id(
    const TermUniverse *universe, size_t index);
static bool term_universe_atom_id_to_physical_index(
    const TermUniverse *universe, AtomId id, size_t *out_index);
static size_t term_universe_atom_id_storage_width_bytes(
    const TermUniverse *universe);
static size_t term_universe_slot_storage_width_bytes(
    const TermUniverse *universe);
static inline size_t term_universe_intern_pair_width(size_t id_width);
static AtomId term_universe_load_stored_atom_id(const TermUniverse *universe,
                                                const uint8_t *src);
static uint64_t term_universe_load_slot_value(const TermUniverse *universe,
                                              const uint8_t *slots,
                                              size_t idx);
static bool term_universe_store_slot_value(TermUniverseStoreFormat format,
                                           uint8_t *slots,
                                           size_t idx,
                                           uint64_t value);
static bool term_universe_encode_expr_payload(const TermUniverse *universe,
                                              const AtomId *child_ids,
                                              uint32_t arity,
                                              uint8_t **out_payload,
                                              size_t *out_payload_len);
static bool term_universe_record_payload_len(const TermUniverse *universe,
                                             const CettaTermHdr *hdr,
                                             size_t *out_len);
static bool term_universe_reserve_entries(TermUniverse *universe,
                                          size_t needed);
static bool term_universe_append_raw_record(TermUniverse *universe,
                                            const CettaTermHdr *hdr,
                                            const uint8_t *payload,
                                            size_t payload_len,
                                            TermEntry *out_entry);
/* A miss proves this position is the first vacancy on its probe path.
 * Constructors may reuse it only while layout and occupancy stay unchanged. */
typedef struct {
    size_t slot, mask, used;
    TermUniverseStoreFormat format;
    CettaIntegerInternPage *integer_page;
    uint16_t integer_position, integer_length;
    bool integer_dense;
} TermUniverseVacancy;

static AtomId term_universe_insert_new_record(TermUniverse *universe,
                                              const CettaTermHdr *hdr,
                                              const uint8_t *payload,
                                              size_t payload_len,
                                              uint32_t coordinate,
                                              const TermUniverseVacancy *vacancy);
static bool term_universe_notify_store_format_observers(
    TermUniverse *universe,
    TermUniverseStoreFormat old_format,
    TermUniverseStoreFormat new_format);
static bool term_universe_counts_reserve(TermUniverse *universe,
                                         size_t needed);
static void term_universe_count_birth(TermUniverse *universe, size_t index);
static inline void term_universe_count_birth_record(TermUniverse *universe,
                                                    size_t index,
                                                    const CettaTermHdr *hdr,
                                                    const uint8_t *payload);
static void term_universe_free_record_bytes(TermUniverse *universe,
                                            uint64_t off, uint32_t len);
static void term_universe_counting_reset(TermUniverse *universe);
static void term_universe_counting_start(TermUniverse *universe);
static void term_universe_record_free_reset(TermUniverse *universe);
static void term_universe_free_slots_reset(TermUniverse *universe);
static bool term_universe_take_free_slot(TermUniverse *universe,
                                         size_t *out_index);
static void term_universe_return_free_slot(TermUniverse *universe,
                                           size_t index);

typedef struct {
    AtomId id;
    Atom *atom;
} TermUniverseCopyMemoSlot;

typedef struct {
    TermUniverseCopyMemoSlot inline_slots[CETTA_TERM_UNIVERSE_COPY_MEMO_INLINE_CAP];
    TermUniverseCopyMemoSlot *slots;
    size_t cap;
    size_t used;
    TermUniverseSymbolRead read_symbol;
    void *read_context;
} TermUniverseCopyMemo;

typedef struct {
    Atom *atom;
    AtomId id;
    uint64_t generation;
} TermUniverseSourceMemoSlot;

typedef struct {
    TermUniverse *universe;
    uint64_t universe_instance_id;
    uint64_t universe_storage_epoch;
    uint64_t universe_collection_epoch;
    const Arena *source_arena;
    uint32_t source_arena_identity;
    uint64_t source_arena_reset_epoch;
    uint64_t generation;
    TermUniverseSourceMemoSlot *slots;
} TermUniverseSourceMemo;

typedef struct TermUniverseSourceMemoRun {
    TermUniverseSourceMemo *memo;
    uint64_t lookups;
    uint64_t hits;
    uint64_t stores;
} TermUniverseSourceMemoRun;

static _Thread_local TermUniverseSourceMemo *g_term_universe_source_memo = NULL;
static pthread_key_t g_term_universe_source_memo_key;
static pthread_once_t g_term_universe_source_memo_key_once = PTHREAD_ONCE_INIT;
static bool g_term_universe_source_memo_key_ready = false;

static void term_universe_source_memo_destroy(void *raw) {
    TermUniverseSourceMemo *memo = raw;
    if (!memo)
        return;
    free(memo->slots);
    free(memo);
}

static void term_universe_source_memo_make_key(void) {
    g_term_universe_source_memo_key_ready =
        pthread_key_create(&g_term_universe_source_memo_key,
                           term_universe_source_memo_destroy) == 0;
}

static TermUniverseSourceMemo *term_universe_source_memo_get(void) {
    if (g_term_universe_source_memo)
        return g_term_universe_source_memo;
    pthread_once(&g_term_universe_source_memo_key_once,
                 term_universe_source_memo_make_key);
    if (!g_term_universe_source_memo_key_ready)
        return NULL;
    TermUniverseSourceMemo *memo = calloc(1u, sizeof(*memo));
    if (!memo)
        return NULL;
    memo->slots = calloc(CETTA_TERM_UNIVERSE_SOURCE_MEMO_CAP,
                         sizeof(*memo->slots));
    if (!memo->slots ||
        pthread_setspecific(g_term_universe_source_memo_key, memo) != 0) {
        term_universe_source_memo_destroy(memo);
        return NULL;
    }
    g_term_universe_source_memo = memo;
    return memo;
}

static bool term_universe_atom_has_expression_child(const Atom *atom) {
    if (!atom || atom->kind != ATOM_EXPR)
        return false;
    for (CettaExprIndex index = 0u; index < atom->expr.len; index++) {
        if (atom->expr.elems[index] &&
            atom->expr.elems[index]->kind == ATOM_EXPR) {
            return true;
        }
    }
    return false;
}

static TermUniverseSourceMemoRun term_universe_source_memo_begin(
    TermUniverse *universe, const Arena *source_arena,
    const Atom *source_root) {
    TermUniverseSourceMemoRun run = {0};
    if (!universe || !source_arena || source_arena->identity == 0u ||
        !term_universe_atom_has_expression_child(source_root)) {
        return run;
    }
    TermUniverseSourceMemo *memo = term_universe_source_memo_get();
    if (!memo)
        return run;
    if (memo->universe != universe ||
        memo->universe_instance_id != universe->instance_id ||
        memo->universe_storage_epoch != universe->storage_epoch ||
        memo->universe_collection_epoch != universe->collection_epoch ||
        memo->source_arena != source_arena ||
        memo->source_arena_identity != source_arena->identity ||
        memo->source_arena_reset_epoch != source_arena->reset_epoch) {
        memo->generation++;
        if (memo->generation == 0u) {
            memset(memo->slots, 0,
                   CETTA_TERM_UNIVERSE_SOURCE_MEMO_CAP *
                       sizeof(*memo->slots));
            memo->generation = 1u;
        }
        memo->universe = universe;
        memo->universe_instance_id = universe->instance_id;
        memo->universe_storage_epoch = universe->storage_epoch;
        memo->universe_collection_epoch = universe->collection_epoch;
        memo->source_arena = source_arena;
        memo->source_arena_identity = source_arena->identity;
        memo->source_arena_reset_epoch = source_arena->reset_epoch;
    }
    run.memo = memo;
    return run;
}

static size_t term_universe_source_memo_slot_index(const Atom *atom) {
    uint64_t key = (uint64_t)(uintptr_t)atom;
    key >>= 4u;
    key ^= key >> 33u;
    key *= UINT64_C(0xff51afd7ed558ccd);
    key ^= key >> 33u;
    return (size_t)key & (CETTA_TERM_UNIVERSE_SOURCE_MEMO_CAP - 1u);
}

static bool term_universe_source_memo_lookup(
    TermUniverseSourceMemoRun *run, Atom *atom, AtomId *out_id) {
    if (!run || !run->memo || !atom || !out_id ||
        atom->arena_id != run->memo->source_arena_identity) {
        return false;
    }
    run->lookups++;
    TermUniverseSourceMemoSlot *slot =
        &run->memo->slots[term_universe_source_memo_slot_index(atom)];
    if (slot->generation != run->memo->generation || slot->atom != atom)
        return false;
    run->hits++;
    *out_id = slot->id;
    return true;
}

static void term_universe_source_memo_finish(
    const TermUniverseSourceMemoRun *run) {
    if (!run || !run->memo)
        return;
    cetta_runtime_stats_add(
        CETTA_RUNTIME_COUNTER_TERM_UNIVERSE_SOURCE_MEMO_LOOKUP,
        run->lookups);
    cetta_runtime_stats_add(
        CETTA_RUNTIME_COUNTER_TERM_UNIVERSE_SOURCE_MEMO_HIT, run->hits);
    cetta_runtime_stats_add(
        CETTA_RUNTIME_COUNTER_TERM_UNIVERSE_SOURCE_MEMO_STORE, run->stores);
}

#if CETTA_BUILD_WITH_TERM_UNIVERSE_DIAGNOSTICS
#define TU_DIAG_INC(universe, field)                                             \
    do {                                                                         \
        if ((universe))                                                          \
            (universe)->diagnostics.field++;                                     \
    } while (0)
#define TU_DIAG_LOOKUP_PROBES(universe, count)                                   \
    do {                                                                         \
        if ((universe)) {                                                        \
            uint64_t probe_count__ = (uint64_t)(count);                          \
            (universe)->diagnostics.direct_lookup_probes += probe_count__;       \
            if (probe_count__ >                                                  \
                (universe)->diagnostics.direct_lookup_max_probe) {               \
                (universe)->diagnostics.direct_lookup_max_probe = probe_count__; \
            }                                                                    \
        }                                                                        \
    } while (0)
#else
#define TU_DIAG_INC(universe, field)                                             \
    do {                                                                         \
        (void)(universe);                                                        \
    } while (0)
#define TU_DIAG_LOOKUP_PROBES(universe, count)                                   \
    do {                                                                         \
        (void)(universe);                                                        \
        (void)(count);                                                           \
    } while (0)
#endif

static inline uint32_t term_universe_aux_make(uint32_t data, bool has_vars) {
    return (data & CETTA_TERM_HDR_DATA_MASK) |
           (has_vars ? CETTA_TERM_HDR_HAS_VARS : 0u);
}

static inline uint32_t term_universe_aux_data(const CettaTermHdr *hdr) {
    return hdr ? (hdr->aux32 & CETTA_TERM_HDR_DATA_MASK) : 0u;
}

static inline bool term_universe_hdr_has_vars(const CettaTermHdr *hdr) {
    return hdr && (hdr->aux32 & CETTA_TERM_HDR_HAS_VARS) != 0;
}

static void term_universe_set_error(TermUniverse *universe,
                                    TermUniverseError error) {
    if (universe && error != TERM_UNIVERSE_ERROR_NONE)
        universe->last_error = error;
}

static bool term_universe_expr_arity_checked(TermUniverse *universe,
                                             CettaExprLen arity,
                                             uint32_t *out_arity) {
    if (!out_arity)
        return false;
    if (!cetta_expr_len_fits_u32(arity)) {
        term_universe_set_error(universe, TERM_UNIVERSE_ERROR_STORAGE_TOO_LARGE);
        return false;
    }
    if (arity > (CettaExprLen)CETTA_TERM_HDR_DATA_MASK) {
        term_universe_set_error(universe, TERM_UNIVERSE_ERROR_STORAGE_TOO_LARGE);
        return false;
    }
    *out_arity = (uint32_t)arity;
    return true;
}

void term_universe_clear_error(TermUniverse *universe) {
    if (universe)
        universe->last_error = TERM_UNIVERSE_ERROR_NONE;
}

TermUniverseError term_universe_last_error_code(const TermUniverse *universe) {
    return universe ? universe->last_error : TERM_UNIVERSE_ERROR_NONE;
}

const char *term_universe_error_name(TermUniverseError error) {
    switch (error) {
    case TERM_UNIVERSE_ERROR_NONE:
        return "None";
    case TERM_UNIVERSE_ERROR_ATOM_ID_EXHAUSTED:
        return "TermUniverseAtomIdExhausted";
    case TERM_UNIVERSE_ERROR_STORAGE_TOO_LARGE:
        return "TermUniverseStorageTooLarge";
    case TERM_UNIVERSE_ERROR_ALLOCATION_FAILED:
        return "TermUniverseAllocationFailed";
    case TERM_UNIVERSE_ERROR_UNSUPPORTED_STORE_FORMAT:
        return "TermUniverseStoreFormatUnsupported";
    case TERM_UNIVERSE_ERROR_STORE_FORMAT_MIGRATION_FAILED:
        return "TermUniverseStoreFormatMigrationFailed";
    }
    return "TermUniverseUnknownError";
}

TermUniverseStoreFormat
term_universe_store_format(const TermUniverse *universe) {
    return universe ? universe->store_format
                    : TERM_UNIVERSE_STORE_FORMAT_COMPACT32_V1;
}

const char *term_universe_store_format_name(TermUniverseStoreFormat format) {
    switch (format) {
    case TERM_UNIVERSE_STORE_FORMAT_COMPACT32_V1:
        return "Compact32V1";
    case TERM_UNIVERSE_STORE_FORMAT_WIDE64_V1:
        return "Wide64V1";
    }
    return "TermUniverseFormatUnknown";
}

uint32_t term_universe_store_format_version(TermUniverseStoreFormat format) {
    switch (format) {
    case TERM_UNIVERSE_STORE_FORMAT_COMPACT32_V1:
    case TERM_UNIVERSE_STORE_FORMAT_WIDE64_V1:
        return 1u;
    }
    return 0;
}

uint32_t term_universe_store_format_atom_id_width_bits(TermUniverseStoreFormat format) {
    switch (format) {
    case TERM_UNIVERSE_STORE_FORMAT_COMPACT32_V1:
        return 32u;
    case TERM_UNIVERSE_STORE_FORMAT_WIDE64_V1:
        return 64u;
    }
    return 0;
}

/* ── Registries: a universe's holders, by function and context ────────── */

/* A registry scans its slots while it holds fewer holders than this.  From
 * there an index maps each holder to its slot, so adding one (with its check
 * for a duplicate) and removing one take constant expected time however
 * many holders there are; the slots, and the order a removal leaves them
 * in, are the same either way.  An index that cannot grow is dropped, and
 * the registry scans again. */
enum { TERM_UNIVERSE_REGISTRY_INDEXED = 16u };

static size_t term_universe_registry_home(uintptr_t fn, const void *ctx,
                                          size_t mask) {
    uint64_t h = (uint64_t)(uintptr_t)ctx * UINT64_C(0x9e3779b97f4a7c15) ^
                 (uint64_t)fn;
    h ^= h >> 29;
    h *= UINT64_C(0xbf58476d1ce4e5b9);
    h ^= h >> 32;
    return (size_t)h & mask;
}

static TermUniverseRegistryCell *term_universe_registry_find(
    const TermUniverseRegistryIndex *index, uintptr_t fn, const void *ctx) {
    if (!index->cells)
        return NULL;
    for (size_t at = term_universe_registry_home(fn, ctx, index->mask);;
         at = (at + 1u) & index->mask) {
        TermUniverseRegistryCell *cell = &index->cells[at];
        if (cell->fn == 0u)
            return NULL;
        if (cell->fn == fn && cell->ctx == ctx)
            return cell;
    }
}

static void term_universe_registry_place(TermUniverseRegistryIndex *index,
                                         uintptr_t fn, void *ctx,
                                         size_t slot) {
    size_t at = term_universe_registry_home(fn, ctx, index->mask);
    while (index->cells[at].fn != 0u)
        at = (at + 1u) & index->mask;
    index->cells[at] =
        (TermUniverseRegistryCell){.fn = fn, .ctx = ctx, .slot = slot};
}

/* Room for `count` holders at half load.  False, with the index dropped,
 * when the table cannot grow. */
static bool term_universe_registry_reserve(TermUniverseRegistryIndex *index,
                                           size_t count) {
    size_t cap = index->cells ? index->mask + 1u : 0u;
    if (count * 2u <= cap)
        return true;
    size_t next = cap ? cap : 64u;
    while (next < count * 2u)
        next *= 2u;
    TermUniverseRegistryCell *cells = calloc(next, sizeof(*cells));
    if (!cells) {
        free(index->cells);
        *index = (TermUniverseRegistryIndex){0};
        return false;
    }
    TermUniverseRegistryCell *old = index->cells;
    index->cells = cells;
    index->mask = next - 1u;
    for (size_t i = 0u; i < cap; i++) {
        if (old[i].fn != 0u)
            term_universe_registry_place(index, old[i].fn, old[i].ctx,
                                         old[i].slot);
    }
    free(old);
    return true;
}

/* Backward-shift deletion: each later cell of the run moves into the hole
 * when its home lies cyclically at or before the hole, so no run breaks. */
static void term_universe_registry_delete(TermUniverseRegistryIndex *index,
                                          TermUniverseRegistryCell *cell) {
    size_t hole = (size_t)(cell - index->cells);
    for (size_t at = (hole + 1u) & index->mask; index->cells[at].fn != 0u;
         at = (at + 1u) & index->mask) {
        size_t home = term_universe_registry_home(
            index->cells[at].fn, index->cells[at].ctx, index->mask);
        bool movable = hole <= at ? (home <= hole || home > at)
                                  : (home <= hole && home > at);
        if (movable) {
            index->cells[hole] = index->cells[at];
            hole = at;
        }
    }
    index->cells[hole] = (TermUniverseRegistryCell){0};
}

static void term_universe_registry_free(TermUniverseRegistryIndex *index) {
    free(index->cells);
    *index = (TermUniverseRegistryIndex){0};
}

bool term_universe_add_store_format_observer(
    TermUniverse *universe,
    TermUniverseStoreFormatObserver fn,
    void *ctx) {
    TU_SECTION(universe);
    if (!universe || !fn)
        return false;
    uintptr_t key = (uintptr_t)fn;
    if (universe->observer_index.cells) {
        if (term_universe_registry_find(&universe->observer_index, key, ctx))
            return true;
    } else {
        for (size_t i = 0; i < universe->observer_len; i++) {
            if (universe->observers[i].fn == fn &&
                universe->observers[i].ctx == ctx)
                return true;
        }
    }
    if (universe->observer_len == universe->observer_cap) {
        size_t next_cap =
            universe->observer_cap ? universe->observer_cap * 2u : 8u;
        if (next_cap <= universe->observer_cap ||
            next_cap > SIZE_MAX / sizeof(*universe->observers)) {
            term_universe_set_error(universe, TERM_UNIVERSE_ERROR_ALLOCATION_FAILED);
            errno = EOVERFLOW; return false;
        }
        TermUniverseStoreFormatObserverEntry *next =
            realloc(universe->observers, sizeof(*next) * next_cap);
        if (!next) {
            term_universe_set_error(universe,
                                    TERM_UNIVERSE_ERROR_ALLOCATION_FAILED);
            return false;
        }
        universe->observers = next;
        universe->observer_cap = next_cap;
    }
    size_t slot = universe->observer_len++;
    universe->observers[slot] =
        (TermUniverseStoreFormatObserverEntry){.fn = fn, .ctx = ctx};
    if (universe->observer_index.cells) {
        if (term_universe_registry_reserve(&universe->observer_index,
                                           universe->observer_len))
            term_universe_registry_place(&universe->observer_index, key, ctx,
                                         slot);
    } else if (universe->observer_len >= TERM_UNIVERSE_REGISTRY_INDEXED &&
               term_universe_registry_reserve(&universe->observer_index,
                                              universe->observer_len)) {
        for (size_t i = 0u; i < universe->observer_len; i++)
            term_universe_registry_place(
                &universe->observer_index, (uintptr_t)universe->observers[i].fn,
                universe->observers[i].ctx, i);
    }
    return true;
}

void term_universe_remove_store_format_observer(
    TermUniverse *universe,
    TermUniverseStoreFormatObserver fn,
    void *ctx) {
    TU_SECTION(universe);
    if (!universe || !fn)
        return;
    size_t i = universe->observer_len;
    if (universe->observer_index.cells) {
        TermUniverseRegistryCell *cell = term_universe_registry_find(
            &universe->observer_index, (uintptr_t)fn, ctx);
        if (!cell)
            return;
        i = cell->slot;
        term_universe_registry_delete(&universe->observer_index, cell);
    } else {
        for (i = 0; i < universe->observer_len; i++) {
            if (universe->observers[i].fn == fn &&
                universe->observers[i].ctx == ctx)
                break;
        }
        if (i == universe->observer_len)
            return;
    }
    universe->observer_len--;
    if (i != universe->observer_len) {
        universe->observers[i] = universe->observers[universe->observer_len];
        TermUniverseRegistryCell *moved = term_universe_registry_find(
            &universe->observer_index, (uintptr_t)universe->observers[i].fn,
            universe->observers[i].ctx);
        if (moved)
            moved->slot = i;
    }
}

static size_t
term_universe_store_format_atom_id_width_bytes(TermUniverseStoreFormat format) {
    return cetta_atom_id_storage_width_bytes_from_bits(
        term_universe_store_format_atom_id_width_bits(format));
}

static bool term_universe_store_format_supported(TermUniverseStoreFormat format) {
    switch (format) {
    case TERM_UNIVERSE_STORE_FORMAT_COMPACT32_V1:
    case TERM_UNIVERSE_STORE_FORMAT_WIDE64_V1:
        return true;
    }
    return false;
}

static bool term_universe_notify_store_format_observers(
    TermUniverse *universe,
    TermUniverseStoreFormat old_format,
    TermUniverseStoreFormat new_format) {
    if (!universe)
        return false;
    for (size_t i = 0; i < universe->observer_len; i++) {
        TermUniverseStoreFormatObserverEntry observer = universe->observers[i];
        if (!observer.fn)
            continue;
        if (!observer.fn(universe, old_format, new_format, observer.ctx)) {
            term_universe_set_error(
                universe, TERM_UNIVERSE_ERROR_STORE_FORMAT_MIGRATION_FAILED);
            return false;
        }
    }
    return true;
}

static uint64_t
term_universe_logical_atom_id_base(const TermUniverse *universe) {
#if CETTA_BUILD_WITH_TERM_UNIVERSE_DIAGNOSTICS
    if (universe &&
        term_universe_store_format(universe) ==
            TERM_UNIVERSE_STORE_FORMAT_WIDE64_V1 &&
        universe->diag_logical_atom_id_base_override != 0) {
        return universe->diag_logical_atom_id_base_override;
    }
#else
    (void)universe;
#endif
    return 0;
}

static AtomId term_universe_physical_index_to_atom_id(
    const TermUniverse *universe, size_t index) {
    uint64_t base = term_universe_logical_atom_id_base(universe);
    if ((uint64_t)index > UINT64_MAX - base - 1u)
        return CETTA_ATOM_ID_NONE;
    return (AtomId)(base + (uint64_t)index);
}

#if CETTA_BUILD_WITH_TERM_UNIVERSE_COLLECTION_CHECKS
/* Reads made while probing for an entry, or while collecting, are not reads
 * of a held id: a probe compares candidates it may then pass over. */
static _Thread_local uint32_t g_term_universe_collection_probe_depth = 0u;
#define TU_COLLECTION_PROBE_ENTER() (g_term_universe_collection_probe_depth++)
#define TU_COLLECTION_PROBE_LEAVE() (g_term_universe_collection_probe_depth--)

static bool term_universe_collection_dead_at(const TermUniverse *universe,
                                             size_t index) {
    return universe->collection_dead &&
           (index >> 6) < universe->collection_dead_words &&
           ((universe->collection_dead[index >> 6] >> (index & 63u)) & 1u) !=
               0u;
}

static void term_universe_collection_trap(const TermUniverse *universe,
                                          size_t index, const char *what) {
    fprintf(stderr,
            "CeTTa: %s entry %zu, which collection %" PRIu64
            " found unreachable and no lookup has found since\n",
            what, index, universe->collection_epoch);
    void *frames[64];
    int depth = backtrace(frames, 64);
    backtrace_symbols_fd(frames, depth, 2);
    abort();
}
#else
#define TU_COLLECTION_PROBE_ENTER() ((void)0)
#define TU_COLLECTION_PROBE_LEAVE() ((void)0)
#endif

#if CETTA_BUILD_WITH_TERM_UNIVERSE_COLLECTION_CHECKS
static void term_universe_collection_revive(const TermUniverse *universe,
                                            AtomId id);
#define TU_COLLECTION_FOUND(universe, id) \
    term_universe_collection_revive((universe), (id))
#else
#define TU_COLLECTION_FOUND(universe, id) ((void)0)
#endif

static inline bool term_universe_atom_id_to_physical_index_read(
    const TermUniverse *universe, AtomId id, size_t *out_index, bool held) {
    if (!universe || !out_index || id == CETTA_ATOM_ID_NONE)
        return false;
    uint64_t base = term_universe_logical_atom_id_base(universe);
    if (id < base)
        return false;
    uint64_t physical = id - base;
    size_t len = held ? universe->len : TU_LOAD(universe->len);
    if (physical >= len || physical > SIZE_MAX)
        return false;
#if CETTA_BUILD_WITH_TERM_UNIVERSE_COLLECTION_CHECKS
    if (g_term_universe_collection_probe_depth == 0u &&
        term_universe_collection_dead_at(universe, (size_t)physical))
        term_universe_collection_trap(universe, (size_t)physical, "read of");
#endif
    *out_index = (size_t)physical;
    return true;
}

static bool term_universe_atom_id_to_physical_index(
    const TermUniverse *universe, AtomId id, size_t *out_index) {
    return term_universe_atom_id_to_physical_index_read(
        universe, id, out_index, false);
}

static bool term_universe_atom_id_to_physical_index_held(
    const TermUniverse *universe, AtomId id, size_t *out_index) {
    return term_universe_atom_id_to_physical_index_read(
        universe, id, out_index, true);
}

uint64_t term_universe_atom_id_capacity(const TermUniverse *universe) {
#if CETTA_BUILD_WITH_TERM_UNIVERSE_DIAGNOSTICS
    if (universe &&
        term_universe_store_format(universe) ==
            TERM_UNIVERSE_STORE_FORMAT_COMPACT32_V1 &&
        universe->diag_atom_id_capacity_override != 0) {
        return universe->diag_atom_id_capacity_override;
    }
#endif
    switch (term_universe_store_format(universe)) {
    case TERM_UNIVERSE_STORE_FORMAT_COMPACT32_V1:
        return (uint64_t)UINT32_MAX;
    case TERM_UNIVERSE_STORE_FORMAT_WIDE64_V1:
        return UINT64_MAX;
    }
    return 0;
}

static uint64_t
term_universe_compact32_auto_migration_threshold(const TermUniverse *universe) {
    uint64_t capacity = term_universe_atom_id_capacity(universe);
    if (capacity == 0)
        return 0;
    uint64_t headroom = capacity / 64u;
    if (headroom == 0)
        headroom = 1u;
    if (headroom >= capacity)
        return capacity;
    return capacity - headroom;
}

static bool term_universe_atom_id_capacity_available_slow(
    TermUniverse *universe);

/* Room for one more atom: below the compact store's migration threshold,
 * or below the wide store's capacity, one comparison; otherwise the store
 * migrates or is exhausted. */
static inline bool term_universe_atom_id_capacity_available(
    TermUniverse *universe) {
#if !CETTA_BUILD_WITH_TERM_UNIVERSE_DIAGNOSTICS
    if (universe) {
        TermUniverseStoreFormat format = term_universe_store_format(universe);
        if (format == TERM_UNIVERSE_STORE_FORMAT_COMPACT32_V1
                ? (uint64_t)universe->len <
                      term_universe_compact32_auto_migration_threshold(universe)
                : format == TERM_UNIVERSE_STORE_FORMAT_WIDE64_V1 &&
                      (uint64_t)universe->len < UINT64_MAX)
            return true;
    }
#endif
    return term_universe_atom_id_capacity_available_slow(universe);
}

static bool term_universe_atom_id_capacity_available_slow(
    TermUniverse *universe) {
    if (!universe)
        return false;
    if (term_universe_store_format(universe) ==
        TERM_UNIVERSE_STORE_FORMAT_COMPACT32_V1) {
        uint64_t threshold =
            term_universe_compact32_auto_migration_threshold(universe);
        if ((uint64_t)universe->len < threshold)
            return true;
        if (term_universe_migrate_store_format_locked(
                universe, TERM_UNIVERSE_STORE_FORMAT_WIDE64_V1) &&
            (uint64_t)universe->len < term_universe_atom_id_capacity(universe)) {
            return true;
        }
        if (term_universe_last_error_code(universe) ==
            TERM_UNIVERSE_ERROR_NONE) {
            term_universe_set_error(
                universe, TERM_UNIVERSE_ERROR_STORE_FORMAT_MIGRATION_FAILED);
        }
        return false;
    }
    if ((uint64_t)universe->len < term_universe_atom_id_capacity(universe))
        return true;
    term_universe_set_error(universe,
                            TERM_UNIVERSE_ERROR_ATOM_ID_EXHAUSTED);
    return false;
}

static bool term_universe_double_request(TermUniverse *universe,
                                         size_t current,
                                         size_t initial,
                                         size_t *out) {
    if (!out)
        return false;
    if (current == 0) {
        *out = initial;
        return true;
    }
    if (current > SIZE_MAX / 2u) {
        term_universe_set_error(universe,
                                TERM_UNIVERSE_ERROR_STORAGE_TOO_LARGE);
        return false;
    }
    *out = current * 2u;
    return true;
}

static bool term_universe_next_capacity(TermUniverse *universe,
                                        size_t current,
                                        size_t needed,
                                        size_t initial,
                                        size_t elem_size,
                                        size_t *out) {
    if (!out || needed == 0) {
        term_universe_set_error(universe,
                                TERM_UNIVERSE_ERROR_STORAGE_TOO_LARGE);
        return false;
    }
    size_t next = current ? current : initial;
    while (next < needed) {
        if (next > SIZE_MAX / 2u) {
            term_universe_set_error(universe,
                                    TERM_UNIVERSE_ERROR_STORAGE_TOO_LARGE);
            return false;
        }
        next *= 2u;
    }
    if (elem_size != 0 && (size_t)next > SIZE_MAX / elem_size) {
        term_universe_set_error(universe,
                                TERM_UNIVERSE_ERROR_STORAGE_TOO_LARGE);
        return false;
    }
    *out = next;
    return true;
}

static inline size_t term_universe_align_up(size_t n) {
    return (n + (CETTA_TERM_ENTRY_ALIGN - 1u)) &
           ~(size_t)(CETTA_TERM_ENTRY_ALIGN - 1u);
}

static bool term_universe_atom_is_epoch_var(const Atom *atom, void *context) {
    (void)context;
    return atom->kind == ATOM_VAR &&
        !cetta_frame_identity_is_none(var_epoch_suffix(atom->var_id));
}

static bool term_universe_atom_contains_epoch_var(Atom *atom) {
    /* An atom without variables has no epoch variable. */
    return atom && atom_has_vars(atom) &&
        atom_shared_any(atom, term_universe_atom_is_epoch_var, atom_is_closed,
                        NULL);
}

bool term_universe_atom_is_stable(Atom *atom) {
    Atom **stack = NULL;
    uint32_t len = 0;
    uint32_t cap = 0;
    bool stable = false;

    /* The scalar spelling of a managed native identifier is not its lifetime.
     * Preserve its owner in the existing pointer-backed fallback, never in the
     * pointer-free integer encoding. The fact composes through expressions. */
    if (atom && (atom->structural_facts &
                 (ATOM_STRUCTURAL_HAS_NATIVE_HANDLE_ID |
                  ATOM_STRUCTURAL_HAS_SPELLED_SYMBOL)) != 0u)
        return false;

    /* The compositional leaf summary answers this for immutable atoms built
     * through the ordinary constructors.  The traversal remains authoritative
     * when that positive proof was not established. */
    if (atom && (atom->flags & ATOM_FLAG_TERM_STABLE) != 0u)
        return true;

#define PUSH_STABLE_ATOM(candidate) do { \
    if (len == cap) { \
        uint32_t next_cap = cap ? cap * 2u : 64u; \
        Atom **next_stack = cetta_realloc(stack, sizeof(Atom *) * next_cap); \
        if (!next_stack) goto done; \
        stack = next_stack; \
        cap = next_cap; \
    } \
    stack[len++] = (candidate); \
} while (0)

    if (!atom)
        goto done;
    PUSH_STABLE_ATOM(atom);
    while (len > 0) {
        Atom *cur = stack[--len];
        if (!cur)
            goto done;
        switch (cur->kind) {
        case ATOM_SYMBOL:
            if (atom_symbol_is_spelled(cur))
                goto done;
            break;
        case ATOM_VAR:
            break;
        case ATOM_GROUNDED:
            if ((cur->structural_facts &
                 ATOM_STRUCTURAL_HAS_NATIVE_HANDLE_ID) != 0u ||
                !atom_grounded_is_term_stable(cur))
                goto done;
            break;
        case ATOM_EXPR:
            for (CettaExprIndex i = 0; i < cur->expr.len; i++)
                PUSH_STABLE_ATOM(cur->expr.elems[i]);
            break;
        }
    }
    stable = true;

done:
    free(stack);
#undef PUSH_STABLE_ATOM
    return stable;
}

/* Tracing, a collection's work is about the live entries it marks, so the
 * next one waits for a constant share of them: as many entries made again,
 * or an eighth of them released by spaces (removed occurrences, the garbage's
 * estimate).  Either way the work is paid for by the growth or the garbage
 * that asked for it.  A reclaiming universe's first collection counts
 * every reference, work about every entry, and waits for the floor's
 * entries made: below them a universe holds too little to repay that
 * count, whatever its occurrences released.  A build with collection checks
 * collects often, so its traps see every holder the tests reach. */
#define TERM_UNIVERSE_COLLECTION_FLOOR ((uint64_t)1u << 16)
/* Entries do not bound the bytes a universe holds, so in every mode a
 * collection is also due once the record bytes made since the last reach
 * those held then, and at least this floor. */
#define TERM_UNIVERSE_COLLECTION_BYTE_FLOOR ((uint64_t)4u << 20)

/* A floor the environment sets, decimal; FALLBACK when it is unset or not
 * a number.  The floors pace collection, which no answer depends on. */
static uint64_t term_universe_floor_setting(const char *name,
                                            uint64_t fallback) {
    const char *text = getenv(name);
    if (!text || !*text)
        return fallback;
    uint64_t value = 0u;
    for (const char *at = text; *at; at++) {
        if (*at < '0' || *at > '9' ||
            value > (UINT64_MAX - (uint64_t)(*at - '0')) / 10u)
            return fallback;
        value = value * 10u + (uint64_t)(*at - '0');
    }
    return value;
}

/* Counting, a collection costs its candidates and the ids it lists, so it
 * waits for candidates twice the ids listed last time, and for a sixty-fourth
 * of the live entries: the garbage it leaves between collections stays a
 * small share of what lives. */
#define TERM_UNIVERSE_COUNTING_FLOOR ((uint64_t)1u << 12)
/* Freed record bytes below this are left to the size lists. */
#define TERM_UNIVERSE_COMPACT_FLOOR ((uint64_t)1u << 16)

/* The collection floors the environment gives, and with collection
 * checks the pace of full checks, read once by the first universe: every
 * clear and collection consults them. */
static struct {
    uint64_t floor;
    uint64_t byte_floor;
#if CETTA_BUILD_WITH_TERM_UNIVERSE_COLLECTION_CHECKS
    uint64_t check_pace;
#endif
} term_universe_collection_settings;
static pthread_once_t term_universe_collection_settings_once = PTHREAD_ONCE_INIT;

static void term_universe_collection_settings_read(void) {
    term_universe_collection_settings.floor = term_universe_floor_setting(
        "CETTA_TERM_UNIVERSE_COLLECTION_FLOOR", TERM_UNIVERSE_COLLECTION_FLOOR);
    term_universe_collection_settings.byte_floor = term_universe_floor_setting(
        "CETTA_TERM_UNIVERSE_COLLECTION_BYTE_FLOOR",
        TERM_UNIVERSE_COLLECTION_BYTE_FLOOR);
#if CETTA_BUILD_WITH_TERM_UNIVERSE_COLLECTION_CHECKS
    term_universe_collection_settings.check_pace = term_universe_floor_setting(
        "CETTA_TERM_UNIVERSE_COLLECTION_CHECK_PACE", 16u);
#endif
}

static void term_universe_set_collection_due(TermUniverse *universe,
                                             uint64_t live) {
    pthread_once(&term_universe_collection_settings_once,
                 term_universe_collection_settings_read);
    uint64_t floor = term_universe_collection_settings.floor;
    uint64_t byte_floor = term_universe_collection_settings.byte_floor;
    uint64_t held = term_universe_held_record_bytes(universe) +
                    universe->fallback_bytes;
    universe->collection_bytes_after = held;
    universe->collection_due_bytes = held > byte_floor ? held : byte_floor;
    if (universe->collection_eager) {
        /* Every eligible safe point is due, including callers that consult
         * the cheap due predicate before offering the collection. */
        universe->collection_due = 0u;
        universe->collection_due_released = 0u;
        universe->collection_due_bytes = 0u;
    } else if (universe->counting) {
        uint64_t due = TERM_UNIVERSE_COUNTING_FLOOR;
        if (universe->collection_roots_after * 2u > due)
            due = universe->collection_roots_after * 2u;
        if (live / 64u > due)
            due = live / 64u;
        if (universe->collection_backoff > due)
            due = universe->collection_backoff;
        universe->collection_due = due;
        universe->collection_due_released = UINT64_MAX;
    } else {
        universe->collection_due = live > floor ? live : floor;
        universe->collection_due_released =
            universe->collection_mode == TERM_UNIVERSE_COLLECTION_RECLAIM
                ? UINT64_MAX
                : live / 8u > floor / 16u ? live / 8u : floor / 16u;
    }
    universe->collection_released = 0u;
}

/* The mode CETTA_TERM_UNIVERSE_COLLECTION names when a universe is made:
 * off, shadow or reclaim, and shadow-every or reclaim-every to collect
 * eagerly.  Without it the universe reclaims; a build with collection checks
 * reclaims at every safe point, so its checks run wherever the build runs. */
static TermUniverseCollectionMode term_universe_default_collection_mode(
    bool *eager) {
    const char *mode = getenv("CETTA_TERM_UNIVERSE_COLLECTION");
    *eager = CETTA_BUILD_WITH_TERM_UNIVERSE_COLLECTION_CHECKS != 0;
    if (mode && (strcmp(mode, "reclaim-every") == 0 ||
                 strcmp(mode, "shadow-every") == 0))
        *eager = true;
    if (mode && strncmp(mode, "shadow", 6u) == 0)
        return TERM_UNIVERSE_COLLECTION_SHADOW;
    if (mode && strcmp(mode, "off") == 0)
        return TERM_UNIVERSE_COLLECTION_OFF;
    return TERM_UNIVERSE_COLLECTION_RECLAIM;
}

static void term_universe_clear_storage(TermUniverse *universe) {
    if (!universe)
        return;
    /* Fast path for already-empty universes (e.g. thread-local fallbacks
     * reset around every top-level directive). */
    if (!universe->entries && !universe->blob_pool &&
        !universe->decoded_pages && !universe->intern_slots &&
        !universe->integer_slots && !universe->ptr_slots &&
        !universe->fallbacks && !universe->retired &&
        !universe->variable_support_blocks && !universe->collection_dead &&
        !universe->retired_supports && !universe->counts &&
        !universe->free_slots && !universe->quarantine &&
        universe->frame_identities.len == 0u &&
        !universe->frame_identities.identities) {
        TermUniverseStoreFormat format = term_universe_store_format_supported(
                                             universe->store_format)
                                             ? universe->store_format
                                             : TERM_UNIVERSE_STORE_FORMAT_COMPACT32_V1;
        universe->collection_epoch++;
        universe->last_error = TERM_UNIVERSE_ERROR_NONE;
        universe->store_format = format;
        if (universe->storage_epoch == UINT64_MAX) {
            fputs("CeTTa: exhausted TermUniverse storage generations\n", stderr);
            abort();
        }
        universe->storage_epoch++;
        return;
    }
    if (universe->fallbacks)
        term_universe_fallback_clear(universe);
    cetta_frame_identity_scope_clear(&universe->frame_identities);
    universe->has_frame_variables = false;
    TermUniverseStoreFormat format = term_universe_store_format_supported(
                                         universe->store_format)
                                         ? universe->store_format
                                         : TERM_UNIVERSE_STORE_FORMAT_COMPACT32_V1;
    if (universe->variable_support_blocks) {
        for (size_t i = 0u; i < universe->variable_support_block_cap; i++) {
            CettaTermVariableSupportBlock *block = atomic_load_explicit(
                &universe->variable_support_blocks[i], memory_order_relaxed);
            if (!block)
                continue;
            for (size_t slot = 0u;
                 slot < CETTA_TERM_VARIABLE_SUPPORT_BLOCK_SIZE; slot++) {
                free(atomic_load_explicit(
                    &block->slots[slot], memory_order_relaxed));
            }
            free(block);
        }
        free(universe->variable_support_blocks);
        universe->variable_support_blocks = NULL;
        universe->variable_support_block_cap = 0u;
    }
    if (universe->blob_pool) {
        free(universe->blob_pool);
        universe->blob_pool = NULL;
    }
    universe->blob_len = 0u;
    universe->blob_cap = 0u;
    if (universe->entries) {
        free(universe->entries);
        universe->entries = NULL;
    }
    universe->len = 0u;
    universe->cap = 0u;
    universe->snapshot_entries = false;
    if (universe->decoded_pages)
        term_universe_free_decoded(universe);
    if (universe->decode_epochs)
        term_universe_decode_forget_slots(universe);
    if (universe->intern_slots) {
        free(universe->intern_slots);
        universe->intern_slots = NULL;
        universe->intern_mask = 0;
        universe->intern_used = 0;
        universe->intern_key = cetta_placement_key_next();
    }
    if (universe->integer_slots) {
        term_universe_integer_free(universe);
        universe->integer_slots = NULL;
        universe->integer_mask = 0;
        universe->integer_used = 0;
        universe->integer_key = cetta_placement_key_next();
    }
    if (universe->ptr_slots) {
        free(universe->ptr_slots);
        universe->ptr_slots = NULL;
        universe->ptr_mask = 0;
        universe->ptr_used = 0;
    }
    if (universe->retired) {
        for (size_t i = 0u; i < universe->retired_len; i++)
            free(universe->retired[i]);
        free(universe->retired);
        universe->retired = NULL;
        universe->retired_len = 0u;
        universe->retired_cap = 0u;
    }
    if (universe->collection_dead) {
        free(universe->collection_dead);
        universe->collection_dead = NULL;
        universe->collection_dead_words = 0u;
    }
#if CETTA_BUILD_WITH_TERM_UNIVERSE_COLLECTION_CHECKS
    universe->collection_unchecked = 0u;
#endif
    if (universe->retired_supports) {
        for (size_t i = 0u; i < universe->retired_support_len; i++)
            free(universe->retired_supports[i]);
        free(universe->retired_supports);
        universe->retired_supports = NULL;
        universe->retired_support_len = 0u;
        universe->retired_support_cap = 0u;
    }
    universe->collection_len_after = 0u;
    universe->collection_live_after = 0u;
    if (universe->counts || universe->zero || universe->zero_bits ||
        universe->root_bits || universe->generations)
        term_universe_counting_reset(universe);
    if (universe->record_free_bytes || universe->record_hole_bytes)
        term_universe_record_free_reset(universe);
    if (universe->free_slots || universe->quarantine || universe->quarantine_at)
        term_universe_free_slots_reset(universe);
    universe->live_entries = 0u;
    universe->collection_roots_after = 0u;
    term_universe_set_collection_due(universe, 0u);
    universe->collection_epoch++;
    universe->last_error = TERM_UNIVERSE_ERROR_NONE;
    universe->store_format = format;
    if (universe->storage_epoch == UINT64_MAX) {
        fputs("CeTTa: exhausted TermUniverse storage generations\n", stderr);
        abort();
    }
    universe->storage_epoch++;
}

bool term_universe_init_with_store_format(TermUniverse *universe,
                                          TermUniverseStoreFormat format) {
    if (!universe)
        return false;
    /* Every field starts zero, NULL or false, so a universe made on the
     * stack has no field left unset; the rest are set below. */
    memset(universe, 0, sizeof(*universe));
    universe->instance_id = term_universe_fresh_instance_id();
    universe->storage_epoch = 1u;
    if (!term_universe_store_format_supported(format)) {
        universe->last_error = TERM_UNIVERSE_ERROR_UNSUPPORTED_STORE_FORMAT;
        universe->store_format = TERM_UNIVERSE_STORE_FORMAT_COMPACT32_V1;
        return false;
    }
    universe->integer_key = cetta_placement_key_next();
    universe->intern_key = cetta_placement_key_next();
    atomic_init(&universe->concurrent.word, 0u);
    universe->collection_mode =
        term_universe_default_collection_mode(&universe->collection_eager);
    universe->collection_epoch = 1u;
    term_universe_record_free_reset(universe);
    universe->last_error = TERM_UNIVERSE_ERROR_NONE;
    universe->store_format = format;
    term_universe_diag_reset(universe);
    term_universe_set_collection_due(universe, 0u);
    return true;
}

void term_universe_init(TermUniverse *universe) {
    (void)term_universe_init_with_store_format(
        universe, TERM_UNIVERSE_STORE_FORMAT_COMPACT32_V1);
}

void term_universe_free(TermUniverse *universe) {
    if (!universe)
        return;
    term_universe_clear_storage(universe);
    term_universe_disable_decode_epochs(universe);
    universe->counting = false;
    free(universe->observers);
    universe->observers = NULL;
    universe->observer_len = 0;
    universe->observer_cap = 0;
    term_universe_registry_free(&universe->observer_index);
    free(universe->root_providers);
    universe->root_providers = NULL;
    universe->root_provider_len = 0u;
    universe->root_provider_cap = 0u;
    term_universe_registry_free(&universe->root_provider_index);
    universe->persistent_arena = NULL;
}

void term_universe_storage_census(const TermUniverse *u, CettaStorageCensus *c) {
    if (!u || !cetta_storage_object(c, u, 0u, CETTA_STORAGE_VISITED)) return;
    cetta_storage_array(c, u->blob_pool, u->blob_cap, 1u, 0u);
    cetta_storage_array(c, u->entries, u->cap, sizeof(*u->entries), 0u);
    cetta_storage_array(c, u->observers, u->observer_cap, sizeof(*u->observers), 0u);
    cetta_storage_array(c, u->decoded_pages, u->decoded_page_cap,
        sizeof(*u->decoded_pages), 0u);
    for (size_t i = 0u; u->decoded_pages && i < u->decoded_page_cap; i++)
        cetta_storage_array(c, u->decoded_pages[i], TERM_DECODED_PAGE_ENTRIES,
            sizeof(*u->decoded_pages[i]), 0u);
    cetta_storage_array(c, u->root_providers, u->root_provider_cap,
        sizeof(*u->root_providers), 0u);
    size_t width = term_universe_slot_storage_width_bytes(u);
    if (u->intern_slots && u->intern_mask == SIZE_MAX) cetta_storage_refuse(c, "InternCapacity");
    else cetta_storage_array(c, u->intern_slots, u->intern_mask + 1u, term_universe_intern_pair_width(width), 0u);
    if (u->ptr_slots && u->ptr_mask == SIZE_MAX) cetta_storage_refuse(c, "PointerIndexCapacity");
    else cetta_storage_array(c, u->ptr_slots, u->ptr_mask + 1u, width, 0u);
    if (u->frame_identities.identities != u->frame_identities.inline_identities)
        cetta_storage_array(c, u->frame_identities.identities, u->frame_identities.cap,
            sizeof(*u->frame_identities.identities), 0u);
    if (u->integer_slots) {
        if (u->integer_mask == SIZE_MAX) { cetta_storage_refuse(c, "IntegerIndexCapacity"); return; }
        cetta_storage_array(c, u->integer_slots, u->integer_mask + 1u, sizeof(*u->integer_slots), 0u);
        for (size_t i = 0u; i <= u->integer_mask; i++) {
            const CettaIntegerInternPage *page = u->integer_slots[i].page;
            if (!page || !cetta_storage_object(c, page, sizeof(*page), CETTA_STORAGE_BLOCK)) continue;
            if (page->dense) cetta_storage_array(c, page->data.positions,
                TERM_UNIVERSE_INTEGER_PAGE_SIZE, sizeof(*page->data.positions), 0u);
            else cetta_storage_array(c, page->data.sparse, page->cap, sizeof(*page->data.sparse), 0u);
        }
    }
    cetta_storage_array(c, u->variable_support_blocks, u->variable_support_block_cap,
        sizeof(*u->variable_support_blocks), 0u);
    for (size_t i = 0u; u->variable_support_blocks && i < u->variable_support_block_cap; i++) {
        const CettaTermVariableSupportBlock *block = atomic_load_explicit(
            &u->variable_support_blocks[i], memory_order_acquire);
        if (!block || !cetta_storage_object(c, block, sizeof(*block), CETTA_STORAGE_BLOCK)) continue;
        for (size_t j = 0u; j < CETTA_TERM_VARIABLE_SUPPORT_BLOCK_SIZE; j++) {
            const CettaTermVariableSupport *support = atomic_load_explicit(&block->slots[j], memory_order_acquire);
            if (!support) continue;
            size_t n = support->representation == CETTA_TERM_VARIABLE_SUPPORT_DENSE64 ? 0u : support->count;
            cetta_storage_array(c, support, n, sizeof(*support->sparse_base_ids), sizeof(*support));
        }
    }
    if (u->fallbacks &&
        cetta_storage_object(c, u->fallbacks, sizeof(*u->fallbacks),
                             CETTA_STORAGE_BLOCK)) {
        cetta_storage_array(c, u->fallbacks->slots, u->fallbacks->cap,
                            sizeof(*u->fallbacks->slots), 0u);
        for (uint32_t i = 0u; i < u->fallbacks->len; i++)
            if (u->fallbacks->slots[i].image)
                term_universe_fallback_storage(u->fallbacks->slots[i].image, c);
    }
}

void term_universe_set_persistent_arena(TermUniverse *universe,
                                        Arena *persistent_arena) {
    TU_SECTION(universe);
    if (!universe)
        return;
    /* Some evaluator fallbacks are zero-initialized thread locals rather than
       explicitly initialized objects.  Give those lifetimes the same identity
       discipline before a pointer-derived accelerator can observe them. */
    if (universe->instance_id == 0u) {
        universe->instance_id = term_universe_fresh_instance_id();
        if (universe->storage_epoch == 0u)
            universe->storage_epoch = 1u;
    }
    if (universe->persistent_arena == persistent_arena)
        return;
    term_universe_clear_storage(universe);
    universe->persistent_arena = persistent_arena;
    term_universe_diag_reset(universe);
}

static bool term_universe_migrate_store_format_probing(
    TermUniverse *universe, TermUniverseStoreFormat format);

static bool term_universe_migrate_store_format_locked(
    TermUniverse *universe, TermUniverseStoreFormat format) {
    TU_COLLECTION_PROBE_ENTER();
    bool migrated = term_universe_migrate_store_format_probing(universe, format);
    TU_COLLECTION_PROBE_LEAVE();
    return migrated;
}

bool term_universe_migrate_store_format(TermUniverse *universe,
                                        TermUniverseStoreFormat format) {
    TU_SECTION(universe);
    return term_universe_migrate_store_format_locked(universe, format);
}

static bool term_universe_migrate_store_format_probing(
    TermUniverse *universe, TermUniverseStoreFormat format) {
    TermUniverseStoreFormat old_format;
    if (!universe)
        return false;
    if (!term_universe_store_format_supported(format)) {
        term_universe_set_error(universe,
                                TERM_UNIVERSE_ERROR_UNSUPPORTED_STORE_FORMAT);
        return false;
    }
    old_format = universe->store_format;
    if (universe->store_format == format)
        return true;
    if (format == TERM_UNIVERSE_STORE_FORMAT_COMPACT32_V1 &&
        universe->len > (size_t)UINT32_MAX) {
        term_universe_set_error(universe,
                                TERM_UNIVERSE_ERROR_ATOM_ID_EXHAUSTED);
        return false;
    }

    TermUniverse staging = {0};
    staging.store_format = format;
    staging.last_error = TERM_UNIVERSE_ERROR_NONE;
    TermEntry *next_entries = NULL;
    if (universe->len != 0) {
        size_t alloc_cap = universe->cap ? universe->cap : universe->len;
        next_entries = cetta_malloc(sizeof(*next_entries) * alloc_cap);
        if (!next_entries) {
            term_universe_set_error(universe,
                                    TERM_UNIVERSE_ERROR_ALLOCATION_FAILED);
            return false;
        }
        staging.entries = next_entries;
        staging.cap = alloc_cap;
    }

    for (size_t i = 0; i < universe->len; i++) {
        TermEntry src_entry = universe->entries[i];
        TermEntry *dst_entry = &next_entries[i];
        *dst_entry = (TermEntry){
            .record = CETTA_TERM_ENTRY_BLOB_NONE,
            .coordinate = src_entry.coordinate,
        };
        if (!term_universe_entry_has_blob(&src_entry))
            continue;

        const CettaTermHdr *hdr =
            (const CettaTermHdr *)(universe->blob_pool +
                                   term_universe_entry_offset(&src_entry));
        const uint8_t *payload = (const uint8_t *)(hdr + 1);
        size_t payload_len = 0;
        if (!term_universe_record_payload_len(universe, hdr, &payload_len)) {
            term_universe_set_error(universe,
                                    TERM_UNIVERSE_ERROR_STORE_FORMAT_MIGRATION_FAILED);
            free(next_entries);
            free(staging.blob_pool);
            return false;
        }

        const uint8_t *payload_src = payload;
        uint8_t *expr_payload = NULL;
        if (hdr->tag == ATOM_EXPR && payload_len != 0) {
            uint32_t arity = term_universe_aux_data(hdr);
            AtomId *child_ids =
                arity ? cetta_malloc(sizeof(*child_ids) * arity) : NULL;
            if (arity != 0 && !child_ids) {
                term_universe_set_error(universe,
                                        TERM_UNIVERSE_ERROR_ALLOCATION_FAILED);
                free(next_entries);
                free(staging.blob_pool);
                return false;
            }
            size_t old_width = term_universe_atom_id_storage_width_bytes(universe);
            for (uint32_t j = 0; j < arity; j++) {
                child_ids[j] = term_universe_load_stored_atom_id(
                    universe, payload + ((size_t)j * old_width));
            }
            TermUniverse shadow = *universe;
            shadow.store_format = format;
            size_t new_payload_len = 0;
            if (!term_universe_encode_expr_payload(&shadow, child_ids, arity,
                                                   &expr_payload,
                                                   &new_payload_len)) {
                free(child_ids);
                term_universe_set_error(universe, shadow.last_error);
                free(next_entries);
                free(staging.blob_pool);
                return false;
            }
            free(child_ids);
            payload_src = expr_payload;
            payload_len = new_payload_len;
        }

        if (!term_universe_append_raw_record(&staging, hdr, payload_src,
                                             payload_len, dst_entry)) {
            free(expr_payload);
            term_universe_set_error(universe, staging.last_error);
            free(next_entries);
            free(staging.blob_pool);
            return false;
        }
        free(expr_payload);
    }

    TermUniverse shadow = *universe;
    shadow.store_format = format;
    shadow.blob_pool = staging.blob_pool;
    shadow.blob_len = staging.blob_len;
    shadow.blob_cap = staging.blob_cap;
    shadow.entries = next_entries;
    shadow.cap = staging.cap;
    shadow.intern_slots = NULL;
    shadow.intern_mask = 0;
    shadow.intern_used = 0;
    shadow.ptr_slots = NULL;
    shadow.ptr_mask = 0;
    shadow.ptr_used = 0;

    if (universe->len != 0) {
        size_t min_intern_slots =
            universe->intern_slots ? (universe->intern_mask + 1u) : 1024u;
        if (!term_universe_intern_reserve(&shadow, min_intern_slots)) {
            term_universe_set_error(universe, shadow.last_error);
            free(next_entries);
            free(staging.blob_pool);
            return false;
        }
        for (size_t i = 0; i < universe->len; i++) {
            AtomId id = term_universe_physical_index_to_atom_id(&shadow, i);
            if (id == CETTA_ATOM_ID_NONE)
                continue;
            if (term_universe_entry_has_blob(&next_entries[i]) &&
                !term_universe_insert_stable_id(&shadow, id)) {
                term_universe_set_error(
                    universe, TERM_UNIVERSE_ERROR_STORE_FORMAT_MIGRATION_FAILED);
                free(next_entries);
                free(staging.blob_pool);
                free(shadow.intern_slots);
                free(shadow.ptr_slots);
                return false;
            }
        }

        size_t min_ptr_slots =
            universe->ptr_slots ? (universe->ptr_mask + 1u) : 1024u;
        if (!term_universe_ptr_reserve(&shadow, min_ptr_slots)) {
            term_universe_set_error(universe, shadow.last_error);
            free(next_entries);
            free(staging.blob_pool);
            free(shadow.intern_slots);
            free(shadow.ptr_slots);
            return false;
        }
        for (size_t i = 0; i < universe->len; i++) {
            AtomId id = term_universe_physical_index_to_atom_id(&shadow, i);
            Atom *atom = term_universe_decoded_at_held(&shadow, i);
            if (!atom)
                continue;
            if (!term_universe_insert_ptr_id(&shadow, id, atom)) {
                term_universe_set_error(
                    universe, TERM_UNIVERSE_ERROR_STORE_FORMAT_MIGRATION_FAILED);
                free(next_entries);
                free(staging.blob_pool);
                free(shadow.intern_slots);
                free(shadow.ptr_slots);
                return false;
            }
        }
    }

    if (!term_universe_notify_store_format_observers(universe, old_format,
                                                     format)) {
        free(next_entries);
        free(staging.blob_pool);
        free(shadow.intern_slots);
        free(shadow.ptr_slots);
        return false;
    }

    term_universe_retire(universe, universe->blob_pool);
    term_universe_retire(universe, universe->entries);
    free(universe->intern_slots);
    free(universe->ptr_slots);
    TU_PUBLISH(universe->blob_pool, staging.blob_pool);
    TU_PUBLISH(universe->blob_len, staging.blob_len);
    universe->blob_cap = staging.blob_cap;
    TU_PUBLISH(universe->entries, next_entries);
    universe->cap = staging.cap;
    universe->intern_slots = shadow.intern_slots;
    universe->intern_mask = shadow.intern_mask;
    universe->intern_used = shadow.intern_used;
    universe->ptr_slots = shadow.ptr_slots;
    universe->ptr_mask = shadow.ptr_mask;
    universe->ptr_used = shadow.ptr_used;
    term_universe_record_free_reset(universe);
    universe->store_format = format;
    universe->last_error = TERM_UNIVERSE_ERROR_NONE;
    TU_DIAG_INC(universe, store_format_migrations);
    return true;
}

void term_universe_diag_reset(TermUniverse *universe) {
    if (!universe)
        return;
#if CETTA_BUILD_WITH_TERM_UNIVERSE_DIAGNOSTICS
    memset(&universe->diagnostics, 0, sizeof(universe->diagnostics));
    universe->diag_atom_id_capacity_override = 0;
    universe->diag_logical_atom_id_base_override = 0;
#endif
}

void term_universe_diag_snapshot(const TermUniverse *universe,
                                 CettaTermUniverseDiagnostics *out) {
    if (!out)
        return;
    memset(out, 0, sizeof(*out));
#if CETTA_BUILD_WITH_TERM_UNIVERSE_DIAGNOSTICS
    if (universe)
        *out = universe->diagnostics;
#else
    (void)universe;
#endif
}

#if CETTA_BUILD_WITH_TERM_UNIVERSE_DIAGNOSTICS
void term_universe_diag_set_atom_id_capacity_override(TermUniverse *universe,
                                                      uint64_t capacity) {
    if (!universe)
        return;
    universe->diag_atom_id_capacity_override = capacity;
}

void term_universe_diag_set_logical_atom_id_base_override(
    TermUniverse *universe, uint64_t base) {
    if (!universe)
        return;
    universe->diag_logical_atom_id_base_override = base;
}
#endif

typedef struct {
    CettaVarMap *src_to_canonical;
} TermUniverseCanonicalizeCtx;

static Atom *term_universe_create_canonical_var(Arena *dst, Atom *src_var,
                                                uint32_t ordinal, void *ctx) {
    (void)ctx;
    VarId canonical_id = var_id_from_base(ordinal ? ordinal : 1u);
    return atom_var_like(dst, src_var, canonical_id);
}

static Atom *term_universe_create_alpha_key_var(Arena *dst, Atom *src_var,
                                                uint32_t ordinal, void *ctx) {
    (void)src_var;
    (void)ctx;
    VarId canonical_id = var_id_from_base(ordinal ? ordinal : 1u);
    /* Alpha keys intentionally erase both symbol and structural name-key
       presentation.  Only the equality partition induced by repeated VarIds
       belongs in the key. */
    return atom_var_with_spelling(dst, SYMBOL_ID_NONE, canonical_id);
}

static Atom *term_universe_rewrite_epochless_var(Arena *dst, Atom *src_var,
                                                 void *ctx) {
    TermUniverseCanonicalizeCtx *canon = ctx;
    if (!canon || !canon->src_to_canonical)
        return NULL;
    return cetta_var_map_get_or_add(canon->src_to_canonical, dst, src_var,
                                    term_universe_create_canonical_var, NULL);
}

static Atom *term_universe_rewrite_alpha_key_var(Arena *dst, Atom *src_var,
                                                 void *ctx) {
    TermUniverseCanonicalizeCtx *canon = ctx;
    if (!canon || !canon->src_to_canonical)
        return NULL;
    return cetta_var_map_get_or_add(canon->src_to_canonical, dst, src_var,
                                    term_universe_create_alpha_key_var, NULL);
}

Atom *term_universe_canonicalize_atom(Arena *dst, Atom *src) {
    if (!term_universe_atom_contains_epoch_var(src))
        return atom_deep_copy(dst, src);
    CettaVarMap src_to_canonical;
    cetta_var_map_init(&src_to_canonical);
    TermUniverseCanonicalizeCtx canon = {
        .src_to_canonical = &src_to_canonical,
    };
    Atom *canonical =
        cetta_atom_rewrite_vars(dst, src,
                                term_universe_rewrite_epochless_var,
                                &canon, true);
    cetta_var_map_free(&src_to_canonical);
    return canonical;
}

enum {
    TERM_UNIVERSE_ALPHA_KEY_DEPTH = 512u,
};

/* The variables an alpha key has renamed, in order of first occurrence. */
typedef struct {
    VarId source[TERM_UNIVERSE_ALPHA_KEY_VARS];
    AtomId key[TERM_UNIVERSE_ALPHA_KEY_VARS];
    uint32_t len;
} TermUniverseAlphaKeyVars;

static AtomId term_universe_alpha_key_at(TermUniverse *universe, AtomId id,
                                         TermUniverseAlphaKeyVars *vars,
                                         uint32_t depth) {
    const CettaTermHdr *hdr = tu_hdr_held(universe, id);
    if (!hdr || depth > TERM_UNIVERSE_ALPHA_KEY_DEPTH)
        return CETTA_ATOM_ID_NONE;
    if (!term_universe_hdr_has_vars(hdr))
        return id;
    if (hdr->tag == ATOM_VAR) {
        VarId var = tu_var_id(universe, id);
        for (uint32_t index = 0u; index < vars->len; index++) {
            if (var_id_eq(vars->source[index], var))
                return vars->key[index];
        }
        if (vars->len == TERM_UNIVERSE_ALPHA_KEY_VARS)
            return CETTA_ATOM_ID_NONE;
        /* A variable that is already the key's next one is its own key. */
        VarId numbered = var_id_from_base(vars->len + 1u);
        AtomId key = hdr->sym_or_head == SYMBOL_ID_NONE &&
                hdr->subtag == 0u && var_id_eq(var, numbered)
            ? id : tu_intern_var_locked(universe, SYMBOL_ID_NONE, numbered);
        if (key == CETTA_ATOM_ID_NONE)
            return CETTA_ATOM_ID_NONE;
        vars->source[vars->len] = var;
        vars->key[vars->len++] = key;
        return key;
    }
    if (hdr->tag != ATOM_EXPR || !tu_plain_expr(universe, id, hdr))
        return CETTA_ATOM_ID_NONE;
    /* The children are read before any is stored: storing may move the
     * records, and with them `hdr`. */
    CettaExprLen len = (CettaExprLen)term_universe_aux_data(hdr);
    AtomId inline_children[16];
    AtomId *children = len <= 16u
        ? inline_children : malloc(sizeof(*children) * (size_t)len);
    if (!children)
        return CETTA_ATOM_ID_NONE;
    for (CettaExprIndex index = 0u; index < len; index++)
        children[index] = tu_child_from_header(universe, hdr, index);
    AtomId result = CETTA_ATOM_ID_NONE;
    CettaExprIndex index = 0u;
    bool own = true;
    for (; index < len; index++) {
        AtomId key = term_universe_alpha_key_at(
            universe, children[index], vars, depth + 1u);
        if (key == CETTA_ATOM_ID_NONE)
            break;
        own = own && key == children[index];
        children[index] = key;
    }
    /* An expression whose elements are their own keys is its own key. */
    if (index == len)
        result = own ? id : tu_expr_from_ids_locked(universe, children, len);
    if (children != inline_children)
        free(children);
    return result;
}

/* The alpha keys asked for lately.  An order compares the same occurrences many
 * times, and a key is a walk of the term's records and a lookup of every
 * part.  An entry is the key of one stored term of one universe at one
 * state of its storage: a reset, a tracing collection and a counting
 * collection, each of which may free a term or give its id to another,
 * change a stamp and so leave every entry unmatched.  A term that has no
 * key is remembered as having none. */
typedef struct {
    uint64_t instance_id;
    uint64_t storage_epoch;
    uint64_t collection_epoch;
    uint64_t counting_collections;
    AtomId id;
    AtomId key;
} TermUniverseAlphaKeyMemo;

enum { TERM_UNIVERSE_ALPHA_KEY_MEMO = 256 };

static __thread TermUniverseAlphaKeyMemo
    g_term_universe_alpha_key_memo[TERM_UNIVERSE_ALPHA_KEY_MEMO];

AtomId term_universe_alpha_key_id(TermUniverse *universe, AtomId id) {
    TU_SECTION(universe);
    if (!universe || id == CETTA_ATOM_ID_NONE)
        return CETTA_ATOM_ID_NONE;
    TermUniverseAlphaKeyMemo *memo = universe->instance_id != 0u
        ? &g_term_universe_alpha_key_memo[
              ((uint64_t)id * UINT64_C(0x9E3779B97F4A7C15) >> 32) %
              TERM_UNIVERSE_ALPHA_KEY_MEMO]
        : NULL;
    if (memo && memo->id == id &&
        memo->instance_id == universe->instance_id &&
        memo->storage_epoch == universe->storage_epoch &&
        memo->collection_epoch == universe->collection_epoch &&
        memo->counting_collections == universe->counting_collections)
        return memo->key;
    TermUniverseAlphaKeyVars vars;
    vars.len = 0u;
    AtomId key = term_universe_alpha_key_at(universe, id, &vars, 0u);
    /* Making the key stores its parts, which no stamp records: the entry
     * is written with the stamps as they stand after it. */
    if (memo)
        *memo = (TermUniverseAlphaKeyMemo){
            .instance_id = universe->instance_id,
            .storage_epoch = universe->storage_epoch,
            .collection_epoch = universe->collection_epoch,
            .counting_collections = universe->counting_collections,
            .id = id,
            .key = key,
        };
    return key;
}

Atom *term_universe_alpha_canonicalize_atom(Arena *dst, Atom *src) {
    if (!dst || !src)
        return NULL;
    if (!atom_has_vars(src))
        return atom_deep_copy(dst, src);
    CettaVarMap src_to_canonical;
    cetta_var_map_init(&src_to_canonical);
    TermUniverseCanonicalizeCtx key_ctx = {
        .src_to_canonical = &src_to_canonical,
    };
    Atom *canonical = cetta_atom_rewrite_vars(
        dst, src, term_universe_rewrite_alpha_key_var, &key_ctx, true);
    cetta_var_map_free(&src_to_canonical);
    return canonical;
}

static bool term_universe_reserve_entries(TermUniverse *universe,
                                          size_t needed) {
    if (!universe)
        return false;
    if (needed <= universe->cap)
        return true;
    size_t next_cap = 0;
    if (!term_universe_next_capacity(universe, universe->cap, needed, 64,
                                     sizeof(TermEntry), &next_cap)) {
        return false;
    }
    size_t next_block_cap =
        (next_cap + CETTA_TERM_VARIABLE_SUPPORT_BLOCK_SIZE - 1u) /
        CETTA_TERM_VARIABLE_SUPPORT_BLOCK_SIZE;
    _Atomic(CettaTermVariableSupportBlock *) *next_blocks =
        cetta_malloc(sizeof(*next_blocks) * next_block_cap);
    if (!next_blocks) {
        term_universe_set_error(universe,
                                TERM_UNIVERSE_ERROR_ALLOCATION_FAILED);
        return false;
    }
    for (size_t i = 0u; i < universe->variable_support_block_cap; i++) {
        CettaTermVariableSupportBlock *block =
            universe->variable_support_blocks
            ? atomic_load_explicit(
                  &universe->variable_support_blocks[i],
                  memory_order_relaxed)
            : NULL;
        atomic_init(&next_blocks[i], block);
    }
    for (size_t i = universe->variable_support_block_cap;
         i < next_block_cap; i++) {
        atomic_init(&next_blocks[i], NULL);
    }

    if (universe->counting &&
        !term_universe_counts_reserve(universe, next_cap)) {
        free(next_blocks);
        term_universe_set_error(universe,
                                TERM_UNIVERSE_ERROR_ALLOCATION_FAILED);
        return false;
    }
    TermEntry *next = term_universe_grow_published(
        universe, universe->entries, sizeof(TermEntry) * universe->cap,
        sizeof(TermEntry) * next_cap);
    if (!next) {
        free(next_blocks);
        term_universe_set_error(universe,
                                TERM_UNIVERSE_ERROR_ALLOCATION_FAILED);
        return false;
    }
    TU_PUBLISH(universe->entries, next);
    term_universe_retire(universe, universe->variable_support_blocks);
    TU_PUBLISH(universe->variable_support_blocks, next_blocks);
    TU_PUBLISH(universe->variable_support_block_cap, next_block_cap);
    universe->cap = next_cap;
    return true;
}

#ifdef CETTA_TU_CHECKED_TRACE_DIAGNOSTICS
/* Private fixture: prepare real spare entry capacity before a callback. */
bool cetta_test_reserve_universe_entries(TermUniverse *u, size_t needed) {
    return term_universe_reserve_entries(u, needed);
}
#endif

static bool term_universe_blob_reserve(TermUniverse *universe,
                                       size_t needed) {
    if (!universe)
        return false;
    if (needed <= universe->blob_cap)
        return true;
    size_t next_cap = 0;
    if (!term_universe_next_capacity(universe, universe->blob_cap, needed,
                                     1024, sizeof(uint8_t), &next_cap)) {
        return false;
    }
    uint8_t *next = term_universe_grow_published(
        universe, universe->blob_pool, universe->blob_len, next_cap);
    if (!next) {
        term_universe_set_error(universe,
                                TERM_UNIVERSE_ERROR_ALLOCATION_FAILED);
        return false;
    }
    TU_PUBLISH(universe->blob_pool, next);
    universe->blob_cap = next_cap;
    return true;
}

static inline const TermEntry *term_universe_entry_read(
    const TermUniverse *universe, AtomId id, bool held) {
    size_t physical_index = 0;
    if (!term_universe_atom_id_to_physical_index_read(
            universe, id, &physical_index, held))
        return NULL;
    return held ? &universe->entries[physical_index]
                : &TU_LOAD(universe->entries)[physical_index];
}

static const TermEntry *term_universe_entry(const TermUniverse *universe,
                                            AtomId id) {
    return term_universe_entry_read(universe, id, false);
}

static const TermEntry *term_universe_entry_held(const TermUniverse *universe,
                                                 AtomId id) {
    return term_universe_entry_read(universe, id, true);
}


_Static_assert(_Alignof(Atom) >= 8, "Atom pointers keep low three tag bits clear");

/* A slot of the decoded pages holds:
 *   - an ordinary decoded persistent Atom * (low three bits 000),
 *   - an atom of the current decoded-copy epoch tagged with bit 2 (low three
 *     bits 100), so a lock-free read of a persistent atom tests nothing more,
 *   - a fallback image root tagged with bit 1 (low two bits 10), so lock-free
 *     readers recognize ordinary decoded atoms even when fallbacks exist, or
 *   - a view count shifted and tagged with bit 0 (low bit 1). */
enum { TERM_UNIVERSE_SLOT_EPOCH = 4u };

static inline bool term_universe_slot_holds_epoch_atom(const Atom *slot) {
    return ((uintptr_t)slot & 7u) == TERM_UNIVERSE_SLOT_EPOCH;
}

static inline Atom *term_universe_slot_epoch_atom(const Atom *slot) {
    return (Atom *)((uintptr_t)slot & ~(uintptr_t)TERM_UNIVERSE_SLOT_EPOCH);
}

static inline Atom *term_universe_decoded_slot(const TermUniverse *universe,
                                               size_t index) {
    size_t page = index >> TERM_DECODED_PAGE_BITS;
    if (!universe || page >= TU_LOAD(universe->decoded_page_cap))
        return NULL;
    Atom **entries = TU_LOAD(TU_LOAD(universe->decoded_pages)[page]);
    return entries
        ? TU_LOAD(entries[index & (TERM_DECODED_PAGE_ENTRIES - 1u)]) : NULL;
}

static inline Atom *term_universe_decoded_slot_held(
    const TermUniverse *universe, size_t index) {
    size_t page = index >> TERM_DECODED_PAGE_BITS;
    if (!universe || page >= universe->decoded_page_cap)
        return NULL;
    Atom **entries = universe->decoded_pages[page];
    return entries
        ? entries[index & (TERM_DECODED_PAGE_ENTRIES - 1u)] : NULL;
}

static inline bool term_universe_slot_counts_views(const Atom *slot) {
    return ((uintptr_t)slot & 1u) != 0u;
}

/* The atom the entry at physical INDEX decodes to (including a fallback root
 * and an epoch's atom), when it has one. */
static Atom *term_universe_decoded_at(const TermUniverse *universe,
                                      size_t index) {
    Atom *slot = term_universe_decoded_slot(universe, index);
    return term_universe_slot_counts_views(slot)
        ? NULL : (Atom *)((uintptr_t)slot & ~(uintptr_t)6u);
}

static Atom *term_universe_decoded_at_held(const TermUniverse *universe,
                                           size_t index) {
    Atom *slot = term_universe_decoded_slot_held(universe, index);
    return term_universe_slot_counts_views(slot)
        ? NULL : (Atom *)((uintptr_t)slot & ~(uintptr_t)6u);
}

static Atom *term_universe_decoded_atom_at_held(const TermUniverse *universe,
                                                AtomId id) {
    size_t physical_index = 0u;
    return term_universe_atom_id_to_physical_index_held(universe, id,
                                                        &physical_index)
        ? term_universe_decoded_at_held(universe, physical_index) : NULL;
}

/* Record ATOM as the atom of the entry at physical INDEX; NULL clears it. */
static bool term_universe_set_decoded_at(TermUniverse *universe, size_t index,
                                         Atom *atom) {
    size_t page = index >> TERM_DECODED_PAGE_BITS;
    if (page >= universe->decoded_page_cap) {
        if (!atom)
            return true;
        size_t cap = universe->decoded_page_cap ? universe->decoded_page_cap : 16u;
        while (cap <= page) {
            if (cap > SIZE_MAX / 2u / sizeof(Atom **))
                return false;
            cap *= 2u;
        }
        Atom ***pages = term_universe_grow_published(
            universe, universe->decoded_pages,
            universe->decoded_page_cap * sizeof(*pages), cap * sizeof(*pages));
        if (!pages)
            return false;
        memset(pages + universe->decoded_page_cap, 0,
               (cap - universe->decoded_page_cap) * sizeof(*pages));
        TU_PUBLISH(universe->decoded_pages, pages);
        TU_PUBLISH(universe->decoded_page_cap, cap);
    }
    if (!universe->decoded_pages[page]) {
        if (!atom)
            return true;
        Atom **entries = calloc(TERM_DECODED_PAGE_ENTRIES, sizeof(Atom *));
        if (!entries)
            return false;
        TU_PUBLISH(universe->decoded_pages[page], entries);
    }
    TU_PUBLISH(universe->decoded_pages[page]
                   [index & (TERM_DECODED_PAGE_ENTRIES - 1u)], atom);
    return true;
}

static void term_universe_free_decoded(TermUniverse *universe) {
    for (size_t page = 0u; page < universe->decoded_page_cap; page++)
        free(universe->decoded_pages[page]);
    free(universe->decoded_pages);
    universe->decoded_pages = NULL;
    universe->decoded_page_cap = 0u;
}

/* ── Decoded-copy epochs (term_universe.h) ──────────────────────────────── */

/* Epoch e is bit (e mod 64) of a holder's set: at most 64 epochs are unfreed
 * at once, and an epoch's number skips any bit an unfreed epoch has, so a
 * bit names one epoch while any holder may keep its atoms. */
enum { TERM_UNIVERSE_DECODE_WINDOW = 64u };

static inline uint64_t term_universe_decode_bit(uint64_t epoch) {
    return (uint64_t)1u << (epoch & (TERM_UNIVERSE_DECODE_WINDOW - 1u));
}

typedef struct {
    Arena *arena;
    uint64_t epoch;
} TermUniverseClosedEpoch;

typedef struct TermUniverseDecodeEpochs {
    TermUniverse *universe;
    /* Decodes go here; its epoch is the clock's value. */
    Arena *current;
    /* Closed epochs not yet freed, oldest first. */
    TermUniverseClosedEpoch closed[TERM_UNIVERSE_DECODE_WINDOW - 1u];
    uint32_t closed_len;
    /* The current epoch closes at budget_bytes, never below least_budget. */
    size_t budget_bytes, least_budget;
    /* The slots (physical indexes) given the current epoch's atoms, so a
     * close visits those alone; when one could not be noted, every slot. */
    size_t *slot_log;
    size_t slot_log_len, slot_log_cap;
    bool slot_log_lost;
    /* Decodes in progress: a close waits until none is, so every atom of a
     * decode lies in the epoch it began in. */
    uint32_t decoding;
    bool poison;
} TermUniverseDecodeEpochs;

/* The decoded pages are gone: no slot holds an epoch's atom. */
static void term_universe_decode_forget_slots(TermUniverse *universe) {
    universe->decode_epochs->slot_log_len = 0u;
    universe->decode_epochs->slot_log_lost = false;
}

/* The slot at INDEX was given one of the current epoch's atoms. */
static void term_universe_decode_log_slot(TermUniverse *universe, size_t index) {
    TermUniverseDecodeEpochs *epochs = universe->decode_epochs;
    if (epochs->slot_log_lost)
        return;
    if (epochs->slot_log_len == epochs->slot_log_cap) {
        size_t cap = epochs->slot_log_cap ? epochs->slot_log_cap * 2u : 256u;
        size_t *log = cap <= SIZE_MAX / sizeof(*log)
            ? realloc(epochs->slot_log, cap * sizeof(*log)) : NULL;
        if (!log) {
            epochs->slot_log_lost = true;
            return;
        }
        epochs->slot_log = log;
        epochs->slot_log_cap = cap;
    }
    epochs->slot_log[epochs->slot_log_len++] = index;
}

/* A thread with holders, and the epochs it may keep atoms of, published for
 * other threads' releases as one word: the union of the sets on its holder
 * stack (running) and of the sets of the holders that left it and live on
 * (suspended).  The word changes under the thread's lock, one transition at
 * a time, so a release never sees a holder between the two; a holder handed
 * between threads moves under the release lock. */
typedef struct TermUniverseDecodeThread {
    _Atomic uint64_t held;
    /* The thread's lock: a flag spun on, its sections a few stores long and
     * never waiting on anything (term_universe_decode_thread_lock).  Zero is
     * free. */
    _Atomic bool lock;
    /* Under lock: the running union (the owner computes it) and the
     * suspended union, with, for each epoch bit, how many suspended holders
     * keep it. */
    uint64_t running_held, suspended_mask;
    uint32_t suspended_count[TERM_UNIVERSE_DECODE_WINDOW];
    /* Under lock: the holders whose suspended_on names this record.  The
     * record outlives its thread while any does. */
    uint64_t suspended_holders;
    bool exited;
    /* The thread's own holder, below every machine's: what ended machines
     * passed down, and what cursors that left it lent.  The stack, whose top
     * is term_universe_decode_innermost, is the owner's alone. */
    TermUniverseDecodeHolder base;
    /* This thread's number among all threads' (its pushes so far are
     * term_universe_decode_pushes). */
    uint64_t number;
    struct TermUniverseDecodeThread *prev, *next;
} TermUniverseDecodeThread;

static inline void term_universe_decode_thread_lock(
    TermUniverseDecodeThread *thread) {
    while (atomic_exchange_explicit(&thread->lock, true, memory_order_acquire))
        while (atomic_load_explicit(&thread->lock, memory_order_relaxed))
            ;
}

static inline void term_universe_decode_thread_unlock(
    TermUniverseDecodeThread *thread) {
    atomic_store_explicit(&thread->lock, false, memory_order_release);
}

/* The release lock: the epochs, the thread list, and every holder moved
 * between threads. */
static pthread_mutex_t g_decode_epoch_mutex = PTHREAD_MUTEX_INITIALIZER;
/* The current epoch. */
static _Atomic uint64_t g_decode_clock = 1u;
/* Whether a closed epoch waits to be freed. */
static _Atomic bool g_decode_waiting;
/* The one universe that keeps epochs: holders' sets name its epochs alone. */
static TermUniverseDecodeEpochs *g_decode_epochs;
static TermUniverseDecodeThread *g_decode_threads;
static _Thread_local TermUniverseDecodeThread *t_decode_thread;
/* The top of the calling thread's holder stack, and its pushes so far
 * (term_universe.h). */
_Thread_local TermUniverseDecodeHolder *term_universe_decode_innermost;
_Thread_local uint64_t term_universe_decode_pushes;
static pthread_key_t g_decode_thread_key;
static pthread_once_t g_decode_thread_key_once = PTHREAD_ONCE_INIT;
/* A thread that could not list itself: nothing is freed from then on. */
static _Atomic bool g_decode_thread_unlisted;
/* The threads listed so far. */
static _Atomic uint64_t g_decode_thread_numbers;
/* The identities of every unfreed epoch's storage, read without the lock:
 * a mask of (identity mod 64) answers most questions at once. */
static _Atomic uint64_t g_decode_identity_mask;
static _Atomic uint32_t g_decode_identities[TERM_UNIVERSE_DECODE_WINDOW];

/* Under the release lock, after the epochs changed.  Each unfreed epoch's
 * identity keeps one slot for the epoch's life: a reader scanning the slots
 * while they change sees every identity that was unfreed before its scan
 * began and stays unfreed through it.  New identities are placed before
 * freed ones are cleared, and the mask is recomputed last. */
static void term_universe_decode_identities_publish(
    const TermUniverseDecodeEpochs *epochs) {
    uint32_t live[TERM_UNIVERSE_DECODE_WINDOW];
    uint32_t live_len = 0u;
    if (epochs && epochs->current) {
        live[live_len++] = epochs->current->identity;
        for (uint32_t index = 0u; index < epochs->closed_len; index++)
            live[live_len++] = epochs->closed[index].arena->identity;
    }
    for (uint32_t index = 0u; index < live_len; index++) {
        bool placed = false;
        for (uint32_t slot = 0u; !placed && slot < TERM_UNIVERSE_DECODE_WINDOW;
             slot++)
            placed = atomic_load_explicit(&g_decode_identities[slot],
                                          memory_order_relaxed) == live[index];
        for (uint32_t slot = 0u; !placed && slot < TERM_UNIVERSE_DECODE_WINDOW;
             slot++) {
            if (atomic_load_explicit(&g_decode_identities[slot],
                                     memory_order_relaxed) == 0u) {
                atomic_store_explicit(&g_decode_identities[slot], live[index],
                                      memory_order_release);
                placed = true;
            }
        }
    }
    uint64_t mask = 0u;
    for (uint32_t slot = 0u; slot < TERM_UNIVERSE_DECODE_WINDOW; slot++) {
        uint32_t seen = atomic_load_explicit(&g_decode_identities[slot],
                                             memory_order_relaxed);
        bool keep = false;
        for (uint32_t index = 0u; !keep && seen && index < live_len; index++)
            keep = live[index] == seen;
        if (seen && !keep)
            atomic_store_explicit(&g_decode_identities[slot], 0u,
                                  memory_order_release);
        else if (seen)
            mask |= (uint64_t)1u << (seen & 63u);
    }
    atomic_store_explicit(&g_decode_identity_mask, mask, memory_order_release);
}

bool term_universe_identity_is_decoded(uint32_t identity) {
    if (identity == 0u ||
        !(atomic_load_explicit(&g_decode_identity_mask, memory_order_acquire) &
          ((uint64_t)1u << (identity & 63u))))
        return false;
    for (uint32_t index = 0u; index < TERM_UNIVERSE_DECODE_WINDOW; index++) {
        if (atomic_load_explicit(&g_decode_identities[index],
                                 memory_order_acquire) == identity)
            return true;
    }
    return false;
}

/* Under the release lock: unlist and free a record no holder names. */
static void term_universe_decode_thread_free_locked(
    TermUniverseDecodeThread *thread) {
    if (thread->prev)
        thread->prev->next = thread->next;
    else
        g_decode_threads = thread->next;
    if (thread->next)
        thread->next->prev = thread->prev;
    free(thread);
}

/* Under the thread's lock: publish its word. */
static void term_universe_decode_word_store(TermUniverseDecodeThread *thread) {
    atomic_store_explicit(&thread->held,
                          thread->running_held | thread->suspended_mask,
                          memory_order_release);
}

static void term_universe_decode_thread_exit(void *record) {
    TermUniverseDecodeThread *thread = record;
    if (!thread)
        return;
    pthread_mutex_lock(&g_decode_epoch_mutex);
    term_universe_decode_thread_lock(thread);
    thread->base.held = 0u;
    thread->running_held = 0u;
    thread->exited = true;
    term_universe_decode_word_store(thread);
    /* Holders that left this thread and live on still name the record. */
    bool named = thread->suspended_holders != 0u;
    term_universe_decode_thread_unlock(thread);
    if (!named)
        term_universe_decode_thread_free_locked(thread);
    pthread_mutex_unlock(&g_decode_epoch_mutex);
    term_universe_decode_innermost = NULL;
    t_decode_thread = NULL;
}

static void term_universe_decode_thread_key_make(void) {
    (void)pthread_key_create(&g_decode_thread_key,
                             term_universe_decode_thread_exit);
}

/* List the calling thread before it holds a decoded copy. */
static void term_universe_decode_thread_enter(void) {
    if (__builtin_expect(t_decode_thread != NULL, 1))
        return;
    pthread_once(&g_decode_thread_key_once, term_universe_decode_thread_key_make);
    TermUniverseDecodeThread *thread = calloc(1u, sizeof(*thread));
    if (!thread) {
        atomic_store(&g_decode_thread_unlisted, true);
        return;
    }
    atomic_init(&thread->held, 0u);
    thread->number = atomic_fetch_add(&g_decode_thread_numbers, 1u) + 1u;
    thread->base = (TermUniverseDecodeHolder)TERM_UNIVERSE_DECODE_HOLDER_INIT;
    thread->base.thread_number = thread->number;
    pthread_mutex_lock(&g_decode_epoch_mutex);
    thread->next = g_decode_threads;
    if (g_decode_threads)
        g_decode_threads->prev = thread;
    g_decode_threads = thread;
    pthread_mutex_unlock(&g_decode_epoch_mutex);
    t_decode_thread = thread;
    term_universe_decode_innermost = &thread->base;
    (void)pthread_setspecific(g_decode_thread_key, thread);
}

/* The union of the sets on the thread's stack; the owner's alone.  A holder
 * that ended passed its set down, so the stack covers it. */
static uint64_t term_universe_decode_stack_union(void) {
    uint64_t held = 0u;
    for (const TermUniverseDecodeHolder *holder =
             term_universe_decode_innermost;
         holder; holder = holder->below)
        held |= holder->held;
    return held;
}

/* The owner, under its lock, after changing its stack: publish. */
static void term_universe_decode_running_store(
    TermUniverseDecodeThread *thread) {
    thread->running_held = term_universe_decode_stack_union();
    term_universe_decode_word_store(thread);
}

/* Under the thread's lock: suspended holders keep BITS more, or (ADD false)
 * no longer. */
static void term_universe_decode_suspended_count(
    TermUniverseDecodeThread *thread, uint64_t bits, bool add) {
    for (uint64_t rest = bits; rest; rest &= rest - 1u) {
        unsigned index = (unsigned)__builtin_ctzll(rest);
        uint64_t bit = UINT64_C(1) << index;
        if (add) {
            if (thread->suspended_count[index]++ == 0u)
                thread->suspended_mask |= bit;
        } else if (thread->suspended_count[index] != 0u &&
                   --thread->suspended_count[index] == 0u) {
            thread->suspended_mask &= ~bit;
        }
    }
}

/* Under the thread's lock: HOLDER, suspended on THREAD, is no longer.  True
 * when the record is now free to go (its thread exited, nothing names it). */
static bool term_universe_decode_unsuspend_locked(
    TermUniverseDecodeThread *thread, TermUniverseDecodeHolder *holder) {
    term_universe_decode_suspended_count(thread, holder->held, false);
    holder->suspended_on = NULL;
    thread->suspended_holders--;
    term_universe_decode_word_store(thread);
    return thread->exited && thread->suspended_holders == 0u;
}

/* HOLDER, suspended on another thread's record, is no longer: under the
 * release lock, so no release sees it neither running nor suspended. */
static void term_universe_decode_unsuspend_foreign_locked(
    TermUniverseDecodeHolder *holder) {
    TermUniverseDecodeThread *owner = holder->suspended_on;
    term_universe_decode_thread_lock(owner);
    bool free_owner = term_universe_decode_unsuspend_locked(owner, holder);
    term_universe_decode_thread_unlock(owner);
    if (free_owner)
        term_universe_decode_thread_free_locked(owner);
}

/* The running holder keeps the current epoch from now on: it was handed one
 * of its atoms.  The holder is not the thread's base: a reader outside
 * every machine is given persistent copies (term_universe_decode_for_reader). */
static void term_universe_decode_note_read(TermUniverseDecodeThread *thread) {
    uint64_t bit = term_universe_decode_bit(
        atomic_load_explicit(&g_decode_clock, memory_order_acquire));
    TermUniverseDecodeHolder *holder = term_universe_decode_innermost;
    if (__builtin_expect((holder->held & bit) != 0u, 1))
        return;
    term_universe_decode_thread_lock(thread);
    holder->held |= bit;
    thread->running_held |= bit;
    term_universe_decode_word_store(thread);
    term_universe_decode_thread_unlock(thread);
}

static void term_universe_decode_epoch_destroy(Arena *arena, bool poison) {
    if (!arena)
        return;
    if (poison)
        arena_free_poisoned(arena, 0xdb);
    else
        arena_free(arena);
    free(arena);
}

/* Free every closed epoch no thread holds: an epoch that is not current and
 * that no live holder keeps holds no atom any reader can reach. */
static void term_universe_decode_release_locked(void) {
    TermUniverseDecodeEpochs *epochs = g_decode_epochs;
    if (!epochs || epochs->closed_len == 0u) {
        atomic_store_explicit(&g_decode_waiting, false, memory_order_release);
        return;
    }
    uint64_t held = 0u;
    for (TermUniverseDecodeThread *thread = g_decode_threads; thread;
         thread = thread->next)
        held |= atomic_load_explicit(&thread->held, memory_order_acquire);
    if (atomic_load(&g_decode_thread_unlisted))
        held = UINT64_MAX;
    uint32_t kept = 0u;
    bool freed = false;
    for (uint32_t index = 0u; index < epochs->closed_len; index++) {
        TermUniverseClosedEpoch *closed = &epochs->closed[index];
        if (!(held & term_universe_decode_bit(closed->epoch))) {
            term_universe_decode_epoch_destroy(closed->arena, epochs->poison);
            freed = true;
            continue;
        }
        epochs->closed[kept++] = *closed;
    }
    epochs->closed_len = kept;
    if (freed)
        term_universe_decode_identities_publish(epochs);
    atomic_store_explicit(&g_decode_waiting, kept != 0u, memory_order_release);
}

void term_universe_decode_epochs_release(void) {
    if (!atomic_load_explicit(&g_decode_waiting, memory_order_acquire))
        return;
    pthread_mutex_lock(&g_decode_epoch_mutex);
    term_universe_decode_release_locked();
    pthread_mutex_unlock(&g_decode_epoch_mutex);
}

/* HOLDER runs innermost on THREAD.  The stack is the owner's alone; the
 * published word changes only under the owner's lock. */
static void term_universe_decode_link(TermUniverseDecodeThread *thread,
                                      TermUniverseDecodeHolder *holder) {
    holder->thread_number = thread->number;
    holder->push_number = ++term_universe_decode_pushes;
    holder->below = term_universe_decode_innermost;
    term_universe_decode_innermost = holder;
}

void term_universe_decode_holder_push_slow(TermUniverseDecodeHolder *holder) {
    if (!holder || !g_decode_epochs)
        return;
    term_universe_decode_thread_enter();
    TermUniverseDecodeThread *thread = t_decode_thread;
    if (!thread)
        return;
    TermUniverseDecodeThread *owner = holder->suspended_on;
    if (!owner && !holder->held) {
        /* A holder that keeps nothing yet changes no published word. */
        term_universe_decode_link(thread, holder);
        return;
    }
    if (owner && owner != thread) {
        /* Running here first, then not suspended there, under the release
         * lock: no release sees the holder in neither. */
        pthread_mutex_lock(&g_decode_epoch_mutex);
        term_universe_decode_thread_lock(thread);
        term_universe_decode_link(thread, holder);
        thread->running_held |= holder->held;
        term_universe_decode_word_store(thread);
        term_universe_decode_thread_unlock(thread);
        term_universe_decode_unsuspend_foreign_locked(holder);
        pthread_mutex_unlock(&g_decode_epoch_mutex);
        return;
    }
    /* One transition: running and no longer suspended, in one store. */
    term_universe_decode_thread_lock(thread);
    term_universe_decode_link(thread, holder);
    thread->running_held |= holder->held;
    if (owner)
        (void)term_universe_decode_unsuspend_locked(thread, holder);
    else
        term_universe_decode_word_store(thread);
    term_universe_decode_thread_unlock(thread);
}

void term_universe_decode_holder_leave_slow(TermUniverseDecodeHolder *holder) {
    TermUniverseDecodeThread *thread = t_decode_thread;
    if (!holder || !thread || term_universe_decode_innermost != holder ||
        !holder->below)
        return;
    TermUniverseDecodeHolder *below = holder->below;
    if (!holder->held) {
        /* Keeping nothing, it lends nothing and is counted nowhere until
         * it keeps something (term_universe_decode_holder_receive). */
        term_universe_decode_innermost = below;
        holder->below = NULL;
        return;
    }
    /* One transition: running below (which it lends to) and suspended. */
    term_universe_decode_thread_lock(thread);
    term_universe_decode_innermost = below;
    holder->below = NULL;
    below->held |= holder->held;
    term_universe_decode_suspended_count(thread, holder->held, true);
    holder->suspended_on = thread;
    thread->suspended_holders++;
    term_universe_decode_running_store(thread);
    term_universe_decode_thread_unlock(thread);
}

void term_universe_decode_holder_forget_slow(TermUniverseDecodeHolder *holder) {
    if (!holder || (!holder->suspended_on && !holder->held))
        return;
    TermUniverseDecodeThread *owner = holder->suspended_on;
    if (owner && owner == t_decode_thread) {
        term_universe_decode_thread_lock(owner);
        (void)term_universe_decode_unsuspend_locked(owner, holder);
        term_universe_decode_thread_unlock(owner);
    } else if (owner) {
        pthread_mutex_lock(&g_decode_epoch_mutex);
        term_universe_decode_unsuspend_foreign_locked(holder);
        pthread_mutex_unlock(&g_decode_epoch_mutex);
    }
    holder->held = 0u;
    term_universe_decode_epochs_release();
}

/* Under OWNER's lock (OWNER is HOLDER's suspended record, or NULL): HOLDER
 * keeps HELD from now on. */
static void term_universe_decode_holder_set_locked(
    TermUniverseDecodeThread *owner, TermUniverseDecodeHolder *holder,
    uint64_t held) {
    if (owner) {
        term_universe_decode_suspended_count(owner, held & ~holder->held, true);
        term_universe_decode_suspended_count(owner, holder->held & ~held, false);
    }
    holder->held = held;
}

void term_universe_decode_holder_receive_slow(TermUniverseDecodeHolder *holder,
                                              bool reclaimed,
                                              TermUniverseDecodeMark mark) {
    TermUniverseDecodeThread *thread = t_decode_thread;
    if (!holder || !thread)
        return;
    TermUniverseDecodeHolder *giver = term_universe_decode_innermost;
    if (giver == holder)
        return;
    /* A holder's collection may shrink its set to the epochs it still points
     * into; a host that returned its storage to the mark points into what it
     * held there. */
    bool restore = reclaimed && mark.thread_number == giver->thread_number &&
        mark.push_number == giver->push_number;
    /* A step that read no decoded copy changes nothing. */
    uint64_t gained = giver->held & ~holder->held;
    if (!gained && !(restore && (giver->held & ~mark.held)))
        return;
    TermUniverseDecodeThread *owner = holder->suspended_on;
    if (!owner || owner == thread) {
        /* One transition: the receiver gains, then the giver may drop. */
        term_universe_decode_thread_lock(thread);
        if (!owner && gained) {
            /* It left keeping nothing (term_universe_decode_holder_leave):
             * from now on this thread counts it as suspended. */
            holder->suspended_on = owner = thread;
            thread->suspended_holders++;
        }
        term_universe_decode_holder_set_locked(owner, holder,
                                               holder->held | giver->held);
        if (restore)
            giver->held &= mark.held;
        term_universe_decode_running_store(thread);
        term_universe_decode_thread_unlock(thread);
        return;
    }
    pthread_mutex_lock(&g_decode_epoch_mutex);
    term_universe_decode_thread_lock(owner);
    term_universe_decode_holder_set_locked(owner, holder,
                                           holder->held | giver->held);
    term_universe_decode_word_store(owner);
    term_universe_decode_thread_unlock(owner);
    term_universe_decode_thread_lock(thread);
    if (restore)
        giver->held &= mark.held;
    term_universe_decode_running_store(thread);
    term_universe_decode_thread_unlock(thread);
    pthread_mutex_unlock(&g_decode_epoch_mutex);
}

void term_universe_decode_restore(TermUniverseDecodeMark mark) {
    TermUniverseDecodeThread *thread = t_decode_thread;
    if (!thread)
        return;
    TermUniverseDecodeHolder *running = term_universe_decode_innermost;
    if (mark.thread_number != running->thread_number ||
        mark.push_number != running->push_number ||
        (running->held & ~mark.held) == 0u)
        return;
    term_universe_decode_thread_lock(thread);
    running->held &= mark.held;
    term_universe_decode_running_store(thread);
    term_universe_decode_thread_unlock(thread);
    term_universe_decode_epochs_release();
}

bool term_universe_decode_detach_due(const TermUniverseDecodeHolder *holder,
                                     size_t collect_bytes) {
    TermUniverseDecodeThread *thread = t_decode_thread;
    if (!holder || !holder->held || !thread ||
        !atomic_load_explicit(&g_decode_waiting, memory_order_acquire))
        return false;
    /* The epochs every other holder keeps: this thread's other running ones,
     * its suspended ones (HOLDER runs, so it is not among them), and every
     * other thread's. */
    uint64_t others = 0u;
    for (const TermUniverseDecodeHolder *below =
             term_universe_decode_innermost;
         below; below = below->below)
        if (below != holder)
            others |= below->held;
    size_t alone = 0u;
    size_t least = 0u;
    bool full = false;
    pthread_mutex_lock(&g_decode_epoch_mutex);
    term_universe_decode_thread_lock(thread);
    others |= thread->suspended_mask;
    term_universe_decode_thread_unlock(thread);
    for (TermUniverseDecodeThread *other = g_decode_threads; other;
         other = other->next)
        if (other != thread)
            others |= atomic_load_explicit(&other->held, memory_order_acquire);
    TermUniverseDecodeEpochs *epochs = g_decode_epochs;
    for (uint32_t index = 0u; epochs && index < epochs->closed_len; index++) {
        const TermUniverseClosedEpoch *closed = &epochs->closed[index];
        uint64_t bit = term_universe_decode_bit(closed->epoch);
        if ((holder->held & bit) && !(others & bit))
            alone += arena_accounted_live_bytes(closed->arena);
    }
    if (epochs) {
        least = epochs->least_budget;
        full = epochs->closed_len == TERM_UNIVERSE_DECODE_WINDOW - 1u;
    }
    pthread_mutex_unlock(&g_decode_epoch_mutex);
    return alone != 0u &&
        (full || (alone >= least && alone >= collect_bytes / 2u));
}

void term_universe_decode_holder_emptied(TermUniverseDecodeHolder *holder) {
    TermUniverseDecodeThread *thread = t_decode_thread;
    if (!holder || !holder->held || !thread)
        return;
    TermUniverseDecodeThread *owner = holder->suspended_on;
    if (owner && owner != thread) {
        pthread_mutex_lock(&g_decode_epoch_mutex);
        term_universe_decode_thread_lock(owner);
        term_universe_decode_holder_set_locked(owner, holder, 0u);
        term_universe_decode_word_store(owner);
        term_universe_decode_thread_unlock(owner);
        pthread_mutex_unlock(&g_decode_epoch_mutex);
    } else {
        term_universe_decode_thread_lock(thread);
        term_universe_decode_holder_set_locked(owner, holder, 0u);
        term_universe_decode_running_store(thread);
        term_universe_decode_thread_unlock(thread);
    }
    term_universe_decode_epochs_release();
}

/* The thread's base forgets what it kept: the results of earlier forms, or
 * of a worker's published tasks, are dead or copied out. */
void term_universe_decode_base_clear(void) {
    TermUniverseDecodeThread *thread = t_decode_thread;
    if (!thread || term_universe_decode_innermost != &thread->base ||
        !thread->base.held)
        return;
    term_universe_decode_thread_lock(thread);
    thread->base.held = 0u;
    term_universe_decode_running_store(thread);
    term_universe_decode_thread_unlock(thread);
    term_universe_decode_epochs_release();
}

void term_universe_decode_worker_leave(void) {
    term_universe_decode_base_clear();
}

static Arena *term_universe_decode_epoch_new(void) {
    Arena *arena = malloc(sizeof(*arena));
    if (!arena)
        return NULL;
    if (!arena_try_init(arena)) {
        free(arena);
        return NULL;
    }
    arena_set_hashcons(arena, NULL);
    return arena;
}

bool term_universe_enable_decode_epochs(TermUniverse *universe) {
    if (!universe || !universe->persistent_arena)
        return false;
    if (universe->decode_epochs)
        return true;
    const char *enabled = getenv("CETTA_DECODE_EPOCHS");
    if (enabled && strcmp(enabled, "0") == 0)
        return false;
    TermUniverseDecodeEpochs *epochs = calloc(1u, sizeof(*epochs));
    if (!epochs)
        return false;
    epochs->current = term_universe_decode_epoch_new();
    if (!epochs->current) {
        free(epochs);
        return false;
    }
    const char *kb = getenv("CETTA_DECODE_EPOCH_KB");
    unsigned long long budget = kb && kb[0] ? strtoull(kb, NULL, 10) : 0u;
    if (budget == 0u || budget > SIZE_MAX / 2048u)
        budget = 1024u;
    epochs->least_budget = epochs->budget_bytes = (size_t)budget * 1024u;
    const char *poison = getenv("CETTA_DECODE_EPOCH_POISON");
    epochs->poison = poison && strcmp(poison, "1") == 0;
    epochs->universe = universe;
    pthread_mutex_lock(&g_decode_epoch_mutex);
    bool taken = g_decode_epochs != NULL;
    if (!taken) {
        g_decode_epochs = epochs;
        term_universe_decode_identities_publish(epochs);
    }
    pthread_mutex_unlock(&g_decode_epoch_mutex);
    if (taken) {
        term_universe_decode_epoch_destroy(epochs->current, false);
        free(epochs);
        return false;
    }
    universe->decode_epochs = epochs;
    universe->decode_identity = epochs->current->identity;
    return true;
}

static void term_universe_disable_decode_epochs(TermUniverse *universe) {
    TermUniverseDecodeEpochs *epochs = universe ? universe->decode_epochs : NULL;
    if (!epochs)
        return;
    pthread_mutex_lock(&g_decode_epoch_mutex);
    if (g_decode_epochs == epochs) {
        g_decode_epochs = NULL;
        term_universe_decode_identities_publish(NULL);
    }
    /* The universe's storage goes with it: nothing may hold its copies. */
    for (uint32_t index = 0u; index < epochs->closed_len; index++)
        term_universe_decode_epoch_destroy(epochs->closed[index].arena,
                                           epochs->poison);
    term_universe_decode_epoch_destroy(epochs->current, epochs->poison);
    atomic_store(&g_decode_waiting, false);
    pthread_mutex_unlock(&g_decode_epoch_mutex);
    free(epochs->slot_log);
    free(epochs);
    universe->decode_epochs = NULL;
    universe->decode_identity = 0u;
}

bool term_universe_decode_arena_epoch(uint32_t identity, uint64_t *reset_epoch) {
    if (!reset_epoch || !term_universe_identity_is_decoded(identity))
        return false;
    bool found = false;
    pthread_mutex_lock(&g_decode_epoch_mutex);
    TermUniverseDecodeEpochs *epochs = g_decode_epochs;
    if (epochs && epochs->current && epochs->current->identity == identity) {
        *reset_epoch = epochs->current->reset_epoch;
        found = true;
    }
    for (uint32_t index = 0u; epochs && !found && index < epochs->closed_len;
         index++) {
        if (epochs->closed[index].arena->identity == identity) {
            *reset_epoch = epochs->closed[index].arena->reset_epoch;
            found = true;
        }
    }
    pthread_mutex_unlock(&g_decode_epoch_mutex);
    return found;
}

/* Whether ARENA_ID names storage the universe decodes into now: its slots
 * and pointer table hold atoms of these arenas only. */
static inline bool term_universe_decoded_identity(const TermUniverse *universe,
                                                  uint32_t arena_id) {
    const Arena *persistent = universe->persistent_arena;
    if (arena_id == 0u)
        return true;
    if (persistent && (arena_id == persistent->identity ||
                       (persistent->older_identity != 0u &&
                        arena_id == persistent->older_identity)))
        return true;
    return universe->decode_identity != 0u &&
        arena_id == universe->decode_identity;
}

/* Whether ATOM, untagged, is one of the current epoch's atoms. */
static inline bool term_universe_decode_current(const TermUniverse *universe,
                                                const Atom *atom) {
    return atom && universe->decode_identity != 0u &&
        atom->arena_id == universe->decode_identity;
}

static Atom *term_universe_decode_for_reader_slow(TermUniverse *universe,
                                                  AtomId id, Atom *atom);

/* What a reader is given for the entry ID's atom ATOM, read under the
 * section: an atom of the current epoch is handed out by the slow path; any
 * other atom, a persistent one among them, as it is, without a call. */
static inline __attribute__((always_inline)) Atom *
term_universe_decode_for_reader(TermUniverse *universe, AtomId id, Atom *atom) {
    return universe && term_universe_decode_current(universe, atom)
        ? term_universe_decode_for_reader_slow(universe, id, atom) : atom;
}

/* SLOT holds one of the current epoch's atoms: the atom, when the reader is a
 * machine whose running holder keeps the epoch already, or NULL (the locked
 * read notes it, or gives a reader outside every machine a persistent atom). */
static inline Atom *term_universe_decode_held_epoch_atom(const Atom *slot) {
    /* The base, below every machine, is the holder with nothing below. */
    const TermUniverseDecodeHolder *holder = term_universe_decode_innermost;
    if (!holder || !holder->below)
        return NULL;
    uint64_t bit = term_universe_decode_bit(
        atomic_load_explicit(&g_decode_clock, memory_order_acquire));
    return (holder->held & bit) != 0u ? term_universe_slot_epoch_atom(slot)
                                      : NULL;
}

/* A lock-free read of the entry at physical INDEX: its persistent atom, or
 * its current epoch's atom for a machine whose running holder keeps that
 * epoch; NULL sends the read to the locked path.  A persistent atom costs
 * the one test it cost before epochs. */
static inline __attribute__((always_inline)) Atom *
term_universe_decoded_read_at(const TermUniverse *universe, size_t index) {
    Atom *slot = term_universe_decoded_slot(universe, index);
    if (((uintptr_t)slot & 7u) == 0u)
        return slot;
    return term_universe_slot_holds_epoch_atom(slot)
        ? term_universe_decode_held_epoch_atom(slot) : NULL;
}

static void term_universe_ptr_remove(TermUniverse *universe, Atom *atom,
                                     AtomId id);

/* At a close: clear the slot at INDEX when it holds an atom of the closing
 * storage CLOSING and its entry has a record (the slot is then a cache; an
 * entry without a record keeps its atom).  Only a slot tagged as an epoch's
 * holds a decoded copy. */
static void term_universe_decode_clear_slot(TermUniverse *universe,
                                            size_t index, uint32_t closing) {
    size_t page = index >> TERM_DECODED_PAGE_BITS;
    if (page >= universe->decoded_page_cap || !universe->decoded_pages[page] ||
        index >= universe->len ||
        !term_universe_entry_has_blob(tu_entry_at(universe, index)))
        return;
    Atom **slot = &universe->decoded_pages[page]
                                          [index & (TERM_DECODED_PAGE_ENTRIES - 1u)];
    if (!term_universe_slot_holds_epoch_atom(*slot))
        return;
    Atom *atom = term_universe_slot_epoch_atom(*slot);
    if (atom->arena_id != closing)
        return;
    term_universe_ptr_remove(
        universe, atom, term_universe_physical_index_to_atom_id(universe, index));
    TU_PUBLISH(*slot, (Atom *)NULL);
}

static void term_universe_decode_close(TermUniverse *universe);

/* Whether the current epoch has outgrown its budget and no decode is under
 * way. */
static inline bool term_universe_decode_outgrown(const TermUniverse *universe) {
    const TermUniverseDecodeEpochs *epochs = universe->decode_epochs;
    return epochs != NULL && epochs->decoding == 0u &&
        arena_accounted_live_bytes(epochs->current) >= epochs->budget_bytes;
}

/* Close the current epoch when it has outgrown its budget (one test of its
 * size otherwise).  Called at the top of a read, never inside a decode.  Never
 * while a concurrent scope may read the slots: a thread that has the universe
 * to itself closes it then (term_universe_collect_at_safe_point). */
static inline void term_universe_decode_maybe_close(TermUniverse *universe) {
    if (__builtin_expect(term_universe_decode_outgrown(universe), 0) &&
        !cetta_shared_transition_any_scope_active())
        term_universe_decode_close(universe);
}

/* Close the current epoch: clear every slot holding one of its atoms, then
 * start the next epoch.  The next epoch's bit names no unfreed epoch. */
static void term_universe_decode_close(TermUniverse *universe) {
    TermUniverseDecodeEpochs *epochs = universe->decode_epochs;
    if (epochs->closed_len == TERM_UNIVERSE_DECODE_WINDOW - 1u) {
        term_universe_decode_epochs_release();
        if (epochs->closed_len == TERM_UNIVERSE_DECODE_WINDOW - 1u)
            return;
    }
    uint64_t now = atomic_load_explicit(&g_decode_clock, memory_order_acquire);
    /* Epoch numbers are names: the next one skips any whose bit an unfreed
     * epoch still has, so an epoch held for long does not stop the others. */
    uint64_t taken = term_universe_decode_bit(now);
    for (uint32_t index = 0u; index < epochs->closed_len; index++)
        taken |= term_universe_decode_bit(epochs->closed[index].epoch);
    uint64_t following = now + 1u;
    while (taken & term_universe_decode_bit(following))
        following++;
    Arena *next = term_universe_decode_epoch_new();
    if (!next)
        return;
    uint32_t closing = epochs->current->identity;
    if (!epochs->slot_log_lost) {
        for (size_t logged = 0u; logged < epochs->slot_log_len; logged++)
            term_universe_decode_clear_slot(universe, epochs->slot_log[logged],
                                            closing);
    } else {
        for (size_t page = 0u; page < universe->decoded_page_cap; page++) {
            if (!universe->decoded_pages[page])
                continue;
            for (size_t at = 0u; at < TERM_DECODED_PAGE_ENTRIES; at++)
                term_universe_decode_clear_slot(
                    universe, (page << TERM_DECODED_PAGE_BITS) | at, closing);
        }
    }
    epochs->slot_log_len = 0u;
    epochs->slot_log_lost = false;
    pthread_mutex_lock(&g_decode_epoch_mutex);
    epochs->closed[epochs->closed_len++] = (TermUniverseClosedEpoch){
        .arena = epochs->current, .epoch = now};
    epochs->current = next;
    universe->decode_identity = next->identity;
    /* The next budget: a quarter of what closed epochs still hold, at least
     * the least budget.  An epoch kept long makes the following ones
     * larger, so the window of 64 is not used up. */
    size_t unfreed = 0u;
    for (uint32_t index = 0u; index < epochs->closed_len; index++)
        unfreed += arena_accounted_live_bytes(epochs->closed[index].arena);
    epochs->budget_bytes = unfreed / 4u > epochs->least_budget
        ? unfreed / 4u : epochs->least_budget;
    term_universe_decode_identities_publish(epochs);
    atomic_store_explicit(&g_decode_clock, following, memory_order_release);
    atomic_store_explicit(&g_decode_waiting, true, memory_order_release);
    term_universe_decode_release_locked();
    pthread_mutex_unlock(&g_decode_epoch_mutex);
}

void term_universe_decode_top_level_begin(TermUniverse *universe) {
    const TermUniverseDecodeHolder *innermost = term_universe_decode_innermost;
    if (innermost && !innermost->below && innermost->held)
        term_universe_decode_base_clear();
    if (universe && universe->decode_epochs) {
        TU_SECTION(universe);
        term_universe_decode_maybe_close(universe);
    }
}

static bool term_universe_entry_has_blob(const TermEntry *entry) {
    return entry && entry->record != CETTA_TERM_ENTRY_BLOB_NONE;
}

/* The bytes of the record whose header is HDR, as its creation sized
 * them: 0 for a header no record has. */
static size_t term_universe_record_bytes(const TermUniverse *universe,
                                         const CettaTermHdr *hdr) {
    size_t payload_len = 0u;
    if (!term_universe_record_payload_len(universe, hdr, &payload_len) ||
        payload_len > SIZE_MAX - sizeof(CettaTermHdr) -
                          (CETTA_TERM_ENTRY_ALIGN - 1u))
        return 0u;
    return term_universe_align_up(sizeof(CettaTermHdr) + payload_len);
}

/* The record of ENTRY, when it lies whole in the pool. */
static const uint8_t *term_universe_entry_record(const TermUniverse *universe,
                                                 const TermEntry *entry) {
    if (!term_universe_entry_has_blob(entry))
        return NULL;
    size_t blob_len = TU_LOAD(universe->blob_len);
    const uint8_t *pool = TU_LOAD(universe->blob_pool);
    size_t off = term_universe_entry_offset(entry);
    if (!pool || off > blob_len || sizeof(CettaTermHdr) > blob_len - off)
        return NULL;
    const uint8_t *record = pool + off;
    size_t bytes =
        term_universe_record_bytes(universe, (const CettaTermHdr *)record);
    return bytes != 0u && bytes <= blob_len - off ? record : NULL;
}

/* The record of ID for reading: its header lies in the pool, and a record
 * is whole by its creation (term_universe_append_raw_record). */
static inline const uint8_t *term_universe_entry_bytes_read(
    const TermUniverse *universe, AtomId id, bool held) {
    const TermEntry *entry = term_universe_entry_read(universe, id, held);
    if (!term_universe_entry_has_blob(entry))
        return NULL;
    const uint8_t *pool = held ? universe->blob_pool
                               : TU_LOAD(universe->blob_pool);
    return pool ? pool + term_universe_entry_offset(entry) : NULL;
}

static const uint8_t *term_universe_entry_bytes(const TermUniverse *universe,
                                                AtomId id) {
    return term_universe_entry_bytes_read(universe, id, false);
}

static const uint8_t *term_universe_entry_bytes_held(
    const TermUniverse *universe, AtomId id) {
    return term_universe_entry_bytes_read(universe, id, true);
}

const CettaTermHdr *term_universe_hdr_checked(const TermUniverse *universe,
                                              AtomId id) {
    return (const CettaTermHdr *)term_universe_entry_record(
        universe, term_universe_entry(universe, id));
}

static const uint8_t *term_universe_payload(const TermUniverse *universe,
                                            AtomId id) {
    const uint8_t *bytes = term_universe_entry_bytes(universe, id);
    return bytes ? bytes + sizeof(CettaTermHdr) : NULL;
}

static const uint8_t *term_universe_payload_held(const TermUniverse *universe,
                                                 AtomId id) {
    const uint8_t *bytes = term_universe_entry_bytes_held(universe, id);
    return bytes ? bytes + sizeof(CettaTermHdr) : NULL;
}

static size_t term_universe_atom_id_storage_width_bytes(
    const TermUniverse *universe) {
    return term_universe_store_format_atom_id_width_bytes(
        term_universe_store_format(universe));
}

static size_t term_universe_slot_storage_width_bytes(
    const TermUniverse *universe) {
    return term_universe_atom_id_storage_width_bytes(universe);
}

static bool term_universe_expr_payload_len_for_format(
    TermUniverseStoreFormat format, uint32_t arity, size_t *out_len) {
    if (!out_len)
        return false;
    size_t atom_id_width = term_universe_store_format_atom_id_width_bytes(format);
    if (atom_id_width == 0 || (size_t)arity > SIZE_MAX / atom_id_width)
        return false;
    *out_len = (size_t)arity * atom_id_width;
    return true;
}

static uint64_t term_universe_load_u64(const uint8_t *src) {
    uint64_t value = 0;
    memcpy(&value, src, sizeof(value));
    return value;
}

static int64_t term_universe_load_i64(const uint8_t *src) {
    int64_t value = 0;
    memcpy(&value, src, sizeof(value));
    return value;
}

static double term_universe_load_double(const uint8_t *src) {
    double value = 0.0;
    memcpy(&value, src, sizeof(value));
    return value;
}

static AtomId term_universe_load_stored_atom_id(const TermUniverse *universe,
                                                const uint8_t *src) {
    return cetta_atom_id_storage_load_bits(
        src,
        term_universe_store_format_atom_id_width_bits(
            term_universe_store_format(universe)));
}

static uint64_t term_universe_load_slot_value(const TermUniverse *universe,
                                              const uint8_t *slots,
                                              size_t idx) {
    size_t width = term_universe_slot_storage_width_bytes(universe);
    const uint8_t *src = NULL;
    if (!slots || width == 0)
        return 0;
    src = slots + (idx * width);
    switch (term_universe_store_format(universe)) {
    case TERM_UNIVERSE_STORE_FORMAT_COMPACT32_V1: {
        uint32_t value = 0;
        memcpy(&value, src, sizeof(value));
        return value;
    }
    case TERM_UNIVERSE_STORE_FORMAT_WIDE64_V1:
        return term_universe_load_u64(src);
    }
    return 0;
}

static void term_universe_store_u64(uint8_t *dst, uint64_t value) {
    memcpy(dst, &value, sizeof(value));
}

/* A variable record's payload: the id's base and epoch words, then, for a
 * name-keyed variable, the key's atom id. */
#define TERM_UNIVERSE_VAR_ID_BYTES (2u * sizeof(uint64_t))

static void term_universe_store_var_id(uint8_t *dst, VarId id) {
    term_universe_store_u64(dst, id.base);
    term_universe_store_u64(dst + sizeof(uint64_t), id.epoch.word);
}

static VarId term_universe_load_var_id(const uint8_t *src) {
    return (VarId){term_universe_load_u64(src),
                   {term_universe_load_u64(src + sizeof(uint64_t))}};
}

static void term_universe_store_i64(uint8_t *dst, int64_t value) {
    memcpy(dst, &value, sizeof(value));
}

static void term_universe_store_double(uint8_t *dst, double value) {
    memcpy(dst, &value, sizeof(value));
}

static bool term_universe_store_stored_atom_id(TermUniverseStoreFormat format,
                                               uint8_t *dst, AtomId value) {
    return cetta_atom_id_storage_store_bits(
        dst, term_universe_store_format_atom_id_width_bits(format), value);
}

static bool term_universe_store_slot_value(TermUniverseStoreFormat format,
                                           uint8_t *slots,
                                           size_t idx,
                                           uint64_t value) {
    size_t width = term_universe_store_format_atom_id_width_bytes(format);
    uint8_t *dst = NULL;
    if (!slots || width == 0)
        return false;
    if (format == TERM_UNIVERSE_STORE_FORMAT_COMPACT32_V1 &&
        value > UINT32_MAX) {
        return false;
    }
    dst = slots + (idx * width);
    switch (format) {
    case TERM_UNIVERSE_STORE_FORMAT_COMPACT32_V1: {
        uint32_t narrowed = (uint32_t)value;
        memcpy(dst, &narrowed, sizeof(narrowed));
        return true;
    }
    case TERM_UNIVERSE_STORE_FORMAT_WIDE64_V1:
        memcpy(dst, &value, sizeof(value));
        return true;
    }
    return false;
}

static bool term_universe_fill_expr_payload(const TermUniverse *universe,
                                            const AtomId *child_ids,
                                            uint32_t arity,
                                            uint8_t *payload,
                                            size_t payload_len) {
    if (arity == 0u)
        return payload_len == 0u;
    if (!universe || !child_ids || !payload)
        return false;
    size_t atom_id_width = term_universe_atom_id_storage_width_bytes(universe);
    if (atom_id_width == 0 || arity > SIZE_MAX / atom_id_width ||
        payload_len != (size_t)arity * atom_id_width) {
        return false;
    }
    for (uint32_t i = 0; i < arity; i++) {
        if (!term_universe_store_stored_atom_id(
                term_universe_store_format(universe),
                payload + ((size_t)i * atom_id_width),
                child_ids[i])) {
            term_universe_set_error((TermUniverse *)universe,
                                    TERM_UNIVERSE_ERROR_ATOM_ID_EXHAUSTED);
            return false;
        }
    }
    return true;
}

static bool term_universe_encode_expr_payload(const TermUniverse *universe,
                                              const AtomId *child_ids,
                                              uint32_t arity,
                                              uint8_t **out_payload,
                                              size_t *out_payload_len) {
    if (!out_payload || !out_payload_len)
        return false;
    *out_payload = NULL;
    *out_payload_len = 0;
    if (arity == 0)
        return true;
    if (!universe || !child_ids)
        return false;
    size_t atom_id_width = term_universe_atom_id_storage_width_bytes(universe);
    if (atom_id_width == 0 || arity > SIZE_MAX / atom_id_width) {
        term_universe_set_error((TermUniverse *)universe,
                                TERM_UNIVERSE_ERROR_STORAGE_TOO_LARGE);
        return false;
    }
    size_t payload_len = (size_t)arity * atom_id_width;
    uint8_t *payload = cetta_malloc(payload_len);
    if (!payload) {
        term_universe_set_error((TermUniverse *)universe,
                                TERM_UNIVERSE_ERROR_ALLOCATION_FAILED);
        return false;
    }
    if (!term_universe_fill_expr_payload(
            universe, child_ids, arity, payload, payload_len)) {
        free(payload);
        return false;
    }
    *out_payload = payload;
    *out_payload_len = payload_len;
    return true;
}

static bool term_universe_record_payload_len(const TermUniverse *universe,
                                             const CettaTermHdr *hdr,
                                             size_t *out_len) {
    if (!out_len || !hdr)
        return false;
    switch ((AtomKind)hdr->tag) {
    case ATOM_SYMBOL:
        *out_len = 0;
        return true;
    case ATOM_VAR:
        *out_len = hdr->subtag == CETTA_VAR_SPELLING_NAME_KEY
                       ? TERM_UNIVERSE_VAR_ID_BYTES + sizeof(uint64_t)
                       : TERM_UNIVERSE_VAR_ID_BYTES;
        return true;
    case ATOM_GROUNDED:
        switch ((GroundedKind)hdr->subtag) {
        case GV_INT:
        case GV_FLOAT:
            *out_len = sizeof(uint64_t);
            return true;
        case GV_BOOL:
            *out_len = 0;
            return true;
        case GV_STRING:
        case GV_BIGINT:
        case GV_RATIONAL:
            *out_len = (size_t)term_universe_aux_data(hdr) + 1u;
            return true;
        case GV_SPACE:
        case GV_STATE:
        case GV_CAPTURE:
        case GV_BINDINGS:
        case GV_TENSOR:
        case GV_FOREIGN:
        case GV_STRUCTURAL:
        case GV_SEAL:
        case GV_TERM_GRAPH:
        case GV_PRIME_NEED_CAPABILITY:
        case GV_PRIME_CONTEXT:
            return false;
        case GV_INTERNAL_TAG:
            *out_len = 0;
            return cetta_internal_tag_is_term_stable(
                (int64_t)term_universe_aux_data(hdr));
        }
        return false;
    case ATOM_EXPR:
        return term_universe_expr_payload_len_for_format(
            term_universe_store_format(universe), term_universe_aux_data(hdr),
            out_len);
    }
    return false;
}

/*
 * A record's hash32 is its atom's structural hash: these helpers compute
 * exactly what atom_hash_compute() in atom.c computes for the atom, for every
 * kind of term, an integer and a float included (both halves of their 64
 * bits, low then high, as atom.c mixes them).  Lookups by atom
 * compare atom_hash() with a record's hash32, and an atom decoded or viewed
 * from a record takes the record's hash32 as its own (atom_hash_cache_adopt),
 * which atom.c's hash-consing and comparisons then meet: a hash that
 * differed would part equal terms.
 */
static inline uint32_t term_universe_hash_mix(uint32_t h, uint32_t piece) {
    return ((h << 5) + h) ^ piece;
}

/*
 * The stored hash32 remains the cross-module structural-hash contract and the
 * cheap equality pre-filter.  It is deliberately not the intern-table hash:
 * 32 bits collide by the birthday bound at the sizes the universe reaches,
 * and no finalizer can separate keys that have already collapsed to the
 * same 32-bit value.
 *
 * The intern index therefore derives a second, 64-bit structural hash from
 * the same canonical fields.  Expressions mix their canonical child ids in
 * position order.  Atom-based expression lookup first resolves those same
 * child ids through the non-inserting bottom-up path; leaf Atom lookup hashes
 * its canonical scalar payload directly.  Exact record/Atom equality remains
 * authoritative, so this hash is only an accelerator.  Lookup, insertion,
 * and rehashing must all use these helpers.
 */
static inline uint64_t term_universe_index_mix(uint64_t h, uint64_t value) {
    value += UINT64_C(0x9e3779b97f4a7c15);
    value = (value ^ (value >> 30)) * UINT64_C(0xbf58476d1ce4e5b9);
    value = (value ^ (value >> 27)) * UINT64_C(0x94d049bb133111eb);
    value ^= value >> 31;
    h ^= value;
    h = ((h << 27) | (h >> 37)) * UINT64_C(5) +
        UINT64_C(0x52dce729);
    return h;
}

static inline uint64_t term_universe_index_finalize(uint64_t h) {
    h ^= h >> 33;
    h *= UINT64_C(0xff51afd7ed558ccd);
    h ^= h >> 33;
    h *= UINT64_C(0xc4ceb9fe1a85ec53);
    h ^= h >> 33;
    return h;
}

/* A record's coordinate in the intern table: its slot hash folded to 32
 * bits, which the record's entry keeps. */
static inline uint32_t term_universe_coordinate(uint64_t slot_hash) {
    return (uint32_t)(slot_hash ^ (slot_hash >> 32u));
}

/* The intern table is open addressing over pairs: a record's tag, then its
 * id.  The tag is the record's coordinate, made nonzero, and a zero tag is
 * an empty pair.  A probe compares tags and reads the record only when they
 * agree, and probing is linear from the tag's home, so a probe sequence
 * stays within a cache line or two.  Coordinates are folded from mixed
 * hashes, so homes spread without a secondary stride. */
static inline uint32_t term_universe_intern_tag(uint32_t coordinate) {
    return coordinate ? coordinate : 1u;
}

static inline size_t term_universe_intern_index(
    uint32_t tag, size_t probe, size_t mask, uint64_t key) {
    uint64_t x = (uint64_t)tag ^ key;
    x ^= x >> 30;
    x *= UINT64_C(0xbf58476d1ce4e5b9);
    x ^= x >> 27;
    return ((size_t)x + probe) & mask;
}

/* A pair's width: a four-byte tag, then the id at the store format's width,
 * aligned to it. */
static inline size_t term_universe_intern_pair_width(size_t id_width) {
    return id_width == 4u ? 8u : 16u;
}

static inline uint32_t term_universe_intern_tag_at(const uint8_t *pairs,
                                                   size_t pair_width,
                                                   size_t idx) {
    uint32_t tag = 0u;
    memcpy(&tag, pairs + idx * pair_width, sizeof(tag));
    return tag;
}

static inline AtomId term_universe_intern_id_at(const uint8_t *pairs,
                                                size_t pair_width,
                                                size_t idx) {
    const uint8_t *src = pairs + idx * pair_width;
    if (pair_width == 8u) {
        uint32_t id = 0u;
        memcpy(&id, src + 4u, sizeof(id));
        return id;
    }
    uint64_t id = 0u;
    memcpy(&id, src + 8u, sizeof(id));
    return id;
}

static inline void term_universe_intern_store_pair(uint8_t *pairs,
                                                   size_t pair_width,
                                                   size_t idx, uint32_t tag,
                                                   AtomId id) {
    uint8_t *dst = pairs + idx * pair_width;
    memcpy(dst, &tag, sizeof(tag));
    if (pair_width == 8u) {
        uint32_t narrow = (uint32_t)id;
        memcpy(dst + 4u, &narrow, sizeof(narrow));
    } else {
        memcpy(dst + 8u, &id, sizeof(id));
    }
}

static inline size_t term_universe_intern_width(const TermUniverse *universe) {
    return term_universe_intern_pair_width(
        term_universe_slot_storage_width_bytes(universe));
}

static uint64_t term_universe_index_mix_span(
    uint64_t h, const uint8_t *bytes, size_t len) {
    uint64_t span = UINT64_C(14695981039346656037);
    for (size_t i = 0; i < len; i++) {
        span ^= bytes[i];
        span *= UINT64_C(1099511628211);
    }
    h = term_universe_index_mix(h, len);
    return term_universe_index_mix(h, span);
}

/* The words of a record's payload its slot hash mixes into H, by kind (a
 * symbol's record has none). */
static uint64_t term_universe_record_payload_hash(
    const TermUniverse *universe, const CettaTermHdr *hdr,
    const uint8_t *payload, size_t payload_len, uint64_t h) {
    switch ((AtomKind)hdr->tag) {
    case ATOM_SYMBOL:
        break;
    case ATOM_VAR:
        if (payload_len >= TERM_UNIVERSE_VAR_ID_BYTES) {
            VarId var_id = term_universe_load_var_id(payload);
            h = term_universe_index_mix(h, var_id.base);
            h = term_universe_index_mix(h, var_id.epoch.word);
        }
        if (hdr->subtag == CETTA_VAR_SPELLING_NAME_KEY &&
            payload_len >= TERM_UNIVERSE_VAR_ID_BYTES + sizeof(uint64_t)) {
            AtomId key_id = (AtomId)term_universe_load_u64(
                payload + TERM_UNIVERSE_VAR_ID_BYTES);
            h = term_universe_index_mix(h, tu_hash32(universe, key_id));
        }
        break;
    case ATOM_GROUNDED:
        switch ((GroundedKind)hdr->subtag) {
        case GV_INT:
            if (payload_len >= sizeof(int64_t)) {
                h = term_universe_index_mix(
                    h, (uint64_t)term_universe_load_i64(payload));
            }
            break;
        case GV_FLOAT:
            /* A float by its bits, as interning compares it. */
            if (payload_len >= sizeof(double))
                h = term_universe_index_mix(h, term_universe_load_u64(payload));
            break;
        case GV_BOOL:
            h = term_universe_index_mix(
                h, term_universe_aux_data(hdr) != 0u);
            break;
        case GV_BIGINT:
#if CETTA_PACK_NUMERALS
            if (!hdr->arity_or_len) {
                /* The structural hash already saw the magnitude. Mix
                 * the entire sign and magnitude again, a word at a time,
                 * for independent placement in the intern table. */
                uint64_t span = UINT64_C(14695981039346656037);
                while (payload_len >= sizeof(uint64_t)) {
                    span ^= term_universe_load_u64(payload);
                    span *= UINT64_C(1099511628211);
                    payload += sizeof(uint64_t);
                    payload_len -= sizeof(uint64_t);
                }
                while (payload_len--) {
                    span ^= *payload++;
                    span *= UINT64_C(1099511628211);
                }
                h = term_universe_index_mix(h, span);
                break;
            }
            /* fall through */
#endif
        case GV_STRING:
        case GV_RATIONAL: {
            size_t logical_len = term_universe_aux_data(hdr);
            if (logical_len > payload_len)
                logical_len = payload_len;
            h = term_universe_index_mix_span(h, payload, logical_len);
            break;
        }
        case GV_SPACE:
        case GV_STATE:
        case GV_CAPTURE:
        case GV_BINDINGS:
        case GV_TENSOR:
        case GV_FOREIGN:
        case GV_STRUCTURAL:
        case GV_SEAL:
        case GV_TERM_GRAPH:
        case GV_PRIME_NEED_CAPABILITY:
        case GV_PRIME_CONTEXT:
            break;
        case GV_INTERNAL_TAG:
            h = term_universe_index_mix(h, term_universe_aux_data(hdr));
            break;
        }
        break;
    case ATOM_EXPR: {
        uint32_t arity = term_universe_aux_data(hdr);
        size_t width = term_universe_atom_id_storage_width_bytes(universe);
        size_t available = width == 0 ? 0 : payload_len / width;
        if ((size_t)arity > available)
            arity = (uint32_t)available;
        for (uint32_t i = 0; i < arity; i++) {
            AtomId child_id = term_universe_load_stored_atom_id(
                universe, payload + ((size_t)i * width));
            h = term_universe_index_mix(
                h, child_id);
        }
        break;
    }
    }
    return h;
}

/* A record's intern-table slot hash: its header's words, mixed where the
 * record is interned (all a symbol's record has), then its payload's. */
static inline __attribute__((always_inline)) uint64_t
term_universe_record_slot_hash(const TermUniverse *universe,
                               const CettaTermHdr *hdr,
                               const uint8_t *payload, size_t payload_len) {
    if (!universe || !hdr)
        return 0;

    uint64_t h = UINT64_C(0x243f6a8885a308d3);
    h = term_universe_index_mix(h, hdr->tag);
    h = term_universe_index_mix(h, hdr->subtag);
    h = term_universe_index_mix(h, hdr->sym_or_head);
    h = term_universe_index_mix(h, term_universe_aux_data(hdr));
    h = term_universe_index_mix(h, hdr->hash32);
    if ((AtomKind)hdr->tag != ATOM_SYMBOL)
        h = term_universe_record_payload_hash(universe, hdr, payload,
                                              payload_len, h);
    return term_universe_index_finalize(h);
}

/* Compute the intern-table coordinate of an expression directly from its
 * canonical children.  The encoded record path above performs the same mix;
 * keeping this read-only form separate lets borrowed term views probe the
 * universe without allocating a temporary payload. */
static uint64_t term_universe_expr_ids_slot_hash(
        const CettaTermHdr *hdr, const AtomId *child_ids,
        uint32_t arity) {
    if (!hdr || (arity > 0u && !child_ids))
        return 0u;
    uint64_t h = UINT64_C(0x243f6a8885a308d3);
    h = term_universe_index_mix(h, hdr->tag);
    h = term_universe_index_mix(h, hdr->subtag);
    h = term_universe_index_mix(h, hdr->sym_or_head);
    h = term_universe_index_mix(h, term_universe_aux_data(hdr));
    h = term_universe_index_mix(h, hdr->hash32);
    for (uint32_t i = 0u; i < arity; i++)
        h = term_universe_index_mix(h, child_ids[i]);
    return term_universe_index_finalize(h);
}

static uint64_t term_universe_atom_slot_hash(Atom *atom) {
    if (!atom)
        return 0;

    uint8_t subtag = 0;
    uint32_t sym_or_head = SYMBOL_ID_NONE;
    uint32_t aux_data = 0;
    if (atom->kind == ATOM_SYMBOL) {
        sym_or_head = atom_symbol_current_id(atom);
    } else if (atom->kind == ATOM_VAR) {
        subtag = atom->name_key
                     ? (uint8_t)CETTA_VAR_SPELLING_NAME_KEY
                     : 0u;
        sym_or_head = atom->name_key ? SYMBOL_ID_NONE : atom_symbol_current_id(atom);
    } else if (atom->kind == ATOM_GROUNDED) {
        subtag = (uint8_t)atom->ground.gkind;
        if (atom->ground.gkind == GV_BOOL)
            aux_data = atom->ground.bval ? 1u : 0u;
        else if (atom->ground.gkind == GV_STRING)
            aux_data = atom->ground.slen;
        else if (atom->ground.gkind == GV_BIGINT)
            aux_data = (uint32_t)strlen(atom_bigint_cstr(atom));
        else if (atom->ground.gkind == GV_RATIONAL)
            aux_data = (uint32_t)strlen(atom_rational_cstr(atom));
        else if (atom->ground.gkind == GV_INTERNAL_TAG)
            aux_data = (uint32_t)atom->ground.ival;
    } else if (atom->kind == ATOM_EXPR) {
        sym_or_head = atom_head_symbol_id(atom);
        aux_data = (uint32_t)atom->expr.len;
    }

    uint64_t h = UINT64_C(0x243f6a8885a308d3);
    h = term_universe_index_mix(h, atom->kind);
    h = term_universe_index_mix(h, subtag);
    h = term_universe_index_mix(h, sym_or_head);
    h = term_universe_index_mix(h, aux_data);
    h = term_universe_index_mix(h, atom_hash(atom));

    switch (atom->kind) {
    case ATOM_SYMBOL:
        break;
    case ATOM_VAR:
        h = term_universe_index_mix(h, atom->var_id.base);
        h = term_universe_index_mix(h, atom->var_id.epoch.word);
        if (atom->name_key) {
            h = term_universe_index_mix(
                h, atom_hash(atom->name_key));
        }
        break;
    case ATOM_GROUNDED:
        switch (atom->ground.gkind) {
        case GV_INT:
            h = term_universe_index_mix(
                h, (uint64_t)atom->ground.ival);
            break;
        case GV_FLOAT: {
            uint64_t bits = 0;
            memcpy(&bits, &atom->ground.fval, sizeof(bits));
            h = term_universe_index_mix(h, bits);
            break;
        }
        case GV_BOOL:
            h = term_universe_index_mix(
                h, atom->ground.bval ? 1u : 0u);
            break;
        case GV_STRING:
            h = term_universe_index_mix_span(
                h, (const uint8_t *)atom->ground.sval,
                atom->ground.slen);
            break;
        case GV_BIGINT: {
            const char *text = atom_bigint_cstr(atom);
            h = term_universe_index_mix_span(
                h, (const uint8_t *)text, strlen(text));
            break;
        }
        case GV_RATIONAL: {
            const char *text = atom_rational_cstr(atom);
            h = term_universe_index_mix_span(
                h, (const uint8_t *)text, strlen(text));
            break;
        }
        case GV_SPACE:
        case GV_STATE:
        case GV_CAPTURE:
        case GV_BINDINGS:
        case GV_TENSOR:
        case GV_FOREIGN:
        case GV_STRUCTURAL:
        case GV_SEAL:
        case GV_TERM_GRAPH:
        case GV_PRIME_NEED_CAPABILITY:
        case GV_PRIME_CONTEXT:
            break;
        case GV_INTERNAL_TAG:
            h = term_universe_index_mix(h, (uint64_t)atom->ground.ival);
            break;
        }
        break;
    case ATOM_EXPR:
        for (CettaExprIndex i = 0; i < atom->expr.len; i++) {
            h = term_universe_index_mix(
                h, atom_hash(atom->expr.elems[i]));
        }
        break;
    }
    return term_universe_index_finalize(h);
}


static uint32_t term_universe_hash_symbol_id(SymbolId sym_id) {
    uint32_t h = 5381u;
    uint64_t sh = symbol_hash_value(g_symbols, sym_id);
    h = term_universe_hash_mix(h, (uint32_t)ATOM_SYMBOL);
    h = term_universe_hash_mix(h, (uint32_t)(sh & 0xffffffffu));
    h = term_universe_hash_mix(h, (uint32_t)(sh >> 32));
    return ATOM_HASH_SPELL(h);
}

static uint32_t term_universe_hash_var_id(VarId var_id) {
    uint32_t h = 5381u;
    h = term_universe_hash_mix(h, (uint32_t)ATOM_VAR);
    h = term_universe_hash_mix(h, (uint32_t)(var_id.base & 0xffffffffu));
    h = term_universe_hash_mix(h, (uint32_t)((var_id.base >> 32) ^
                                             var_id.epoch.word ^
                                             (var_id.epoch.word >> 32)));
    return ATOM_HASH_SPELL(h);
}

static uint32_t term_universe_hash_int_value(int64_t value) {
    uint32_t h = 5381u;
    h = term_universe_hash_mix(h, (uint32_t)ATOM_GROUNDED);
    h = term_universe_hash_mix(h, (uint32_t)GV_INT);
    h = term_universe_hash_mix(h, (uint32_t)((uint64_t)value & 0xffffffffu));
    h = term_universe_hash_mix(h, (uint32_t)((uint64_t)value >> 32));
    return ATOM_HASH_SPELL(h);
}

static uint32_t term_universe_hash_float_value(double value) {
    uint32_t h = 5381u;
    union {
        double d;
        uint64_t u;
    } conv;
    conv.d = value;
    h = term_universe_hash_mix(h, (uint32_t)ATOM_GROUNDED);
    h = term_universe_hash_mix(h, (uint32_t)GV_FLOAT);
    h = term_universe_hash_mix(h, (uint32_t)(conv.u & 0xffffffffu));
    h = term_universe_hash_mix(h, (uint32_t)(conv.u >> 32));
    return ATOM_HASH_SPELL(h);
}

static uint32_t term_universe_hash_bool_value(bool value) {
    uint32_t h = 5381u;
    h = term_universe_hash_mix(h, (uint32_t)ATOM_GROUNDED);
    h = term_universe_hash_mix(h, (uint32_t)GV_BOOL);
    h = term_universe_hash_mix(h, value ? 1u : 0u);
    return ATOM_HASH_SPELL(h);
}

static uint32_t term_universe_hash_list_tag_value(int64_t tag) {
    uint32_t h = 5381u;
    h = term_universe_hash_mix(h, (uint32_t)ATOM_GROUNDED);
    h = term_universe_hash_mix(h, (uint32_t)GV_INTERNAL_TAG);
    h = term_universe_hash_mix(h, (uint32_t)(tag & 0xFFFFFFFF));
    return ATOM_HASH_SPELL(h);
}

static uint32_t term_universe_hash_text_value(GroundedKind kind,
                                              const char *value) {
    uint32_t h = 5381u;
    h = term_universe_hash_mix(h, (uint32_t)ATOM_GROUNDED);
    h = term_universe_hash_mix(h, (uint32_t)kind);
    for (const char *p = value; p && *p; p++)
        h = term_universe_hash_mix(h, (uint32_t)*p);
    return ATOM_HASH_SPELL(h);
}

/* A string hashes over its bytes, embedded NUL included, exactly as
 * atom_hash_compute() does. */
static uint32_t term_universe_hash_string_bytes(const char *bytes,
                                                size_t len) {
    uint32_t h = 5381u;
    h = term_universe_hash_mix(h, (uint32_t)ATOM_GROUNDED);
    h = term_universe_hash_mix(h, (uint32_t)GV_STRING);
    for (size_t i = 0; i < len; i++)
        h = term_universe_hash_mix(h, (uint32_t)bytes[i]);
    return ATOM_HASH_SPELL(h);
}

static uint32_t term_universe_hash_bigint_value(const char *value) {
    return term_universe_hash_text_value(GV_BIGINT, value);
}

static uint32_t term_universe_hash_rational_value(const char *value) {
    return term_universe_hash_text_value(GV_RATIONAL, value);
}

static uint32_t term_universe_hash_expr_ids(const TermUniverse *universe,
                                            const AtomId *child_ids,
                                            uint32_t arity) {
    uint32_t h = 5381u;
    h = term_universe_hash_mix(h, (uint32_t)ATOM_EXPR);
    h = term_universe_hash_mix(h, arity);
    h = term_universe_hash_mix(h, 0u);
    for (uint32_t i = 0; i < arity; i++)
        h = term_universe_hash_mix(h, tu_hash32(universe, child_ids[i]));
    return ATOM_HASH_SPELL(atom_hash_expr_finish(h));
}

#if CETTA_PACK_NUMERALS
/* Lookups always supply the ordinary sign and magnitude, including
 * both independent hashes. A large stored leaf can instead name one
 * immutable integer in this universe's table of owned images. The
 * eight-byte handle is shorter than any packed integer payload. */
typedef struct { uint32_t slot, bytes; } IntegerImage;
_Static_assert(sizeof(IntegerImage) == 8u, "integer handle layout");

static inline bool shared_integer(const CettaTermHdr *hdr) {
    return hdr->tag == ATOM_GROUNDED && hdr->subtag == GV_BIGINT &&
           hdr->arity_or_len == 0 && term_universe_aux_data(hdr) == sizeof(IntegerImage) - 1u;
}

static inline IntegerImage integer_image(const uint8_t *payload) {
    IntegerImage image;
    memcpy(&image, payload, sizeof image);
    return image;
}

/* The caller holds the leaf lock. The returned atom cannot escape
 * without the receiver acquiring its own reference to the integer. */
static Atom *integer_in_store(const TermUniverse *u, AtomId id, const uint8_t *payload) {
    IntegerImage ref = integer_image(payload);
    TermUniverseFallbackSlots *slots = u->fallbacks;
    if (!ref.slot || !slots || ref.slot > slots->len) return NULL;
    TermUniverseFallbackImage *image = slots->slots[ref.slot - 1u].image;
    Atom *root = image && image->id == id ? image->root : NULL;
    return root && root->kind == ATOM_GROUNDED && root->ground.gkind == GV_BIGINT
        ? root : NULL;
}
#endif

static bool term_universe_entry_eq_record(const TermUniverse *universe, AtomId id,
                                          const CettaTermHdr *want_hdr,
                                          const uint8_t *want_payload,
                                          size_t want_payload_len) {
    const CettaTermHdr *have_hdr = tu_hdr_held(universe, id);
    const uint8_t *have_payload = term_universe_payload_held(universe, id);
    if (!have_hdr || !want_hdr)
        return false;
#if CETTA_PACK_NUMERALS
    if (shared_integer(have_hdr) && !shared_integer(want_hdr)) {
        if (want_hdr->tag != ATOM_GROUNDED || want_hdr->subtag != GV_BIGINT ||
            want_hdr->arity_or_len || !have_payload || !want_payload)
            return false;
        uint32_t bytes = integer_image(have_payload).bytes;
        return term_universe_aux_data(want_hdr) == bytes &&
               want_payload_len == (size_t)bytes + 1u &&
               integer_payload_matches(integer_in_store(universe, id, have_payload), want_payload, bytes);
    }
#endif
    if (have_hdr->tag != want_hdr->tag ||
        have_hdr->subtag != want_hdr->subtag ||
        have_hdr->arity_or_len != want_hdr->arity_or_len ||
        have_hdr->aux32 != want_hdr->aux32) {
        return false;
    }

    switch ((AtomKind)want_hdr->tag) {
    case ATOM_SYMBOL:
        return have_hdr->sym_or_head == want_hdr->sym_or_head;
    case ATOM_VAR:
        if (!have_payload || !want_payload ||
            !var_id_eq(term_universe_load_var_id(have_payload),
                       term_universe_load_var_id(want_payload))) {
            return false;
        }
        return want_hdr->subtag != CETTA_VAR_SPELLING_NAME_KEY ||
               term_universe_load_u64(have_payload + TERM_UNIVERSE_VAR_ID_BYTES) ==
                   term_universe_load_u64(want_payload + TERM_UNIVERSE_VAR_ID_BYTES);
    case ATOM_GROUNDED:
        switch ((GroundedKind)want_hdr->subtag) {
        case GV_INT:
            return have_payload && want_payload &&
                   term_universe_load_i64(have_payload) ==
                       term_universe_load_i64(want_payload);
        case GV_FLOAT:
            /* A record is one term: a float by its bits, as it hashes, so
             * a NaN is found again and 0.0 and -0.0 stay two terms.  The
             * dialects' equality of floats is term_equality.h's. */
            return have_payload && want_payload &&
                   term_universe_load_u64(have_payload) ==
                       term_universe_load_u64(want_payload);
        case GV_BOOL:
            return term_universe_aux_data(have_hdr) ==
                   term_universe_aux_data(want_hdr);
        case GV_STRING:
            if (want_payload_len == 0)
                return true;
            return have_payload && want_payload &&
                   memcmp(have_payload, want_payload, want_payload_len) == 0;
        case GV_BIGINT:
            if (want_payload_len == 0)
                return true;
            return have_payload && want_payload &&
                   memcmp(have_payload, want_payload, want_payload_len) == 0;
        case GV_RATIONAL:
            if (want_payload_len == 0)
                return true;
            return have_payload && want_payload &&
                   memcmp(have_payload, want_payload, want_payload_len) == 0;
        case GV_SPACE:
        case GV_STATE:
        case GV_CAPTURE:
        case GV_BINDINGS:
        case GV_TENSOR:
        case GV_FOREIGN:
        case GV_STRUCTURAL:
        case GV_SEAL:
        case GV_TERM_GRAPH:
        case GV_PRIME_NEED_CAPABILITY:
        case GV_PRIME_CONTEXT:
            return false;
        case GV_INTERNAL_TAG:
            return term_universe_aux_data(have_hdr) ==
                   term_universe_aux_data(want_hdr);
        }
        return false;
    case ATOM_EXPR:
        if (have_hdr->sym_or_head != want_hdr->sym_or_head)
            return false;
        if (want_payload_len == 0)
            return true;
        return have_payload && want_payload &&
               memcmp(have_payload, want_payload, want_payload_len) == 0;
    }
    return false;
}

static size_t term_universe_integer_hash(uint64_t prefix) {
    uint64_t x = prefix;
    x ^= x >> 30;
    x *= UINT64_C(0xbf58476d1ce4e5b9);
    x ^= x >> 27;
    return (size_t)x;
}

/* The slot a page's home is, under the table's key. */
static size_t term_universe_integer_home(const TermUniverse *universe,
                                         uint64_t prefix) {
    return term_universe_integer_hash(prefix ^ universe->integer_key) &
           universe->integer_mask;
}

/* How far a page may sit from its home: 8 log2(cap) slots, at least 64,
 * about twice the farthest a random placement reaches at two-thirds load. */
static size_t term_universe_integer_reach(size_t cap) {
    /* ceil(log2(cap)), from the highest set bit of cap - 1. The probe
     * bound is consulted on every lookup, not just when the table grows. */
    size_t log2_cap = cap > 1u
        ? sizeof(unsigned long long) * CHAR_BIT -
            (size_t)__builtin_clzll((unsigned long long)(cap - 1u))
        : 0u;
    size_t reach = 8u * log2_cap;
    return reach < 64u ? 64u : reach;
}

/* Place every page in a table of CAP slots under KEY.  A page that would
 * sit out of reach takes the table to twice the slots while it is more than
 * a quarter full, and to a fresh key otherwise, until every page is within
 * reach (BoundedProbeTable.Within). */
static bool term_universe_integer_rebuild(TermUniverse *universe, size_t cap,
                                          uint64_t key) {
    for (;;) {
        if (cap > SIZE_MAX / sizeof(CettaIntegerInternSlot)) {
            term_universe_set_error(universe,
                                    TERM_UNIVERSE_ERROR_STORAGE_TOO_LARGE);
            return false;
        }
        CettaIntegerInternSlot *slots = calloc(cap, sizeof(*slots));
        if (!slots) {
            term_universe_set_error(universe,
                                    TERM_UNIVERSE_ERROR_ALLOCATION_FAILED);
            return false;
        }
        size_t reach = term_universe_integer_reach(cap);
        bool within = true;
        for (size_t i = 0u; within && universe->integer_slots &&
                            i <= universe->integer_mask; i++) {
            CettaIntegerInternSlot entry = universe->integer_slots[i];
            if (!entry.page)
                continue;
            size_t home = term_universe_integer_hash(entry.prefix ^ key) &
                          (cap - 1u);
            size_t pos = home;
            while (slots[pos].page)
                pos = (pos + 1u) & (cap - 1u);
            within = ((pos - home) & (cap - 1u)) <= reach;
            slots[pos] = entry;
        }
        if (within) {
            free(universe->integer_slots);
            universe->integer_slots = slots;
            universe->integer_mask = cap - 1u;
            universe->integer_key = key;
            return true;
        }
        free(slots);
        if (universe->integer_used > cap / 4u)
            cap *= 2u;
        else
            key = cetta_placement_key_next();
    }
}

static bool term_universe_integer_reserve(TermUniverse *universe,
                                           size_t additional) {
    if (additional > SIZE_MAX - universe->integer_used)
        goto too_large;
    size_t required = universe->integer_used + additional;
    size_t cap = universe->integer_slots ? universe->integer_mask + 1u : 128u;
    while (required > cap - cap / 3u) {
        if (cap > SIZE_MAX / 2u)
            goto too_large;
        cap *= 2u;
    }
    if (universe->integer_slots && cap == universe->integer_mask + 1u)
        return true;
    return term_universe_integer_rebuild(universe, cap,
                                         universe->integer_key);
too_large:
    term_universe_set_error(universe, TERM_UNIVERSE_ERROR_STORAGE_TOO_LARGE);
    return false;
}

static CettaIntegerInternPage *term_universe_integer_page(
        const TermUniverse *universe, int64_t value, size_t *vacancy,
        size_t *probes) {
    if (probes)
        *probes = 0u;
    if (!universe || !universe->integer_slots)
        return NULL;
    uint64_t prefix = (uint64_t)value >> TERM_UNIVERSE_INTEGER_PAGE_BITS;
    size_t pos = term_universe_integer_home(universe, prefix);
    /* Every page sits within reach of its home: a page farther on is
     * absent (BoundedProbeTable.lookup_iff). */
    size_t reach = term_universe_integer_reach(universe->integer_mask + 1u);
    for (size_t step = 0u;; step++, pos = (pos + 1u) & universe->integer_mask) {
        CettaIntegerInternSlot slot = universe->integer_slots[pos];
        if (probes)
            (*probes)++;
        if (!slot.page) {
            if (vacancy)
                *vacancy = step <= reach ? pos : SIZE_MAX;
            return NULL;
        }
        if (slot.prefix == prefix)
            return slot.page;
        if (step >= reach) {
            if (vacancy)
                *vacancy = SIZE_MAX;
            return NULL;
        }
    }
}

static uint16_t term_universe_integer_sparse_position(
        const CettaIntegerInternPage *page, uint16_t offset) {
    uint16_t lo = 0u, hi = page->len;
    while (lo < hi) {
        uint16_t mid = lo + (hi - lo) / 2u;
        if (page->data.sparse[mid].offset < offset)
            lo = mid + 1u;
        else
            hi = mid;
    }
    return lo;
}

static AtomId term_universe_lookup_integer(const TermUniverse *universe,
                                           int64_t value,
                                           TermUniverseVacancy *vacancy) {
    if (vacancy) *vacancy = (TermUniverseVacancy){.slot = SIZE_MAX};
    cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_TERM_UNIVERSE_LOOKUP);
    size_t probes = 0u;
    CettaIntegerInternPage *page = term_universe_integer_page(universe, value, NULL, &probes);
    size_t physical = 0u;
    uint16_t offset = (uint64_t)value & (TERM_UNIVERSE_INTEGER_PAGE_SIZE - 1u);
    if (page) {
        if (page->dense) {
            physical = page->data.positions[offset];
        } else {
            uint16_t pos = term_universe_integer_sparse_position(page, offset);
            if (pos < page->len && page->data.sparse[pos].offset == offset)
                physical = page->data.sparse[pos].physical_plus_one;
            if (vacancy) vacancy->integer_position = pos;
        }
        if (vacancy) {
            vacancy->integer_page = page;
            vacancy->integer_length = page->len;
            vacancy->integer_dense = page->dense;
        }
    }
    TU_DIAG_LOOKUP_PROBES((TermUniverse *)universe, probes);
    if (physical) {
        cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_TERM_UNIVERSE_HIT);
        TU_DIAG_INC((TermUniverse *)universe, direct_lookup_hits);
        AtomId id = term_universe_physical_index_to_atom_id(universe, physical - 1u);
        TU_COLLECTION_FOUND(universe, id);
        return id;
    }
    TU_DIAG_INC((TermUniverse *)universe, direct_lookup_misses);
    return CETTA_ATOM_ID_NONE;
}

/* Reserve the publication coordinate before appending a record. Promotion
 * retains all old physical positions; zero remains the only absent value. */
static CettaIntegerInternPage *term_universe_integer_prepare(
        TermUniverse *universe, int64_t value, uint16_t *position,
        const TermUniverseVacancy *hint) {
    size_t vacancy = SIZE_MAX;
    /* An existing page keeps its address through slot-table growth. Only
     * sparse coordinates depend on occupancy; dense coordinates are offsets. */
    CettaIntegerInternPage *page = hint ? hint->integer_page : NULL;
    bool hint_current = page && page->len == hint->integer_length &&
        page->dense == hint->integer_dense;
    if (!hint_current)
        page = term_universe_integer_page(universe, value, &vacancy, NULL);
    if (!page) {
        if (!term_universe_integer_reserve(universe, 1u))
            return NULL;
        (void)term_universe_integer_page(universe, value, &vacancy, NULL);
        while (vacancy == SIZE_MAX) {
            /* Out of reach: a larger table while it is more than a quarter
             * full, a fresh key otherwise. */
            size_t cap = universe->integer_mask + 1u;
            bool grown = universe->integer_used > cap / 4u;
            if (!term_universe_integer_rebuild(
                    universe, grown ? cap * 2u : cap,
                    grown ? universe->integer_key
                          : cetta_placement_key_next()))
                return NULL;
            (void)term_universe_integer_page(universe, value, &vacancy, NULL);
        }
        page = calloc(1u, sizeof(*page));
        if (!page)
            goto allocation_failed;
        universe->integer_slots[vacancy] = (CettaIntegerInternSlot){
            .prefix = (uint64_t)value >> TERM_UNIVERSE_INTEGER_PAGE_BITS,
            .page = page};
        universe->integer_used++;
    }
    uint16_t offset = (uint64_t)value & (TERM_UNIVERSE_INTEGER_PAGE_SIZE - 1u);
    if (!page->dense && page->len >= TERM_UNIVERSE_INTEGER_DENSE_AT) {
        size_t *positions = calloc(TERM_UNIVERSE_INTEGER_PAGE_SIZE, sizeof(*positions));
        if (!positions)
            goto allocation_failed;
        for (uint16_t i = 0u; i < page->len; i++)
            positions[page->data.sparse[i].offset] = page->data.sparse[i].physical_plus_one;
        free(page->data.sparse);
        page->data.positions = positions;
        page->dense = true;
    }
    if (page->dense) {
        *position = offset;
        return page;
    }
    if (page->len == page->cap) {
        uint16_t cap = page->cap ? page->cap * 2u : 4u;
        CettaIntegerPageEntry *entries = realloc(page->data.sparse, cap * sizeof(*entries));
        if (!entries)
            goto allocation_failed;
        page->data.sparse = entries;
        page->cap = cap;
    }
    *position = hint_current && !page->dense
        ? hint->integer_position : term_universe_integer_sparse_position(page, offset);
    return page;
allocation_failed:
    term_universe_set_error(universe, TERM_UNIVERSE_ERROR_ALLOCATION_FAILED);
    return NULL;
}

static AtomId term_universe_lookup_record_at_probing(
                                             const TermUniverse *universe,
                                             const CettaTermHdr *hdr,
                                             const uint8_t *payload,
                                             size_t payload_len,
                                             uint32_t hslot,
                                             TermUniverseVacancy *vacancy) {
    if (vacancy) {
        *vacancy = (TermUniverseVacancy){.slot = SIZE_MAX};
        if (universe) {
            vacancy->mask = universe->intern_mask;
            vacancy->used = universe->intern_used;
            vacancy->format = term_universe_store_format(universe);
        }
    }
    if (!universe || !universe->intern_slots || !hdr)
        return CETTA_ATOM_ID_NONE;
    cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_TERM_UNIVERSE_LOOKUP);
    uint32_t h = hdr->hash32;
    uint32_t tag = term_universe_intern_tag(hslot);
    size_t width = term_universe_intern_width(universe);
    for (size_t probe = 0; probe <= universe->intern_mask; probe++) {
        size_t idx = term_universe_intern_index(
            tag, probe, universe->intern_mask, universe->intern_key);
        uint32_t have_tag = term_universe_intern_tag_at(
            universe->intern_slots, width, idx);
        if (have_tag == 0u) {
            if (vacancy)
                vacancy->slot = idx;
            TU_DIAG_LOOKUP_PROBES(
                (TermUniverse *)universe, probe + 1u);
            TU_DIAG_INC((TermUniverse *)universe, direct_lookup_misses);
            return CETTA_ATOM_ID_NONE;
        }
        if (have_tag != tag)
            continue;
        AtomId id = term_universe_intern_id_at(
            universe->intern_slots, width, idx);
        const CettaTermHdr *have_hdr = tu_hdr_held(universe, id);
        if (term_universe_entry_held(universe, id) && have_hdr &&
            have_hdr->hash32 == h &&
            term_universe_entry_eq_record(universe, id, hdr, payload,
                                          payload_len)) {
            cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_TERM_UNIVERSE_HIT);
            TU_DIAG_LOOKUP_PROBES(
                (TermUniverse *)universe, probe + 1u);
            TU_DIAG_INC((TermUniverse *)universe, direct_lookup_hits);
            return id;
        }
    }
    TU_DIAG_LOOKUP_PROBES(
        (TermUniverse *)universe, universe->intern_mask + 1u);
    TU_DIAG_INC((TermUniverse *)universe, direct_lookup_misses);
    return CETTA_ATOM_ID_NONE;
}

static AtomId term_universe_lookup_record_at(const TermUniverse *universe,
                                             const CettaTermHdr *hdr,
                                             const uint8_t *payload,
                                             size_t payload_len,
                                             uint32_t hslot,
                                             TermUniverseVacancy *vacancy) {
    TU_COLLECTION_PROBE_ENTER();
    AtomId id = term_universe_lookup_record_at_probing(
        universe, hdr, payload, payload_len, hslot, vacancy);
    TU_COLLECTION_PROBE_LEAVE();
    TU_COLLECTION_FOUND(universe, id);
    return id;
}

static AtomId term_universe_lookup_record_id(const TermUniverse *universe,
                                             const CettaTermHdr *hdr,
                                             const uint8_t *payload,
                                             size_t payload_len) {
    if (hdr && hdr->tag == ATOM_GROUNDED && hdr->subtag == GV_INT &&
        payload && payload_len == sizeof(int64_t))
        return term_universe_lookup_integer(
            universe, term_universe_load_i64(payload), NULL);
    return term_universe_lookup_record_at(
        universe, hdr, payload, payload_len,
        term_universe_coordinate(term_universe_record_slot_hash(
            universe, hdr, payload, payload_len)), NULL);
}

static bool term_universe_entry_eq_expr_ids(
        const TermUniverse *universe, AtomId id,
        const CettaTermHdr *want_hdr, const AtomId *child_ids,
        uint32_t arity) {
    const CettaTermHdr *have_hdr = tu_hdr_held(universe, id);
    if (!have_hdr || !want_hdr || have_hdr->tag != ATOM_EXPR ||
        have_hdr->tag != want_hdr->tag ||
        have_hdr->subtag != want_hdr->subtag ||
        have_hdr->arity_or_len != want_hdr->arity_or_len ||
        have_hdr->sym_or_head != want_hdr->sym_or_head ||
        have_hdr->aux32 != want_hdr->aux32 ||
        term_universe_aux_data(have_hdr) != arity) {
        return false;
    }
    const uint8_t *payload = term_universe_payload_held(universe, id);
    size_t width = term_universe_atom_id_storage_width_bytes(universe);
    if ((arity > 0u && (!payload || !child_ids)) || width == 0u)
        return false;
    for (uint32_t i = 0u; i < arity; i++) {
        if (term_universe_load_stored_atom_id(
                universe, payload + (size_t)i * width) != child_ids[i]) {
            return false;
        }
    }
    return true;
}

static AtomId term_universe_lookup_expr_id_from_ids_probing(
        const TermUniverse *universe, const CettaTermHdr *hdr,
        const AtomId *child_ids, uint32_t arity, uint32_t hslot,
        TermUniverseVacancy *vacancy) {
    if (vacancy) {
        *vacancy = (TermUniverseVacancy){.slot = SIZE_MAX};
        if (universe) {
            vacancy->mask = universe->intern_mask;
            vacancy->used = universe->intern_used;
            vacancy->format = term_universe_store_format(universe);
        }
    }
    if (!universe || !universe->intern_slots || !hdr ||
        (arity > 0u && !child_ids)) {
        return CETTA_ATOM_ID_NONE;
    }
    cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_TERM_UNIVERSE_LOOKUP);
    uint32_t tag = term_universe_intern_tag(hslot);
    size_t width = term_universe_intern_width(universe);
    for (size_t probe = 0u; probe <= universe->intern_mask; probe++) {
        size_t idx = term_universe_intern_index(
            tag, probe, universe->intern_mask, universe->intern_key);
        uint32_t have_tag = term_universe_intern_tag_at(
            universe->intern_slots, width, idx);
        if (have_tag == 0u) {
            if (vacancy)
                vacancy->slot = idx;
            TU_DIAG_LOOKUP_PROBES(
                (TermUniverse *)universe, probe + 1u);
            TU_DIAG_INC((TermUniverse *)universe, direct_lookup_misses);
            return CETTA_ATOM_ID_NONE;
        }
        if (have_tag != tag)
            continue;
        AtomId id = term_universe_intern_id_at(
            universe->intern_slots, width, idx);
        const CettaTermHdr *have_hdr = tu_hdr_held(universe, id);
        if (term_universe_entry_held(universe, id) && have_hdr &&
            have_hdr->hash32 == hdr->hash32 &&
            term_universe_entry_eq_expr_ids(
                universe, id, hdr, child_ids, arity)) {
            cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_TERM_UNIVERSE_HIT);
            TU_DIAG_LOOKUP_PROBES(
                (TermUniverse *)universe, probe + 1u);
            TU_DIAG_INC((TermUniverse *)universe, direct_lookup_hits);
            return id;
        }
    }
    TU_DIAG_LOOKUP_PROBES(
        (TermUniverse *)universe, universe->intern_mask + 1u);
    TU_DIAG_INC((TermUniverse *)universe, direct_lookup_misses);
    return CETTA_ATOM_ID_NONE;
}

static AtomId term_universe_lookup_expr_id_from_ids(
        const TermUniverse *universe, const CettaTermHdr *hdr,
        const AtomId *child_ids, uint32_t arity, uint32_t hslot,
        TermUniverseVacancy *vacancy) {
    TU_COLLECTION_PROBE_ENTER();
    AtomId id = term_universe_lookup_expr_id_from_ids_probing(
        universe, hdr, child_ids, arity, hslot, vacancy);
    TU_COLLECTION_PROBE_LEAVE();
    TU_COLLECTION_FOUND(universe, id);
    return id;
}

static bool term_universe_append_raw_record(TermUniverse *universe,
                                            const CettaTermHdr *hdr,
                                            const uint8_t *payload,
                                            size_t payload_len,
                                            TermEntry *out_entry) {
    if (!universe || !hdr || !out_entry)
        return false;
    if (payload_len > SIZE_MAX - sizeof(CettaTermHdr))
        return false;
    /* An entry keeps no length: a record's is its header's. */
    size_t header_payload_len = 0u;
    if (!term_universe_record_payload_len(universe, hdr, &header_payload_len) ||
        header_payload_len != payload_len)
        return false;
    size_t raw_len = sizeof(CettaTermHdr) + payload_len;
    if (raw_len > SIZE_MAX - (CETTA_TERM_ENTRY_ALIGN - 1u))
        return false;
    size_t total_len = term_universe_align_up(raw_len);
    if (total_len > UINT32_MAX)
        return false;
    /* A freed record of this size takes it; otherwise the pool's tail does. */
    size_t size_class = total_len / CETTA_TERM_ENTRY_ALIGN;
    size_t off = 0u;
    bool reused = false;
    if (size_class < TERM_UNIVERSE_RECORD_CLASSES &&
        universe->record_free[size_class] != 0u) {
        off = (size_t)(universe->record_free[size_class] - 1u);
        universe->record_free[size_class] =
            term_universe_load_u64(universe->blob_pool + off);
        universe->record_free_bytes -= total_len;
        reused = true;
    } else {
        off = term_universe_align_up(universe->blob_len);
        if (off > SIZE_MAX - total_len ||
            off / CETTA_TERM_ENTRY_ALIGN >= (size_t)CETTA_TERM_ENTRY_BLOB_NONE) {
            term_universe_set_error(universe,
                                    TERM_UNIVERSE_ERROR_STORAGE_TOO_LARGE);
            return false;
        }
        size_t needed = off + total_len;
        if (!term_universe_blob_reserve(universe, needed))
            return false;
        if (off > universe->blob_len)
            memset(universe->blob_pool + universe->blob_len, 0,
                   off - universe->blob_len);
    }
    uint8_t *dst = universe->blob_pool + off;
    memcpy(dst, hdr, sizeof(*hdr));
    if (payload_len != 0 && payload)
        memcpy(dst + sizeof(CettaTermHdr), payload, payload_len);
    /* The header and every payload byte have just been initialized.  Only
     * alignment padding needs zeroing, including for a reused record. */
    if (total_len > raw_len)
        memset(dst + raw_len, 0, total_len - raw_len);

    if (!reused)
        TU_PUBLISH(universe->blob_len, off + total_len);
    out_entry->record = (uint32_t)(off / CETTA_TERM_ENTRY_ALIGN);
    return true;
}

#if CETTA_PACK_NUMERALS
/* The original record has already missed an exact lookup. Publish
 * the same coordinate, which is independent of the slot selected
 * here. Promotion copies the handle inside the same universe. */
static AtomId store_integer_image(TermUniverse *u, const CettaTermHdr *hdr,
                                  const uint8_t *payload, uint32_t coordinate,
                                  TermUniverseVacancy *vacancy, const Atom *source,
                                  mpz_srcptr number) {
    TermUniverseFallbackImage *image = calloc(1u, sizeof(*image));
    if (!image) {
        term_universe_set_error(u, TERM_UNIVERSE_ERROR_ALLOCATION_FAILED);
        return CETTA_ATOM_ID_NONE;
    }
    atomic_init(&image->references, 1u);
    arena_init_detached(&image->syntax);
    arena_set_block_growth(&image->syntax, 256u);
    uint32_t bytes = term_universe_aux_data(hdr);
    /* A slot number is only a suggestion. The mutable directory is
     * observed under the same lock as insertion and may be recycled.
     * Sharing requires exact agreement of the retained magnitude. */
    size_t length = mpz_size(number);
    const mp_limb_t *words = mpz_limbs_read(number);
    unsigned bucket = (unsigned)(length ^ words[length - 1u] ^ words[length / 2u]) & 63u;
    TermUniverseFallbackSlots *slots = u->fallbacks;
    uint32_t prior = slots ? slots->integers[bucket] : 0u;
    TermUniverseFallbackImage *previous = prior && prior <= slots->len
        ? slots->slots[prior - 1u].image : NULL;
    if (!atom_bigint_is_compact(source))
        image->root = atom_bigint_try_compact(&image->syntax, number,
                                           previous ? previous->root : NULL);
    if (!image->root)
        image->root = source ? atom_bigint_copy(&image->syntax, source)
                             : integer_payload_read(&image->syntax, payload, bytes);
    if (!image->root) {
        term_universe_fallback_release(image);
        term_universe_set_error(u, TERM_UNIVERSE_ERROR_ALLOCATION_FAILED);
        return CETTA_ATOM_ID_NONE;
    }
    atom_hash_cache_adopt(image->root, hdr->hash32);
    image->bytes = sizeof(*image) + image->syntax.reserved_bytes + image->syntax.external_bytes;
    IntegerImage ref = {term_universe_fallback_insert(u, image), bytes};
    if (!ref.slot) {
        term_universe_fallback_release(image);
        term_universe_set_error(u, TERM_UNIVERSE_ERROR_ALLOCATION_FAILED);
        return CETTA_ATOM_ID_NONE;
    }
    CettaTermHdr handle = *hdr;
    handle.aux32 = term_universe_aux_make(sizeof(ref) - 1u, false);
    AtomId id = term_universe_insert_new_record(u, &handle,
        (const uint8_t *)&ref, sizeof ref, coordinate, vacancy);
    if (id == CETTA_ATOM_ID_NONE)
        term_universe_fallback_remove(u, ref.slot);
    else {
        image->id = id;
        u->fallbacks->integers[bucket] = ref.slot;
    }
    return id;
}
#endif

/* Intern a record, telling whether this call inserted it rather than
 * finding it stored. */
static AtomId term_universe_intern_record_noting(TermUniverse *universe,
                                                 const CettaTermHdr *hdr,
                                                 const uint8_t *payload,
                                                 size_t payload_len,
                                                 bool *inserted_out) {
    *inserted_out = false;
    if (!universe || !universe->persistent_arena || !hdr)
        return CETTA_ATOM_ID_NONE;

    bool integer = hdr->tag == ATOM_GROUNDED && hdr->subtag == GV_INT;
    uint32_t coordinate = integer ? hdr->hash32 : term_universe_coordinate(
        term_universe_record_slot_hash(universe, hdr, payload, payload_len));
    TermUniverseVacancy vacancy;
    AtomId existing = integer
        ? term_universe_lookup_integer(universe, term_universe_load_i64(payload), &vacancy)
        : term_universe_lookup_record_at(
            universe, hdr, payload, payload_len, coordinate, &vacancy);
    if (existing != CETTA_ATOM_ID_NONE)
        return existing;

    if (!term_universe_atom_id_capacity_available(universe))
        return CETTA_ATOM_ID_NONE;
    AtomId inserted = term_universe_insert_new_record(
        universe, hdr, payload, payload_len, coordinate, &vacancy);
    *inserted_out = inserted != CETTA_ATOM_ID_NONE;
    return inserted;
}

static AtomId term_universe_intern_record(TermUniverse *universe,
                                          const CettaTermHdr *hdr,
                                          const uint8_t *payload,
                                          size_t payload_len) {
    bool inserted;
    return term_universe_intern_record_noting(universe, hdr, payload,
                                              payload_len, &inserted);
}

static AtomId term_universe_insert_new_record(TermUniverse *universe,
                                              const CettaTermHdr *hdr,
                                              const uint8_t *payload,
                                              size_t payload_len,
                                              uint32_t coordinate,
                                              const TermUniverseVacancy *vacancy) {
    if (!universe || !universe->persistent_arena || !hdr)
        return CETTA_ATOM_ID_NONE;
    if (universe->free_slot_len == 0u &&
        !term_universe_reserve_entries(universe, universe->len + 1))
        return CETTA_ATOM_ID_NONE;

    bool integer = hdr->tag == ATOM_GROUNDED && hdr->subtag == GV_INT;
    uint16_t integer_position = 0u;
    CettaIntegerInternPage *integer_page = integer
        ? term_universe_integer_prepare(universe, term_universe_load_i64(payload),
                                        &integer_position, vacancy) : NULL;
    if (integer && !integer_page)
        return CETTA_ATOM_ID_NONE;
    size_t needed = universe->intern_slots ? (universe->intern_mask + 1) : 0;
    if (!integer && (needed == 0 || (universe->intern_used + 1) * 10 > needed * 7)) {
        size_t min_slots = 0;
        if (!term_universe_double_request(universe, needed, 1024,
                                          &min_slots) ||
            !term_universe_intern_reserve(universe, min_slots)) {
            return CETTA_ATOM_ID_NONE;
        }
    }

    TermEntry entry = {
        .record = CETTA_TERM_ENTRY_BLOB_NONE,
        .coordinate = coordinate,
    };
    if (!term_universe_append_raw_record(universe, hdr, payload, payload_len,
                                         &entry)) {
        return CETTA_ATOM_ID_NONE;
    }
    size_t record_bytes =
        term_universe_align_up(sizeof(CettaTermHdr) + payload_len);

    size_t physical_index = universe->len;
    bool reused = term_universe_take_free_slot(universe, &physical_index);
    AtomId id = term_universe_physical_index_to_atom_id(universe, physical_index);
    if (id == CETTA_ATOM_ID_NONE) {
        if (reused)
            term_universe_return_free_slot(universe, physical_index);
        term_universe_free_record_bytes(
            universe, term_universe_entry_offset(&entry),
            (uint32_t)record_bytes);
        return CETTA_ATOM_ID_NONE;
    }
    *tu_entry_mut(universe, physical_index) = entry;
    if (!reused)
        TU_PUBLISH(universe->len, universe->len + 1u);
    bool published = false;
    size_t width = term_universe_intern_width(universe);
    if (integer) {
        if (integer_page->dense) {
            integer_page->data.positions[integer_position] = physical_index + 1u;
            integer_page->len++;
        } else {
            memmove(integer_page->data.sparse + integer_position + 1u,
                    integer_page->data.sparse + integer_position,
                    (integer_page->len - integer_position) * sizeof(CettaIntegerPageEntry));
            integer_page->data.sparse[integer_position] = (CettaIntegerPageEntry){
                .offset = (uint64_t)term_universe_load_i64(payload) &
                    (TERM_UNIVERSE_INTEGER_PAGE_SIZE - 1u),
                .physical_plus_one = physical_index + 1u};
            integer_page->len++;
        }
        published = true;
    } else if (vacancy && vacancy->slot <= universe->intern_mask &&
        vacancy->mask == universe->intern_mask &&
        vacancy->used == universe->intern_used &&
        vacancy->format == term_universe_store_format(universe) &&
        term_universe_intern_tag_at(
            universe->intern_slots, width, vacancy->slot) == 0u) {
        term_universe_intern_store_pair(
            universe->intern_slots, width, vacancy->slot,
            term_universe_intern_tag(coordinate), id);
        universe->intern_used++;
        published = true;
    } else {
        published = term_universe_insert_stable_id(universe, id);
    }
    if (!published) {
        *tu_entry_mut(universe, physical_index) =
            (TermEntry){.record = CETTA_TERM_ENTRY_BLOB_NONE};
        (void)term_universe_set_decoded_at(universe, physical_index, NULL);
        if (reused)
            term_universe_return_free_slot(universe, physical_index);
        else
            TU_PUBLISH(universe->len, universe->len - 1u);
        term_universe_free_record_bytes(
            universe, term_universe_entry_offset(&entry),
            (uint32_t)record_bytes);
        return CETTA_ATOM_ID_NONE;
    }
    universe->live_entries++;
    if (universe->counting)
        term_universe_count_birth_record(universe, physical_index, hdr,
                                         payload);
    cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_TERM_UNIVERSE_INSERT);
    cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_TERM_UNIVERSE_BYTE_ENTRY);
    cetta_runtime_stats_add(CETTA_RUNTIME_COUNTER_TERM_UNIVERSE_BLOB_BYTES,
                            record_bytes);
    return id;
}

AtomKind term_universe_kind_unrecorded(const TermUniverse *universe,
                                       AtomId id) {
    const TermEntry *entry = term_universe_entry(universe, id);
    return (entry && term_universe_decoded_atom_at(universe, id)) ? term_universe_decoded_atom_at(universe, id)->kind
                                           : ATOM_SYMBOL;
}

CettaExprLen term_universe_arity_unrecorded(const TermUniverse *universe,
                                            AtomId id) {
    const TermEntry *entry = term_universe_entry(universe, id);
    return (entry && term_universe_decoded_atom_at(universe, id) &&
            term_universe_decoded_atom_at(universe, id)->kind == ATOM_EXPR)
               ? term_universe_decoded_atom_at(universe, id)->expr.len
               : 0u;
}

uint32_t tu_hash32(const TermUniverse *universe, AtomId id) {
    const CettaTermHdr *hdr = tu_hdr(universe, id);
    if (hdr)
        return hdr->hash32;
    const TermEntry *entry = term_universe_entry(universe, id);
    return (entry && term_universe_decoded_atom_at(universe, id)) ? atom_hash(term_universe_decoded_atom_at(universe, id)) : 0u;
}

SymbolId tu_sym(const TermUniverse *universe, AtomId id) {
    const CettaTermHdr *hdr = tu_hdr(universe, id);
    if (hdr) {
        if (hdr->tag == ATOM_SYMBOL ||
            (hdr->tag == ATOM_VAR &&
             hdr->subtag == CETTA_VAR_SPELLING_SYMBOL))
            return hdr->sym_or_head;
        return SYMBOL_ID_NONE;
    }
    const TermEntry *entry = term_universe_entry(universe, id);
    if (!entry || !term_universe_decoded_atom_at(universe, id))
        return SYMBOL_ID_NONE;
    return (term_universe_decoded_atom_at(universe, id)->kind == ATOM_SYMBOL ||
            term_universe_decoded_atom_at(universe, id)->kind == ATOM_VAR)
               ? atom_symbol_current_id(term_universe_decoded_atom_at(universe, id))
               : SYMBOL_ID_NONE;
}

VarId tu_var_id(const TermUniverse *universe, AtomId id) {
    const CettaTermHdr *hdr = tu_hdr(universe, id);
    if (hdr) {
        if (hdr->tag == ATOM_VAR)
            return term_universe_load_var_id(term_universe_payload(universe, id));
        return VAR_ID_NONE;
    }
    const TermEntry *entry = term_universe_entry(universe, id);
    return (entry && term_universe_decoded_atom_at(universe, id) &&
            term_universe_decoded_atom_at(universe, id)->kind == ATOM_VAR)
               ? term_universe_decoded_atom_at(universe, id)->var_id
               : VAR_ID_NONE;
}

static AtomId tu_var_name_key_id_locked(const TermUniverse *universe,
                                        AtomId id) {
    const CettaTermHdr *hdr = tu_hdr_held(universe, id);
    if (hdr && hdr->tag == ATOM_VAR &&
        hdr->subtag == CETTA_VAR_SPELLING_NAME_KEY) {
        const uint8_t *payload = term_universe_payload_held(universe, id);
        return payload
                   ? (AtomId)term_universe_load_u64(payload + TERM_UNIVERSE_VAR_ID_BYTES)
                   : CETTA_ATOM_ID_NONE;
    }
    Atom *decoded = term_universe_decoded_atom_at_held(universe, id);
    if (decoded && decoded->kind == ATOM_VAR && decoded->name_key) {
        return term_universe_lookup_stable_id(universe, decoded->name_key);
    }
    return CETTA_ATOM_ID_NONE;
}

AtomId tu_var_name_key_id(const TermUniverse *universe, AtomId id) {
    TU_SECTION(universe);
    return tu_var_name_key_id_locked(universe, id);
}

SymbolId term_universe_head_sym_unrecorded(const TermUniverse *universe,
                                           AtomId id) {
    const TermEntry *entry = term_universe_entry(universe, id);
    return (entry && term_universe_decoded_atom_at(universe, id))
               ? atom_head_symbol_id(term_universe_decoded_atom_at(universe, id))
               : SYMBOL_ID_NONE;
}

GroundedKind tu_ground_kind(const TermUniverse *universe, AtomId id) {
    const CettaTermHdr *hdr = tu_hdr(universe, id);
    if (hdr)
        return (GroundedKind)hdr->subtag;
    const TermEntry *entry = term_universe_entry(universe, id);
    return (entry && term_universe_decoded_atom_at(universe, id) &&
            term_universe_decoded_atom_at(universe, id)->kind == ATOM_GROUNDED)
               ? term_universe_decoded_atom_at(universe, id)->ground.gkind
               : GV_FOREIGN;
}

int64_t tu_int(const TermUniverse *universe, AtomId id) {
    const CettaTermHdr *hdr = tu_hdr(universe, id);
    if (hdr) {
        if (hdr->tag == ATOM_GROUNDED &&
            (GroundedKind)hdr->subtag == GV_INT) {
            return term_universe_load_i64(term_universe_payload(universe, id));
        }
        return 0;
    }
    const TermEntry *entry = term_universe_entry(universe, id);
    return (entry && term_universe_decoded_atom_at(universe, id) &&
            term_universe_decoded_atom_at(universe, id)->kind == ATOM_GROUNDED &&
            term_universe_decoded_atom_at(universe, id)->ground.gkind == GV_INT)
               ? term_universe_decoded_atom_at(universe, id)->ground.ival
               : 0;
}

double tu_float(const TermUniverse *universe, AtomId id) {
    const CettaTermHdr *hdr = tu_hdr(universe, id);
    if (hdr) {
        if (hdr->tag == ATOM_GROUNDED &&
            (GroundedKind)hdr->subtag == GV_FLOAT) {
            return term_universe_load_double(term_universe_payload(universe, id));
        }
        return 0.0;
    }
    const TermEntry *entry = term_universe_entry(universe, id);
    return (entry && term_universe_decoded_atom_at(universe, id) &&
            term_universe_decoded_atom_at(universe, id)->kind == ATOM_GROUNDED &&
            term_universe_decoded_atom_at(universe, id)->ground.gkind == GV_FLOAT)
               ? term_universe_decoded_atom_at(universe, id)->ground.fval
               : 0.0;
}

CettaExprLen tu_authored_arity(const TermUniverse *universe, AtomId id) {
    CettaExprLen arity = tu_arity(universe, id);
    if (arity < 3u || tu_kind(universe, id) != ATOM_EXPR)
        return arity;
    AtomId head = tu_child(universe, id, 0u);
    SymbolId sym = tu_kind(universe, head) == ATOM_SYMBOL
        ? tu_sym(universe, head) : SYMBOL_ID_NONE;
    if (!atom_prime_scope_metadata_shape(arity, sym))
        return arity;
    AtomId last = tu_child(universe, id, arity - 1u);
    if (tu_kind(universe, last) != ATOM_EXPR || tu_arity(universe, last) < 2u ||
        tu_internal_tag(universe, tu_child(universe, last, 0u)) !=
            (int64_t)CETTA_INTERNAL_TAG_PRIME_OWN)
        return arity;
    return arity - 1u;
}

int64_t tu_internal_tag(const TermUniverse *universe, AtomId id) {
    const CettaTermHdr *hdr = tu_hdr(universe, id);
    if (hdr)
        return (AtomKind)hdr->tag == ATOM_GROUNDED &&
                       (GroundedKind)hdr->subtag == GV_INTERNAL_TAG
                   ? (int64_t)term_universe_aux_data(hdr)
                   : 0;
    Atom *atom = term_universe_peek_atom(universe, id);
    return atom && atom->kind == ATOM_GROUNDED &&
                   atom->ground.gkind == GV_INTERNAL_TAG
               ? atom->ground.ival
               : 0;
}

bool tu_is_carrier(const TermUniverse *universe, AtomId id) {
    const CettaTermHdr *hdr = tu_hdr(universe, id);
    return hdr ? tu_hdr_is_carrier(universe, hdr)
               : atom_is_carrier(term_universe_peek_atom(universe, id));
}

PeTTaValueRepresentation tu_petta_value_representation(
    const TermUniverse *universe, AtomId id) {
    const CettaTermHdr *header = tu_hdr(universe, id);
    if ((header ? (AtomKind)header->tag : tu_kind(universe, id)) != ATOM_EXPR)
        return PETTA_VALUE_ORDINARY;
    CettaExprLen length = header
        ? (CettaExprLen)term_universe_aux_data(header) : tu_arity(universe, id);
    if (length != 2u && length != 3u)
        return PETTA_VALUE_ORDINARY;
    /* A recorded symbol head cannot be a private internal tag. Domain-based
     * callable identity is still checked below for ordinary symbol heads. */
    int64_t head = header && header->sym_or_head != SYMBOL_ID_NONE
        ? 0 : tu_internal_tag(universe, header
            ? tu_child_from_header(universe, header, 0u) : tu_child(universe, id, 0u));
    if ((length == 2u && head == CETTA_INTERNAL_TAG_PETTA_PROLOG_COMPOUND) ||
        (length == 3u && head == CETTA_INTERNAL_TAG_PETTA_PARTIAL))
        return PETTA_VALUE_COMPOUND;
    if (length == 3u) {
        if (head == CETTA_INTERNAL_TAG_PETTA_NULLARY_CALLABLE)
            return PETTA_VALUE_REGISTERED_CALLABLE;
        AtomId domain = header
            ? tu_child_from_header(universe, header, 1u) : tu_child(universe, id, 1u);
        /* A callable's identity is a pair headed by an internal tag, which
         * a pair whose header records a symbol head is not. */
        const CettaTermHdr *domain_header = tu_hdr(universe, domain);
        if (domain_header && domain_header->tag == ATOM_EXPR &&
            domain_header->sym_or_head != SYMBOL_ID_NONE)
            return PETTA_VALUE_ORDINARY;
        if (tu_kind(universe, domain) == ATOM_EXPR &&
            tu_arity(universe, domain) == 2u &&
            tu_internal_tag(universe, tu_child(universe, domain, 0u)) ==
                CETTA_INTERNAL_TAG_PETTA_CALLABLE_IDENTITY)
            return PETTA_VALUE_REGISTERED_CALLABLE;
    }
    return PETTA_VALUE_ORDINARY;
}

bool tu_bool(const TermUniverse *universe, AtomId id) {
    const CettaTermHdr *hdr = tu_hdr(universe, id);
    if (hdr) {
        if (hdr->tag == ATOM_GROUNDED &&
            (GroundedKind)hdr->subtag == GV_BOOL) {
            return term_universe_aux_data(hdr) != 0;
        }
        return false;
    }
    const TermEntry *entry = term_universe_entry(universe, id);
    return entry && term_universe_decoded_atom_at(universe, id) &&
           term_universe_decoded_atom_at(universe, id)->kind == ATOM_GROUNDED &&
           term_universe_decoded_atom_at(universe, id)->ground.gkind == GV_BOOL &&
           term_universe_decoded_atom_at(universe, id)->ground.bval;
}

const char *tu_string_cstr(const TermUniverse *universe, AtomId id) {
    const CettaTermHdr *hdr = tu_hdr(universe, id);
    if (hdr) {
        if (hdr->tag == ATOM_GROUNDED &&
            (GroundedKind)hdr->subtag == GV_STRING) {
            return (const char *)term_universe_payload(universe, id);
        }
        return NULL;
    }
    const TermEntry *entry = term_universe_entry(universe, id);
    return (entry && term_universe_decoded_atom_at(universe, id) &&
            term_universe_decoded_atom_at(universe, id)->kind == ATOM_GROUNDED &&
            term_universe_decoded_atom_at(universe, id)->ground.gkind == GV_STRING)
               ? term_universe_decoded_atom_at(universe, id)->ground.sval
               : NULL;
}

size_t tu_string_len(const TermUniverse *universe, AtomId id) {
    const CettaTermHdr *hdr = tu_hdr(universe, id);
    if (hdr) {
        if (hdr->tag == ATOM_GROUNDED &&
            (GroundedKind)hdr->subtag == GV_STRING)
            return term_universe_aux_data(hdr);
        return 0u;
    }
    const TermEntry *entry = term_universe_entry(universe, id);
    return (entry && term_universe_decoded_atom_at(universe, id) &&
            term_universe_decoded_atom_at(universe, id)->kind == ATOM_GROUNDED &&
            term_universe_decoded_atom_at(universe, id)->ground.gkind == GV_STRING)
               ? term_universe_decoded_atom_at(universe, id)->ground.slen
               : 0u;
}

const char *tu_bigint_cstr(const TermUniverse *universe, AtomId id) {
    const CettaTermHdr *hdr = tu_hdr(universe, id);
    if (hdr) {
        if (hdr->tag == ATOM_GROUNDED &&
            (GroundedKind)hdr->subtag == GV_BIGINT) {
#if CETTA_PACK_NUMERALS
            if (!hdr->arity_or_len)
                return atom_bigint_cstr(term_universe_get_atom(universe, id));
#endif
            return (const char *)term_universe_payload(universe, id);
        }
        return NULL;
    }
    const TermEntry *entry = term_universe_entry(universe, id);
    return (entry && term_universe_decoded_atom_at(universe, id) &&
            term_universe_decoded_atom_at(universe, id)->kind == ATOM_GROUNDED &&
            term_universe_decoded_atom_at(universe, id)->ground.gkind == GV_BIGINT)
               ? atom_bigint_cstr(term_universe_decoded_atom_at(universe, id))
               : NULL;
}

const char *tu_rational_cstr(const TermUniverse *universe, AtomId id) {
    const CettaTermHdr *hdr = tu_hdr(universe, id);
    if (hdr) {
        if (hdr->tag == ATOM_GROUNDED &&
            (GroundedKind)hdr->subtag == GV_RATIONAL) {
            return (const char *)term_universe_payload(universe, id);
        }
        return NULL;
    }
    const TermEntry *entry = term_universe_entry(universe, id);
    return (entry && term_universe_decoded_atom_at(universe, id) &&
            term_universe_decoded_atom_at(universe, id)->kind == ATOM_GROUNDED &&
            term_universe_decoded_atom_at(universe, id)->ground.gkind == GV_RATIONAL)
               ? atom_rational_cstr(term_universe_decoded_atom_at(universe, id))
               : NULL;
}

bool tu_has_vars(const TermUniverse *universe, AtomId id) {
    const CettaTermHdr *hdr = tu_hdr(universe, id);
    if (hdr)
        return term_universe_hdr_has_vars(hdr);
    const TermEntry *entry = term_universe_entry(universe, id);
    return entry && atom_has_vars(term_universe_decoded_atom_at(universe, id));
}

static int term_variable_base_id_compare(const void *left,
                                         const void *right) {
    uint64_t a = *(const uint64_t *)left;
    uint64_t b = *(const uint64_t *)right;
    return (a > b) - (a < b);
}

static size_t term_variable_support_slot(
    const AtomId *seen, size_t cap, AtomId key) {
    size_t mask = cap - 1u;
    size_t slot = (size_t)term_universe_index_mix(0u, key) & mask;
    while (seen[slot] != 0u && seen[slot] != key)
        slot = (slot + 1u) & mask;
    return slot;
}

static bool term_variable_support_visit(
    AtomId **seen, size_t *cap, size_t *len, AtomId id, bool *first) {
    AtomId key = id + 1u;
    size_t slot = term_variable_support_slot(*seen, *cap, key);
    *first = (*seen)[slot] == 0u;
    if (!*first)
        return true;
    if (*len >= *cap / 2u) {
        if (*cap > SIZE_MAX / 2u / sizeof(**seen))
            return false;
        size_t next_cap = *cap * 2u;
        AtomId *next = calloc(next_cap, sizeof(*next));
        if (!next)
            return false;
        for (size_t i = 0u; i < *cap; i++) {
            AtomId previous = (*seen)[i];
            if (previous != 0u)
                next[term_variable_support_slot(next, next_cap, previous)] = previous;
        }
        free(*seen);
        *seen = next;
        *cap = next_cap;
        slot = term_variable_support_slot(*seen, *cap, key);
    }
    (*seen)[slot] = key;
    (*len)++;
    return true;
}

static bool term_universe_variable_support_build(
    const TermUniverse *universe, AtomId root,
    CettaTermVariableSupport **out) {
    AtomId *work = NULL;
    size_t work_len = 0u;
    size_t work_cap = 0u;
    uint64_t *base_ids = NULL;
    size_t base_len = 0u;
    size_t base_cap = 0u;
    size_t seen_len = 0u, seen_cap = 64u;
    AtomId *seen = calloc(seen_cap, sizeof(*seen));
    *out = NULL;
    if (!seen)
        return false;

#define PUSH_VARIABLE_SUPPORT_ATOM(atom_id_)                                \
    do {                                                                    \
        if (work_len == work_cap) {                                         \
            size_t next_cap = work_cap ? work_cap * 2u : 16u;               \
            if (next_cap < work_cap ||                                      \
                next_cap > SIZE_MAX / sizeof(*work)) {                      \
                goto fail;                                                  \
            }                                                               \
            work = cetta_realloc(work, next_cap * sizeof(*work));           \
            if (!work)                                                      \
                goto fail;                                                  \
            work_cap = next_cap;                                            \
        }                                                                   \
        work[work_len++] = (atom_id_);                                      \
    } while (0)

    PUSH_VARIABLE_SUPPORT_ATOM(root);
    while (work_len > 0u) {
        AtomId id = work[--work_len];
        const CettaTermHdr *hdr = tu_hdr(universe, id);
        if (!hdr)
            goto fail;
        /* Support is a set. Read each open DAG node once, even when it
         * occurs under several paths from the stored root. */
        bool first;
        if (!term_variable_support_visit(&seen, &seen_cap, &seen_len, id, &first))
            goto fail;
        if (!first)
            continue;
        switch ((AtomKind)hdr->tag) {
        case ATOM_VAR:
            if (base_len == base_cap) {
                size_t next_cap = base_cap ? base_cap * 2u : 8u;
                if (next_cap < base_cap ||
                    next_cap > SIZE_MAX / sizeof(*base_ids)) {
                    goto fail;
                }
                base_ids = cetta_realloc(
                    base_ids, next_cap * sizeof(*base_ids));
                if (!base_ids)
                    goto fail;
                base_cap = next_cap;
            }
            base_ids[base_len++] = var_base_id(tu_var_id(universe, id));
            break;
        case ATOM_EXPR: {
            CettaExprLen arity = tu_arity(universe, id);
            for (CettaExprIndex i = 0u; i < arity; i++) {
                AtomId child = tu_child(universe, id, i);
                if (child == CETTA_ATOM_ID_NONE)
                    goto fail;
                if (tu_has_vars(universe, child))
                    PUSH_VARIABLE_SUPPORT_ATOM(child);
            }
            break;
        }
        case ATOM_SYMBOL:
        case ATOM_GROUNDED:
            break;
        }
    }
    free(work);
    work = NULL;
    free(seen);
    seen = NULL;
    if (base_len == 0u) {
        free(base_ids);
        return true;
    }

    qsort(base_ids, base_len, sizeof(*base_ids),
          term_variable_base_id_compare);
    size_t unique_len = 1u;
    for (size_t i = 1u; i < base_len; i++) {
        if (base_ids[i] != base_ids[unique_len - 1u])
            base_ids[unique_len++] = base_ids[i];
    }
    if (unique_len > UINT32_MAX)
        goto fail;

    uint64_t spread =
        (uint64_t)base_ids[unique_len - 1u] - (uint64_t)base_ids[0];
    bool dense = spread < 64u;
    size_t sparse_bytes = dense ? 0u : unique_len * sizeof(*base_ids);
    if (sparse_bytes > SIZE_MAX - sizeof(CettaTermVariableSupport))
        goto fail;
    CettaTermVariableSupport *support =
        cetta_malloc(sizeof(*support) + sparse_bytes);
    if (!support)
        goto fail;
    support->count = (uint32_t)unique_len;
    /* Each variable record was visited once, even in a shared subterm. */
    support->shared_base = unique_len != base_len;
    support->first_base_id = base_ids[0];
    support->representation = dense
        ? CETTA_TERM_VARIABLE_SUPPORT_DENSE64
        : CETTA_TERM_VARIABLE_SUPPORT_SPARSE64;
    support->dense_mask = 0u;
    if (dense) {
        for (size_t i = 0u; i < unique_len; i++) {
            uint32_t offset = (uint32_t)(base_ids[i] - support->first_base_id);
            support->dense_mask |= UINT64_C(1) << offset;
        }
    } else {
        memcpy(support->sparse_base_ids, base_ids, sparse_bytes);
    }
    free(base_ids);
    *out = support;
    return true;

fail:
    free(seen);
    free(work);
    free(base_ids);
    return false;
#undef PUSH_VARIABLE_SUPPORT_ATOM
}

bool term_universe_variable_support(
    TermUniverse *universe, AtomId id,
    const CettaTermVariableSupport **out) {
    size_t physical_index = 0u;
    if (!universe || !out ||
        !term_universe_atom_id_to_physical_index(
            universe, id, &physical_index)) {
        return false;
    }
    *out = NULL;
    if (!tu_has_vars(universe, id))
        return true;

    size_t block_index = physical_index / CETTA_TERM_VARIABLE_SUPPORT_BLOCK_SIZE;
    size_t slot_index = physical_index % CETTA_TERM_VARIABLE_SUPPORT_BLOCK_SIZE;
    if (block_index >= TU_LOAD(universe->variable_support_block_cap))
        return false;
    _Atomic(CettaTermVariableSupportBlock *) *blocks =
        TU_LOAD(universe->variable_support_blocks);
    if (!blocks)
        return false;
    CettaTermVariableSupportBlock *block = atomic_load_explicit(
        &blocks[block_index], memory_order_acquire);
    if (!block) {
        CettaTermVariableSupportBlock *candidate =
            cetta_malloc(sizeof(*candidate));
        if (!candidate)
            return false;
        for (size_t i = 0u;
             i < CETTA_TERM_VARIABLE_SUPPORT_BLOCK_SIZE; i++) {
            atomic_init(&candidate->slots[i], NULL);
        }
        CettaTermVariableSupportBlock *expected_block = NULL;
        if (!atomic_compare_exchange_strong_explicit(
                &blocks[block_index],
                &expected_block, candidate, memory_order_release,
                memory_order_acquire)) {
            free(candidate);
            block = expected_block;
        } else {
            block = candidate;
        }
    }
    CettaTermVariableSupport *cached = atomic_load_explicit(
        &block->slots[slot_index], memory_order_acquire);
    if (cached) {
        *out = cached;
        return true;
    }

    CettaTermVariableSupport *computed = NULL;
    if (!term_universe_variable_support_build(
            universe, id, &computed) || !computed) {
        return false;
    }
    CettaTermVariableSupport *expected = NULL;
    if (!atomic_compare_exchange_strong_explicit(
            &block->slots[slot_index],
            &expected, computed, memory_order_release,
            memory_order_acquire)) {
        free(computed);
        computed = expected;
    }
    *out = computed;
    return true;
}

bool term_universe_needs_frame_slots(const TermUniverse *universe, AtomId id) {
    if (!universe || id == CETTA_ATOM_ID_NONE)
        return false;
    TU_SECTION(universe);
    if (!tu_has_vars(universe, id)) return false;
    /* An image can carry captures of its own. For encoded rows, the
     * spelling of the variable determines its scope, even if its issuing
     * activation no longer has a live handle. */
    if (!tu_hdr_held(universe, id)) return true;
    if (!universe->has_frame_variables) return false;
    const CettaTermVariableSupport *support = NULL;
    return !term_universe_variable_support((TermUniverse *)universe, id, &support) ||
           (support && support->shared_base);
}

static AtomId tu_intern_symbol_locked(TermUniverse *universe, SymbolId sym_id) {
    CettaTermHdr hdr = {0};
    hdr.tag = (uint8_t)ATOM_SYMBOL;
    hdr.sym_or_head = sym_id;
    hdr.aux32 = term_universe_aux_make(0u, false);
    hdr.hash32 = term_universe_hash_symbol_id(sym_id);
    TU_DIAG_INC(universe, direct_constructor_leaf_hits);
    return term_universe_intern_record(universe, &hdr, NULL, 0u);
}

AtomId tu_intern_symbol(TermUniverse *universe, SymbolId sym_id) {
    TU_SECTION(universe);
    return tu_intern_symbol_locked(universe, sym_id);
}

static void term_universe_note_variable(TermUniverse *universe, VarId var_id) {
    CettaFrameIdentity frame = var_epoch_suffix(var_id);
    if (cetta_frame_identity_is_none(frame)) return;
    universe->has_frame_variables = true;
    (void)cetta_frame_identity_scope_retain(&universe->frame_identities, frame);
}

static AtomId tu_intern_var_locked(TermUniverse *universe, SymbolId sym_id,
                                   VarId var_id) {
    CettaTermHdr hdr = {0};
    uint8_t payload[TERM_UNIVERSE_VAR_ID_BYTES] = {0};
    hdr.tag = (uint8_t)ATOM_VAR;
    hdr.sym_or_head = sym_id;
    hdr.aux32 = term_universe_aux_make(0u, true);
    hdr.hash32 = term_universe_hash_var_id(var_id);
    term_universe_store_var_id(payload, var_id);
    TU_DIAG_INC(universe, direct_constructor_leaf_hits);
    bool inserted;
    AtomId result = term_universe_intern_record_noting(
        universe, &hdr, payload, sizeof(payload), &inserted);
    /* The stored record spells the epoch, so the universe holds it live for
     * as long as the record; finding the record again needs no new hold. */
    if (inserted) term_universe_note_variable(universe, var_id);
    return result;
}

AtomId tu_intern_var(TermUniverse *universe, SymbolId sym_id, VarId var_id) {
    TU_SECTION(universe);
    return tu_intern_var_locked(universe, sym_id, var_id);
}

static AtomId tu_intern_named_var_locked(TermUniverse *universe,
                                         AtomId name_key_id, VarId var_id) {
    if (!universe || name_key_id == CETTA_ATOM_ID_NONE ||
        !term_universe_entry_held(universe, name_key_id) ||
        tu_has_vars(universe, name_key_id)) {
        return CETTA_ATOM_ID_NONE;
    }
    CettaTermHdr hdr = {0};
    uint8_t payload[TERM_UNIVERSE_VAR_ID_BYTES + sizeof(uint64_t)] = {0};
    hdr.tag = (uint8_t)ATOM_VAR;
    hdr.subtag = (uint8_t)CETTA_VAR_SPELLING_NAME_KEY;
    hdr.sym_or_head = SYMBOL_ID_NONE;
    hdr.aux32 = term_universe_aux_make(0u, true);
    hdr.hash32 = term_universe_hash_var_id(var_id);
    term_universe_store_var_id(payload, var_id);
    term_universe_store_u64(payload + TERM_UNIVERSE_VAR_ID_BYTES, name_key_id);
    TU_DIAG_INC(universe, direct_constructor_leaf_hits);
    bool inserted;
    AtomId result = term_universe_intern_record_noting(
        universe, &hdr, payload, sizeof(payload), &inserted);
    /* The stored record spells the epoch, so the universe holds it live for
     * as long as the record; finding the record again needs no new hold. */
    if (inserted) term_universe_note_variable(universe, var_id);
    return result;
}

AtomId tu_intern_named_var(TermUniverse *universe, AtomId name_key_id,
                           VarId var_id) {
    TU_SECTION(universe);
    return tu_intern_named_var_locked(universe, name_key_id, var_id);
}

static AtomId tu_intern_int_locked(TermUniverse *universe, int64_t value) {
    enum { TERM_UNIVERSE_SMALL_INT_CACHE = 256 };
    static _Thread_local struct {
        uint64_t instance_id;
        uint64_t storage_epoch;
        uint64_t collection_epoch;
        AtomId ids[TERM_UNIVERSE_SMALL_INT_CACHE];
    } small_ints;
    CettaTermHdr hdr = {0};
    uint8_t payload[sizeof(int64_t)] = {0};
    AtomId id;
    if (!universe)
        return CETTA_ATOM_ID_NONE;
    if (value >= 0 && value < TERM_UNIVERSE_SMALL_INT_CACHE) {
        if (small_ints.instance_id != universe->instance_id ||
            small_ints.storage_epoch != universe->storage_epoch ||
            small_ints.collection_epoch != universe->collection_epoch) {
            for (size_t i = 0; i < TERM_UNIVERSE_SMALL_INT_CACHE; i++)
                small_ints.ids[i] = CETTA_ATOM_ID_NONE;
            small_ints.instance_id = universe->instance_id;
            small_ints.storage_epoch = universe->storage_epoch;
            small_ints.collection_epoch = universe->collection_epoch;
        }
        if (small_ints.ids[value] != CETTA_ATOM_ID_NONE)
            return small_ints.ids[value];
    }
    hdr.tag = (uint8_t)ATOM_GROUNDED;
    hdr.subtag = (uint8_t)GV_INT;
    hdr.aux32 = term_universe_aux_make(0u, false);
    hdr.hash32 = term_universe_hash_int_value(value);
    term_universe_store_i64(payload, value);
    TU_DIAG_INC(universe, direct_constructor_leaf_hits);
    id = term_universe_intern_record(universe, &hdr, payload,
                                     sizeof(payload));
    if (id != CETTA_ATOM_ID_NONE &&
        value >= 0 && value < TERM_UNIVERSE_SMALL_INT_CACHE &&
        small_ints.instance_id == universe->instance_id &&
        small_ints.storage_epoch == universe->storage_epoch &&
        small_ints.collection_epoch == universe->collection_epoch) {
        small_ints.ids[value] = id;
    }
    return id;
}

AtomId tu_intern_int(TermUniverse *universe, int64_t value) {
    TU_SECTION(universe);
    return tu_intern_int_locked(universe, value);
}

AtomId tu_lookup_int(const TermUniverse *universe, int64_t value) {
    if (!universe)
        return CETTA_ATOM_ID_NONE;
    TU_SECTION(universe);
    return term_universe_lookup_integer(universe, value, NULL);
}

/* Integer positions are independent of the encoded AtomId width. Batch
 * reservation and prefetching preserve scalar constructor identity and order. */
bool tu_intern_ints(TermUniverse *universe, const int64_t *values,
                    size_t count, AtomId *ids) {
    TU_SECTION(universe);
    enum { WINDOW = 32 };
    if (!universe || !universe->persistent_arena ||
        (count && (!values || !ids)))
        return false;
    for (size_t first = 0u; first < count;) {
        size_t length = count - first < WINDOW ? count - first : WINDOW;
        if (!term_universe_integer_reserve(universe, length))
            return false;
        for (size_t i = 0u; i < length; i++) {
            size_t home = term_universe_integer_home(
                universe,
                (uint64_t)values[first + i] >> TERM_UNIVERSE_INTEGER_PAGE_BITS);
            __builtin_prefetch(&universe->integer_slots[home], 1, 1);
        }
        for (size_t i = 0u; i < length; i++) {
            ids[first + i] = tu_intern_int_locked(universe, values[first + i]);
            if (ids[first + i] == CETTA_ATOM_ID_NONE)
                return false;
        }
        first += length;
    }
    return true;
}

/* A grounded leaf's record is built once, for interning and for lookup
 * alike: a lookup finds a leaf under the header, payload and slot it was
 * interned under. */
static AtomId term_universe_leaf_record(TermUniverse *universe,
                                        const CettaTermHdr *hdr,
                                        const uint8_t *payload,
                                        size_t payload_len, bool insert) {
    if (!insert)
        return term_universe_lookup_record_id(universe, hdr, payload,
                                              payload_len);
    TU_DIAG_INC(universe, direct_constructor_leaf_hits);
    return term_universe_intern_record(universe, hdr, payload, payload_len);
}

static AtomId term_universe_float_record(TermUniverse *universe,
                                         double value, bool insert) {
    CettaTermHdr hdr = {0};
    uint8_t payload[sizeof(double)] = {0};
    hdr.tag = (uint8_t)ATOM_GROUNDED;
    hdr.subtag = (uint8_t)GV_FLOAT;
    hdr.aux32 = term_universe_aux_make(0u, false);
    hdr.hash32 = term_universe_hash_float_value(value);
    term_universe_store_double(payload, value);
    return term_universe_leaf_record(universe, &hdr, payload,
                                     sizeof(payload), insert);
}

AtomId tu_intern_float(TermUniverse *universe, double value) {
    TU_SECTION(universe);
    return term_universe_float_record(universe, value, true);
}

static AtomId term_universe_bool_record(TermUniverse *universe, bool value,
                                        bool insert) {
    CettaTermHdr hdr = {0};
    hdr.tag = (uint8_t)ATOM_GROUNDED;
    hdr.subtag = (uint8_t)GV_BOOL;
    hdr.aux32 = term_universe_aux_make(value ? 1u : 0u, false);
    hdr.hash32 = term_universe_hash_bool_value(value);
    return term_universe_leaf_record(universe, &hdr, NULL, 0u, insert);
}

AtomId tu_intern_bool(TermUniverse *universe, bool value) {
    TU_SECTION(universe);
    return term_universe_bool_record(universe, value, true);
}

/* Admit immutable structural tags under atom.h's retention judgment. */
static AtomId term_universe_stable_tag_record(TermUniverse *universe,
                                              int64_t tag, bool insert) {
    if (!cetta_internal_tag_is_term_stable(tag))
        return CETTA_ATOM_ID_NONE;
    CettaTermHdr hdr = {0};
    hdr.tag = (uint8_t)ATOM_GROUNDED;
    hdr.subtag = (uint8_t)GV_INTERNAL_TAG;
    hdr.aux32 = term_universe_aux_make((uint32_t)tag, false);
    hdr.hash32 = term_universe_hash_list_tag_value(tag);
    return term_universe_leaf_record(universe, &hdr, NULL, 0u, insert);
}

AtomId tu_intern_stable_tag(TermUniverse *universe, int64_t tag) {
    TU_SECTION(universe);
    return term_universe_stable_tag_record(universe, tag, true);
}

static AtomId term_universe_string_record(TermUniverse *universe,
                                          const char *bytes, size_t len_sz,
                                          bool insert) {
    if (!bytes || len_sz > CETTA_STRING_BYTES_MAX)
        return CETTA_ATOM_ID_NONE;
    uint32_t len = (uint32_t)len_sz;
    CettaTermHdr hdr = {0};
    hdr.tag = (uint8_t)ATOM_GROUNDED;
    hdr.subtag = (uint8_t)GV_STRING;
    hdr.arity_or_len = len > UINT16_MAX ? UINT16_MAX : (uint16_t)len;
    hdr.aux32 = term_universe_aux_make(len, false);
    hdr.hash32 = term_universe_hash_string_bytes(bytes, len);
    /* The payload is the bytes and a NUL kept for C interoperation. */
    uint8_t stack_payload[256];
    uint8_t *payload = len + 1u <= sizeof stack_payload
        ? stack_payload
        : malloc((size_t)len + 1u);
    if (!payload)
        return CETTA_ATOM_ID_NONE;
    memcpy(payload, bytes, len);
    payload[len] = 0u;
    AtomId id = term_universe_leaf_record(universe, &hdr, payload, len + 1u,
                                          insert);
    if (payload != stack_payload)
        free(payload);
    return id;
}

AtomId tu_intern_string_n(TermUniverse *universe, const char *bytes,
                          size_t len_sz) {
    TU_SECTION(universe);
    return term_universe_string_record(universe, bytes, len_sz, true);
}

AtomId tu_intern_string(TermUniverse *universe, const char *value) {
    TU_SECTION(universe);
    if (!value)
        return CETTA_ATOM_ID_NONE;
    return term_universe_string_record(universe, value, strlen(value), true);
}

#if CETTA_PACK_NUMERALS
/* Decimal records have a positive spelling length. A zero length
 * tag queries by one sign byte and the full little-endian magnitude.
 * A stored copy uses either that payload or an IntegerImage. Both
 * forms keep the same record extent rule and intern coordinate. */
static AtomId term_universe_bigint_magnitude(TermUniverse *universe,
                                             mpz_srcptr n, size_t bytes, bool insert,
                                             const Atom *source) {
    if (bytes > CETTA_TERM_HDR_DATA_MASK) return CETTA_ATOM_ID_NONE;
    uint8_t *payload = cetta_malloc(bytes + 1u);
    if (!payload) return CETTA_ATOM_ID_NONE;
    payload[0] = (uint8_t)(mpz_sgn(n) < 0);
    memcpy(payload + 1, integer_magnitude(n), bytes);
    CettaTermHdr hdr = {.tag = ATOM_GROUNDED, .subtag = GV_BIGINT};
    hdr.aux32 = term_universe_aux_make((uint32_t)bytes, false);
    uint32_t h = term_universe_hash_mix(5381u, ATOM_GROUNDED);
    h = term_universe_hash_mix(h, GV_BIGINT);
    hdr.hash32 = ATOM_HASH_SPELL(integer_magnitude_mix(h, n, bytes));
    AtomId id;
    if (insert && bytes >= CETTA_BIGINT_SHARED_BYTES) {
        TU_DIAG_INC(universe, direct_constructor_leaf_hits);
        uint32_t coordinate = term_universe_coordinate(term_universe_record_slot_hash(
            universe, &hdr, payload, bytes + 1u));
        TermUniverseVacancy vacancy;
        id = term_universe_lookup_record_at(universe, &hdr, payload,
                                            bytes + 1u, coordinate, &vacancy);
        if (id == CETTA_ATOM_ID_NONE && universe->persistent_arena &&
            term_universe_atom_id_capacity_available(universe))
            id = store_integer_image(universe, &hdr, payload, coordinate, &vacancy, source, n);
    } else {
        id = term_universe_leaf_record(universe, &hdr, payload, bytes + 1u, insert);
    }
    free(payload);
    return id;
}
#endif

/* A typed integer already has a canonical spelling. External text still
 * enters through tu_intern_bigint, and small values share the int64 table. */
static AtomId term_universe_bigint_record(TermUniverse *universe,
                                          const char *canonical, bool insert) {
    if (!canonical)
        return CETTA_ATOM_ID_NONE;
    size_t length = strlen(canonical);
    if (length > (size_t)UINT32_MAX - 1u)
        return CETTA_ATOM_ID_NONE;
    int64_t small = 0;
#if CETTA_PACK_NUMERALS
    if (length >= CETTA_PACK_MIN_TEXT) {
        mpz_t number;
        mpz_init_set_str(number, canonical, 10);
        size_t bytes = integer_payload_size(number);
        AtomId id = bytes ? term_universe_bigint_magnitude(universe, number, bytes, insert, NULL)
                          : CETTA_ATOM_ID_NONE;
        mpz_clear(number);
        if (bytes) return id;
    }
#endif
    if (length <= sizeof("-9223372036854775808") - 1u &&
        cetta_bigint_text_fits_i64(canonical, &small))
        return insert ? tu_intern_int_locked(universe, small)
                      : term_universe_lookup_integer(universe, small, NULL);
    uint32_t len = (uint32_t)length;
    CettaTermHdr hdr = {0};
    hdr.tag = (uint8_t)ATOM_GROUNDED;
    hdr.subtag = (uint8_t)GV_BIGINT;
    hdr.arity_or_len = len > UINT16_MAX ? UINT16_MAX : (uint16_t)len;
    hdr.aux32 = term_universe_aux_make(len, false);
    hdr.hash32 = term_universe_hash_bigint_value(canonical);
    return term_universe_leaf_record(universe, &hdr, (const uint8_t *)canonical,
                                     len + 1u, insert);
}

static AtomId term_universe_bigint_atom(TermUniverse *universe, const Atom *value, bool insert) {
#if CETTA_PACK_NUMERALS
    if (atom_bigint_is_compact(value)) {
        mpz_t expanded;
        mpz_init(expanded);
        AtomId id = atom_bigint_get_mpz(value, expanded)
            ? term_universe_bigint_magnitude(universe, expanded,
                                            integer_payload_size(expanded), insert, value)
            : CETTA_ATOM_ID_NONE;
        mpz_clear(expanded);
        return id;
    }
    mpz_srcptr number = atom_bigint_mpz_view(value);
    size_t bytes = integer_payload_size(number);
    if (bytes) return term_universe_bigint_magnitude(universe, number, bytes, insert, value);
#endif
    return term_universe_bigint_record(universe, atom_bigint_cstr(value), insert);
}

AtomId tu_intern_bigint(TermUniverse *universe, const char *value) {
    TU_SECTION(universe);
    char *canonical = cetta_bigint_canonicalize_owned(value);
    AtomId id = term_universe_bigint_record(universe, canonical, true);
    free(canonical);
    return id;
}

static AtomId term_universe_rational_record(TermUniverse *universe,
                                            const char *value, bool insert) {
    if (!value)
        return CETTA_ATOM_ID_NONE;
    char *canonical = cetta_rational_canonicalize_owned(value);
    if (!canonical)
        return CETTA_ATOM_ID_NONE;
    char *slash = strchr(canonical, '/');
    if (slash && strcmp(slash + 1, "1") == 0) {
        *slash = '\0';
        AtomId id = term_universe_bigint_record(universe, canonical, insert);
        free(canonical);
        return id;
    }
    size_t len_sz = strlen(canonical);
    if (len_sz > (size_t)UINT32_MAX - 1u) {
        free(canonical);
        return CETTA_ATOM_ID_NONE;
    }
    uint32_t len = (uint32_t)len_sz;
    CettaTermHdr hdr = {0};
    hdr.tag = (uint8_t)ATOM_GROUNDED;
    hdr.subtag = (uint8_t)GV_RATIONAL;
    hdr.arity_or_len = len > UINT16_MAX ? UINT16_MAX : (uint16_t)len;
    hdr.aux32 = term_universe_aux_make(len, false);
    hdr.hash32 = term_universe_hash_rational_value(canonical);
    AtomId id = term_universe_leaf_record(universe, &hdr,
                                          (const uint8_t *)canonical,
                                          len + 1u, insert);
    free(canonical);
    return id;
}

AtomId tu_intern_rational(TermUniverse *universe, const char *value) {
    TU_SECTION(universe);
    return term_universe_rational_record(universe, value, true);
}

/* The list [elems...], or [elems... | rest] when rest is not
 * CETTA_ATOM_ID_NONE: [x... | [y...]] is [x..., y...] and
 * [x... | [y... | r]] is [x..., y... | r]. */
AtomId tu_list_from_ids(TermUniverse *universe, const AtomId *elems,
                        CettaExprLen elem_len, AtomId rest) {
    TU_SECTION(universe);
    int64_t tag = CETTA_INTERNAL_TAG_LIST;
    /* The rest's own elements, when it is a list or list pattern to splice. */
    CettaExprLen spliced = 0u;
    CettaExprLen len;
    AtomId *children;
    AtomId result;

    if (!universe || (elem_len > 0u && !elems))
        return CETTA_ATOM_ID_NONE;
    if (rest != CETTA_ATOM_ID_NONE) {
        tag = CETTA_INTERNAL_TAG_LIST_REST;
        if (tu_kind(universe, rest) == ATOM_EXPR &&
            tu_arity(universe, rest) > 0u) {
            int64_t rest_tag = tu_internal_tag(
                universe, tu_child(universe, rest, 0u));
            if (cetta_internal_tag_is_list(rest_tag)) {
                tag = rest_tag;
                spliced = tu_arity(universe, rest) - 1u;
            }
        }
    }
    len = 1u + elem_len +
          (rest == CETTA_ATOM_ID_NONE ? 0u
           : tag == CETTA_INTERNAL_TAG_LIST_REST && spliced == 0u ? 1u
           : spliced);
    if (!cetta_expr_len_mul_fits_size(len, sizeof(*children)))
        return CETTA_ATOM_ID_NONE;
    children = cetta_malloc((size_t)len * sizeof(*children));
    children[0] = term_universe_stable_tag_record(universe, tag, true);
    for (CettaExprIndex i = 0u; i < elem_len; i++)
        children[1u + i] = elems[i];
    if (spliced > 0u) {
        for (CettaExprIndex i = 0u; i < spliced; i++)
            children[1u + elem_len + i] = tu_child(universe, rest, 1u + i);
    } else if (rest != CETTA_ATOM_ID_NONE &&
               tag == CETTA_INTERNAL_TAG_LIST_REST) {
        children[1u + elem_len] = rest;
    }
    result = children[0] == CETTA_ATOM_ID_NONE
        ? CETTA_ATOM_ID_NONE
        : tu_expr_from_ids_locked(universe, children, len);
    free(children);
    return result;
}

AtomId tu_braces_from_ids(TermUniverse *universe, const AtomId *elems,
                          CettaExprLen elem_len) {
    if (!universe || (elem_len > 0u && !elems) ||
        !cetta_expr_len_mul_fits_size(elem_len + 1u, sizeof(AtomId)))
        return CETTA_ATOM_ID_NONE;
    AtomId *children = cetta_malloc(((size_t)elem_len + 1u) * sizeof(*children));
    children[0] = tu_intern_stable_tag(universe,
                                       CETTA_INTERNAL_TAG_PRIME_BRACES);
    for (CettaExprIndex i = 0u; i < elem_len; i++)
        children[1u + i] = elems[i];
    AtomId result = children[0] == CETTA_ATOM_ID_NONE
        ? CETTA_ATOM_ID_NONE
        : tu_expr_from_ids(universe, children, elem_len + 1u);
    free(children);
    return result;
}

/* Derive the expression header in one walk over its children's headers.
 * This copies metadata: no borrowed blob pointer survives admission. */
static inline bool term_universe_prepare_expr(const TermUniverse *universe,
                                              const AtomId *child_ids, uint32_t arity,
                                              CettaTermHdr *hdr, uint32_t *coordinate) {
    bool has_vars = false;
    SymbolId head_sym = SYMBOL_ID_NONE;
    uint32_t hash = term_universe_hash_mix(5381u, (uint32_t)ATOM_EXPR);
    hash = term_universe_hash_mix(hash, arity);
    hash = term_universe_hash_mix(hash, 0u);
    for (uint32_t i = 0u; i < arity; i++) {
        const CettaTermHdr *child = tu_hdr_held(universe, child_ids[i]);
        if (!child)
            return false;
        has_vars |= term_universe_hdr_has_vars(child);
        hash = term_universe_hash_mix(hash, child->hash32);
        if (i == 0u && child->tag == ATOM_SYMBOL)
            head_sym = child->sym_or_head;
    }
    *hdr = (CettaTermHdr){0};
    hdr->tag = (uint8_t)ATOM_EXPR;
    hdr->arity_or_len = arity > UINT16_MAX ? UINT16_MAX : (uint16_t)arity;
    hdr->sym_or_head = head_sym;
    hdr->aux32 = term_universe_aux_make(arity, has_vars);
    hdr->hash32 = ATOM_HASH_SPELL(atom_hash_expr_finish(hash));
    *coordinate = term_universe_coordinate(
        term_universe_expr_ids_slot_hash(hdr, child_ids, arity));
    return true;
}

static AtomId term_universe_admit_expr(TermUniverse *universe,
                                       const AtomId *child_ids, uint32_t arity32,
                                       const CettaTermHdr *hdr,
                                       uint32_t coordinate) {
    TU_DIAG_INC(universe, direct_constructor_expr_hits);
    TermUniverseVacancy vacancy;
    AtomId id = term_universe_lookup_expr_id_from_ids(
        universe, hdr, child_ids, arity32, coordinate, &vacancy);
    if (id != CETTA_ATOM_ID_NONE)
        return id;
    if (!term_universe_atom_id_capacity_available(universe))
        return CETTA_ATOM_ID_NONE;

    enum { TERM_UNIVERSE_INLINE_EXPR_PAYLOAD = 64 };
    uint8_t inline_payload[TERM_UNIVERSE_INLINE_EXPR_PAYLOAD];
    uint8_t *payload = NULL;
    bool heap_payload = false;
    size_t atom_id_width = term_universe_atom_id_storage_width_bytes(universe);
    size_t payload_len = 0;
    TermUniverseStoreFormat encoded_format = term_universe_store_format(universe);
    if (arity32 > 0u) {
        if (atom_id_width == 0 || arity32 > SIZE_MAX / atom_id_width) {
            term_universe_set_error(universe,
                                    TERM_UNIVERSE_ERROR_STORAGE_TOO_LARGE);
            return CETTA_ATOM_ID_NONE;
        }
        payload_len = (size_t)arity32 * atom_id_width;
        if (payload_len <= TERM_UNIVERSE_INLINE_EXPR_PAYLOAD) {
            payload = inline_payload;
        } else {
            payload = cetta_malloc(payload_len);
            if (!payload) {
                term_universe_set_error(
                    universe, TERM_UNIVERSE_ERROR_ALLOCATION_FAILED);
                return CETTA_ATOM_ID_NONE;
            }
            heap_payload = true;
        }
        if (!term_universe_fill_expr_payload(
                universe, child_ids, arity32, payload, payload_len)) {
            if (heap_payload)
                free(payload);
            return CETTA_ATOM_ID_NONE;
        }
    }
    if (encoded_format != term_universe_store_format(universe)) {
        if (heap_payload)
            free(payload);
        payload = NULL;
        heap_payload = false;
        payload_len = 0;
        if (!term_universe_encode_expr_payload(universe, child_ids, arity32,
                                               &payload, &payload_len))
            return CETTA_ATOM_ID_NONE;
        heap_payload = payload != NULL;
    }
    id = term_universe_insert_new_record(universe, hdr, payload, payload_len,
                                         coordinate, &vacancy);
    if (heap_payload)
        free(payload);
    return id;
}

static AtomId tu_expr_from_ids_locked(TermUniverse *universe,
                                      const AtomId *child_ids,
                                      CettaExprLen arity) {
    uint32_t arity32 = 0u, coordinate = 0u;
    CettaTermHdr hdr;
    if (!universe ||
        !term_universe_expr_arity_checked(universe, arity, &arity32) ||
        (arity32 && !child_ids) ||
        !term_universe_prepare_expr(universe, child_ids, arity32, &hdr, &coordinate))
        return CETTA_ATOM_ID_NONE;
    return term_universe_admit_expr(universe, child_ids, arity32, &hdr, coordinate);
}

AtomId tu_expr_from_ids(TermUniverse *universe, const AtomId *child_ids,
                        CettaExprLen arity) {
    TU_SECTION(universe);
    return tu_expr_from_ids_locked(universe, child_ids, arity);
}

bool tu_exprs_from_ids(TermUniverse *universe, const AtomId *child_ids,
                       size_t count, CettaExprLen arity, const bool *present,
                       AtomId *ids) {
    TU_SECTION(universe);
    enum { WINDOW = 32 };
    uint32_t arity32 = 0u;
    if (!universe || !universe->persistent_arena ||
        !term_universe_expr_arity_checked(universe, arity, &arity32) ||
        (count && (!ids || (arity32 && !child_ids))) ||
        (arity32 && count > SIZE_MAX / arity32 / sizeof(*child_ids)))
        return false;
    for (size_t slot = 0u; slot < count; slot++)
        ids[slot] = CETTA_ATOM_ID_NONE;
    for (size_t first = 0u; first < count;) {
        size_t length = count - first < WINDOW ? count - first : WINDOW;
        CettaTermHdr headers[WINDOW];
        uint32_t coordinates[WINDOW];
        bool valid[WINDOW];
        /* Child records are immutable during preparation. Fetch the bounded
         * window before following its entry-to-blob pointers. Preparation
         * validates each occurrence; admission still publishes in occurrence order. */
        for (size_t i = 0u; i < length; i++) {
            if (present && !present[first + i])
                continue;
            const AtomId *children = arity32
                ? child_ids + (first + i) * arity32 : NULL;
            for (uint32_t child = 0u; child < arity32; child++) {
                const uint8_t *bytes = term_universe_entry_bytes_held(
                    universe, children[child]);
                if (bytes)
                    __builtin_prefetch(bytes, 0, 1);
            }
        }
        for (size_t i = 0u; i < length; i++) {
            if (present && !present[first + i]) {
                valid[i] = false;
                continue;
            }
            const AtomId *children = arity32
                ? child_ids + (first + i) * arity32 : NULL;
            valid[i] = term_universe_prepare_expr(
                universe, children, arity32, &headers[i], &coordinates[i]);
            if (valid[i] && universe->intern_slots) {
                size_t home = term_universe_intern_index(
                    term_universe_intern_tag(coordinates[i]), 0u,
                    universe->intern_mask, universe->intern_key);
                __builtin_prefetch(universe->intern_slots +
                    home * term_universe_intern_width(universe), 1, 1);
            }
        }
        for (size_t i = 0u; i < length; i++) {
            if (present && !present[first + i])
                continue;
            if (!valid[i])
                return false;
            const AtomId *children = arity32
                ? child_ids + (first + i) * arity32 : NULL;
            ids[first + i] = term_universe_admit_expr(
                universe, children, arity32, &headers[i], coordinates[i]);
            if (ids[first + i] == CETTA_ATOM_ID_NONE)
                return false;
        }
        first += length;
    }
    return true;
}

typedef struct {
    Atom *atom;
    /* Where this expression's children's ids start in the store stack's
     * ids, once reserved (UINT32_MAX before). */
    uint32_t child_base;
    uint32_t next_child;
    uint32_t parent_index;
} TermUniverseStoreFrame;

/* The work of storing one atom: a stack of frames, and the ids of each
 * expression frame's children, reserved when the frame is first visited
 * and released when it completes, so the ids grow and shrink with the
 * frames.  A small atom uses the inline storage and allocates nothing. */
enum {
    TERM_UNIVERSE_STORE_INLINE_FRAMES = 32u,
    TERM_UNIVERSE_STORE_INLINE_IDS = 128u,
};

typedef struct {
    TermUniverseStoreFrame *frames;
    uint32_t len, cap;
    AtomId *ids;
    uint32_t ids_len, ids_cap;
    TermUniverseStoreFrame inline_frames[TERM_UNIVERSE_STORE_INLINE_FRAMES];
    AtomId inline_ids[TERM_UNIVERSE_STORE_INLINE_IDS];
} TermUniverseStoreStack;

static void term_universe_store_stack_init(TermUniverseStoreStack *stack) {
    stack->frames = stack->inline_frames;
    stack->len = 0u;
    stack->cap = TERM_UNIVERSE_STORE_INLINE_FRAMES;
    stack->ids = stack->inline_ids;
    stack->ids_len = 0u;
    stack->ids_cap = TERM_UNIVERSE_STORE_INLINE_IDS;
}

static void term_universe_store_stack_free(TermUniverseStoreStack *stack) {
    if (stack->frames != stack->inline_frames)
        free(stack->frames);
    if (stack->ids != stack->inline_ids)
        free(stack->ids);
}

/* Grow `*buffer`, which starts as `inline_buffer`, to at least `need`
 * elements of `size` bytes. */
static bool term_universe_store_stack_grow(void **buffer,
                                           const void *inline_buffer,
                                           uint32_t *cap, uint32_t used,
                                           uint64_t need, size_t size) {
    if (need <= *cap)
        return true;
    uint64_t next = (uint64_t)*cap * 2u;
    if (next < need)
        next = need;
    if (next > UINT32_MAX || next > SIZE_MAX / size)
        return false;
    void *grown = *buffer == inline_buffer
        ? cetta_malloc((size_t)next * size)
        : cetta_realloc(*buffer, (size_t)next * size);
    if (!grown)
        return false;
    if (*buffer == inline_buffer)
        memcpy(grown, inline_buffer, (size_t)used * size);
    *buffer = grown;
    *cap = (uint32_t)next;
    return true;
}

/* A term is named once more than its id, for the empty key is nobody's. */
static AtomPair term_universe_pair(AtomId id) {
    return (AtomPair){.left = (uint64_t)id + 1u};
}

bool term_universe_equals_only_itself(const TermUniverse *universe, AtomId id,
                                      uint32_t levels) {
    CettaTermExactness root = term_universe_exactness(universe, id);
    if (root != CETTA_TERM_EXACT_IF_PARTS)
        return root == CETTA_TERM_EXACT;
    typedef struct {
        AtomId id;
        CettaExprIndex next;
        uint64_t begun;
    } Open;
    AtomPairMemory exact = {0};
    Open inline_stack[16];
    Open *stack = inline_stack;
    uint32_t used = 1u, cap = sizeof(inline_stack) / sizeof(*inline_stack);
    stack[0] = (Open){
        .id = id,
        .begun = atom_pair_memory_begin(&exact, tu_arity(universe, id)),
    };
    bool answer = levels != 0u;
    while (answer && used != 0u) {
        Open *at = &stack[used - 1u];
        if (at->next == tu_arity(universe, at->id)) {
            atom_pair_memory_finish(&exact, term_universe_pair(at->id),
                                    at->begun);
            used--;
            continue;
        }
        AtomId part = tu_child(universe, at->id, at->next++);
        CettaTermExactness of = term_universe_exactness(universe, part);
        if (of == CETTA_TERM_EXACT ||
            (of == CETTA_TERM_EXACT_IF_PARTS &&
             atom_pair_memory_knows(&exact, term_universe_pair(part))))
            continue;
        answer = of == CETTA_TERM_EXACT_IF_PARTS && used < levels &&
            term_universe_store_stack_grow(
                (void **)&stack, inline_stack, &cap, used,
                (uint64_t)used + 1u, sizeof(*stack));
        if (answer)
            stack[used++] = (Open){
                .id = part,
                .begun = atom_pair_memory_begin(&exact,
                                                tu_arity(universe, part)),
            };
    }
    if (stack != inline_stack)
        free(stack);
    atom_pair_memory_end(&exact);
    return answer;
}

static bool term_universe_store_stack_push(TermUniverseStoreStack *stack,
                                           Atom *atom,
                                           uint32_t parent_index) {
    if (!term_universe_store_stack_grow(
            (void **)&stack->frames, stack->inline_frames, &stack->cap,
            stack->len, (uint64_t)stack->len + 1u,
            sizeof(*stack->frames)))
        return false;
    stack->frames[stack->len++] = (TermUniverseStoreFrame){
        .atom = atom,
        .child_base = UINT32_MAX,
        .next_child = 0,
        .parent_index = parent_index,
    };
    return true;
}

/* Reserve the ids of the top frame's `count` children. */
static bool term_universe_store_stack_reserve(TermUniverseStoreStack *stack,
                                              uint32_t count) {
    if (!term_universe_store_stack_grow(
            (void **)&stack->ids, stack->inline_ids, &stack->ids_cap,
            stack->ids_len, (uint64_t)stack->ids_len + count,
            sizeof(*stack->ids)))
        return false;
    stack->frames[stack->len - 1u].child_base = stack->ids_len;
    stack->ids_len += count;
    return true;
}

/* Pop the top frame, releasing its children's ids, and give its id to the
 * frame beneath; true when it was the root, whose id is then `*root`. */
static bool term_universe_store_stack_pop(TermUniverseStoreStack *stack,
                                          AtomId id, AtomId *root) {
    TermUniverseStoreFrame *frame = &stack->frames[stack->len - 1u];
    if (frame->child_base != UINT32_MAX)
        stack->ids_len = frame->child_base;
    uint32_t parent_index = frame->parent_index;
    stack->len--;
    if (stack->len == 0u) {
        *root = id;
        return true;
    }
    stack->ids[stack->frames[stack->len - 1u].child_base + parent_index] = id;
    return false;
}

static AtomId term_universe_leaf_id(TermUniverse *universe, Atom *src,
                                    bool insert) {
    if (!universe || !src)
        return CETTA_ATOM_ID_NONE;
    SymbolId symbol = src->kind == ATOM_SYMBOL
        ? atom_symbol_current_id(src) : SYMBOL_ID_NONE;
    if (!insert && symbol != SYMBOL_ID_NONE) {
        /* A numbered symbol's record is its header alone; a spelling the
         * table does not number takes the stable lookup. */
        CettaTermHdr hdr = {0};
        hdr.tag = (uint8_t)ATOM_SYMBOL;
        hdr.sym_or_head = symbol;
        hdr.aux32 = term_universe_aux_make(0u, false);
        hdr.hash32 = term_universe_hash_symbol_id(symbol);
        return term_universe_lookup_record_id(universe, &hdr, NULL, 0u);
    }
    if (!insert)
        return term_universe_lookup_stable_id(universe, src);
    switch (src->kind) {
    case ATOM_SYMBOL:
        return tu_intern_symbol_locked(universe, atom_symbol_current_id(src));
    case ATOM_VAR:
        if (src->name_key) {
            AtomId key_id = term_universe_store_atom_id_impl(
                universe, universe->persistent_arena, NULL, src->name_key, false);
            return key_id == CETTA_ATOM_ID_NONE
                       ? CETTA_ATOM_ID_NONE
                       : tu_intern_named_var_locked(universe, key_id, src->var_id);
        }
        return tu_intern_var_locked(universe, atom_symbol_current_id(src), src->var_id);
    case ATOM_GROUNDED:
        switch (src->ground.gkind) {
        case GV_INT:
            return tu_intern_int_locked(universe, src->ground.ival);
        case GV_FLOAT:
            return term_universe_float_record(universe, src->ground.fval, true);
        case GV_BOOL:
            return term_universe_bool_record(universe, src->ground.bval, true);
        case GV_STRING:
            return term_universe_string_record(universe, src->ground.sval,
                                               src->ground.slen, true);
        case GV_BIGINT:
            return term_universe_bigint_atom(universe, src, true);
        case GV_RATIONAL:
            return term_universe_rational_record(universe, atom_rational_cstr(src), true);
        case GV_SPACE:
        case GV_STATE:
        case GV_CAPTURE:
        case GV_BINDINGS:
        case GV_TENSOR:
        case GV_FOREIGN:
        case GV_STRUCTURAL:
        case GV_SEAL:
        case GV_TERM_GRAPH:
        case GV_PRIME_NEED_CAPABILITY:
        case GV_PRIME_CONTEXT:
            return CETTA_ATOM_ID_NONE;
        case GV_INTERNAL_TAG:
            return term_universe_stable_tag_record(universe, src->ground.ival, true);
        }
        return CETTA_ATOM_ID_NONE;
    case ATOM_EXPR:
        return CETTA_ATOM_ID_NONE;
    }
    return CETTA_ATOM_ID_NONE;
}

static AtomId term_universe_expr_id_from_ids(TermUniverse *universe,
                                             const AtomId *child_ids,
                                             CettaExprLen arity, bool insert) {
    uint32_t arity32 = 0;
    if (insert)
        return tu_expr_from_ids_locked(universe, child_ids, arity);
    if (!term_universe_expr_arity_checked(universe, arity, &arity32))
        return CETTA_ATOM_ID_NONE;
    if (!universe || (arity > 0 && !child_ids)) {
        return CETTA_ATOM_ID_NONE;
    }

    bool has_vars = false;
    SymbolId head_sym = SYMBOL_ID_NONE;
    for (uint32_t i = 0; i < arity32; i++) {
        const CettaTermHdr *child_hdr;
        if (child_ids[i] == CETTA_ATOM_ID_NONE)
            return CETTA_ATOM_ID_NONE;
        child_hdr = tu_hdr_held(universe, child_ids[i]);
        if (!child_hdr)
            return CETTA_ATOM_ID_NONE;
        if (term_universe_hdr_has_vars(child_hdr))
            has_vars = true;
    }
    if (arity > 0 && tu_kind(universe, child_ids[0]) == ATOM_SYMBOL)
        head_sym = tu_sym(universe, child_ids[0]);

    CettaTermHdr hdr = {0};
    hdr.tag = (uint8_t)ATOM_EXPR;
    hdr.arity_or_len = arity32 > UINT16_MAX ? UINT16_MAX : (uint16_t)arity32;
    hdr.sym_or_head = head_sym;
    hdr.aux32 = term_universe_aux_make(arity32, has_vars);
    hdr.hash32 = term_universe_hash_expr_ids(universe, child_ids, arity32);
    return term_universe_lookup_expr_id_from_ids(
        universe, &hdr, child_ids, arity32,
        term_universe_coordinate(
            term_universe_expr_ids_slot_hash(&hdr, child_ids, arity32)), NULL);
}

AtomId tu_expr_lookup_ids(const TermUniverse *universe,
                          const AtomId *child_ids, CettaExprLen arity) {
    TU_SECTION(universe);
    return term_universe_expr_id_from_ids((TermUniverse *)universe, child_ids,
                                          arity, false);
}

/* Read-only term lookup for the common shallow case.  It shares canonical
 * child ids with the stored expression rather than creating an encoded term.
 * The complete flag distinguishes a proven miss from a shape that should use
 * the general iterative path. */
static AtomId term_universe_lookup_atom_id_borrowed(
        const TermUniverse *universe, Atom *src, uint32_t depth,
        bool shallow, bool *complete) {
    enum {
        TERM_UNIVERSE_LOOKUP_INLINE_CHILDREN = 16u,
        TERM_UNIVERSE_LOOKUP_MAX_DEPTH = 64u,
        TERM_UNIVERSE_LOOKUP_SHALLOW_DEPTH = 2u,
    };
    if (!complete || !*complete || !universe || !src) {
        if (complete)
            *complete = false;
        return CETTA_ATOM_ID_NONE;
    }
    /* The bounded walk starts immediately after a failed root lookup
     * under this same lock. Children and unbounded walks start fresh. */
    if (!shallow || depth) {
        AtomId existing_ptr = term_universe_lookup_ptr_id(universe, src);
        if (existing_ptr != CETTA_ATOM_ID_NONE)
            return existing_ptr;
    }
    if (src->kind != ATOM_EXPR)
        return term_universe_leaf_id((TermUniverse *)universe, src, false);
    if (depth >= TERM_UNIVERSE_LOOKUP_MAX_DEPTH ||
        (shallow && (depth >= TERM_UNIVERSE_LOOKUP_SHALLOW_DEPTH ||
                     src->expr.len > TERM_UNIVERSE_LOOKUP_INLINE_CHILDREN)) ||
        !cetta_expr_len_fits_u32(src->expr.len) ||
        (size_t)src->expr.len > SIZE_MAX / sizeof(AtomId)) {
        *complete = false;
        return CETTA_ATOM_ID_NONE;
    }

    AtomId inline_ids[TERM_UNIVERSE_LOOKUP_INLINE_CHILDREN];
    AtomId *child_ids =
        src->expr.len <= TERM_UNIVERSE_LOOKUP_INLINE_CHILDREN
            ? inline_ids
            : cetta_malloc((size_t)src->expr.len * sizeof(*child_ids));
    if (!child_ids) {
        *complete = false;
        return CETTA_ATOM_ID_NONE;
    }
    AtomId result = CETTA_ATOM_ID_NONE;
    for (CettaExprIndex i = 0u; i < src->expr.len; i++) {
        child_ids[i] = term_universe_lookup_atom_id_borrowed(
            universe, src->expr.elems[i], depth + 1u, shallow, complete);
        if (!*complete || child_ids[i] == CETTA_ATOM_ID_NONE)
            goto done;
    }
    result = term_universe_expr_id_from_ids(
        (TermUniverse *)universe, child_ids, src->expr.len, false);
done:
    if (child_ids != inline_ids)
        free(child_ids);
    return result;
}

/* The id of a subterm the universe decoded itself: an entry whose
 * decoded atom is this very atom, so walking the subterm would only find
 * that entry again.  Decoded atoms live in the persistent arena or the
 * current decoded-copy epoch, or, where that arena interns, are the shared
 * atoms it returns (arena identity 0); an atom of any other arena (a term
 * being built) is never probed. */
static inline __attribute__((always_inline)) AtomId
term_universe_decoded_subterm_id(const TermUniverse *universe, Atom *atom) {
    AtomId origin = term_universe_view_origin_held(universe, atom);
    if (origin != CETTA_ATOM_ID_NONE)
        return origin;
    if (!universe->persistent_arena || !atom || atom->kind != ATOM_EXPR ||
        !term_universe_decoded_identity(universe, atom->arena_id))
        return CETTA_ATOM_ID_NONE;
    return term_universe_lookup_ptr_id(universe, atom);
}

/* The ids one walk already found for the expressions it met: a value shares
 * subterms, and each distinct subterm's id is found once.  Keyed by address;
 * nothing the walk reads moves while it runs. */
typedef struct {
    const Atom *atom;
    AtomId id;
} TermUniverseWalkMemoSlot;

typedef struct {
    TermUniverseWalkMemoSlot *slots;
    size_t cap;
    size_t len;
} TermUniverseWalkMemo;

/* A walk needs no memo of its own to pass this many expressions. */
#define TERM_UNIVERSE_WALK_SHORT 64u

static size_t term_universe_walk_memo_slot(const Atom *atom, size_t cap) {
    uint64_t key = (uint64_t)(uintptr_t)atom;
    key ^= key >> 33u;
    key *= UINT64_C(0xff51afd7ed558ccd);
    key ^= key >> 29u;
    return (size_t)key & (cap - 1u);
}

static AtomId term_universe_walk_memo_find(const TermUniverseWalkMemo *memo,
                                           const Atom *atom) {
    if (!memo->cap)
        return CETTA_ATOM_ID_NONE;
    size_t slot = term_universe_walk_memo_slot(atom, memo->cap);
    while (memo->slots[slot].atom) {
        if (memo->slots[slot].atom == atom)
            return memo->slots[slot].id;
        slot = (slot + 1u) & (memo->cap - 1u);
    }
    return CETTA_ATOM_ID_NONE;
}

/* Keep `atom`'s id; where the memo cannot grow it keeps nothing, and the
 * walk finds the id again where it meets the atom again. */
static void term_universe_walk_memo_store(TermUniverseWalkMemo *memo,
                                          const Atom *atom, AtomId id) {
    if ((memo->len + 1u) * 2u > memo->cap) {
        size_t cap = memo->cap ? memo->cap * 2u : 64u;
        TermUniverseWalkMemoSlot *slots = calloc(cap, sizeof(*slots));
        if (!slots)
            return;
        for (size_t i = 0u; i < memo->cap; i++) {
            if (!memo->slots[i].atom)
                continue;
            size_t slot = term_universe_walk_memo_slot(memo->slots[i].atom, cap);
            while (slots[slot].atom)
                slot = (slot + 1u) & (cap - 1u);
            slots[slot] = memo->slots[i];
        }
        free(memo->slots);
        memo->slots = slots;
        memo->cap = cap;
    }
    size_t slot = term_universe_walk_memo_slot(atom, memo->cap);
    while (memo->slots[slot].atom) {
        if (memo->slots[slot].atom == atom)
            return;
        slot = (slot + 1u) & (memo->cap - 1u);
    }
    memo->slots[slot] = (TermUniverseWalkMemoSlot){atom, id};
    memo->len++;
}

/* Keep `atom`'s id in the source memo.  What that cannot hold, a term of
 * another arena or the one whose slot this takes, goes to the walk's own memo
 * MET, if it has one. */
static void term_universe_source_memo_store(
    TermUniverseSourceMemoRun *run, TermUniverseWalkMemo *met, Atom *atom,
    AtomId id) {
    if (!run || !run->memo ||
        atom->arena_id != run->memo->source_arena_identity) {
        if (met)
            term_universe_walk_memo_store(met, atom, id);
        return;
    }
    TermUniverseSourceMemoSlot *slot =
        &run->memo->slots[term_universe_source_memo_slot_index(atom)];
    if (met && slot->atom != atom && slot->generation == run->memo->generation)
        term_universe_walk_memo_store(met, slot->atom, slot->id);
    slot->atom = atom;
    slot->id = id;
    slot->generation = run->memo->generation;
    run->stores++;
}

/* The caller has just ruled out the root's stored identity in this
 * universe section. Children still read their own stored identities.
 * SOURCE_MEMO, if any, keeps ids from one walk of its arena to the next. */
static AtomId term_universe_stable_atom_id_after_root_miss(
    TermUniverse *universe, Atom *src, bool insert, bool *out_stable,
    TermUniverseSourceMemoRun *source_memo) {
    TermUniverseStoreStack stack;
    term_universe_store_stack_init(&stack);
    TermUniverseWalkMemo met = {0};
    size_t passed = 0u;
    AtomId result = CETTA_ATOM_ID_NONE;
    bool stable = false;

    if (out_stable)
        *out_stable = false;
    if (!universe || !src)
        goto done;

    if (term_universe_source_memo_lookup(source_memo, src, &result)) {
        stable = true;
        goto done;
    }

    if (!term_universe_store_stack_push(&stack, src, UINT32_MAX))
        goto done;

    while (stack.len > 0) {
        TermUniverseStoreFrame *frame = &stack.frames[stack.len - 1];
        Atom *atom = frame->atom;
        AtomId id = CETTA_ATOM_ID_NONE;

        if (!atom)
            goto done;

        if (atom->kind == ATOM_EXPR &&
            !cetta_expr_len_fits_u32(atom->expr.len)) {
            term_universe_set_error(universe,
                                    TERM_UNIVERSE_ERROR_STORAGE_TOO_LARGE);
            goto done;
        }

        if (atom->kind != ATOM_EXPR) {
            id = term_universe_leaf_id(universe, atom, insert);
            if (id == CETTA_ATOM_ID_NONE)
                goto done;
            if (term_universe_store_stack_pop(&stack, id, &result)) {
                stable = true;
                goto done;
            }
            continue;
        }

        if (frame->child_base == UINT32_MAX && atom->expr.len > 0 &&
            !term_universe_store_stack_reserve(&stack,
                                               (uint32_t)atom->expr.len))
            goto done;
        frame = &stack.frames[stack.len - 1];

        if (frame->next_child < atom->expr.len) {
            uint32_t child_index = frame->next_child++;
            Atom *child = atom->expr.elems[child_index];
            AtomId child_id = term_universe_decoded_subterm_id(universe, child);
            if (child_id == CETTA_ATOM_ID_NONE && child &&
                child->kind == ATOM_EXPR &&
                !term_universe_source_memo_lookup(source_memo, child, &child_id))
                child_id = term_universe_walk_memo_find(&met, child);
            if (child_id != CETTA_ATOM_ID_NONE) {
                stack.ids[frame->child_base + child_index] = child_id;
                continue;
            }
            if (!term_universe_store_stack_push(&stack, child, child_index))
                goto done;
            continue;
        }

        id = term_universe_expr_id_from_ids(
            universe,
            atom->expr.len ? &stack.ids[frame->child_base] : NULL,
            atom->expr.len, insert);
        if (id == CETTA_ATOM_ID_NONE)
            goto done;
        if (frame->parent_index != UINT32_MAX)
            term_universe_source_memo_store(
                source_memo,
                ++passed > TERM_UNIVERSE_WALK_SHORT ? &met : NULL, atom, id);
        if (term_universe_store_stack_pop(&stack, id, &result)) {
            stable = true;
            goto done;
        }
    }

done:
    term_universe_store_stack_free(&stack);
    free(met.slots);
    if (out_stable)
        *out_stable = stable;
    return result;
}

static AtomId term_universe_stable_atom_id_iterative(TermUniverse *universe,
                                                     Atom *src, bool insert,
                                                     bool *out_stable) {
    if (universe && src) {
        AtomId existing = term_universe_lookup_ptr_id(universe, src);
        if (existing != CETTA_ATOM_ID_NONE) {
            if (out_stable) *out_stable = true;
            return existing;
        }
    }
    return term_universe_stable_atom_id_after_root_miss(universe, src, insert,
                                                        out_stable, NULL);
}

typedef struct {
    char *buf;
    size_t len;
    size_t cap;
} TermUniverseStringBuilder;

static void term_universe_sb_reserve(TermUniverseStringBuilder *sb,
                                     size_t needed) {
    if (needed <= sb->cap)
        return;
    size_t next_cap = sb->cap ? sb->cap : 64u;
    while (next_cap < needed)
        next_cap *= 2u;
    sb->buf = cetta_realloc(sb->buf, next_cap);
    sb->cap = next_cap;
}

static void term_universe_sb_append_span(TermUniverseStringBuilder *sb,
                                         const char *text, size_t len) {
    if (!text || len == 0)
        return;
    term_universe_sb_reserve(sb, sb->len + len + 1u);
    memcpy(sb->buf + sb->len, text, len);
    sb->len += len;
    sb->buf[sb->len] = '\0';
}

static void term_universe_sb_append_cstr(TermUniverseStringBuilder *sb,
                                         const char *text) {
    term_universe_sb_append_span(sb, text, text ? strlen(text) : 0u);
}

static void term_universe_sb_append_char(TermUniverseStringBuilder *sb,
                                         char ch) {
    term_universe_sb_reserve(sb, sb->len + 2u);
    sb->buf[sb->len++] = ch;
    sb->buf[sb->len] = '\0';
}

static char *term_universe_sb_finish(TermUniverseStringBuilder *sb, Arena *dst) {
    char *out = arena_strdup(dst, sb->buf ? sb->buf : "");
    free(sb->buf);
    sb->buf = NULL;
    sb->len = 0;
    sb->cap = 0;
    return out;
}

static void term_universe_sb_emit(void *context, const char *bytes,
                                  size_t len) {
    term_universe_sb_append_span((TermUniverseStringBuilder *)context,
                                 bytes, len);
}

static void term_universe_sb_append_escaped_string(TermUniverseStringBuilder *sb,
                                                   const char *text,
                                                   size_t len) {
    term_universe_sb_append_char(sb, '"');
    if (text)
        cetta_string_literal_escape(text, len,
                                    atom_print_raw_string_bytes()
                                        ? CETTA_STRING_LITERAL_RAW_TEXT
                                        : CETTA_STRING_LITERAL_ESCAPED,
                                    false, term_universe_sb_emit, sb);
    term_universe_sb_append_char(sb, '"');
}

typedef struct {
    uint8_t kind; /* 0 = atom, 1 = char, 2 = cstr, 3 = epoch suffix */
    char ch;
    AtomId id;
    const char *cstr;
    uint64_t epoch_word;
} TuSbStep;

static void term_universe_sb_append_atom_text(TermUniverseStringBuilder *sb,
                                              const TermUniverse *universe,
                                              AtomId root_id) {
    TuSbStep inline_stack[64];
    TuSbStep *stack = inline_stack;
    size_t sp = 0, cap = sizeof inline_stack / sizeof *inline_stack;
    stack[sp++] = (TuSbStep){.kind = 0, .id = root_id};

    while (sp) {
        TuSbStep step = stack[--sp];
        if (step.kind == 1) {
            term_universe_sb_append_char(sb, step.ch);
            continue;
        }
        if (step.kind == 2) {
            term_universe_sb_append_cstr(sb, step.cstr);
            continue;
        }
        if (step.kind == 3) {
            char suffix_buf[24];
            int printed = snprintf(suffix_buf, sizeof(suffix_buf), "#%" PRIu64, step.epoch_word);
            if (printed > 0)
                term_universe_sb_append_span(sb, suffix_buf, (size_t)printed);
            continue;
        }

        AtomId id = step.id;
        const CettaTermHdr *hdr = tu_hdr_held(universe, id);
        if (!hdr) {
            Atom *atom = term_universe_peek_atom_locked(universe, id);
            Arena scratch;
            arena_init(&scratch);
            char *text = atom_to_parseable_string(&scratch, atom);
            term_universe_sb_append_cstr(sb, text);
            arena_free(&scratch);
            continue;
        }

        switch ((AtomKind)hdr->tag) {
        case ATOM_SYMBOL:
            term_universe_sb_append_cstr(sb, symbol_bytes(g_symbols, hdr->sym_or_head));
            break;
        case ATOM_VAR: {
            VarId var_id = tu_var_id(universe, id);
            CettaFrameIdentity epoch = var_epoch_suffix(var_id);
            if (hdr->subtag == CETTA_VAR_SPELLING_NAME_KEY) {
                size_t need = cetta_frame_identity_is_none(epoch) ? 1u : 2u;
                if (need > SIZE_MAX - sp) goto done;
                if (sp + need > cap) {
                    size_t nc = cap;
                    while (nc < sp + need) {
                        if (nc > SIZE_MAX / 2u) goto done;
                        nc *= 2u;
                    }
                    if (nc > SIZE_MAX / sizeof *stack) goto done;
                    TuSbStep *grown = stack == inline_stack
                        ? malloc(nc * sizeof *grown)
                        : realloc(stack, nc * sizeof *grown);
                    if (!grown) goto done;
                    if (stack == inline_stack) memcpy(grown, inline_stack, sp * sizeof *grown);
                    stack = grown; cap = nc;
                }
                term_universe_sb_append_cstr(sb, "$@");
                if (!cetta_frame_identity_is_none(epoch))
                    stack[sp++] = (TuSbStep){.kind = 3, .epoch_word = epoch.word};
                stack[sp++] = (TuSbStep){.kind = 0, .id = tu_var_name_key_id_locked(universe, id)};
            } else {
                term_universe_sb_append_char(sb, '$');
                term_universe_sb_append_cstr(
                    sb, symbol_bytes(g_symbols, hdr->sym_or_head));
                if (!cetta_frame_identity_is_none(epoch)) {
                    char suffix_buf[24];
                    int printed = snprintf(suffix_buf, sizeof(suffix_buf), "#%" PRIu64, epoch.word);
                    if (printed > 0)
                        term_universe_sb_append_span(sb, suffix_buf, (size_t)printed);
                }
            }
            break;
        }
        case ATOM_GROUNDED:
            switch ((GroundedKind)hdr->subtag) {
            case GV_INT: {
                char buf[32];
                int printed = snprintf(buf, sizeof(buf), "%" PRId64, tu_int(universe, id));
                if (printed > 0)
                    term_universe_sb_append_span(sb, buf, (size_t)printed);
                break;
            }
            case GV_FLOAT: {
                char buf[64];
                int printed = cetta_format_float(buf, sizeof(buf),
                                                 tu_float(universe, id));
                if (printed > 0)
                    term_universe_sb_append_span(sb, buf, (size_t)printed);
                break;
            }
            case GV_BOOL:
                term_universe_sb_append_cstr(sb, tu_bool(universe, id) ? "True" : "False");
                break;
            case GV_STRING:
                term_universe_sb_append_escaped_string(
                    sb, tu_string_cstr(universe, id), tu_string_len(universe, id));
                break;
            case GV_BIGINT:
                term_universe_sb_append_cstr(sb, tu_bigint_cstr(universe, id));
                break;
            case GV_RATIONAL:
                term_universe_sb_append_cstr(sb, tu_rational_cstr(universe, id));
                break;
            case GV_SPACE:
            case GV_STATE:
            case GV_CAPTURE:
            case GV_BINDINGS:
            case GV_TENSOR:
            case GV_FOREIGN:
            case GV_STRUCTURAL:
            case GV_SEAL:
            case GV_TERM_GRAPH:
            case GV_PRIME_NEED_CAPABILITY:
            case GV_PRIME_CONTEXT:
            case GV_INTERNAL_TAG:
                break;
            }
            break;
        case ATOM_EXPR: {
            CettaExprLen len = tu_arity(universe, id);
            int64_t list_tag = 0;
            if (len > 0u) {
                const CettaTermHdr *head = tu_hdr_held(universe, tu_child(universe, id, 0));
                if (head && (AtomKind)head->tag == ATOM_GROUNDED &&
                    (GroundedKind)head->subtag == GV_INTERNAL_TAG)
                    list_tag = (int64_t)term_universe_aux_data(head);
            }
            size_t need = (size_t)len * 2u + 1u;
            if (need > SIZE_MAX - sp) goto done;
            if (sp + need > cap) {
                size_t nc = cap;
                while (nc < sp + need) {
                    if (nc > SIZE_MAX / 2u) goto done;
                    nc *= 2u;
                }
                if (nc > SIZE_MAX / sizeof *stack) goto done;
                TuSbStep *grown = stack == inline_stack
                    ? malloc(nc * sizeof *grown)
                    : realloc(stack, nc * sizeof *grown);
                if (!grown) goto done;
                if (stack == inline_stack) memcpy(grown, inline_stack, sp * sizeof *grown);
                stack = grown; cap = nc;
            }
            if (cetta_internal_tag_is_list(list_tag)) {
                /* [x1 x2] and [x1 | rest], as the atom printer writes them */
                term_universe_sb_append_char(sb, '[');
                stack[sp++] = (TuSbStep){.kind = 1, .ch = ']'};
                for (CettaExprIndex i = len; i-- > 1u;) {
                    stack[sp++] = (TuSbStep){.kind = 0, .id = tu_child(universe, id, i)};
                    if (i != 1u) {
                        stack[sp++] = (TuSbStep){
                            .kind = 2,
                            .cstr = list_tag == CETTA_INTERNAL_TAG_LIST_REST &&
                                            i + 1u == len
                                        ? " | " : " "
                        };
                    }
                }
                break;
            }
            bool braces = list_tag == CETTA_INTERNAL_TAG_PRIME_BRACES;
            CettaExprIndex first = braces ? 1u : 0u;
            term_universe_sb_append_char(sb, braces ? '{' : '(');
            stack[sp++] = (TuSbStep){.kind = 1, .ch = braces ? '}' : ')'};
            for (CettaExprIndex i = len; i-- > first;) {
                stack[sp++] = (TuSbStep){.kind = 0, .id = tu_child(universe, id, i)};
                if (i != first)
                    stack[sp++] = (TuSbStep){.kind = 1, .ch = ' '};
            }
            break;
        }
        }
    }
done:
    if (stack != inline_stack) free(stack);
}

static void term_universe_copy_memo_clear_slots(TermUniverseCopyMemoSlot *slots,
                                                size_t cap) {
    for (size_t i = 0; i < cap; i++) {
        slots[i].id = CETTA_ATOM_ID_NONE;
        slots[i].atom = NULL;
    }
}

static void term_universe_copy_memo_init(TermUniverseCopyMemo *memo) {
    if (!memo)
        return;
    memo->slots = memo->inline_slots;
    memo->cap = CETTA_TERM_UNIVERSE_COPY_MEMO_INLINE_CAP;
    memo->used = 0;
    memo->read_symbol = NULL;
    memo->read_context = NULL;
    term_universe_copy_memo_clear_slots(memo->slots, memo->cap);
}

static void term_universe_copy_memo_free(TermUniverseCopyMemo *memo) {
    if (!memo)
        return;
    if (memo->slots && memo->slots != memo->inline_slots)
        free(memo->slots);
    memo->slots = memo->inline_slots;
    memo->cap = CETTA_TERM_UNIVERSE_COPY_MEMO_INLINE_CAP;
    memo->used = 0;
}

static size_t term_universe_copy_memo_hash(AtomId id, size_t cap) {
    uint64_t h = (uint64_t)id;
    h ^= h >> 33;
    h *= UINT64_C(0xff51afd7ed558ccd);
    h ^= h >> 33;
    h *= UINT64_C(0xc4ceb9fe1a85ec53);
    h ^= h >> 33;
    return (size_t)h & (cap - 1u);
}

static Atom *term_universe_copy_memo_lookup(TermUniverseCopyMemo *memo,
                                            AtomId id) {
    if (!memo || !memo->slots || id == CETTA_ATOM_ID_NONE)
        return NULL;
    size_t idx = term_universe_copy_memo_hash(id, memo->cap);
    for (size_t probe = 0; probe < memo->cap; probe++) {
        TermUniverseCopyMemoSlot *slot =
            &memo->slots[(idx + probe) & (memo->cap - 1u)];
        if (slot->id == id)
            return slot->atom;
        if (slot->id == CETTA_ATOM_ID_NONE)
            return NULL;
    }
    return NULL;
}

static bool term_universe_copy_memo_insert_slot(TermUniverseCopyMemoSlot *slots,
                                                size_t cap,
                                                AtomId id,
                                                Atom *atom) {
    size_t idx = term_universe_copy_memo_hash(id, cap);
    for (size_t probe = 0; probe < cap; probe++) {
        TermUniverseCopyMemoSlot *slot = &slots[(idx + probe) & (cap - 1u)];
        if (slot->id == id) {
            slot->atom = atom;
            return true;
        }
        if (slot->id == CETTA_ATOM_ID_NONE) {
            slot->id = id;
            slot->atom = atom;
            return true;
        }
    }
    return false;
}

static bool term_universe_copy_memo_grow(TermUniverseCopyMemo *memo) {
    if (!memo || memo->cap > SIZE_MAX / 2u)
        return false;
    size_t next_cap = memo->cap * 2u;
    if (next_cap > SIZE_MAX / sizeof(TermUniverseCopyMemoSlot))
        return false;
    size_t bytes = sizeof(TermUniverseCopyMemoSlot) * next_cap;
    TermUniverseCopyMemoSlot *next = cetta_malloc(bytes);
    term_universe_copy_memo_clear_slots(next, next_cap);
    for (size_t i = 0; i < memo->cap; i++) {
        if (memo->slots[i].id == CETTA_ATOM_ID_NONE)
            continue;
        if (!term_universe_copy_memo_insert_slot(next, next_cap,
                                                 memo->slots[i].id,
                                                 memo->slots[i].atom)) {
            free(next);
            return false;
        }
    }
    if (memo->slots != memo->inline_slots)
        free(memo->slots);
    memo->slots = next;
    memo->cap = next_cap;
    cetta_runtime_stats_add(CETTA_RUNTIME_COUNTER_TERM_UNIVERSE_COPY_MEMO_HEAP_BYTES,
                            (uint64_t)bytes);
    return true;
}

static bool term_universe_copy_memo_store(TermUniverseCopyMemo *memo,
                                          AtomId id,
                                          Atom *atom) {
    if (!memo || id == CETTA_ATOM_ID_NONE || !atom)
        return true;
    if ((memo->used + 1u) * 4u >= memo->cap * 3u &&
        !term_universe_copy_memo_grow(memo)) {
        return false;
    }
    if (!term_universe_copy_memo_insert_slot(memo->slots, memo->cap, id, atom))
        return false;
    memo->used++;
    return true;
}

static size_t term_universe_copy_estimated_arena_bytes(
    const TermUniverse *universe,
    AtomId id,
    const CettaTermHdr *hdr) {
    size_t bytes = sizeof(Atom);
    if (!universe || id == CETTA_ATOM_ID_NONE)
        return 0;
    if (!hdr) {
        Atom *stored = term_universe_peek_atom_locked(universe, id);
        if (stored && stored->kind == ATOM_EXPR &&
            cetta_expr_len_mul_fits_size(stored->expr.len, sizeof(Atom *))) {
            bytes += sizeof(Atom *) * (size_t)stored->expr.len;
        }
        return bytes;
    }
    if ((AtomKind)hdr->tag == ATOM_EXPR) {
        CettaExprLen len = (CettaExprLen)term_universe_aux_data(hdr);
        if (cetta_expr_len_mul_fits_size(len, sizeof(Atom *))) {
            size_t ptr_bytes = sizeof(Atom *) * (size_t)len;
            if (SIZE_MAX - bytes >= ptr_bytes)
                bytes += ptr_bytes;
            if (SIZE_MAX - bytes >= ptr_bytes)
                bytes += ptr_bytes;
        }
    } else if ((AtomKind)hdr->tag == ATOM_GROUNDED) {
        const char *text = NULL;
        switch ((GroundedKind)hdr->subtag) {
        case GV_STRING:
            bytes += tu_string_len(universe, id) + 1u;
            break;
        case GV_BIGINT:
#if CETTA_PACK_NUMERALS
            if (shared_integer(hdr)) {
                bytes += (size_t)integer_image((const uint8_t *)(hdr + 1)).bytes + 1u;
                break;
            }
#endif
            bytes += term_universe_aux_data(hdr) + 1u;
            break;
        case GV_RATIONAL:
            text = tu_rational_cstr(universe, id);
            break;
        default:
            break;
        }
        if (text)
            bytes += strlen(text) + 1u;
    }
    return bytes;
}

static Atom *term_universe_copy_read_leaf(Arena *dst, Atom *atom, void *context) {
    TermUniverseCopyMemo *memo = context;
    Atom *value = atom->kind == ATOM_SYMBOL
        ? memo->read_symbol(memo->read_context, atom_symbol_current_id(atom)) : NULL;
    return atom_deep_copy(dst, value ? value : atom);
}

/* Count the copy OUT of a record, and keep it for the other places that
 * mention the record. */
static bool term_universe_copy_finish(const TermUniverse *universe, AtomId id,
                                      Atom *out, TermUniverseCopyMemo *memo) {
    if (!out)
        return false;
    cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_TERM_UNIVERSE_COPY_NODE);
    size_t estimated_arena_bytes =
        term_universe_copy_estimated_arena_bytes(universe, id, tu_hdr_held(universe, id));
    cetta_runtime_stats_add(
        CETTA_RUNTIME_COUNTER_TERM_UNIVERSE_COPY_ESTIMATED_ARENA_BYTES,
        (uint64_t)estimated_arena_bytes);
    (void)estimated_arena_bytes;
    return term_universe_copy_memo_store(memo, id, out);
}

static Atom *term_universe_copy_atom_impl(const TermUniverse *universe,
                                          Arena *dst, AtomId id,
                                          CettaFrameIdentity epoch,
                                          bool rename_epoch_vars,
                                          TermUniverseCopyMemo *memo);

/* The copy of a term that has no record, or whose record has no children. */
static Atom *term_universe_copy_leaf(const TermUniverse *universe, Arena *dst,
                                     AtomId id, const CettaTermHdr *hdr,
                                     CettaFrameIdentity epoch,
                                     bool rename_epoch_vars,
                                     TermUniverseCopyMemo *memo) {
    Atom *out = NULL;
    if (!hdr) {
        Atom *stored = term_universe_peek_atom_locked(universe, id);
        if (!stored)
            return NULL;
        return rename_epoch_vars ? atom_freshen_epoch(dst, stored, epoch)
            : memo->read_symbol
                ? atom_deep_copy_mapped(dst, stored,
                      term_universe_copy_read_leaf, memo)
                : atom_deep_copy(dst, stored);
    }

    switch ((AtomKind)hdr->tag) {
    case ATOM_SYMBOL: {
        /* A reader can grow the record pool even when it leaves this
         * symbol unchanged. Retain the id across the call. */
        SymbolId symbol = hdr->sym_or_head;
        Atom *value = memo->read_symbol
            ? memo->read_symbol(memo->read_context, symbol) : NULL;
        out = value ? atom_deep_copy(dst, value) : atom_symbol_id(dst, symbol);
        break;
    }
    case ATOM_VAR: {
        VarId var_id = tu_var_id(universe, id);
        if (rename_epoch_vars)
            var_id = var_epoch_id(var_id, epoch);
        if (hdr->subtag == CETTA_VAR_SPELLING_NAME_KEY) {
            AtomId name_key_id = tu_var_name_key_id_locked(universe, id);
            Atom *key = memo->read_symbol
                ? term_universe_copy_atom_locked(universe, dst, name_key_id)
                : term_universe_copy_atom_impl(universe, dst, name_key_id,
                      epoch, false, memo);
            out = key ? atom_var_with_name_key(dst, key, var_id) : NULL;
        } else {
            out = atom_var_with_spelling(dst, hdr->sym_or_head, var_id);
        }
        break;
    }
    case ATOM_GROUNDED:
        switch ((GroundedKind)hdr->subtag) {
        case GV_INT:
            out = atom_int(dst, tu_int_from_header(hdr));
            break;
        case GV_FLOAT:
            out = atom_float(dst, term_universe_load_double((const uint8_t *)(hdr + 1)));
            break;
        case GV_BOOL:
            out = atom_bool(dst, term_universe_aux_data(hdr) != 0u);
            break;
        case GV_STRING:
            out = atom_string_n(dst, tu_string_cstr(universe, id),
                                tu_string_len(universe, id));
            break;
        case GV_BIGINT:
#if CETTA_PACK_NUMERALS
            if (shared_integer(hdr)) {
                out = atom_bigint_copy(dst, integer_in_store(universe, id, (const uint8_t *)(hdr + 1)));
                break;
            }
            if (!hdr->arity_or_len) {
                out = integer_payload_read(dst, (const uint8_t *)(hdr + 1),
                                           term_universe_aux_data(hdr));
                break;
            }
#endif
            out = atom_bigint_from_record(dst, tu_bigint_cstr(universe, id));
            break;
        case GV_RATIONAL:
            out = atom_rational(dst, tu_rational_cstr(universe, id));
            break;
        case GV_SPACE:
        case GV_STATE:
        case GV_CAPTURE:
        case GV_BINDINGS:
        case GV_TENSOR:
        case GV_FOREIGN:
        case GV_STRUCTURAL:
        case GV_SEAL:
        case GV_TERM_GRAPH:
        case GV_PRIME_NEED_CAPABILITY:
        case GV_PRIME_CONTEXT:
            return NULL;
        case GV_INTERNAL_TAG:
            out = atom_internal_tag(
                dst, (CettaInternalTag)term_universe_aux_data(hdr));
            break;
        }
        break;
    case ATOM_EXPR:
        return NULL;
    }
    return out;
}

/* An expression whose children are being copied. */
typedef struct {
    AtomId id;
    CettaExprLen len;
    CettaExprIndex next;
    Atom **elems;
    Atom **into;
} TermUniverseCopyFrame;

/* The stack is explicit, so a term may be nested as deeply as memory
 * allows. */
static Atom *term_universe_copy_atom_impl(const TermUniverse *universe,
                                          Arena *dst, AtomId id,
                                          CettaFrameIdentity epoch,
                                          bool rename_epoch_vars,
                                          TermUniverseCopyMemo *memo) {
    TermUniverseCopyFrame inline_stack[16];
    TermUniverseCopyFrame *stack = inline_stack;
    uint32_t used = 0u, cap = sizeof(inline_stack) / sizeof(*inline_stack);
    Atom *result = NULL;
    Atom **into = &result;
    if (!universe || !dst)
        return NULL;
    for (;;) {
        if (id == CETTA_ATOM_ID_NONE)
            goto failed;
        Atom *out = term_universe_copy_memo_lookup(memo, id);
        const CettaTermHdr *hdr = out ? NULL : tu_hdr_held(universe, id);
        if (out) {
            cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_TERM_UNIVERSE_COPY_MEMO_HIT);
            *into = out;
        } else if (hdr && (AtomKind)hdr->tag == ATOM_EXPR) {
            CettaExprLen len = tu_arity(universe, id);
            Atom **elems = NULL;
            if (!cetta_expr_len_mul_fits_size(len, sizeof(Atom *)) ||
                !term_universe_store_stack_grow(
                    (void **)&stack, inline_stack, &cap, used,
                    (uint64_t)used + 1u, sizeof(*stack)) ||
                (len > 0 &&
                 !(elems = arena_alloc(dst, sizeof(Atom *) * (size_t)len))))
                goto failed;
            stack[used++] = (TermUniverseCopyFrame){
                .id = id, .len = len, .elems = elems, .into = into };
        } else {
            out = term_universe_copy_leaf(universe, dst, id, hdr, epoch,
                                          rename_epoch_vars, memo);
            if (!term_universe_copy_finish(universe, id, out, memo))
                goto failed;
            *into = out;
        }
        while (used > 0u && stack[used - 1u].next == stack[used - 1u].len) {
            TermUniverseCopyFrame *done = &stack[--used];
            out = atom_expr_shared(dst, done->elems, done->len);
            if (!term_universe_copy_finish(universe, done->id, out, memo))
                goto failed;
            *done->into = out;
        }
        if (used == 0u)
            break;
        /* A symbol reader can grow the store while a child is copied.
         * Reacquire the parent's record for each edge. */
        TermUniverseCopyFrame *open = &stack[used - 1u];
        into = &open->elems[open->next];
        id = tu_child_from_header(
            universe, tu_hdr_held(universe, open->id), open->next++);
    }
release:
    if (stack != inline_stack)
        free(stack);
    return result;
failed:
    result = NULL;
    goto release;
}

static Atom *term_universe_copy_atom_locked(const TermUniverse *universe,
                                            Arena *dst, AtomId id) {
    TermUniverseCopyMemo memo;
    term_universe_copy_memo_init(&memo);
    cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_TERM_UNIVERSE_COPY_CALL);
    Atom *out = term_universe_copy_atom_impl(universe, dst, id, CETTA_FRAME_IDENTITY_NONE, false, &memo);
    term_universe_copy_memo_free(&memo);
    return out;
}

Atom *term_universe_copy_atom(const TermUniverse *universe, Arena *dst,
                              AtomId id) {
    TU_SECTION(universe);
    return term_universe_copy_atom_locked(universe, dst, id);
}

Atom *term_universe_copy_atom_read_symbols(
    const TermUniverse *universe, Arena *dst, AtomId id,
    TermUniverseSymbolRead read, void *context) {
    TU_SECTION(universe);
    TermUniverseCopyMemo memo;
    term_universe_copy_memo_init(&memo);
    memo.read_symbol = read;
    memo.read_context = context;
    cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_TERM_UNIVERSE_COPY_CALL);
    Atom *out = term_universe_copy_atom_impl(universe, dst, id, CETTA_FRAME_IDENTITY_NONE, false, &memo);
    term_universe_copy_memo_free(&memo);
    return out;
}

Atom *term_universe_copy_atom_epoch(const TermUniverse *universe, Arena *dst,
                                    AtomId id, CettaFrameIdentity epoch) {
    TU_SECTION(universe);
    TermUniverseCopyMemo memo;
    term_universe_copy_memo_init(&memo);
    cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_TERM_UNIVERSE_COPY_CALL);
    Atom *out = term_universe_copy_atom_impl(universe, dst, id, epoch, true, &memo);
    term_universe_copy_memo_free(&memo);
    return out;
}

char *term_universe_atom_to_string(Arena *a, const TermUniverse *universe,
                                   AtomId id) {
    TU_SECTION(universe);
    const CettaTermHdr *hdr = tu_hdr_held(universe, id);
    if (!a || !universe || id == CETTA_ATOM_ID_NONE ||
        !term_universe_entry_held(universe, id))
        return NULL;
    if (!hdr) {
        Atom *atom = term_universe_peek_atom_locked(universe, id);
        return atom ? atom_to_string(a, atom) : NULL;
    }
    if (hdr->tag == ATOM_GROUNDED && (GroundedKind)hdr->subtag == GV_STRING) {
        size_t len = tu_string_len(universe, id);
        char *copy = arena_alloc(a, len + 1u);
        memcpy(copy, tu_string_cstr(universe, id), len);
        copy[len] = '\0';
        return copy;
    }

    TermUniverseStringBuilder sb = {0};
    term_universe_sb_append_atom_text(&sb, universe, id);
    return term_universe_sb_finish(&sb, a);
}

char *term_universe_atom_to_parseable_string(Arena *a,
                                             const TermUniverse *universe,
                                             AtomId id) {
    TU_SECTION(universe);
    const CettaTermHdr *hdr = tu_hdr_held(universe, id);
    if (!a || !universe || id == CETTA_ATOM_ID_NONE ||
        !term_universe_entry_held(universe, id))
        return NULL;
    if (!hdr) {
        Atom *atom = term_universe_peek_atom_locked(universe, id);
        return atom ? atom_to_parseable_string(a, atom) : NULL;
    }

    TermUniverseStringBuilder sb = {0};
    term_universe_sb_append_atom_text(&sb, universe, id);
    return term_universe_sb_finish(&sb, a);
}

static bool term_universe_intern_reserve(TermUniverse *universe,
                                         size_t min_slots) {
    size_t width = 0;
    if (!universe)
        return false;
    if (universe->intern_slots && universe->intern_mask + 1 >= min_slots)
        return true;
    width = term_universe_slot_storage_width_bytes(universe);
    if (width == 0) {
        term_universe_set_error(universe,
                                TERM_UNIVERSE_ERROR_UNSUPPORTED_STORE_FORMAT);
        return false;
    }
    width = term_universe_intern_pair_width(width);
    size_t size = 1024;
    while (size < min_slots) {
        if (size > SIZE_MAX / 2u) {
            term_universe_set_error(universe,
                                    TERM_UNIVERSE_ERROR_STORAGE_TOO_LARGE);
            return false;
        }
        size <<= 1;
    }
    if (size > SIZE_MAX / width) {
        term_universe_set_error(universe,
                                TERM_UNIVERSE_ERROR_STORAGE_TOO_LARGE);
        return false;
    }
    uint8_t *next = cetta_malloc(width * size);
    if (!next) {
        term_universe_set_error(universe,
                                TERM_UNIVERSE_ERROR_ALLOCATION_FAILED);
        return false;
    }
    memset(next, 0, width * size);
    size_t next_mask = size - 1;
    /* Each pair moves by its tag alone; no record is read. */
    if (universe->intern_slots) {
        for (size_t i = 0; i <= universe->intern_mask; i++) {
            uint32_t tag = term_universe_intern_tag_at(
                universe->intern_slots, width, i);
            if (tag == 0u)
                continue;
            AtomId id = term_universe_intern_id_at(
                universe->intern_slots, width, i);
            for (size_t probe = 0; probe < size; probe++) {
                size_t idx = term_universe_intern_index(
                    tag, probe, next_mask, universe->intern_key);
                if (term_universe_intern_tag_at(next, width, idx) == 0u) {
                    term_universe_intern_store_pair(
                        next, width, idx, tag, id);
                    break;
                }
            }
        }
        free(universe->intern_slots);
    }
    universe->intern_slots = next;
    universe->intern_mask = next_mask;
    return true;
}

/* Atoms come from arenas at a fixed stride, so their addresses differ
 * mostly in middle bits; the table takes the low bits of the hash, and a
 * full mix spreads every address bit into them. */
static uint32_t term_universe_ptr_hash(Atom *atom) {
    uint64_t bits = (uint64_t)(uintptr_t)atom;
    bits ^= bits >> 33;
    bits *= UINT64_C(0xff51afd7ed558ccd);
    bits ^= bits >> 33;
    bits *= UINT64_C(0xc4ceb9fe1a85ec53);
    bits ^= bits >> 33;
    return (uint32_t)bits;
}

/* Tags follow the IDs in the same allocation. Zero denotes a vacant slot.
 * A probe need only load and decode an ID when its tag matches. */
static inline uint8_t *term_universe_ptr_tags(const TermUniverse *universe) {
    return universe->ptr_slots +
           term_universe_slot_storage_width_bytes(universe) *
               (universe->ptr_mask + 1u);
}

static inline uint8_t term_universe_ptr_tag(uint32_t hash) {
    uint8_t tag = (uint8_t)(hash >> 24);
    return tag ? tag : 1u;
}

static bool term_universe_ptr_reserve(TermUniverse *universe,
                                      size_t min_slots) {
    size_t width = 0;
    if (!universe)
        return false;
    if (universe->ptr_slots && universe->ptr_mask + 1 >= min_slots)
        return true;
    width = term_universe_slot_storage_width_bytes(universe);
    if (width == 0) {
        term_universe_set_error(universe,
                                TERM_UNIVERSE_ERROR_UNSUPPORTED_STORE_FORMAT);
        return false;
    }
    size_t size = 1024;
    while (size < min_slots) {
        if (size > SIZE_MAX / 2u) {
            term_universe_set_error(universe,
                                    TERM_UNIVERSE_ERROR_STORAGE_TOO_LARGE);
            return false;
        }
        size <<= 1;
    }
    if (size > SIZE_MAX / (width + 1u)) {
        term_universe_set_error(universe,
                                TERM_UNIVERSE_ERROR_STORAGE_TOO_LARGE);
        return false;
    }
    uint8_t *next = cetta_malloc((width + 1u) * size);
    if (!next) {
        term_universe_set_error(universe,
                                TERM_UNIVERSE_ERROR_ALLOCATION_FAILED);
        return false;
    }
    memset(next, 0, (width + 1u) * size);
    uint8_t *next_tags = next + width * size;
    size_t next_mask = size - 1;
    TU_COLLECTION_PROBE_ENTER();
    if (universe->ptr_slots) {
        for (size_t i = 0; i <= universe->ptr_mask; i++) {
            uint64_t slot =
                term_universe_load_slot_value(universe, universe->ptr_slots, i);
            if (slot == 0)
                continue;
            AtomId id = slot - 1;
            Atom *atom = term_universe_decoded_atom_at_held(universe, id);
            if (!atom)
                continue;
            uint32_t h = term_universe_ptr_hash(atom);
            for (size_t probe = 0; probe < size; probe++) {
                size_t idx = ((size_t)h + probe) & next_mask;
                if (term_universe_load_slot_value(universe, next, idx) == 0) {
                    (void)term_universe_store_slot_value(
                        term_universe_store_format(universe), next, idx, slot);
                    next_tags[idx] = term_universe_ptr_tag(h);
                    break;
                }
            }
        }
        free(universe->ptr_slots);
    }
    TU_COLLECTION_PROBE_LEAVE();
    universe->ptr_slots = next;
    universe->ptr_mask = next_mask;
    return true;
}

typedef struct {
    size_t index;
    uint8_t tag;
} PointerVacancy;

static AtomId term_universe_lookup_ptr_id_probing(
        const TermUniverse *universe, Atom *src, PointerVacancy *vacancy) {
    if (!universe || !universe->ptr_slots || !src)
        return CETTA_ATOM_ID_NONE;
    /* Besides shared atoms and the current decode arenas, the table can
     * hold roots of fallback images. Their presence need not force a
     * pointer probe for every temporary term in an unrelated arena. */
    if (src->arena_id != 0u &&
        (!universe->persistent_arena ||
         !term_universe_decoded_identity(universe, src->arena_id)) &&
        (!universe->fallbacks ||
         !(universe->fallbacks->root_arenas & term_universe_arena_bit(src->arena_id))))
        return CETTA_ATOM_ID_NONE;
    uint32_t h = term_universe_ptr_hash(src);
    uint8_t tag = term_universe_ptr_tag(h);
    const uint8_t *tags = term_universe_ptr_tags(universe);
    for (size_t probe = 0; probe <= universe->ptr_mask; probe++) {
        size_t idx = ((size_t)h + probe) & universe->ptr_mask;
        uint8_t stored_tag = tags[idx];
        if (stored_tag == 0) {
            if (vacancy)
                *vacancy = (PointerVacancy){idx, tag};
            return CETTA_ATOM_ID_NONE;
        }
        if (stored_tag != tag)
            continue;
        AtomId id = term_universe_load_slot_value(universe, universe->ptr_slots, idx) - 1u;
        if (term_universe_decoded_atom_at_held(universe, id) == src)
            return id;
    }
    return CETTA_ATOM_ID_NONE;
}

/* The entry a view names itself, for an operation that holds the section. */
static inline AtomId term_universe_view_origin_held(
    const TermUniverse *universe, const Atom *atom) {
    const AtomStoredOrigin *origin = atom_stored_origin(atom);
    return origin && universe && origin->owner == universe &&
           origin->instance_id == universe->instance_id &&
           origin->storage_epoch == universe->storage_epoch &&
           origin->collection_epoch == universe->collection_epoch
        ? (AtomId)origin->id : CETTA_ATOM_ID_NONE;
}

AtomId term_universe_view_origin(const TermUniverse *universe,
                                 const Atom *atom) {
    TU_SECTION(universe);
    return term_universe_view_origin_held(universe, atom);
}

bool term_universe_copy_decoded_source_ids(
    TermUniverse *universe, AtomId id, const Atom *view,
    VarId *inline_ids, uint32_t inline_cap, VarId **ids_out,
    uint32_t *count_out) {
    if (!ids_out || !count_out)
        return false;
    *ids_out = NULL;
    *count_out = 0u;
    if (!universe || !view || id == CETTA_ATOM_ID_NONE)
        return false;
    TU_SECTION(universe);
    if (term_universe_decoded_atom_at_held(universe, id) != view ||
        !tu_hdr(universe, id))
        return false;
    const CettaTermVariableSupport *support = NULL;
    if (!term_universe_variable_support(universe, id, &support) ||
        !support || support->count == 0u ||
        (size_t)support->count > SIZE_MAX / sizeof(VarId))
        return false;
    VarId *ids = support->count <= inline_cap
        ? inline_ids : cetta_malloc((size_t)support->count * sizeof(*ids));
    if (!ids)
        return false;
    CettaTermVariableSupportIterator iterator;
    cetta_term_variable_support_iterator_init(&iterator, support);
    uint64_t base;
    uint32_t count = 0u;
    while (cetta_term_variable_support_iterator_next(&iterator, &base))
        ids[count++] = var_id_from_base(base);
    *ids_out = ids;
    *count_out = count;
    return true;
}

static inline AtomId term_universe_probe_ptr(
        const TermUniverse *universe, Atom *src, PointerVacancy *vacancy) {
    /* A view names its entry itself. */
    AtomId id = term_universe_view_origin_held(universe, src);
    if (id != CETTA_ATOM_ID_NONE) {
        TU_COLLECTION_FOUND(universe, id);
        return id;
    }
    TU_COLLECTION_PROBE_ENTER();
    id = term_universe_lookup_ptr_id_probing(universe, src, vacancy);
    TU_COLLECTION_PROBE_LEAVE();
    TU_COLLECTION_FOUND(universe, id);
    return id;
}

static AtomId term_universe_lookup_ptr_id(const TermUniverse *universe,
                                          Atom *src) {
    return term_universe_probe_ptr(universe, src, NULL);
}

static bool term_universe_fill_ptr_slot(
        TermUniverse *universe, AtomId id, PointerVacancy slot) {
    if (!term_universe_store_slot_value(term_universe_store_format(universe),
                                        universe->ptr_slots, slot.index,
                                        (uint64_t)id + 1u))
        return false;
    term_universe_ptr_tags(universe)[slot.index] = slot.tag;
    universe->ptr_used++;
    return true;
}

/* Both callers already hold the decoded atom for this id. Growing
 * the pointer index changes its slots, leaving the decoded pages intact. */
static bool term_universe_insert_ptr_id(TermUniverse *universe, AtomId id,
                                         Atom *atom) {
    if (!universe || !universe->ptr_slots || !atom)
        return false;
    uint32_t h = term_universe_ptr_hash(atom);
    for (size_t probe = 0; probe <= universe->ptr_mask; probe++) {
        size_t idx = ((size_t)h + probe) & universe->ptr_mask;
        uint64_t slot =
            term_universe_load_slot_value(universe, universe->ptr_slots, idx);
        if (slot == 0)
            return term_universe_fill_ptr_slot(universe, id,
                (PointerVacancy){idx, term_universe_ptr_tag(h)});
        if (slot - 1 == id)
            return true;
    }
    return false;
}

/* A pair of a stored expression and an equal one is compared once. */
static bool term_universe_entry_eq_atom_in(
    const TermUniverse *universe, AtomId id, Atom *src,
    AtomPairMemory *equal) {
    const CettaTermHdr *hdr = tu_hdr_held(universe, id);
    if (!src)
        return false;
    if (!hdr) {
        Atom *decoded = term_universe_decoded_atom_at_held(universe, id);
        return decoded && atom_eq(decoded, src);
    }

    const uint8_t *payload = term_universe_payload_held(universe, id);
    switch ((AtomKind)hdr->tag) {
    case ATOM_SYMBOL:
        return src->kind == ATOM_SYMBOL && atom_symbol_current_id(src) == hdr->sym_or_head;
    case ATOM_VAR:
        return src->kind == ATOM_VAR &&
               var_id_eq(src->var_id, term_universe_load_var_id(payload));
    case ATOM_GROUNDED:
        if (src->kind != ATOM_GROUNDED ||
            src->ground.gkind != (GroundedKind)hdr->subtag) {
            return false;
        }
        switch ((GroundedKind)hdr->subtag) {
        case GV_INT:
            return src->ground.ival == term_universe_load_i64(payload);
        case GV_FLOAT:
        {
            /* A record is one term: a float by its bits. */
            double stored = term_universe_load_double(payload);
            return memcmp(&src->ground.fval, &stored, sizeof(stored)) == 0;
        }
        case GV_BOOL:
            return src->ground.bval == (term_universe_aux_data(hdr) != 0);
        case GV_STRING: {
            uint32_t len = term_universe_aux_data(hdr);
            return src->ground.slen == len &&
                   memcmp(src->ground.sval, payload, len) == 0;
        }
        case GV_BIGINT: {
            uint32_t len = term_universe_aux_data(hdr);
#if CETTA_PACK_NUMERALS
            if (shared_integer(hdr))
                return atom_bigint_equal(src, integer_in_store(universe, id, payload));
            if (!hdr->arity_or_len) return integer_payload_matches(src, payload, len);
#endif
            const char *text = atom_bigint_cstr(src);
            return strlen(text) == len &&
                   memcmp(text, payload, len) == 0;
        }
        case GV_RATIONAL: {
            uint32_t len = term_universe_aux_data(hdr);
            const char *text = atom_rational_cstr(src);
            return strlen(text) == len &&
                   memcmp(text, payload, len) == 0;
        }
        case GV_SPACE:
        case GV_STATE:
        case GV_CAPTURE:
        case GV_BINDINGS:
        case GV_TENSOR:
        case GV_FOREIGN:
        case GV_STRUCTURAL:
        case GV_SEAL:
        case GV_TERM_GRAPH:
        case GV_PRIME_NEED_CAPABILITY:
        case GV_PRIME_CONTEXT:
            return false;
        case GV_INTERNAL_TAG:
            return src->ground.ival == (int64_t)term_universe_aux_data(hdr);
        }
        return false;
    case ATOM_EXPR: {
        uint32_t len = term_universe_aux_data(hdr);
        if (src->kind != ATOM_EXPR || src->expr.len != len)
            return false;
        if (atom_head_symbol_id(src) != hdr->sym_or_head)
            return false;
        AtomPair pair = {(uint64_t)id, 0u, (uint64_t)(uintptr_t)src, 0u};
        if (atom_pair_memory_knows(equal, pair))
            return true;
        uint64_t begun = atom_pair_memory_begin(equal, len);
        size_t atom_id_width = term_universe_atom_id_storage_width_bytes(universe);
        for (uint32_t i = 0; i < len; i++) {
            AtomId child_id = term_universe_load_stored_atom_id(
                universe, payload + ((size_t)i * atom_id_width));
            if (!term_universe_entry_eq_atom_in(universe, child_id,
                                                src->expr.elems[i], equal)) {
                return false;
            }
        }
        atom_pair_memory_finish(equal, pair, begun);
        return true;
    }
    }
    return false;
}

static bool term_universe_entry_eq_atom(const TermUniverse *universe, AtomId id,
                                        Atom *src) {
    AtomPairMemory equal = {0};
    bool same = term_universe_entry_eq_atom_in(universe, id, src, &equal);
    atom_pair_memory_end(&equal);
    return same;
}

static AtomId term_universe_lookup_stable_id_probing(
                                             const TermUniverse *universe,
                                             Atom *src) {
    if (!universe || !src)
        return CETTA_ATOM_ID_NONE;
    if (src->kind == ATOM_GROUNDED && src->ground.gkind == GV_INT)
        return term_universe_lookup_integer(universe, src->ground.ival, NULL);
    if (!universe->intern_slots)
        return CETTA_ATOM_ID_NONE;
    if (src->kind == ATOM_EXPR) {
        bool stable = false;
        AtomId id = term_universe_stable_atom_id_iterative(
            (TermUniverse *)universe, src, false, &stable);
        return stable ? id : CETTA_ATOM_ID_NONE;
    }
    if (src->kind == ATOM_GROUNDED) {
        /* Lookup only: the record functions intern nothing when told not to. */
        TermUniverse *records = (TermUniverse *)universe;
        switch (src->ground.gkind) {
        case GV_FLOAT:
            return term_universe_float_record(records, src->ground.fval, false);
        case GV_BOOL:
            return term_universe_bool_record(records, src->ground.bval, false);
        case GV_STRING:
            return term_universe_string_record(records, src->ground.sval,
                                               src->ground.slen, false);
        case GV_BIGINT:
            return term_universe_bigint_atom(records, src, false);
        case GV_RATIONAL:
            return term_universe_rational_record(
                records, atom_rational_cstr(src), false);
        case GV_INTERNAL_TAG:
            return term_universe_stable_tag_record(records, src->ground.ival,
                                                   false);
        default:
            break;
        }
    }
    cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_TERM_UNIVERSE_LOOKUP);
    TU_DIAG_INC((TermUniverse *)universe, legacy_hash_recompute_count);
    uint32_t h = atom_hash(src);
    uint32_t tag = term_universe_intern_tag(
        term_universe_coordinate(term_universe_atom_slot_hash(src)));
    size_t width = term_universe_intern_width(universe);
    for (size_t probe = 0; probe <= universe->intern_mask; probe++) {
        size_t idx = term_universe_intern_index(
            tag, probe, universe->intern_mask, universe->intern_key);
        uint32_t have_tag = term_universe_intern_tag_at(
            universe->intern_slots, width, idx);
        if (have_tag == 0u)
            return CETTA_ATOM_ID_NONE;
        if (have_tag != tag)
            continue;
        AtomId id = term_universe_intern_id_at(
            universe->intern_slots, width, idx);
        const CettaTermHdr *hdr = tu_hdr_held(universe, id);
        if (term_universe_entry_held(universe, id) && hdr && hdr->hash32 == h &&
            term_universe_entry_eq_atom(universe, id, src)) {
            cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_TERM_UNIVERSE_HIT);
            return id;
        }
    }
    return CETTA_ATOM_ID_NONE;
}

static AtomId term_universe_lookup_stable_id(const TermUniverse *universe,
                                             Atom *src) {
    TU_COLLECTION_PROBE_ENTER();
    AtomId id = term_universe_lookup_stable_id_probing(universe, src);
    TU_COLLECTION_PROBE_LEAVE();
    TU_COLLECTION_FOUND(universe, id);
    return id;
}

static AtomId term_universe_lookup_atom_id_locked(const TermUniverse *universe,
                                                  Atom *src) {
    if (!universe || !src)
        return CETTA_ATOM_ID_NONE;
    AtomId existing_ptr = term_universe_lookup_ptr_id(universe, src);
    if (existing_ptr != CETTA_ATOM_ID_NONE)
        return existing_ptr;
    if (!term_universe_atom_is_stable(src))
        return CETTA_ATOM_ID_NONE;
    /* Reuse the borrowed reader for bounded shallow structure. Its unknown
     * result retains the iterative path for deeper or wider graphs. */
    bool complete = true;
    AtomId stable_id = term_universe_lookup_atom_id_borrowed(
        universe, src, 0u, true, &complete);
    if (!complete) {
        bool stable = false;
        stable_id = term_universe_stable_atom_id_after_root_miss(
            (TermUniverse *)universe, src, false, &stable, NULL);
        if (!stable)
            return CETTA_ATOM_ID_NONE;
    }
    /* A snapshot preserves the graph's pointer identities outside the
     * structural intern table. A miss there is inconclusive even for a
     * shallow expression whose ordinary lookup finished. */
    if (stable_id == CETTA_ATOM_ID_NONE && universe->snapshot_entries) {
        for (size_t i = 0u; i < universe->len; i++) {
            const TermEntry *entry = &universe->entries[i];
            if (!term_universe_entry_has_blob(entry) && term_universe_decoded_at_held(universe, i) &&
                atom_eq(term_universe_decoded_at_held(universe, i), src))
                return term_universe_physical_index_to_atom_id(universe, i);
        }
    }
    return stable_id;
}

AtomId term_universe_lookup_atom_id(const TermUniverse *universe, Atom *src) {
    TU_SECTION(universe);
    return term_universe_lookup_atom_id_locked(universe, src);
}

AtomId term_universe_lookup_expression_coordinates(
        const TermUniverse *universe, Atom *const *coordinates,
        CettaExprLen coordinate_count) {
    TU_SECTION(universe);
    enum { TERM_UNIVERSE_LOOKUP_INLINE_COORDINATES = 16u };
    if (!universe ||
        (coordinate_count > 0u && !coordinates) ||
        !cetta_expr_len_mul_fits_size(
            coordinate_count, sizeof(AtomId))) {
        return CETTA_ATOM_ID_NONE;
    }
    AtomId inline_ids[TERM_UNIVERSE_LOOKUP_INLINE_COORDINATES];
    AtomId *child_ids =
        coordinate_count <= TERM_UNIVERSE_LOOKUP_INLINE_COORDINATES
            ? inline_ids
            : cetta_malloc((size_t)coordinate_count * sizeof(*child_ids));
    if (!child_ids)
        return CETTA_ATOM_ID_NONE;
    AtomId result = CETTA_ATOM_ID_NONE;
    for (CettaExprIndex index = 0u;
         index < coordinate_count; index++) {
        bool complete = true;
        child_ids[index] = term_universe_lookup_atom_id_borrowed(
            universe, coordinates[index], 0u, false, &complete);
        if (!complete) {
            child_ids[index] = term_universe_lookup_atom_id_locked(
                universe, coordinates[index]);
        }
        if (child_ids[index] == CETTA_ATOM_ID_NONE)
            goto done;
    }
    result = term_universe_expr_id_from_ids(
        (TermUniverse *)universe, child_ids, coordinate_count, false);
done:
    if (child_ids != inline_ids)
        free(child_ids);
    return result;
}

AtomId term_universe_lookup_symbol_application(
        const TermUniverse *universe, SymbolId head,
        Atom *const *arguments, CettaExprLen argument_count) {
    TU_SECTION(universe);
    enum { TERM_UNIVERSE_LOOKUP_INLINE_APPLICATION = 16u };
    if (!universe || head == SYMBOL_ID_NONE ||
        (argument_count > 0u && !arguments) ||
        argument_count == UINT64_MAX ||
        !cetta_expr_len_mul_fits_size(
            argument_count + 1u, sizeof(AtomId))) {
        return CETTA_ATOM_ID_NONE;
    }

    CettaExprLen coordinate_count = argument_count + 1u;
    AtomId inline_ids[TERM_UNIVERSE_LOOKUP_INLINE_APPLICATION];
    AtomId *child_ids =
        coordinate_count <= TERM_UNIVERSE_LOOKUP_INLINE_APPLICATION
            ? inline_ids
            : cetta_malloc((size_t)coordinate_count * sizeof(*child_ids));
    if (!child_ids)
        return CETTA_ATOM_ID_NONE;

    CettaTermHdr head_hdr = {0};
    head_hdr.tag = (uint8_t)ATOM_SYMBOL;
    head_hdr.sym_or_head = head;
    head_hdr.aux32 = term_universe_aux_make(0u, false);
    head_hdr.hash32 = term_universe_hash_symbol_id(head);
    child_ids[0] = term_universe_lookup_record_id(
        universe, &head_hdr, NULL, 0u);
    AtomId result = CETTA_ATOM_ID_NONE;
    if (child_ids[0] == CETTA_ATOM_ID_NONE)
        goto done;

    for (CettaExprIndex index = 0u;
         index < argument_count; index++) {
        bool complete = true;
        child_ids[index + 1u] = term_universe_lookup_atom_id_borrowed(
            universe, arguments[index], 0u, false, &complete);
        if (!complete) {
            child_ids[index + 1u] = term_universe_lookup_atom_id_locked(
                universe, arguments[index]);
        }
        if (child_ids[index + 1u] == CETTA_ATOM_ID_NONE)
            goto done;
    }
    result = term_universe_expr_id_from_ids(
        (TermUniverse *)universe, child_ids, coordinate_count, false);
done:
    if (child_ids != inline_ids)
        free(child_ids);
    return result;
}

bool term_universe_root_token_capture(
        const TermUniverse *universe, AtomId root_id,
        TermUniverseRootToken *out) {
    TU_SECTION(universe);
    if (out)
        *out = (TermUniverseRootToken){0};
    if (!universe || !out || root_id == CETTA_ATOM_ID_NONE ||
        !term_universe_get_atom_at((TermUniverse *)universe, root_id, 0u)) {
        return false;
    }
    *out = (TermUniverseRootToken){
        .universe = universe,
        .instance_id = universe->instance_id,
        .storage_epoch = universe->storage_epoch,
        .collection_epoch = universe->collection_epoch,
        .root_id = root_id,
    };
    return true;
}

static bool term_universe_root_token_matches_live_universe_locked(
        TermUniverseRootToken token,
        const TermUniverse *live_universe) {
    return live_universe && token.universe == live_universe &&
        token.instance_id != 0u &&
        token.instance_id == live_universe->instance_id &&
        token.storage_epoch != 0u &&
        token.storage_epoch == live_universe->storage_epoch &&
        token.collection_epoch == live_universe->collection_epoch &&
        token.root_id != CETTA_ATOM_ID_NONE &&
        term_universe_get_atom_at((TermUniverse *)live_universe,
                                  token.root_id, 0u) != NULL;
}

bool term_universe_root_token_matches_live_universe(
        TermUniverseRootToken token,
        const TermUniverse *live_universe) {
    TU_SECTION(live_universe);
    return term_universe_root_token_matches_live_universe_locked(
        token, live_universe);
}

Atom *term_universe_root_token_resolve(
        TermUniverseRootToken token,
        const TermUniverse *live_universe) {
    TU_SECTION(live_universe);
    return term_universe_root_token_matches_live_universe_locked(
               token, live_universe)
        ? term_universe_read_at((TermUniverse *)live_universe, token.root_id)
        : NULL;
}

bool term_universe_atom_id_eq(const TermUniverse *universe, AtomId id,
                              Atom *src) {
    TU_SECTION(universe);
    if (!universe || id == CETTA_ATOM_ID_NONE || !src)
        return false;
    return term_universe_entry_eq_atom(universe, id, src);
}

static bool term_universe_insert_stable_id(TermUniverse *universe, AtomId id) {
    const CettaTermHdr *hdr = tu_hdr_held(universe, id);
    if (hdr && hdr->tag == ATOM_GROUNDED && hdr->subtag == GV_INT)
        return term_universe_lookup_integer(universe,
            term_universe_load_i64(term_universe_payload_held(universe, id)), NULL) == id;
    const TermEntry *entry =
        universe && universe->intern_slots ? term_universe_entry_held(universe, id)
                                           : NULL;
    if (!entry || !tu_hdr_held(universe, id))
        return false;
    uint32_t tag = term_universe_intern_tag(entry->coordinate);
    size_t width = term_universe_intern_width(universe);
    if (width == 8u && id >= UINT32_MAX)
        return false;
    for (size_t probe = 0; probe <= universe->intern_mask; probe++) {
        size_t idx = term_universe_intern_index(
            tag, probe, universe->intern_mask, universe->intern_key);
        uint32_t have_tag = term_universe_intern_tag_at(
            universe->intern_slots, width, idx);
        if (have_tag == 0u) {
            term_universe_intern_store_pair(
                universe->intern_slots, width, idx, tag, id);
            universe->intern_used++;
            return true;
        }
        if (have_tag == tag &&
            term_universe_intern_id_at(universe->intern_slots, width, idx) ==
                id)
            return true;
    }
    return false;
}

static Atom *term_universe_store_persistent_atom(TermUniverse *universe,
                                                 Atom *src) {
    Arena *dst = universe ? universe->persistent_arena : NULL;
    if (!dst || !src)
        return NULL;
    if (term_universe_atom_contains_epoch_var(src))
        return term_universe_canonicalize_atom(dst, src);
    if (term_universe_atom_is_stable(src))
        return atom_deep_copy_shared(dst, src);
    return atom_deep_copy(dst, src);
}

static TermUniverseFallbackImage *term_universe_fallback_new(
        const TermUniverse *universe, Atom *src) {
    TermUniverseFallbackImage *image = calloc(1u, sizeof(*image));
    if (!image)
        return NULL;
    atomic_init(&image->references, 1u);
    arena_init_detached(&image->syntax);
    /* Classification follows the destination owner, including an explicit
     * independent NULL domain, before constructors acquire native leases. */
    image->syntax.resource_scope = universe ? universe->resource_scope : NULL;
    image->syntax.read_elsewhere =
        image->syntax.resource_scope != arena_current_resource_scope();
    arena_set_block_growth(&image->syntax, 256u);
    /* The caller has already canonicalized unscoped syntax. An opaque
     * child must not erase the variable identities of a scoped term. */
    image->root = atom_deep_copy(&image->syntax, src);
    if (!image->root) {
        term_universe_fallback_release(image);
        return NULL;
    }
    image->bytes = sizeof(*image) + image->syntax.reserved_bytes +
                   image->syntax.external_bytes;
    return image;
}

static bool term_universe_borrow_scope(const TermUniverse *universe, Arena *dst) {
    extern bool eval_resource_scope_hold(Arena *, void *) __attribute__((weak));
    return !universe || !dst || !universe->resource_scope ||
        !eval_resource_scope_hold ||
        eval_resource_scope_hold(dst, universe->resource_scope);
}

static bool term_universe_fallback_hold(TermUniverseFallbackImage *image,
                                        Arena *dst, bool resource) {
    if (image->syntax.state_root_acquisition_generation)
        return arena_retain_state_resource_sized_with_storage(dst, image,
            term_universe_fallback_retain, term_universe_fallback_release,
            image->bytes, image->bytes, term_universe_fallback_storage);
    return resource
        ? arena_retain_resource_sized_with_storage(dst, image,
            term_universe_fallback_retain, term_universe_fallback_release,
            image->bytes, image->bytes, term_universe_fallback_storage)
        : arena_retain_owner_sized_with_storage(dst, image,
            term_universe_fallback_retain, term_universe_fallback_release,
            image->bytes, term_universe_fallback_storage);
}

static Atom *term_universe_fallback_view(TermUniverseFallbackImage *image,
                                         Arena *dst) {
    if (dst->hashcons)
        return atom_deep_copy(dst, image->root);
    return term_universe_fallback_hold(image, dst, true)
        ? image->root : NULL;
}

static void term_universe_track_ptr_id(TermUniverse *universe, AtomId id,
                                        Atom *atom) {
    PointerVacancy vacancy = {0};
    if (term_universe_probe_ptr(universe, atom, &vacancy) != CETTA_ATOM_ID_NONE)
        return;
    size_t needed = universe->ptr_slots ? (universe->ptr_mask + 1) : 0;
    /* Keep short-lived stores in their first allocation. On grown
     * tables, misses for freshly built terms traverse whole clusters,
     * so leave half the slots free. */
    size_t limit = needed == 1024u ? needed * 7u / 10u : needed / 2u;
    if (universe->ptr_used >= limit) {
        size_t min_slots = 0;
        if (!term_universe_double_request(universe, needed, 1024,
                                          &min_slots) ||
            !term_universe_ptr_reserve(universe, min_slots))
            return;
    } else if (vacancy.tag) {
        /* No intervening mutation or growth. Publish in the same slot
         * where the miss stopped, including at the end of a cluster. */
        (void)term_universe_fill_ptr_slot(universe, id, vacancy);
        return;
    }
    (void)term_universe_insert_ptr_id(universe, id, atom);
}

AtomId term_universe_store_snapshot_image(TermUniverse *universe,
        const AtomDeepCopySession *snapshot, const Atom *source) {
    if (!universe || !universe->persistent_arena) return CETTA_ATOM_ID_NONE;
    TU_SECTION(universe);
    Atom *image = atom_deep_copy_session_snapshot_image(
        snapshot, universe->persistent_arena, source);
    if (!image) return CETTA_ATOM_ID_NONE;
    AtomId existing = term_universe_lookup_ptr_id(universe, image);
    if (existing != CETTA_ATOM_ID_NONE) return existing;
    term_universe_clear_error(universe);
    if (!term_universe_atom_id_capacity_available(universe) ||
        universe->len == SIZE_MAX ||
        !term_universe_reserve_entries(universe, universe->len + 1u))
        return CETTA_ATOM_ID_NONE;
    size_t capacity = universe->ptr_slots ? universe->ptr_mask + 1u : 0u;
    if (!capacity || universe->ptr_used >= capacity / 2u) {
        size_t requested = 0u;
        if (!term_universe_double_request(universe, capacity, 1024u, &requested) ||
            !term_universe_ptr_reserve(universe, requested)) return CETTA_ATOM_ID_NONE;
    }
    size_t index = universe->len;
    AtomId id = term_universe_physical_index_to_atom_id(universe, index);
    if (id == CETTA_ATOM_ID_NONE) return CETTA_ATOM_ID_NONE;
    if (!term_universe_set_decoded_at(universe, index, image))
        return CETTA_ATOM_ID_NONE;
    universe->entries[index] = (TermEntry){.record = CETTA_TERM_ENTRY_BLOB_NONE};
    TU_PUBLISH(universe->len, index + 1u);
    if (!term_universe_insert_ptr_id(universe, id, image)) {
        TU_PUBLISH(universe->len, index);
        (void)term_universe_set_decoded_at(universe, index, NULL);
        universe->entries[index] = (TermEntry){.record = CETTA_TERM_ENTRY_BLOB_NONE};
        return CETTA_ATOM_ID_NONE;
    }
    universe->live_entries++;
    if (universe->counting) term_universe_count_birth(universe, index);
    universe->snapshot_entries = true;
    cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_TERM_UNIVERSE_FALLBACK_ENTRY);
    cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_TERM_UNIVERSE_INSERT);
    return id;
}

static AtomId term_universe_store_prepared_atom_id(TermUniverse *universe,
                                                   Atom *src) {
    if (!universe || !src)
        return CETTA_ATOM_ID_NONE;

    AtomId existing_ptr = term_universe_lookup_ptr_id(universe, src);
    if (existing_ptr != CETTA_ATOM_ID_NONE)
        return existing_ptr;

    bool stable = term_universe_atom_is_stable(src);
    if (!stable) {
        if (!term_universe_atom_id_capacity_available(universe))
            return CETTA_ATOM_ID_NONE;
        if (universe->free_slot_len == 0u &&
            !term_universe_reserve_entries(universe, universe->len + 1))
            return CETTA_ATOM_ID_NONE;
        TermUniverseFallbackImage *image = term_universe_fallback_new(universe, src);
        if (!image)
            return CETTA_ATOM_ID_NONE;
        TermEntry entry = {.record = CETTA_TERM_ENTRY_BLOB_NONE,
            .coordinate = term_universe_fallback_insert(universe, image)};
        if (!entry.coordinate) {
            term_universe_fallback_release(image);
            return CETTA_ATOM_ID_NONE;
        }
        size_t physical_index = universe->len;
        bool reused = term_universe_take_free_slot(universe, &physical_index);
        AtomId id = term_universe_physical_index_to_atom_id(universe,
                                                            physical_index);
        image->id = id;
        if (id == CETTA_ATOM_ID_NONE ||
            !term_universe_set_decoded_at(
                universe, physical_index,
                (Atom *)((uintptr_t)image->root | (uintptr_t)2u))) {
            term_universe_fallback_remove(universe, entry.coordinate);
            if (reused)
                term_universe_return_free_slot(universe, physical_index);
            return CETTA_ATOM_ID_NONE;
        }
        cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_TERM_UNIVERSE_FALLBACK_ENTRY);
        *tu_entry_mut(universe, physical_index) = entry;
        if (!reused)
            TU_PUBLISH(universe->len, universe->len + 1u);
        universe->live_entries++;
        if (universe->counting)
            term_universe_count_birth(universe, physical_index);
        cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_TERM_UNIVERSE_INSERT);
        term_universe_track_ptr_id(universe, id, image->root);
        return id;
    }

    switch (src->kind) {
    case ATOM_SYMBOL:
        return tu_intern_symbol_locked(universe, atom_symbol_current_id(src));
    case ATOM_VAR:
        if (src->name_key) {
            AtomId key_id = term_universe_store_atom_id_impl(
                universe, universe->persistent_arena, NULL, src->name_key, false);
            return key_id == CETTA_ATOM_ID_NONE
                       ? CETTA_ATOM_ID_NONE
                       : tu_intern_named_var_locked(universe, key_id, src->var_id);
        }
        return tu_intern_var_locked(universe, atom_symbol_current_id(src), src->var_id);
    case ATOM_GROUNDED:
        switch (src->ground.gkind) {
        case GV_INT:
            return tu_intern_int_locked(universe, src->ground.ival);
        case GV_FLOAT:
            return term_universe_float_record(universe, src->ground.fval, true);
        case GV_BOOL:
            return term_universe_bool_record(universe, src->ground.bval, true);
        case GV_STRING:
            return term_universe_string_record(universe, src->ground.sval,
                                               src->ground.slen, true);
        case GV_BIGINT:
            return term_universe_bigint_atom(universe, src, true);
        case GV_RATIONAL:
            return term_universe_rational_record(universe, atom_rational_cstr(src), true);
        case GV_SPACE:
        case GV_STATE:
        case GV_CAPTURE:
        case GV_BINDINGS:
        case GV_TENSOR:
        case GV_FOREIGN:
        case GV_STRUCTURAL:
        case GV_SEAL:
        case GV_TERM_GRAPH:
        case GV_PRIME_NEED_CAPABILITY:
        case GV_PRIME_CONTEXT:
            /* Filtered by the stable-grounded check above; keep the switch
               exhaustive for -Wswitch cleanliness. */
            return CETTA_ATOM_ID_NONE;
        case GV_INTERNAL_TAG:
            return term_universe_stable_tag_record(universe, src->ground.ival, true);
        }
        return CETTA_ATOM_ID_NONE;
    case ATOM_EXPR: {
        AtomId *child_ids = NULL;
        AtomId id = CETTA_ATOM_ID_NONE;
        if (!cetta_expr_len_fits_u32(src->expr.len)) {
            term_universe_set_error(universe,
                                    TERM_UNIVERSE_ERROR_STORAGE_TOO_LARGE);
            return CETTA_ATOM_ID_NONE;
        }
        if (src->expr.len != 0) {
            child_ids = cetta_malloc(sizeof(AtomId) * (size_t)src->expr.len);
            if (!child_ids)
                return CETTA_ATOM_ID_NONE;
            for (CettaExprIndex i = 0; i < src->expr.len; i++) {
                child_ids[i] = term_universe_store_prepared_atom_id(
                    universe, src->expr.elems[i]);
                if (child_ids[i] == CETTA_ATOM_ID_NONE) {
                    free(child_ids);
                    return CETTA_ATOM_ID_NONE;
                }
            }
        }
        id = tu_expr_from_ids_locked(universe, child_ids, src->expr.len);
        free(child_ids);
        return id;
    }
    }
    return CETTA_ATOM_ID_NONE;
}

/* The name a definition defines: that of its left side, or the one whose type
 * it declares.  NULL for any other term. */
static const Atom *term_universe_defined_name(const Atom *atom) {
    if (atom->kind != ATOM_EXPR || atom->expr.len < 3u ||
        (!atom_is_symbol_id(atom->expr.elems[0], g_builtin_syms.equals) &&
         !atom_is_symbol_id(atom->expr.elems[0], g_builtin_syms.colon) &&
         !atom_is_symbol_id(atom->expr.elems[0], g_builtin_syms.equals_percent)))
        return NULL;
    const Atom *defined = atom->expr.elems[1];
    if (defined->kind == ATOM_EXPR && defined->expr.len != 0u)
        defined = defined->expr.elems[0];
    return defined->kind == ATOM_SYMBOL ? defined : NULL;
}

/* A name first made while the program runs is kept as text, without a number,
 * and spaces and programs file a definition by the number of the name it
 * defines.  So that name gets its number here, before anybody files the
 * definition: filed without one, no call finds it.  The definition's other
 * names are its data and stay text.  Returns the definition copied into
 * SCRATCH when the symbol table holds all of its names by now: then it is
 * stored as if a file had held it, and an equal one is the same term.
 * Otherwise ATOM, which is kept as it stands; whoever files it reads the
 * number its name has now. */
static Atom *term_universe_number_definition(Arena *scratch, Atom *atom) {
    const Atom *defined = term_universe_defined_name(atom);
    if (!defined || atom_symbol_register_id(defined) == SYMBOL_ID_NONE)
        return atom;
    Atom *numbered = atom_deep_copy(scratch, atom);
    return numbered && term_universe_atom_is_stable(numbered) ? numbered : atom;
}

static AtomId term_universe_store_atom_id_impl(
    TermUniverse *universe, Arena *fallback, const Arena *source_arena,
    Atom *src, bool preserve_scope) {
    TermUniverseSourceMemoRun source_memo = {0};
    AtomId result = CETTA_ATOM_ID_NONE;
    Arena canonical_scratch;
    bool have_scratch = false;
    if (!src)
        goto done;
    if (!universe || !universe->persistent_arena) {
        (void)fallback;
        goto done;
    }
    (void)fallback;
    term_universe_clear_error(universe);
    source_memo = term_universe_source_memo_begin(
        universe, source_arena, src);

    Atom *lookup = src;
    if (!preserve_scope && term_universe_atom_contains_epoch_var(src)) {
        arena_init(&canonical_scratch);
        arena_set_hashcons(&canonical_scratch, NULL);
        lookup = term_universe_canonicalize_atom(&canonical_scratch, src);
        have_scratch = true;
    }
    AtomId existing_ptr = term_universe_lookup_ptr_id(universe, lookup);
    if (existing_ptr != CETTA_ATOM_ID_NONE) {
        result = existing_ptr;
        goto done;
    }
    if (__builtin_expect((lookup->structural_facts &
                          ATOM_STRUCTURAL_HAS_SPELLED_SYMBOL) != 0u, 0)) {
        if (!have_scratch) {
            arena_init_detached(&canonical_scratch);
            have_scratch = true;
        }
        lookup = term_universe_number_definition(&canonical_scratch, lookup);
    }
    if (term_universe_atom_is_stable(lookup)) {
        bool stable = false;
        /* A renamed copy's subterms are not the source arena's, so its walk
         * keeps the ids it finds itself. */
        AtomId stable_id = term_universe_stable_atom_id_after_root_miss(
            universe, lookup, true, &stable,
            source_memo.memo && !have_scratch ? &source_memo : NULL);
        if (!stable)
            goto done;
        TU_DIAG_INC(universe, legacy_top_down_stable_admissions);
        result = stable_id;
        goto done;
    }

    result = term_universe_store_prepared_atom_id(universe, lookup);

done:
    if (have_scratch)
        arena_free(&canonical_scratch);
    term_universe_source_memo_finish(&source_memo);
    return result;
}

AtomId term_universe_store_atom_id(TermUniverse *universe, Arena *fallback,
                                   Atom *src) {
    TU_SECTION(universe);
    return term_universe_store_atom_id_impl(universe, fallback, NULL, src, false);
}

AtomId term_universe_store_atom_id_from_source_arena(
    TermUniverse *universe, Arena *fallback, const Arena *source_arena,
    Atom *src) {
    TU_SECTION(universe);
    return term_universe_store_atom_id_impl(
        universe, fallback, source_arena, src, false);
}

AtomId term_universe_store_scoped_atom_id(TermUniverse *universe,
        const Arena *source_arena, Atom *src) {
    TU_SECTION(universe);
    return term_universe_store_atom_id_impl(universe, NULL, source_arena, src, true);
}

static Atom *term_universe_get_atom_at(TermUniverse *universe, AtomId id,
                                       uint32_t depth);
static Atom *term_universe_pin_at(TermUniverse *universe, AtomId id,
                                  uint32_t depth);

/* Decode one entry DEPTH levels below the decode that asked for it, its
 * children one level further down.  PINNED decodes into the persistent arena,
 * each child the persistent atom of its own entry, so a pinned atom shares
 * its subterms with every other pinned atom, as every decode did before
 * decoded copies went into epochs.  Compiled once for each PINNED
 * (term_universe_decode_atom_pinned, term_universe_decode_atom_read). */
static inline __attribute__((always_inline)) Atom *term_universe_decode_atom(
    TermUniverse *universe, AtomId id, uint32_t depth, bool pinned) {
    Arena *epoch = pinned || !universe->decode_epochs
        ? NULL : universe->decode_epochs->current;
    Arena *dst = epoch ? epoch : universe->persistent_arena;
    const CettaTermHdr *hdr = tu_hdr_held(universe, id);
    const uint8_t *payload = term_universe_payload_held(universe, id);
    if (!hdr || !payload || !dst)
        return NULL;

    switch ((AtomKind)hdr->tag) {
    case ATOM_SYMBOL:
        return atom_symbol_id(dst, hdr->sym_or_head);
    case ATOM_VAR:
        if (hdr->subtag == CETTA_VAR_SPELLING_NAME_KEY) {
            AtomId key_id = tu_var_name_key_id_locked(universe, id);
            Atom *key = pinned
                ? term_universe_pin_at(universe, key_id, depth + 1u)
                : term_universe_get_atom_at(universe, key_id, depth + 1u);
            return key ? atom_var_with_name_key(
                             dst, key,
                             term_universe_load_var_id(payload))
                       : NULL;
        }
        return atom_var_with_spelling(
            dst, hdr->sym_or_head, term_universe_load_var_id(payload));
    case ATOM_GROUNDED:
        switch (tu_ground_kind(universe, id)) {
        case GV_INT:
            return atom_int(dst, term_universe_load_i64(payload));
        case GV_FLOAT:
            return atom_float(dst, term_universe_load_double(payload));
        case GV_BOOL:
            return atom_bool(dst, term_universe_aux_data(hdr) != 0);
        case GV_STRING:
            return atom_string_n(dst, (const char *)payload,
                                 term_universe_aux_data(hdr));
        case GV_BIGINT:
#if CETTA_PACK_NUMERALS
            if (shared_integer(hdr))
                return atom_bigint_copy(dst, integer_in_store(universe, id, payload));
            if (!hdr->arity_or_len)
                return integer_payload_read(dst, payload, term_universe_aux_data(hdr));
#endif
            return atom_bigint_from_record(dst, (const char *)payload);
        case GV_RATIONAL:
            return atom_rational(dst, (const char *)payload);
        case GV_SPACE:
        case GV_STATE:
        case GV_CAPTURE:
        case GV_BINDINGS:
        case GV_TENSOR:
        case GV_FOREIGN:
        case GV_STRUCTURAL:
        case GV_SEAL:
        case GV_TERM_GRAPH:
        case GV_PRIME_NEED_CAPABILITY:
        case GV_PRIME_CONTEXT:
            return NULL;
        case GV_INTERNAL_TAG:
            return cetta_internal_tag_is_term_stable(
                       (int64_t)term_universe_aux_data(hdr))
                ? atom_internal_tag(
                      dst, (CettaInternalTag)term_universe_aux_data(hdr))
                : NULL;
        }
        return NULL;
    case ATOM_EXPR: {
        uint32_t len = term_universe_aux_data(hdr);
        /* The constructor copies the children: a few are gathered on the C
         * stack, more in the arena. */
        enum { INLINE_CHILDREN = 32 };
        Atom *inline_elems[INLINE_CHILDREN];
        Atom **elems = len <= INLINE_CHILDREN
            ? inline_elems : arena_alloc(dst, sizeof(Atom *) * len);
        size_t atom_id_width = term_universe_atom_id_storage_width_bytes(universe);
        for (uint32_t i = 0; i < len; i++) {
            AtomId child_id = term_universe_load_stored_atom_id(
                universe, payload + ((size_t)i * atom_id_width));
            elems[i] = pinned
                ? term_universe_pin_at(universe, child_id, depth + 1u)
                : term_universe_get_atom_at(universe, child_id, depth + 1u);
            if (!elems[i])
                return NULL;
        }
        Atom *made = atom_expr_shared(dst, elems, len);
        /* A record carries its term's structural hash: an epoch's copy,
         * which a close may make again, starts with it, as a view does. */
        if (made && epoch)
            atom_hash_cache_adopt(made, hdr->hash32);
        return made;
    }
    }
    return NULL;
}

static Atom *term_universe_decode_atom_pinned(TermUniverse *universe,
                                              AtomId id, uint32_t depth) {
    return term_universe_decode_atom(universe, id, depth, true);
}

static Atom *term_universe_decode_atom_read(TermUniverse *universe, AtomId id,
                                            uint32_t depth) {
    return term_universe_decode_atom(universe, id, depth, false);
}

/* The record of the unspelled variable numbered `ordinal` that alpha keys
 * name, when the universe holds it (as tu_intern_var would make it). */
static AtomId term_universe_alpha_key_var_lookup(const TermUniverse *universe,
                                                 uint32_t ordinal) {
    VarId var_id = var_id_from_base(ordinal);
    CettaTermHdr hdr = {0};
    uint8_t payload[TERM_UNIVERSE_VAR_ID_BYTES] = {0};
    hdr.tag = (uint8_t)ATOM_VAR;
    hdr.sym_or_head = SYMBOL_ID_NONE;
    hdr.aux32 = term_universe_aux_make(0u, true);
    hdr.hash32 = term_universe_hash_var_id(var_id);
    term_universe_store_var_id(payload, var_id);
    return term_universe_lookup_record_id(universe, &hdr, payload,
                                          sizeof(payload));
}

/* The variables an alpha key lookup has renamed, in order of first
 * occurrence. */
typedef TermUniverseAlphaParts TermUniverseAlphaLookupVars;

static AtomId term_universe_alpha_key_lookup_at(
    const TermUniverse *universe, Atom *atom,
    TermUniverseAlphaLookupVars *vars, uint32_t depth, bool *declined) {
    if (!atom || depth > TERM_UNIVERSE_ALPHA_KEY_DEPTH) {
        *declined = true;
        return CETTA_ATOM_ID_NONE;
    }
    if (!atom_has_vars(atom)) {
        if (!term_universe_atom_is_stable(atom)) {
            *declined = true;
            return CETTA_ATOM_ID_NONE;
        }
        return term_universe_lookup_atom_id_locked(universe, atom);
    }
    if (atom->kind == ATOM_VAR) {
        uint32_t ordinal = 0u;
        for (uint32_t index = 0u; !ordinal && index < vars->len; index++) {
            if (var_id_eq(vars->source[index], atom->var_id))
                ordinal = index + 1u;
        }
        if (!ordinal) {
            if (vars->len == TERM_UNIVERSE_ALPHA_KEY_VARS) {
                *declined = true;
                return CETTA_ATOM_ID_NONE;
            }
            vars->source[vars->len++] = atom->var_id;
            ordinal = vars->len;
        }
        return term_universe_alpha_key_var_lookup(universe, ordinal);
    }
    /* A list is stored by its own constructor, which may splice its rest;
     * the copy is read there. */
    if (atom->kind != ATOM_EXPR || atom->expr.len == 0u ||
        atom_structural_may_have_list_carrier(atom) ||
        !cetta_expr_len_fits_u32(atom->expr.len)) {
        *declined = true;
        return CETTA_ATOM_ID_NONE;
    }
    CettaExprLen len = atom->expr.len;
    AtomId inline_children[16];
    AtomId *children = len <= 16u
        ? inline_children : malloc(sizeof(*children) * (size_t)len);
    if (!children) {
        *declined = true;
        return CETTA_ATOM_ID_NONE;
    }
    AtomId result = CETTA_ATOM_ID_NONE;
    CettaExprIndex index = 0u;
    for (; index < len; index++) {
        children[index] = term_universe_alpha_key_lookup_at(
            universe, atom->expr.elems[index], vars, depth + 1u, declined);
        if (children[index] == CETTA_ATOM_ID_NONE)
            break;
    }
    if (index == len)
        result = term_universe_expr_id_from_ids((TermUniverse *)universe,
                                                children, len, false);
    if (children != inline_children)
        free(children);
    return result;
}

/* What the walk below answers for a key that forms when it stores
 * nothing: any id but CETTA_ATOM_ID_NONE. */
#define TERM_UNIVERSE_ALPHA_KEY_FORMS ((AtomId)0u)

/* ATOM's alpha key, stored in UNIVERSE.  With no universe the walk stores
 * nothing and answers TERM_UNIVERSE_ALPHA_KEY_FORMS where it would form
 * the key, so term_universe_alpha_key_forms declines exactly where this
 * does, short of the universe's own failures. */
static AtomId term_universe_store_alpha_key_at(
    TermUniverse *universe, Atom *atom, TermUniverseAlphaLookupVars *vars,
    uint32_t depth) {
    if (!atom || depth > TERM_UNIVERSE_ALPHA_KEY_DEPTH)
        return CETTA_ATOM_ID_NONE;
    if (!atom_has_vars(atom))
        return !term_universe_atom_is_stable(atom) ? CETTA_ATOM_ID_NONE
            : universe ? term_universe_store_atom_id_impl(universe, NULL, NULL,
                                                          atom, false)
            : TERM_UNIVERSE_ALPHA_KEY_FORMS;
    if (atom->kind == ATOM_VAR) {
        uint32_t ordinal = 0u;
        for (uint32_t index = 0u; !ordinal && index < vars->len; index++) {
            if (var_id_eq(vars->source[index], atom->var_id))
                ordinal = index + 1u;
        }
        if (!ordinal) {
            if (vars->len == TERM_UNIVERSE_ALPHA_KEY_VARS)
                return CETTA_ATOM_ID_NONE;
            vars->source[vars->len++] = atom->var_id;
            ordinal = vars->len;
        }
        return universe ? tu_intern_var_locked(universe, SYMBOL_ID_NONE,
                                               var_id_from_base(ordinal))
                        : TERM_UNIVERSE_ALPHA_KEY_FORMS;
    }
    if (atom->kind != ATOM_EXPR || atom->expr.len == 0u ||
        atom_structural_may_have_list_carrier(atom) ||
        !cetta_expr_len_fits_u32(atom->expr.len))
        return CETTA_ATOM_ID_NONE;
    CettaExprLen len = atom->expr.len;
    if (!universe) {
        for (CettaExprIndex index = 0u; index < len; index++) {
            if (term_universe_store_alpha_key_at(
                    NULL, atom->expr.elems[index], vars, depth + 1u) ==
                CETTA_ATOM_ID_NONE)
                return CETTA_ATOM_ID_NONE;
        }
        return TERM_UNIVERSE_ALPHA_KEY_FORMS;
    }
    AtomId inline_children[16];
    AtomId *children = len <= 16u
        ? inline_children : malloc(sizeof(*children) * (size_t)len);
    if (!children)
        return CETTA_ATOM_ID_NONE;
    AtomId result = CETTA_ATOM_ID_NONE;
    CettaExprIndex index = 0u;
    for (; index < len; index++) {
        children[index] = term_universe_store_alpha_key_at(
            universe, atom->expr.elems[index], vars, depth + 1u);
        if (children[index] == CETTA_ATOM_ID_NONE)
            break;
    }
    if (index == len)
        result = tu_expr_from_ids_locked(universe, children, len);
    if (children != inline_children)
        free(children);
    return result;
}

AtomId term_universe_store_alpha_key(TermUniverse *universe, Atom *atom) {
    TU_SECTION(universe);
    if (!universe || !atom)
        return CETTA_ATOM_ID_NONE;
    TermUniverseAlphaLookupVars vars;
    vars.len = 0u;
    return term_universe_store_alpha_key_at(universe, atom, &vars, 0u);
}

size_t term_universe_record_bytes_of(const TermUniverse *universe, AtomId id) {
    const uint8_t *record = term_universe_entry_bytes(universe, id);
    return record ? term_universe_record_bytes(universe,
                                               (const CettaTermHdr *)record)
                  : 0u;
}

uint32_t term_universe_coordinate_of(const TermUniverse *universe, AtomId id) {
    size_t index = 0u;
    if (!term_universe_atom_id_to_physical_index(universe, id, &index))
        return 0u;
    const TermEntry *entry = tu_entry_at(universe, index);
    if (!term_universe_entry_has_blob(entry))
        return 0u;
    return entry->coordinate;
}

AtomId term_universe_store_alpha_key_part(TermUniverse *universe, Atom *atom,
                                          TermUniverseAlphaParts *parts) {
    TU_SECTION(universe);
    if (!universe || !atom || !parts)
        return CETTA_ATOM_ID_NONE;
    return term_universe_store_alpha_key_at(universe, atom, parts, 1u);
}

AtomId term_universe_alpha_key_lookup_part(const TermUniverse *universe,
                                           Atom *atom,
                                           TermUniverseAlphaParts *parts,
                                           bool *declined) {
    TU_SECTION(universe);
    if (!universe || !atom || !parts || !declined) {
        if (declined)
            *declined = true;
        return CETTA_ATOM_ID_NONE;
    }
    return term_universe_alpha_key_lookup_at(universe, atom, parts, 1u,
                                             declined);
}

bool term_universe_alpha_key_forms(Atom *atom) {
    if (!atom)
        return false;
    TermUniverseAlphaLookupVars vars;
    vars.len = 0u;
    return term_universe_store_alpha_key_at(NULL, atom, &vars, 0u) !=
        CETTA_ATOM_ID_NONE;
}

AtomId term_universe_alpha_key_lookup(const TermUniverse *universe,
                                      Atom *atom, bool *declined) {
    TU_SECTION(universe);
    *declined = false;
    if (!universe || !atom) {
        *declined = true;
        return CETTA_ATOM_ID_NONE;
    }
    TermUniverseAlphaLookupVars vars;
    vars.len = 0u;
    return term_universe_alpha_key_lookup_at(universe, atom, &vars, 0u,
                                             declined);
}

enum { TERM_UNIVERSE_VIEW_DEPTH = 512u };

/* The views one view build has made, by id, so a subterm the term shares
 * (a DAG) is viewed once and its node shared, as a decode shares it: the
 * first eight in a list, more in a table.  A table that cannot grow stops
 * remembering; the views stay equal, only unshared. */
enum { TERM_UNIVERSE_VIEW_MEMO_INLINE = 8u };

typedef struct {
    AtomId inline_ids[TERM_UNIVERSE_VIEW_MEMO_INLINE];
    Atom *inline_views[TERM_UNIVERSE_VIEW_MEMO_INLINE];
    AtomId *ids;
    Atom **views;
    size_t len;
    size_t mask;
    bool full;
} TermUniverseViewMemo;

static Atom *term_universe_view_memo_find(const TermUniverseViewMemo *memo,
                                          AtomId id) {
    if (!memo->ids) {
        for (size_t i = 0u; i < memo->len; i++) {
            if (memo->inline_ids[i] == id)
                return memo->inline_views[i];
        }
        return NULL;
    }
    for (size_t at = (size_t)term_universe_index_finalize(id) & memo->mask;;
         at = (at + 1u) & memo->mask) {
        if (memo->ids[at] == CETTA_ATOM_ID_NONE)
            return NULL;
        if (memo->ids[at] == id)
            return memo->views[at];
    }
}

static void term_universe_view_memo_place(TermUniverseViewMemo *memo,
                                          AtomId id, Atom *view) {
    size_t at = (size_t)term_universe_index_finalize(id) & memo->mask;
    while (memo->ids[at] != CETTA_ATOM_ID_NONE)
        at = (at + 1u) & memo->mask;
    memo->ids[at] = id;
    memo->views[at] = view;
}

static void term_universe_view_memo_keep(TermUniverseViewMemo *memo,
                                         AtomId id, Atom *view) {
    if (memo->full)
        return;
    if (!memo->ids && memo->len < TERM_UNIVERSE_VIEW_MEMO_INLINE) {
        memo->inline_ids[memo->len] = id;
        memo->inline_views[memo->len++] = view;
        return;
    }
    size_t cap = memo->ids ? memo->mask + 1u : 0u;
    if ((memo->len + 1u) * 2u > cap) {
        size_t next = cap ? cap * 2u : 4u * TERM_UNIVERSE_VIEW_MEMO_INLINE;
        AtomId *ids = malloc(next * sizeof(*ids));
        Atom **views = malloc(next * sizeof(*views));
        if (!ids || !views) {
            free(ids);
            free(views);
            memo->full = true;
            return;
        }
        for (size_t i = 0u; i < next; i++)
            ids[i] = CETTA_ATOM_ID_NONE;
        AtomId *old_ids = memo->ids;
        Atom **old_views = memo->views;
        memo->ids = ids;
        memo->views = views;
        memo->mask = next - 1u;
        if (old_ids) {
            for (size_t i = 0u; i < cap; i++) {
                if (old_ids[i] != CETTA_ATOM_ID_NONE)
                    term_universe_view_memo_place(memo, old_ids[i],
                                                  old_views[i]);
            }
        } else {
            for (size_t i = 0u; i < memo->len; i++)
                term_universe_view_memo_place(memo, memo->inline_ids[i],
                                              memo->inline_views[i]);
        }
        free(old_ids);
        free(old_views);
    }
    term_universe_view_memo_place(memo, id, view);
    memo->len++;
}

/* A symbol, a number or a truth value read by view: built in the reader's
 * arena, as the view of an expression is, so a view keeps nothing in the
 * universe.  NULL for any other entry. */
static Atom *term_universe_view_leaf(const TermUniverse *universe, Arena *dst,
                                     AtomId id, const CettaTermHdr *hdr) {
    const uint8_t *payload = term_universe_payload_held(universe, id);
    if (!payload)
        return NULL;
    if ((AtomKind)hdr->tag == ATOM_SYMBOL)
        return atom_symbol_id(dst, hdr->sym_or_head);
    if ((AtomKind)hdr->tag != ATOM_GROUNDED)
        return NULL;
    switch (tu_ground_kind(universe, id)) {
    case GV_INT:
        return atom_int(dst, term_universe_load_i64(payload));
    case GV_FLOAT:
        return atom_float(dst, term_universe_load_double(payload));
    case GV_BOOL:
        return atom_bool(dst, term_universe_aux_data(hdr) != 0);
    default:
        return NULL;
    }
}

static Atom *term_universe_view_atom_at(const TermUniverse *universe,
                                        Arena *dst, AtomId id,
                                        uint32_t depth,
                                        TermUniverseViewMemo *memo) {
    size_t physical = 0u;
    if (universe->fallbacks &&
        term_universe_atom_id_to_physical_index_held(universe, id, &physical)) {
        TermUniverseFallbackImage *image = term_universe_fallback_at(
            universe, physical);
        if (image)
            return term_universe_fallback_view(image, dst);
    }
    /* A kept atom the view shares is a read of it. */
    Atom *decoded = term_universe_decoded_atom_at_held(universe, id);
    if (decoded)
        return term_universe_decode_for_reader((TermUniverse *)universe, id,
                                               decoded);
    const CettaTermHdr *hdr = tu_hdr_stored_held(universe, id);
    /* Stored variables are numbered within their term and keep their
     * spelling, so occurrences share them: a variable is the universe's atom of
     * it.  A symbol or a number is the reader's, as the expression is. */
    if (hdr && hdr->tag != ATOM_EXPR) {
        Atom *leaf = term_universe_view_leaf(universe, dst, id, hdr);
        if (leaf)
            return leaf;
    }
    if (!hdr || hdr->tag != ATOM_EXPR || depth > TERM_UNIVERSE_VIEW_DEPTH ||
        !tu_plain_expr(universe, id, hdr))
        return term_universe_read_at((TermUniverse *)universe, id);
    Atom *made = term_universe_view_memo_find(memo, id);
    if (made)
        return made;
    CettaExprLen len = (CettaExprLen)term_universe_aux_data(hdr);
    Atom *inline_elems[16];
    Atom **elems = len <= 16u
        ? inline_elems : arena_alloc(dst, sizeof(*elems) * (size_t)len);
    if (!elems)
        return NULL;
    for (CettaExprIndex index = 0u; index < len; index++) {
        elems[index] = term_universe_view_atom_at(
            universe, dst, tu_child_from_header(universe, hdr, index),
            depth + 1u, memo);
        if (!elems[index])
            return NULL;
    }
    /* A ground view names its entry, so a reader storing or comparing it
     * reads the id instead of walking the view. */
    AtomStoredOrigin origin = {
        .owner = universe,
        .instance_id = universe->instance_id,
        .storage_epoch = universe->storage_epoch,
        .collection_epoch = universe->collection_epoch,
        .id = id,
    };
    Atom *view = (hdr->aux32 & CETTA_TERM_HDR_HAS_VARS) == 0u
        ? atom_expr_with_origin(dst, elems, len, &origin)
        : atom_expr(dst, elems, len);
    /* The record's hash is the term's: a view compares unequal at once to
     * a term whose hash differs, as the decoded atom would. */
    if (view) {
        atom_hash_cache_adopt(view, hdr->hash32);
        term_universe_view_memo_keep(memo, id, view);
    }
    return view;
}

/* Whether the stored expression `id` (header `hdr`) is one a reader may
 * take apart element by element and build again, whatever its variables:
 * not empty, headed by no internal tag (lists, cells, compounds and
 * partials are), with an ordinary representation, which three elements
 * whose second is a two-element domain may not have (a registered
 * callable). */
bool tu_plain_expr(const TermUniverse *universe, AtomId id,
                          const CettaTermHdr *hdr) {
    CettaExprLen len = (CettaExprLen)term_universe_aux_data(hdr);
    if (len == 0u)
        return false;
    if (hdr->sym_or_head == SYMBOL_ID_NONE) {
        const CettaTermHdr *head =
            tu_hdr_stored(universe, tu_child_from_header(universe, hdr, 0u));
        if (!head || (head->tag == ATOM_GROUNDED &&
                      head->subtag == GV_INTERNAL_TAG))
            return false;
    }
    if (len != 3u)
        return true;
    const CettaTermHdr *domain =
        tu_hdr_stored(universe, tu_child_from_header(universe, hdr, 1u));
    return !domain || domain->tag != ATOM_EXPR ||
        term_universe_aux_data(domain) != 2u ||
        domain->sym_or_head != SYMBOL_ID_NONE ||
        tu_petta_value_representation(universe, id) == PETTA_VALUE_ORDINARY;
}

/* Reads by view an entry takes before it is decoded and kept. */
enum { TERM_UNIVERSE_VIEW_READS = 4u };

static Atom *term_universe_view_atom_keeping(const TermUniverse *universe,
                                             Arena *dst, AtomId id,
                                             bool may_keep);

Atom *term_universe_view_atom(const TermUniverse *universe, Arena *dst,
                              AtomId id) {
    return term_universe_view_atom_keeping(universe, dst, id, true);
}

Atom *term_universe_view_atom_rented(const TermUniverse *universe, Arena *dst,
                                     AtomId id) {
    return term_universe_view_atom_keeping(universe, dst, id, false);
}

static Atom *term_universe_view_atom_keeping(const TermUniverse *universe,
                                             Arena *dst, AtomId id,
                                             bool may_keep) {
    if (!universe || !dst || id == CETTA_ATOM_ID_NONE)
        return NULL;
    if (!dst->hashcons) {
        size_t index = 0u;
        if (term_universe_atom_id_to_physical_index(universe, id, &index)) {
            Atom *decoded = term_universe_decoded_read_at(universe, index);
            if (decoded)
                return term_universe_borrow_scope(universe, dst)
                    ? decoded : NULL;
        }
    }
    TU_SECTION(universe);
    if (!term_universe_borrow_scope(universe, dst))
        return NULL;
    size_t physical = 0u;
    if (universe->fallbacks &&
        term_universe_atom_id_to_physical_index_held(universe, id, &physical)) {
        TermUniverseFallbackImage *image = term_universe_fallback_at(
            universe, physical);
        if (image)
            return term_universe_fallback_view(image, dst);
    }
    if (dst->hashcons)
        return term_universe_read_at((TermUniverse *)universe, id);
    /* Rent or buy: a view costs about what a decode costs, and a decode
     * is kept for the entry's life.  A term read a few times (a fact a
     * search reads once) is viewed each time and costs the universe
     * nothing; one read again and again (a rule, a level every probe
     * reads) is decoded at its fourth read and kept. */
    size_t index = 0u;
    if (term_universe_atom_id_to_physical_index_held(universe, id, &index)) {
        Atom *slot = term_universe_decoded_slot_held(universe, index);
        if (slot && !term_universe_slot_counts_views(slot))
            return term_universe_decode_for_reader(
                (TermUniverse *)universe, id,
                term_universe_decoded_at_held(universe, index));
        /* A rented read is not counted: it never buys. */
        uintptr_t views = (uintptr_t)slot >> 1u;
        if (may_keep && (views + 1u >= TERM_UNIVERSE_VIEW_READS ||
                         !term_universe_set_decoded_at(
                             (TermUniverse *)universe, index,
                             (Atom *)(((views + 1u) << 1u) | 1u))))
            return term_universe_read_at((TermUniverse *)universe, id);
    }
    TermUniverseViewMemo memo = {.len = 0u};
    Atom *view = term_universe_view_atom_at(universe, dst, id, 0u, &memo);
    free(memo.ids);
    free(memo.views);
    return view;
}

Atom *term_universe_decoded_atom_at(const TermUniverse *universe, AtomId id) {
    size_t physical_index = 0;
    return term_universe_atom_id_to_physical_index(universe, id,
                                                   &physical_index)
        ? term_universe_decode_for_reader(
              (TermUniverse *)universe, id,
              term_universe_decoded_at(universe, physical_index))
        : NULL;
}

/* Decode one entry and keep its atom: one of the current epoch's, tagged in
 * its slot, whose index the epoch logs for its close; or, PINNED or without
 * epochs, a persistent atom, which replaces the epoch's atom REPLACED the
 * slot held. */
static inline __attribute__((always_inline)) Atom *term_universe_decode_one(
    TermUniverse *universe, AtomId id, size_t physical_index, uint32_t depth,
    bool pinned, Atom *replaced) {
    /* A close waits for the decode, so the atoms it builds lie in the epoch
     * it began in; a pin builds none there. */
    TermUniverseDecodeEpochs *epochs = pinned ? NULL : universe->decode_epochs;
    if (epochs)
        epochs->decoding++;
    Atom *decoded = pinned
        ? term_universe_decode_atom_pinned(universe, id, depth)
        : term_universe_decode_atom_read(universe, id, depth);
    if (epochs)
        epochs->decoding--;
    if (!decoded)
        return NULL;
    Atom *slot = decoded;
    if (epochs && decoded->arena_id == universe->decode_identity)
        slot = (Atom *)((uintptr_t)decoded | TERM_UNIVERSE_SLOT_EPOCH);
    else if (replaced)
        term_universe_ptr_remove(universe, replaced, id);
    if (!term_universe_set_decoded_at(universe, physical_index, slot))
        return NULL;
    if (slot != decoded)
        term_universe_decode_log_slot(universe, physical_index);
    TU_DIAG_INC(universe, lazy_decode_count);
    cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_TERM_UNIVERSE_LAZY_DECODE);
    term_universe_track_ptr_id(universe, id, decoded);
    return decoded;
}

/* An entry that is an expression, holds a record and is not decoded yet
 * (PINNED: has no persistent atom yet). */
static bool term_universe_decode_pending_expr(const TermUniverse *universe,
                                              AtomId id, size_t *physical,
                                              bool pinned) {
    if (!term_universe_atom_id_to_physical_index_held(universe, id, physical) ||
        !term_universe_entry_has_blob(tu_entry_at(universe, *physical)))
        return false;
    Atom *slot = term_universe_decoded_slot_held(universe, *physical);
    if (slot && !term_universe_slot_counts_views(slot) &&
        (!pinned || !term_universe_slot_holds_epoch_atom(slot)))
        return false;
    const CettaTermHdr *hdr = tu_hdr_held(universe, id);
    return hdr && (AtomKind)hdr->tag == ATOM_EXPR;
}

/* The current epoch's atom the slot at physical INDEX holds, if any. */
static inline Atom *term_universe_slot_epoch_atom_at(
    const TermUniverse *universe, size_t index) {
    Atom *slot = term_universe_decoded_slot_held(universe, index);
    return term_universe_slot_holds_epoch_atom(slot)
        ? term_universe_slot_epoch_atom(slot) : NULL;
}

typedef struct {
    AtomId id;
    size_t physical;
    uint32_t next;
} TermUniverseDecodeFrame;

/* Decode ROOT's undecoded expression descendants, children before parents,
 * by an explicit stack in the heap: the C stack holds one frame whatever the
 * term's depth.  The universe is acyclic, so no entry is on the stack twice;
 * an entry reached again by another path is decoded by then. */
static bool term_universe_decode_below(TermUniverse *universe, AtomId root,
                                       bool pinned) {
    enum { INLINE_FRAMES = 32 };
    TermUniverseDecodeFrame inline_frames[INLINE_FRAMES];
    TermUniverseDecodeFrame *frames = inline_frames;
    size_t len = 0u, cap = INLINE_FRAMES;
    size_t width = term_universe_atom_id_storage_width_bytes(universe);
    bool ok = true;
    frames[len++] = (TermUniverseDecodeFrame){.id = root, .next = 0u};
    while (ok && len > 0u) {
        TermUniverseDecodeFrame *top = &frames[len - 1u];
        const CettaTermHdr *hdr = tu_hdr(universe, top->id);
        const uint8_t *payload = term_universe_payload(universe, top->id);
        uint32_t arity = hdr ? term_universe_aux_data(hdr) : 0u;
        AtomId pending = CETTA_ATOM_ID_NONE;
        size_t pending_physical = 0u;
        while (payload && top->next < arity) {
            AtomId child = term_universe_load_stored_atom_id(
                universe, payload + (size_t)top->next * width);
            top->next++;
            if (term_universe_decode_pending_expr(universe, child,
                                                  &pending_physical, pinned)) {
                pending = child;
                break;
            }
        }
        if (pending != CETTA_ATOM_ID_NONE) {
            if (len == cap) {
                size_t grown = cap * 2u;
                TermUniverseDecodeFrame *next = frames == inline_frames
                    ? malloc(grown * sizeof(*next))
                    : realloc(frames, grown * sizeof(*next));
                if (!next) {
                    ok = false;
                    break;
                }
                if (frames == inline_frames)
                    memcpy(next, inline_frames, len * sizeof(*next));
                frames = next;
                cap = grown;
            }
            frames[len++] = (TermUniverseDecodeFrame){
                .id = pending, .physical = pending_physical, .next = 0u};
            continue;
        }
        /* The root is decoded by the caller.  Each entry's expression
         * children are decoded by now, so its build does not descend. */
        if (len > 1u)
            ok = term_universe_decode_one(
                     universe, top->id, top->physical, 0u, pinned,
                     pinned ? term_universe_slot_epoch_atom_at(universe,
                                                               top->physical)
                            : NULL) != NULL;
        len--;
    }
    if (frames != inline_frames)
        free(frames);
    return ok;
}

/* Decoding descends one C frame a level down to this depth; a subtree that
 * starts deeper is decoded by the explicit stack, children before parents,
 * so a term of any depth decodes within a bounded C stack. */
enum { TERM_UNIVERSE_DECODE_RECURSION = 256u };

/* The entry's atom, decoded and kept in its slot when the slot holds none:
 * into the current epoch, or, PINNED, into the persistent arena, where it
 * replaces the entry's atom of the current epoch (term_universe_decode_atom).
 * Each caller passes a constant PINNED. */
static inline __attribute__((always_inline)) Atom *term_universe_atom_at(
    TermUniverse *universe, AtomId id, uint32_t depth, bool pinned) {
    size_t physical_index = 0;
    if (!term_universe_atom_id_to_physical_index_held(universe, id, &physical_index))
        return NULL;
    /* An epoch fills with a machine's reads alone, so they alone close it. */
    if (!pinned && depth == 0u)
        term_universe_decode_maybe_close(universe);
    if (universe->fallbacks) {
        TermUniverseFallbackImage *image = term_universe_fallback_at(
            universe, physical_index);
        if (image) {
            if (!image->persistent && universe->persistent_arena &&
                term_universe_fallback_hold(image, universe->persistent_arena, false))
                image->persistent = image->root;
            return image->persistent;
        }
    }
    /* The entry's atom is the slot's persistent atom or fallback root, or,
     * unless PINNED, its epoch's atom; not a count of views or nothing (no
     * tag bit stands alone).  One test each, as before epochs. */
    Atom *slot = term_universe_decoded_slot_held(universe, physical_index);
    Atom *kept = (Atom *)((uintptr_t)slot &
                          ~(uintptr_t)(pinned ? 2u : 6u));
    if (!((uintptr_t)slot & (pinned ? 5u : 1u)) && kept)
        return kept;
    if (!term_universe_entry_has_blob(tu_entry_at(universe, physical_index)))
        return NULL;
    if (depth >= TERM_UNIVERSE_DECODE_RECURSION) {
        const CettaTermHdr *hdr = tu_hdr_held(universe, id);
        if (hdr && (AtomKind)hdr->tag == ATOM_EXPR &&
            !term_universe_decode_below(universe, id, pinned))
            return NULL;
    }
    return term_universe_decode_one(
        universe, id, physical_index, depth, pinned,
        pinned && term_universe_slot_holds_epoch_atom(slot)
            ? term_universe_slot_epoch_atom(slot) : NULL);
}

static Atom *term_universe_get_atom_at(TermUniverse *universe, AtomId id,
                                       uint32_t depth) {
    return term_universe_atom_at(universe, id, depth, false);
}

/* The entry's persistent atom, decoded into the persistent arena and kept
 * in its slot when the slot holds none (term_universe_decode_atom). */
static Atom *term_universe_pin_at(TermUniverse *universe, AtomId id,
                                  uint32_t depth) {
    return term_universe_atom_at(universe, id, depth, true);
}

void *term_universe_alloc(TermUniverse *universe, size_t size) {
    TU_SECTION(universe);
    return universe && universe->persistent_arena
        ? arena_alloc(universe->persistent_arena, size) : NULL;
}

Atom *term_universe_get_atom(const TermUniverse *universe, AtomId id) {
    /* A plain decoded term is read without the lock, even when the universe
     * also holds fallback entries (whose slots carry tag bit 1). */
    if (universe) {
        size_t index = 0u;
        if (term_universe_atom_id_to_physical_index(universe, id, &index)) {
            Atom *decoded = term_universe_decoded_read_at(universe, index);
            if (decoded)
                return decoded;
        }
    }
    TU_SECTION(universe);
    return term_universe_read_at((TermUniverse *)universe, id);
}

Atom *term_universe_scoped_atom(const TermUniverse *universe, Arena *dst,
                                AtomId id) {
    if (universe) {
        size_t index = 0u;
        if (term_universe_atom_id_to_physical_index(universe, id, &index)) {
            Atom *decoded = term_universe_decoded_read_at(universe, index);
            if (decoded)
                return term_universe_borrow_scope(universe, dst)
                    ? decoded : NULL;
        }
    }
    TU_SECTION(universe);
    if (!term_universe_borrow_scope(universe, dst))
        return NULL;
    size_t index = 0u;
    if (universe && universe->fallbacks &&
        term_universe_atom_id_to_physical_index_held(universe, id, &index)) {
        TermUniverseFallbackImage *image = term_universe_fallback_at(
            universe, index);
        if (image)
            return dst ? term_universe_fallback_view(image, dst) : NULL;
    }
    return term_universe_read_at((TermUniverse *)universe, id);
}

static Atom *term_universe_peek_atom_locked(const TermUniverse *universe,
                                            AtomId id) {
    size_t index = 0u;
    if (universe && universe->fallbacks &&
        term_universe_atom_id_to_physical_index_held(universe, id, &index)) {
        TermUniverseFallbackImage *image = term_universe_fallback_at(
            universe, index);
        if (image)
            return image->root;
    }
    return term_universe_get_atom_at((TermUniverse *)universe, id, 0u);
}

Atom *term_universe_peek_atom(const TermUniverse *universe, AtomId id) {
    if (universe) {
        size_t index = 0u;
        if (term_universe_atom_id_to_physical_index(universe, id, &index)) {
            Atom *decoded = term_universe_decoded_read_at(universe, index);
            if (decoded)
                return decoded;
        }
    }
    TU_SECTION(universe);
    size_t index = 0u;
    if (universe && universe->fallbacks &&
        term_universe_atom_id_to_physical_index_held(universe, id, &index)) {
        TermUniverseFallbackImage *image = term_universe_fallback_at(
            universe, index);
        if (image)
            return image->root;
    }
    return term_universe_read_at((TermUniverse *)universe, id);
}

/* Whether the thread's reader is outside every machine: its innermost
 * holder is its base, or it has none. */
static inline bool term_universe_decode_base_reader(void) {
    const TermUniverseDecodeHolder *innermost = term_universe_decode_innermost;
    return !innermost || !innermost->below;
}

/* What a reader is given for the entry ID's atom ATOM, an atom of the
 * current epoch.  Read inside a machine, it is a read of the running holder,
 * which keeps the epoch from now on.  Code outside the machines keeps what
 * it reads for as long as it likes (a program's candidate snapshots, a
 * judgment environment's rules and definitions), as every decoded atom
 * allowed before epochs, so a reader outside every machine gets the entry's
 * persistent atom, pinned in its slot.  The loops whose occurrences change are the
 * machines'. */
static Atom *term_universe_decode_for_reader_slow(TermUniverse *universe,
                                                  AtomId id, Atom *atom) {
    if (!term_universe_decode_base_reader()) {
        term_universe_decode_note_read(t_decode_thread);
        return atom;
    }
    TU_SECTION(universe);
    Atom *pinned = term_universe_pin_at(universe, id, 0u);
    if (pinned)
        return pinned;
    /* No persistent atom could be made: the thread keeps the epoch. */
    term_universe_decode_thread_enter();
    if (t_decode_thread) {
        TermUniverseDecodeHolder *base = term_universe_decode_innermost;
        term_universe_decode_thread_lock(t_decode_thread);
        base->held |= term_universe_decode_bit(
            atomic_load_explicit(&g_decode_clock, memory_order_acquire));
        term_universe_decode_running_store(t_decode_thread);
        term_universe_decode_thread_unlock(t_decode_thread);
    }
    return atom;
}

/* The top of a read, under the universe's section: a reader outside every
 * machine is given the entry's persistent atom, decoded there at once; a
 * machine's read decodes into the current epoch. */
static Atom *term_universe_read_at(TermUniverse *universe, AtomId id) {
    if (universe && universe->decode_epochs &&
        term_universe_decode_base_reader())
        return term_universe_pin_at(universe, id, 0u);
    return term_universe_decode_for_reader(
        universe, id, term_universe_get_atom_at(universe, id, 0u));
}

Atom *term_universe_get_pinned_atom(const TermUniverse *universe, AtomId id) {
    if (!universe)
        return NULL;
    TU_SECTION(universe);
    return universe->decode_epochs
        ? term_universe_pin_at((TermUniverse *)universe, id, 0u)
        : term_universe_get_atom_at((TermUniverse *)universe, id, 0u);
}

Atom *term_universe_store_atom(TermUniverse *universe, Arena *fallback,
                               Atom *src) {
    TU_SECTION(universe);
    Arena *persistent = universe ? universe->persistent_arena : NULL;
    if (!src)
        return NULL;
    if (!persistent)
        return fallback ? atom_deep_copy(fallback, src) : NULL;
    AtomId id = term_universe_store_atom_id_impl(universe, fallback, NULL, src,
                                                 false);
    if (id == CETTA_ATOM_ID_NONE &&
        term_universe_last_error_code(universe) != TERM_UNIVERSE_ERROR_NONE) {
        return NULL;
    }
    /* The caller keeps what this returns: an entry whose copy lies in an
     * epoch gets a persistent one instead (term_universe_get_pinned_atom). */
    Atom *stored = term_universe_get_pinned_atom(universe, id);
    if (!stored)
        stored = term_universe_store_persistent_atom(universe, src);
    cetta_provenance_assert_not_transient(stored, "term_universe.store_atom");
    return stored;
}

/* ── Reclamation: roots, safe points and collection ─────────────────────── */

static bool term_universe_add_provider(TermUniverse *universe,
                                       TermUniverseRootProvider fn, void *ctx,
                                       bool counted, void *resource_owner) {
    if (!universe || !fn)
        return false;
    uintptr_t key = (uintptr_t)fn;
    if (universe->root_provider_index.cells) {
        if (term_universe_registry_find(&universe->root_provider_index, key,
                                        ctx))
            return true;
    } else {
        for (size_t i = 0u; i < universe->root_provider_len; i++) {
            if (universe->root_providers[i].fn == fn &&
                universe->root_providers[i].ctx == ctx)
                return true;
        }
    }
    if (universe->root_provider_len == universe->root_provider_cap) {
        size_t next_cap = universe->root_provider_cap
            ? universe->root_provider_cap * 2u : 8u;
        if (next_cap <= universe->root_provider_cap ||
            next_cap > SIZE_MAX / sizeof(*universe->root_providers)) {
            universe->collection_mode = TERM_UNIVERSE_COLLECTION_OFF;
            term_universe_set_error(universe, TERM_UNIVERSE_ERROR_ALLOCATION_FAILED);
            errno = EOVERFLOW; return false;
        }
        TermUniverseRootProviderEntry *next = realloc(
            universe->root_providers, sizeof(*next) * next_cap);
        if (!next) {
            /* A holder that cannot be listed could lose what it holds, so
             * this universe stops collecting. */
            universe->collection_mode = TERM_UNIVERSE_COLLECTION_OFF;
            term_universe_set_error(universe,
                                    TERM_UNIVERSE_ERROR_ALLOCATION_FAILED);
            return false;
        }
        universe->root_providers = next;
        universe->root_provider_cap = next_cap;
    }
#if CETTA_BUILD_WITH_TERM_UNIVERSE_COLLECTION_CHECKS
    term_universe_checked_roots_changed(universe);
#endif
    size_t slot = universe->root_provider_len++;
    universe->root_providers[slot] =
        (TermUniverseRootProviderEntry){.fn = fn, .ctx = ctx,
            .counted = counted, .resource_owner = resource_owner};
    if (universe->root_provider_index.cells) {
        if (term_universe_registry_reserve(&universe->root_provider_index,
                                           universe->root_provider_len))
            term_universe_registry_place(&universe->root_provider_index, key,
                                         ctx, slot);
    } else if (universe->root_provider_len >= TERM_UNIVERSE_REGISTRY_INDEXED &&
               term_universe_registry_reserve(&universe->root_provider_index,
                                              universe->root_provider_len)) {
        for (size_t i = 0u; i < universe->root_provider_len; i++)
            term_universe_registry_place(
                &universe->root_provider_index,
                (uintptr_t)universe->root_providers[i].fn,
                universe->root_providers[i].ctx, i);
    }
    /* Finalizers can transfer counted Space occurrences to an uncounted captured
     * reader. Admit its roots before the old owner drops its counts. */
    if (!counted && universe->counted_sweep_active)
        term_universe_counted_admit_provider(universe, fn, ctx);
    return true;
}

bool term_universe_add_root_provider(TermUniverse *universe,
                                     TermUniverseRootProvider fn, void *ctx) {
    TU_SECTION(universe);
    return term_universe_add_provider(universe, fn, ctx, false, NULL);
}

bool term_universe_add_counted_root_provider(TermUniverse *universe,
                                             TermUniverseRootProvider fn,
                                             void *ctx) {
    TU_SECTION(universe);
    return term_universe_add_provider(universe, fn, ctx, true, NULL);
}

bool term_universe_add_owned_root_provider(TermUniverse *universe,
        TermUniverseRootProvider fn, void *ctx, bool counted, void *owner) {
    TU_SECTION(universe);
    return term_universe_add_provider(universe, fn, ctx, counted, owner);
}

void term_universe_remove_root_provider(TermUniverse *universe,
                                        TermUniverseRootProvider fn,
                                        void *ctx) {
    TU_SECTION(universe);
    if (!universe || !fn)
        return;
    size_t i = universe->root_provider_len;
    if (universe->root_provider_index.cells) {
        TermUniverseRegistryCell *cell = term_universe_registry_find(
            &universe->root_provider_index, (uintptr_t)fn, ctx);
        if (!cell)
            return;
        i = cell->slot;
        term_universe_registry_delete(&universe->root_provider_index, cell);
    } else {
        for (i = 0u; i < universe->root_provider_len; i++) {
            if (universe->root_providers[i].fn == fn &&
                universe->root_providers[i].ctx == ctx)
                break;
        }
        if (i == universe->root_provider_len)
            return;
    }
#if CETTA_BUILD_WITH_TERM_UNIVERSE_COLLECTION_CHECKS
    term_universe_checked_roots_changed(universe);
#endif
    universe->root_provider_len--;
    if (i != universe->root_provider_len) {
        universe->root_providers[i] =
            universe->root_providers[universe->root_provider_len];
        TermUniverseRegistryCell *moved = term_universe_registry_find(
            &universe->root_provider_index,
            (uintptr_t)universe->root_providers[i].fn,
            universe->root_providers[i].ctx);
        if (moved)
            moved->slot = i;
    }
}

void term_universe_set_collection_mode(TermUniverse *universe,
                                       TermUniverseCollectionMode mode) {
    TU_SECTION(universe);
    if (!universe)
        return;
    universe->collection_mode = mode;
    if (mode != TERM_UNIVERSE_COLLECTION_RECLAIM && universe->counting) {
        term_universe_counting_reset(universe);
        universe->counting = false;
    }
    universe->collection_backoff = 0u;
    term_universe_set_collection_due(universe, universe->live_entries);
}

void term_universe_collection_inhibit_enter(TermUniverse *universe) {
    if (universe)
        __atomic_fetch_add(&universe->collection_inhibit, 1u,
                           __ATOMIC_RELAXED);
}

void term_universe_collection_inhibit_leave(TermUniverse *universe) {
    if (universe)
        __atomic_fetch_sub(&universe->collection_inhibit, 1u,
                           __ATOMIC_RELAXED);
}

typedef void (*TermUniverseChildVisit)(void *context, size_t parent,
                                       AtomId child);

/* The ids the record at physical INDEX holds: an expression's children, and
 * a named variable's name key. */
static inline void term_universe_record_children(
    const TermUniverse *universe, size_t index, TermUniverseChildVisit visit,
    void *context) {
    const CettaTermHdr *hdr = (const CettaTermHdr *)term_universe_entry_record(
        universe, tu_entry_at(universe, index));
    if (!hdr)
        return;
    const uint8_t *payload = (const uint8_t *)(hdr + 1);
    if (hdr->tag == ATOM_EXPR) {
        uint32_t arity = term_universe_aux_data(hdr);
        size_t width = term_universe_atom_id_storage_width_bytes(universe);
        for (uint32_t i = 0u; i < arity; i++)
            visit(context, index,
                  term_universe_load_stored_atom_id(
                      universe, payload + (size_t)i * width));
    } else if (hdr->tag == ATOM_VAR &&
               hdr->subtag == CETTA_VAR_SPELLING_NAME_KEY) {
        visit(context, index,
              (AtomId)term_universe_load_u64(
                  payload + TERM_UNIVERSE_VAR_ID_BYTES));
    }
}

typedef struct {
    const TermUniverse *universe;
    uint64_t *live;
    /* The downward walk's place: an entry reached below it is met there. */
    size_t cursor;
    /* Entries reached after the downward walk passed them. */
    size_t *pending;
    size_t pending_len, pending_cap;
    bool failed;
    uint64_t roots;
    uint64_t invalid_roots;
} TermUniverseCollectionMark;

static inline bool term_universe_collection_bit(const uint64_t *bits,
                                                size_t index) {
    return ((bits[index >> 6] >> (index & 63u)) & 1u) != 0u;
}

static void term_universe_collection_visit_root(void *context, AtomId id) {
    TermUniverseCollectionMark *mark = context;
    size_t index = 0u;
    mark->roots++;
    if (!term_universe_atom_id_to_physical_index_held(mark->universe, id,
                                                 &index)) {
        mark->invalid_roots++;
        return;
    }
#if CETTA_BUILD_WITH_TERM_UNIVERSE_COLLECTION_CHECKS
    if (term_universe_collection_dead_at(mark->universe, index))
        term_universe_collection_trap(mark->universe, index,
                                      "a root provider lists");
#endif
    mark->live[index >> 6] |= (uint64_t)1u << (index & 63u);
}

static void term_universe_collection_reach(void *context, size_t parent,
                                           AtomId child) {
    TermUniverseCollectionMark *mark = context;
    size_t index = 0u;
    if (!term_universe_atom_id_to_physical_index_held(mark->universe, child,
                                                 &index) ||
        term_universe_collection_bit(mark->live, index))
        return;
    mark->live[index >> 6] |= (uint64_t)1u << (index & 63u);
    /* The downward walk meets an entry below its place; one at or above it,
     * which a reused slot can hold under its parent, is walked from here. */
    (void)parent;
    if (index < mark->cursor)
        return;
    if (mark->pending_len == mark->pending_cap) {
        size_t cap = mark->pending_cap ? mark->pending_cap * 2u : 64u;
        size_t *next = realloc(mark->pending, cap * sizeof(*next));
        if (!next) {
            mark->failed = true;
            return;
        }
        mark->pending = next;
        mark->pending_cap = cap;
    }
    mark->pending[mark->pending_len++] = index;
}

/* Mark every entry the providers' roots reach.  One downward walk over the
 * entries meets most children after their parents, a child being made
 * before its parent; a child in a reused slot, above the walk, is walked
 * at once from a stack. */
static bool term_universe_collection_mark(const TermUniverse *universe,
                                          TermUniverseCollectionMark *mark) {
    for (size_t i = 0u; i < universe->root_provider_len; i++) {
        TermUniverseRootProviderEntry provider = universe->root_providers[i];
        provider.fn(universe, term_universe_collection_visit_root, mark,
                    provider.ctx);
    }
    for (size_t index = universe->len; index-- > 0u && !mark->failed;) {
        if (!term_universe_collection_bit(mark->live, index))
            continue;
        mark->cursor = index;
        term_universe_record_children(universe, index,
                                      term_universe_collection_reach, mark);
        while (mark->pending_len != 0u && !mark->failed)
            term_universe_record_children(
                universe, mark->pending[--mark->pending_len],
                term_universe_collection_reach, mark);
    }
    return !mark->failed;
}

/* Remove ID's pair, whose tag is TAG, from the intern table.  Later pairs
 * of its run move back into the hole unless their home lies cyclically
 * between the hole and them, so every probe sequence stays unbroken and no
 * tombstone is left (Knuth's Algorithm R). */
static void term_universe_intern_remove(TermUniverse *universe, uint32_t tag,
                                        AtomId id) {
    if (!universe->intern_slots)
        return;
    size_t width = term_universe_intern_width(universe);
    size_t mask = universe->intern_mask;
    size_t hole = SIZE_MAX;
    for (size_t probe = 0u; probe <= mask; probe++) {
        size_t idx = term_universe_intern_index(tag, probe, mask,
                                                universe->intern_key);
        uint32_t have = term_universe_intern_tag_at(universe->intern_slots,
                                                    width, idx);
        if (have == 0u)
            return;
        if (have == tag && term_universe_intern_id_at(universe->intern_slots,
                                                      width, idx) == id) {
            hole = idx;
            break;
        }
    }
    if (hole == SIZE_MAX)
        return;
    for (size_t next = (hole + 1u) & mask;; next = (next + 1u) & mask) {
        uint32_t next_tag = term_universe_intern_tag_at(
            universe->intern_slots, width, next);
        if (next_tag == 0u)
            break;
        size_t home = term_universe_intern_index(next_tag, 0u, mask,
                                                 universe->intern_key);
        bool stays = hole < next ? home > hole && home <= next
                                 : home > hole || home <= next;
        if (stays)
            continue;
        term_universe_intern_store_pair(
            universe->intern_slots, width, hole, next_tag,
            term_universe_intern_id_at(universe->intern_slots, width, next));
        hole = next;
    }
    term_universe_intern_store_pair(universe->intern_slots, width, hole, 0u,
                                    0u);
    universe->intern_used--;
}

/* Remove ID's pair from the pointer table, keyed by the atom ATOM it
 * decoded to, the same way. */
static void term_universe_ptr_remove(TermUniverse *universe, Atom *atom,
                                     AtomId id) {
    if (!universe->ptr_slots || !atom)
        return;
    TermUniverseStoreFormat format = term_universe_store_format(universe);
    size_t mask = universe->ptr_mask;
    size_t hash = term_universe_ptr_hash(atom);
    uint8_t *tags = term_universe_ptr_tags(universe);
    size_t hole = SIZE_MAX;
    for (size_t probe = 0u; probe <= mask; probe++) {
        size_t idx = (hash + probe) & mask;
        uint64_t slot = term_universe_load_slot_value(
            universe, universe->ptr_slots, idx);
        if (slot == 0u)
            return;
        if (slot - 1u == id) {
            hole = idx;
            break;
        }
    }
    if (hole == SIZE_MAX)
        return;
    for (size_t next = (hole + 1u) & mask;; next = (next + 1u) & mask) {
        uint64_t slot = term_universe_load_slot_value(
            universe, universe->ptr_slots, next);
        if (slot == 0u)
            break;
        Atom *moved = term_universe_decoded_atom_at_held(universe, slot - 1u);
        size_t home = moved ? term_universe_ptr_hash(moved) & mask : next;
        bool stays = hole < next ? home > hole && home <= next
                                 : home > hole || home <= next;
        if (stays)
            continue;
        (void)term_universe_store_slot_value(format, universe->ptr_slots, hole,
                                             slot);
        tags[hole] = tags[next];
        hole = next;
    }
    (void)term_universe_store_slot_value(format, universe->ptr_slots, hole,
                                         0u);
    tags[hole] = 0u;
    universe->ptr_used--;
}

/* Take the integer VALUE, stored at physical INDEX, out of its page. */
/* The prefix table's slot holding VALUE's page, or SIZE_MAX. */
static size_t term_universe_integer_slot_of(const TermUniverse *universe,
                                            int64_t value) {
    if (!universe->integer_slots)
        return SIZE_MAX;
    uint64_t prefix = (uint64_t)value >> TERM_UNIVERSE_INTEGER_PAGE_BITS;
    size_t reach = term_universe_integer_reach(universe->integer_mask + 1u);
    size_t pos = term_universe_integer_home(universe, prefix);
    for (size_t step = 0u; step <= reach && universe->integer_slots[pos].page;
         step++, pos = (pos + 1u) & universe->integer_mask) {
        if (universe->integer_slots[pos].prefix == prefix)
            return pos;
    }
    return SIZE_MAX;
}

/* A page left empty goes, and its slot with it: the entries after the slot
 * shift back into the hole while their homes allow it, so every remaining
 * page stays on its probe path. */
static void term_universe_integer_release(TermUniverse *universe,
                                          size_t slot) {
    CettaIntegerInternPage *page = universe->integer_slots[slot].page;
    if (page->dense)
        free(page->data.positions);
    else
        free(page->data.sparse);
    free(page);
    size_t mask = universe->integer_mask;
    size_t hole = slot;
    for (size_t next = (hole + 1u) & mask; universe->integer_slots[next].page;
         next = (next + 1u) & mask) {
        size_t home = term_universe_integer_home(
            universe, universe->integer_slots[next].prefix);
        if (((next - home) & mask) >= ((next - hole) & mask)) {
            universe->integer_slots[hole] = universe->integer_slots[next];
            hole = next;
        }
    }
    universe->integer_slots[hole] = (CettaIntegerInternSlot){0};
    universe->integer_used--;
}

/* A dense page with few values left returns to a sorted array of
 * max(4, 2 len).  Without memory it stays dense, which answers alike. */
static void term_universe_integer_make_sparse(CettaIntegerInternPage *page) {
    uint16_t cap = page->len * 2u > 4u ? (uint16_t)(page->len * 2u) : 4u;
    CettaIntegerPageEntry *entries = malloc(cap * sizeof(*entries));
    if (!entries)
        return;
    uint16_t at = 0u;
    for (uint32_t offset = 0u; offset < TERM_UNIVERSE_INTEGER_PAGE_SIZE;
         offset++) {
        if (page->data.positions[offset])
            entries[at++] = (CettaIntegerPageEntry){
                .offset = (uint16_t)offset,
                .physical_plus_one = page->data.positions[offset]};
    }
    free(page->data.positions);
    page->data.sparse = entries;
    page->cap = cap;
    page->dense = false;
}

/* A reclaimed integer leaves its page.  An emptied page goes; a dense page
 * under TERM_UNIVERSE_INTEGER_SPARSE_BELOW values turns sparse; a sparse
 * array a quarter full halves: each page costs at most a constant per live
 * value, and a run that interns ever-new integers keeps only the pages its
 * live ones need. */
static void term_universe_integer_remove(TermUniverse *universe,
                                         int64_t value, size_t index) {
    size_t slot = term_universe_integer_slot_of(universe, value);
    if (slot == SIZE_MAX)
        return;
    CettaIntegerInternPage *page = universe->integer_slots[slot].page;
    uint16_t offset =
        (uint64_t)value & (TERM_UNIVERSE_INTEGER_PAGE_SIZE - 1u);
    if (page->dense) {
        if (page->data.positions[offset] != index + 1u)
            return;
        page->data.positions[offset] = 0u;
        page->len--;
    } else {
        uint16_t pos = term_universe_integer_sparse_position(page, offset);
        if (pos >= page->len || page->data.sparse[pos].offset != offset ||
            page->data.sparse[pos].physical_plus_one != index + 1u)
            return;
        memmove(page->data.sparse + pos, page->data.sparse + pos + 1u,
                (size_t)(page->len - pos - 1u) * sizeof(*page->data.sparse));
        page->len--;
    }
    if (page->len == 0u) {
        term_universe_integer_release(universe, slot);
        return;
    }
    if (page->dense) {
        if (page->len < TERM_UNIVERSE_INTEGER_SPARSE_BELOW)
            term_universe_integer_make_sparse(page);
    } else if (page->cap > 4u && 4u * page->len <= page->cap) {
        uint16_t cap = page->cap / 2u;
        CettaIntegerPageEntry *entries =
            realloc(page->data.sparse, cap * sizeof(*entries));
        if (entries) {
            page->data.sparse = entries;
            page->cap = cap;
        }
    }
}

/* False keeps the slot retired. Its old support is still reachable by
 * readers and must never describe a new term placed at the same index. */
static bool term_universe_variable_support_forget(TermUniverse *universe,
                                                  size_t index) {
    size_t block_index = index / CETTA_TERM_VARIABLE_SUPPORT_BLOCK_SIZE;
    if (!universe->variable_support_blocks ||
        block_index >= universe->variable_support_block_cap)
        return true;
    CettaTermVariableSupportBlock *block = atomic_load_explicit(
        &universe->variable_support_blocks[block_index],
        memory_order_relaxed);
    CettaTermVariableSupport *support = block
        ? atomic_exchange_explicit(
              &block->slots[index % CETTA_TERM_VARIABLE_SUPPORT_BLOCK_SIZE],
              NULL, memory_order_relaxed)
        : NULL;
    if (!support)
        return true;
    if (universe->retired_support_len == universe->retired_support_cap) {
        size_t cap = universe->retired_support_cap
            ? universe->retired_support_cap * 2u : 64u;
        CettaTermVariableSupport **next = realloc(
            universe->retired_supports, cap * sizeof(*next));
        if (!next) {
            /* Without room to keep it, the entry keeps it. */
            atomic_store_explicit(
                &block->slots[index % CETTA_TERM_VARIABLE_SUPPORT_BLOCK_SIZE],
                support, memory_order_relaxed);
            return false;
        }
        universe->retired_supports = next;
        universe->retired_support_cap = cap;
    }
    universe->retired_supports[universe->retired_support_len++] = support;
    return true;
}

/* Close the live records over the freed bytes, in the order they lie in the
 * pool, which a reused record no longer ties to the order of the entries.
 * A bit per eight bytes marks where a live record starts.  While the records
 * move, each one's first word names its entry and its coordinate, and the
 * entry, a word long, keeps the record's first word, so one pass up the pool
 * moves every record down, in place, with nothing beside the bits. */
static void term_universe_compact_records(TermUniverse *universe) {
    _Static_assert(sizeof(TermEntry) == sizeof(uint64_t),
                   "an entry holds its record's first word while records move");
    if (universe->len > UINT32_MAX)
        return;
    size_t slots = universe->blob_len / CETTA_TERM_ENTRY_ALIGN;
    uint64_t *starts = calloc(slots / 64u + 1u, sizeof(*starts));
    if (!starts)
        return;
    for (size_t index = 0u; index < universe->len; index++) {
        TermEntry *entry = &universe->entries[index];
        if (!term_universe_entry_has_blob(entry))
            continue;
        if (!term_universe_entry_record(universe, entry)) {
            fputs("CeTTa: a term record lies outside the record pool\n",
                  stderr);
            abort();
        }
        size_t slot = (size_t)entry->record;
        starts[slot >> 6] |= (uint64_t)1u << (slot & 63u);
        uint8_t *record = universe->blob_pool + term_universe_entry_offset(entry);
        uint64_t first_word = term_universe_load_u64(record);
        term_universe_store_u64(record, (uint64_t)index |
                                            ((uint64_t)entry->coordinate << 32));
        memcpy(entry, &first_word, sizeof(first_word));
    }
    size_t to = 0u;
    for (size_t word = 0u; word <= slots / 64u; word++) {
        for (uint64_t bits = starts[word]; bits; bits &= bits - 1u) {
            size_t off = (word * 64u + (size_t)__builtin_ctzll(bits)) *
                         CETTA_TERM_ENTRY_ALIGN;
            uint64_t named = term_universe_load_u64(universe->blob_pool + off);
            TermEntry *entry = &universe->entries[(uint32_t)named];
            /* The header, its first word from the entry and the rest from
             * the record, gives the record's length. */
            CettaTermHdr header;
            memcpy(&header, entry, sizeof(uint64_t));
            memcpy((uint8_t *)&header + sizeof(uint64_t),
                   universe->blob_pool + off + sizeof(uint64_t),
                   sizeof(header) - sizeof(uint64_t));
            size_t bytes = term_universe_record_bytes(universe, &header);
            if (off != to)
                memmove(universe->blob_pool + to, universe->blob_pool + off,
                        bytes);
            memcpy(universe->blob_pool + to, &header, sizeof(uint64_t));
            entry->record = (uint32_t)(to / CETTA_TERM_ENTRY_ALIGN);
            entry->coordinate = (uint32_t)(named >> 32);
            to += bytes;
        }
    }
    free(starts);
    universe->blob_len = to;
    term_universe_record_free_reset(universe);
    /* Return capacity the live records no longer approach. */
    if (universe->blob_cap > 4096u && universe->blob_cap / 4u > to) {
        size_t cap = to > 512u ? to * 2u : 1024u;
        uint8_t *next = realloc(universe->blob_pool, cap);
        if (next) {
            universe->blob_pool = next;
            universe->blob_cap = cap;
        }
    }
}

/* A tracing collection marks from every holder and reports what it would
 * free.  Its work is the live entries: it is the shadow collector, and the
 * check of the counting one, which alone reclaims. */
static bool term_universe_collect_traced(TermUniverse *universe,
                                         TermUniverseCollectionReport *report) {
    size_t words = (universe->len + 63u) / 64u;
    TermUniverseCollectionMark mark = {
        .universe = universe,
        .live = calloc(words ? words : 1u, sizeof(uint64_t)),
    };
    if (!mark.live)
        return false;
    TU_COLLECTION_PROBE_ENTER();
    bool marked = term_universe_collection_mark(universe, &mark);
    TU_COLLECTION_PROBE_LEAVE();
    free(mark.pending);
    if (!marked) {
        free(mark.live);
        return false;
    }

    report->entries = universe->len;
    report->roots = mark.roots;
    report->invalid_roots = mark.invalid_roots;
    for (size_t index = 0u; index < universe->len; index++) {
        const uint8_t *record =
            term_universe_entry_record(universe, tu_entry_at(universe, index));
        uint64_t bytes = record
            ? term_universe_record_bytes(universe, (const CettaTermHdr *)record)
            : 0u;
        if (bytes) {
            report->records++;
            report->record_bytes += bytes;
        }
        if (term_universe_decoded_at(universe, index))
            report->decoded++;
        if (term_universe_collection_bit(mark.live, index)) {
            report->live++;
            report->live_record_bytes += bytes;
        } else {
            report->dead++;
            report->dead_record_bytes += bytes;
        }
    }

#if CETTA_BUILD_WITH_TERM_UNIVERSE_COLLECTION_CHECKS
    /* The dead entries become the trap set: the live bits, inverted over
     * the entries there are. */
    for (size_t word = 0u; word < words; word++)
        mark.live[word] = ~mark.live[word];
    if (universe->len & 63u)
        mark.live[words - 1u] &= ((uint64_t)1u << (universe->len & 63u)) - 1u;
    free(universe->collection_dead);
    universe->collection_dead = mark.live;
    universe->collection_dead_words = words;
#else
    free(mark.live);
#endif
    universe->collection_epoch++;
    universe->collection_len_after = universe->len;
    universe->collection_live_after = report->live;
    term_universe_set_collection_due(universe, report->live);
    return true;
}

/* ── Counted references ─────────────────────────────────────────────────── */

/* While reclamation counts, an entry's count is the number of records that
 * hold it as a child, a named variable's key among them, plus the occurrences and
 * other counted holders that hold it.  The universe is acyclic, a child
 * being made before its parent, so at a safe point the entries with count
 * zero that no uncounted holder lists, together with the children their
 * freeing leaves at zero, are exactly the entries nothing reaches.  A
 * collection examines only those candidates and the listed ids: its work is
 * the garbage, not the live entries.  A count that reaches UINT16_MAX stays
 * there, and its entry is kept: only an entry that many holders share at
 * once, a symbol or a small number as a rule. */

static inline bool term_universe_count_index(const TermUniverse *universe,
                                             AtomId id, size_t *out_index) {
    uint64_t base = term_universe_logical_atom_id_base(universe);
    if (id == CETTA_ATOM_ID_NONE || id < base || id - base >= universe->len)
        return false;
    *out_index = (size_t)(id - base);
    return true;
}

/* Whether the entry at physical INDEX holds a term: made and not freed. */
static inline bool term_universe_entry_live(const TermUniverse *universe,
                                            size_t index) {
    return term_universe_entry_has_blob(tu_entry_at(universe, index)) ||
           term_universe_decoded_at_held(universe, index) != NULL;
}

static void term_universe_record_free_reset(TermUniverse *universe) {
    memset(universe->record_free, 0, sizeof(universe->record_free));
    universe->record_free_bytes = 0u;
    universe->record_hole_bytes = 0u;
}

/* Give back the record bytes at OFF: the pool's tail shrinks, a small
 * record joins its size's list, a large one is a hole until compaction. */
static void term_universe_free_record_bytes(TermUniverse *universe,
                                            uint64_t off, uint32_t len) {
    if (off + len == universe->blob_len) {
        universe->blob_len = (size_t)off;
        return;
    }
    size_t size_class = len / CETTA_TERM_ENTRY_ALIGN;
    if (len % CETTA_TERM_ENTRY_ALIGN == 0u &&
        size_class < TERM_UNIVERSE_RECORD_CLASSES &&
        len >= sizeof(uint64_t)) {
        term_universe_store_u64(universe->blob_pool + off,
                                universe->record_free[size_class]);
        universe->record_free[size_class] = off + 1u;
        universe->record_free_bytes += len;
    } else {
        universe->record_hole_bytes += len;
    }
}

static void term_universe_counting_reset(TermUniverse *universe) {
    free(universe->generations);
    universe->generations = NULL;
    free(universe->counts);
    free(universe->zero);
    free(universe->zero_bits);
    free(universe->root_bits);
    universe->counts = NULL;
    universe->counts_cap = 0u;
    universe->saturated = 0u;
    universe->zero = NULL;
    universe->zero_len = 0u;
    universe->zero_cap = 0u;
    universe->zero_bits = NULL;
    universe->root_bits = NULL;
}

static bool term_universe_counts_reserve(TermUniverse *universe,
                                         size_t needed) {
    if (needed <= universe->counts_cap)
        return true;
    size_t cap = universe->counts_cap ? universe->counts_cap : 1024u;
    while (cap < needed)
        cap = cap > SIZE_MAX / 2u ? needed : cap * 2u;
    if (cap > SIZE_MAX / sizeof(*universe->counts))
        return false;
    size_t old_words = (universe->counts_cap + 63u) / 64u;
    size_t words = (cap + 63u) / 64u;
    uint16_t *counts = realloc(universe->counts, cap * sizeof(*counts));
    if (!counts)
        return false;
    universe->counts = counts;
    uint64_t *zero_bits =
        realloc(universe->zero_bits, words * sizeof(*zero_bits));
    if (!zero_bits)
        return false;
    universe->zero_bits = zero_bits;
    uint64_t *root_bits =
        realloc(universe->root_bits, words * sizeof(*root_bits));
    if (!root_bits)
        return false;
    universe->root_bits = root_bits;
    memset(zero_bits + old_words, 0,
           (words - old_words) * sizeof(*zero_bits));
    memset(root_bits + old_words, 0,
           (words - old_words) * sizeof(*root_bits));
#if CETTA_BUILD_WITH_TERM_UNIVERSE_COLLECTION_CHECKS
    uint32_t *generations =
        realloc(universe->generations, cap * sizeof(*generations));
    if (!generations)
        return false;
    memset(generations + universe->counts_cap, 0,
           (cap - universe->counts_cap) * sizeof(*generations));
    universe->generations = generations;
#endif
    universe->counts_cap = cap;
    return true;
}

#if CETTA_BUILD_WITH_TERM_UNIVERSE_COLLECTION_CHECKS
static void term_universe_counting_trap(const TermUniverse *universe,
                                        size_t index, const char *what) {
    fprintf(stderr,
            "CeTTa: %s entry %zu (count %u, %s), against the counts "
            "of collection %" PRIu64 "\n",
            what, index,
            index < universe->counts_cap ? (unsigned)universe->counts[index]
                                         : 0u,
            index < universe->len && term_universe_entry_live(universe, index)
                ? "live" : "freed",
            universe->collection_epoch);
    void *frames[64];
    int depth = backtrace(frames, 64);
    backtrace_symbols_fd(frames, depth, 2);
    abort();
}
#endif

bool term_universe_prepare_releases(TermUniverse *universe, size_t count) {
    if (!universe || !universe->counting || !count) return true;
    size_t limit = SIZE_MAX / sizeof(*universe->zero);
    if (universe->zero_len > limit || count > limit - universe->zero_len) return false;
    size_t need = universe->zero_len + count;
    if (need <= universe->zero_cap) return true;
    size_t capacity = universe->zero_cap ? universe->zero_cap : 1024u;
    while (capacity < need) {
        if (capacity > limit / 2u) { capacity = need; break; }
        capacity *= 2u;
    }
    size_t *reserved = realloc(universe->zero, capacity * sizeof(*reserved));
    if (!reserved) return false;
    universe->zero = reserved;
    universe->zero_cap = capacity;
    return true;
}

/* Make the entry at physical INDEX a candidate, once. */
static void term_universe_zero_push(TermUniverse *universe, size_t index) {
    uint64_t bit = (uint64_t)1u << (index & 63u);
    if ((universe->zero_bits[index >> 6] & bit) != 0u)
        return;
    if (universe->zero_len == universe->zero_cap) {
        size_t cap = universe->zero_cap ? universe->zero_cap * 2u : 1024u;
        size_t *next = realloc(universe->zero, cap * sizeof(*next));
        /* Without room the entry is kept: a leak, never a loss. */
        if (!next)
            return;
        universe->zero = next;
        universe->zero_cap = cap;
    }
    universe->zero_bits[index >> 6] |= bit;
    universe->zero[universe->zero_len++] = index;
}

static inline void term_universe_count_hold_at(TermUniverse *universe,
                                               size_t index) {
    uint16_t count = universe->counts[index];
    universe->counts[index] = (uint16_t)(count + (count != UINT16_MAX));
    universe->saturated += count == UINT16_MAX - 1u;
}

static inline void term_universe_count_release_at(TermUniverse *universe,
                                                  size_t index) {
    uint16_t count = universe->counts[index];
    if (count == UINT16_MAX)
        return;
    if (count == 0u) {
#if CETTA_BUILD_WITH_TERM_UNIVERSE_COLLECTION_CHECKS
        term_universe_counting_trap(universe, index,
                                    "a holder releases, uncounted,");
#endif
        return;
    }
    universe->counts[index] = --count;
    if (count == 0u)
        term_universe_zero_push(universe, index);
}

static void term_universe_hold_counted_locked(TermUniverse *universe,
                                              AtomId id) {
    size_t index = 0u;
    if (!term_universe_count_index(universe, id, &index))
        return;
#if CETTA_BUILD_WITH_TERM_UNIVERSE_COLLECTION_CHECKS
    if (!term_universe_entry_live(universe, index))
        term_universe_counting_trap(universe, index, "a holder takes");
#endif
#if CETTA_BUILD_WITH_TERM_UNIVERSE_COLLECTION_CHECKS
    term_universe_checked_roots_changed(universe);
#endif
    term_universe_count_hold_at(universe, index);
}

void term_universe_hold_counted(TermUniverse *universe, AtomId id) {
    TU_SECTION(universe);
    term_universe_hold_counted_locked(universe, id);
}

void term_universe_release_counted(TermUniverse *universe, AtomId id) {
    TU_SECTION(universe);
    size_t index = 0u;
    if (term_universe_count_index(universe, id, &index)) {
#if CETTA_BUILD_WITH_TERM_UNIVERSE_COLLECTION_CHECKS
        term_universe_checked_roots_changed(universe);
#endif
        term_universe_count_release_at(universe, index);
    }
}

static void term_universe_hold_child(void *context, size_t parent,
                                     AtomId child) {
    (void)parent;
    TermUniverse *universe = context;
    size_t index = 0u;
    if (!term_universe_count_index(universe, child, &index))
        return;
#if CETTA_BUILD_WITH_TERM_UNIVERSE_COLLECTION_CHECKS
    if (!term_universe_entry_live(universe, index))
        term_universe_counting_trap(universe, index, "a new record holds");
#endif
    term_universe_count_hold_at(universe, index);
}

static void term_universe_release_child(void *context, size_t parent,
                                        AtomId child) {
    (void)parent;
    TermUniverse *universe = context;
    size_t index = 0u;
    if (term_universe_count_index(universe, child, &index))
        term_universe_count_release_at(universe, index);
}

static void term_universe_hold_listed(void *context, AtomId id) {
    term_universe_hold_counted_locked(context, id);
}

/* A new entry holds its children.  It is a candidate by its place among
 * the entries made since the last collection, until something holds it. */
static void term_universe_birth_candidate(TermUniverse *universe,
                                          size_t index) {
#if CETTA_BUILD_WITH_TERM_UNIVERSE_COLLECTION_CHECKS
    term_universe_checked_roots_changed(universe);
#endif
    /* A reused slot lies below the entries made since the last collection. */
    if (index < universe->collection_len_after || universe->counted_sweep_active)
        term_universe_zero_push(universe, index);
}

static void term_universe_count_birth(TermUniverse *universe, size_t index) {
    universe->counts[index] = 0u;
    term_universe_record_children(universe, index, term_universe_hold_child,
                                  universe);
    term_universe_birth_candidate(universe, index);
}

/* The children the record HDR, with PAYLOAD after it, holds take a count
 * each: read from the payload at the store format's width, without finding
 * the record again through its entry.  A named variable holds its name key. */
static inline void term_universe_hold_record_children(TermUniverse *universe,
                                                      const CettaTermHdr *hdr,
                                                      const uint8_t *payload) {
    if (hdr->tag != ATOM_EXPR) {
        if (hdr->tag == ATOM_VAR &&
            hdr->subtag == CETTA_VAR_SPELLING_NAME_KEY)
            term_universe_hold_child(
                universe, 0u,
                (AtomId)term_universe_load_u64(
                    payload + TERM_UNIVERSE_VAR_ID_BYTES));
        return;
    }
    uint32_t arity = term_universe_aux_data(hdr);
    bool compact = universe->store_format ==
        TERM_UNIVERSE_STORE_FORMAT_COMPACT32_V1;
    for (uint32_t i = 0u; i < arity; i++) {
        AtomId child;
        if (compact) {
            uint32_t value;
            memcpy(&value, payload + (size_t)i * sizeof(value), sizeof(value));
            child = (AtomId)value;
        } else {
            uint64_t value;
            memcpy(&value, payload + (size_t)i * sizeof(value), sizeof(value));
            child = (AtomId)value;
        }
        size_t child_index = 0u;
        if (!term_universe_count_index(universe, child, &child_index))
            continue;
#if CETTA_BUILD_WITH_TERM_UNIVERSE_COLLECTION_CHECKS
        if (!term_universe_entry_live(universe, child_index))
            term_universe_counting_trap(universe, child_index,
                                        "a new record holds");
#endif
        term_universe_count_hold_at(universe, child_index);
    }
}

/* The birth of an entry whose record HDR and PAYLOAD were just written. */
static inline void term_universe_count_birth_record(TermUniverse *universe,
                                                    size_t index,
                                                    const CettaTermHdr *hdr,
                                                    const uint8_t *payload) {
    universe->counts[index] = 0u;
    term_universe_hold_record_children(universe, hdr, payload);
    term_universe_birth_candidate(universe, index);
}

/* Count every reference there is now: the records' children and the
 * counted holders' ids.  Without room for the counts, the universe does not
 * reclaim. */
static void term_universe_counting_start(TermUniverse *universe) {
    term_universe_counting_reset(universe);
    universe->counting = false;
    if (universe->cap != 0u &&
        !term_universe_counts_reserve(universe, universe->cap)) {
        term_universe_counting_reset(universe);
        universe->collection_mode = TERM_UNIVERSE_COLLECTION_OFF;
        return;
    }
    universe->counting = true;
    if (universe->len != 0u)
        memset(universe->counts, 0, universe->len * sizeof(*universe->counts));
    TU_COLLECTION_PROBE_ENTER();
    for (size_t index = 0u; index < universe->len; index++) {
        const CettaTermHdr *hdr = (const CettaTermHdr *)
            term_universe_entry_record(universe, tu_entry_at(universe, index));
        if (!hdr)
            continue;
        term_universe_hold_record_children(universe, hdr,
                                           (const uint8_t *)(hdr + 1));
    }
    for (size_t i = 0u; i < universe->root_provider_len; i++) {
        TermUniverseRootProviderEntry provider = universe->root_providers[i];
        if (provider.counted)
            provider.fn(universe, term_universe_hold_listed, universe,
                        provider.ctx);
    }
    for (size_t index = 0u; index < universe->len; index++) {
        if (universe->counts[index] == 0u &&
            term_universe_entry_live(universe, index))
            term_universe_zero_push(universe, index);
    }
    universe->collection_len_after = universe->len;
    TU_COLLECTION_PROBE_LEAVE();
}

#if CETTA_BUILD_WITH_TERM_UNIVERSE_COLLECTION_CHECKS
/* Refresh only after observed public ownership changes or record birth.
 * Uncounted roots captured by the real sweep remain temporary roots through
 * its end, even if their provider disappears during a resource callback. */
static void term_universe_checked_refresh(TermUniverseCheckedTrace *trace) {
    if (!trace->dirty) return;
#ifdef CETTA_TU_CHECKED_TRACE_DIAGNOSTICS
    cetta_test_checked_trace_refreshes++;
#endif
    TermUniverse *u = trace->universe;
    size_t words = u->len / 64u + (u->len % 64u != 0u);
    uint64_t *live = calloc(words ? words : 1u, sizeof(*live));
    if (!live) { fputs("CeTTa: no room to refresh checked reachability\n", stderr); abort(); }
    TermUniverseCollectionMark mark = {.universe = u, .live = live};
    for (size_t i = 0u; i < trace->protected_count; i++) {
        size_t index = trace->protected_roots[i];
        if (index >= u->len || !term_universe_entry_live(u, index))
            term_universe_counting_trap(u, index, "a captured root was retired");
        live[index >> 6] |= (uint64_t)1u << (index & 63u);
    }
    /* Saturation deliberately keeps a record and its reachable children. */
    for (size_t i = 0u; i < u->len; i++)
        if (term_universe_entry_live(u, i) && u->counts[i] == UINT16_MAX)
            live[i >> 6] |= (uint64_t)1u << (i & 63u);
    trace->tracing = true;
    if (!term_universe_collection_mark(u, &mark)) {
        fputs("CeTTa: no room to trace current checked ownership\n", stderr); abort();
    }
    trace->tracing = false;
    free(mark.pending); free(trace->live);
    trace->live = live; trace->words = words; trace->dirty = false;
}

static void term_universe_collection_trap_set(TermUniverse *universe,
                                              size_t index) {
    size_t words = (universe->len + 63u) / 64u;
    if (words > universe->collection_dead_words) {
        size_t cap = universe->collection_dead_words * 2u > words
            ? universe->collection_dead_words * 2u : words;
        uint64_t *next = realloc(universe->collection_dead,
                                 cap * sizeof(*next));
        if (!next) {
            fputs("CeTTa: no room to trap reads of freed terms\n", stderr);
            abort();
        }
        memset(next + universe->collection_dead_words, 0,
               (cap - universe->collection_dead_words) * sizeof(*next));
        universe->collection_dead = next;
        universe->collection_dead_words = cap;
    }
    universe->collection_dead[index >> 6] |= (uint64_t)1u << (index & 63u);
}
#endif

static void term_universe_free_slots_reset(TermUniverse *universe) {
    free(universe->free_slots);
    free(universe->quarantine);
    free(universe->quarantine_at);
    universe->free_slots = NULL;
    universe->free_slot_len = 0u;
    universe->free_slot_cap = 0u;
    universe->quarantine = NULL;
    universe->quarantine_at = NULL;
    universe->quarantine_len = 0u;
    universe->quarantine_cap = 0u;
    universe->counting_collections = 0u;
}

static bool term_universe_push_free_slot(TermUniverse *universe,
                                         size_t index) {
    if (universe->free_slot_len == universe->free_slot_cap) {
        size_t cap = universe->free_slot_cap ? universe->free_slot_cap * 2u
                                             : 1024u;
        size_t *next = realloc(universe->free_slots, cap * sizeof(*next));
        /* Without room the slot stays a tombstone. */
        if (!next)
            return false;
        universe->free_slots = next;
        universe->free_slot_cap = cap;
    }
    universe->free_slots[universe->free_slot_len++] = index;
    return true;
}

/* A freed slot becomes free for reuse; a checked build holds it back first. */
static void term_universe_give_free_slot(TermUniverse *universe,
                                         size_t index) {
#if CETTA_BUILD_WITH_TERM_UNIVERSE_COLLECTION_CHECKS
    if (universe->quarantine_len == universe->quarantine_cap) {
        size_t cap = universe->quarantine_cap ? universe->quarantine_cap * 2u
                                              : 1024u;
        size_t *slots = realloc(universe->quarantine, cap * sizeof(*slots));
        if (slots)
            universe->quarantine = slots;
        uint64_t *at = realloc(universe->quarantine_at, cap * sizeof(*at));
        if (at)
            universe->quarantine_at = at;
        if (!slots || !at)
            return;
        universe->quarantine_cap = cap;
    }
    universe->quarantine[universe->quarantine_len] = index;
    universe->quarantine_at[universe->quarantine_len++] =
        universe->counting_collections;
#else
    (void)term_universe_push_free_slot(universe, index);
#endif
}

#if CETTA_BUILD_WITH_TERM_UNIVERSE_COLLECTION_CHECKS
/* Slots freed two counting collections ago or earlier become free. */
static void term_universe_release_quarantine(TermUniverse *universe) {
    size_t released = 0u;
    while (released < universe->quarantine_len &&
           universe->quarantine_at[released] + 2u <=
               universe->counting_collections &&
           term_universe_push_free_slot(universe,
                                        universe->quarantine[released]))
        released++;
    if (released == 0u)
        return;
    memmove(universe->quarantine, universe->quarantine + released,
            (universe->quarantine_len - released) *
                sizeof(*universe->quarantine));
    memmove(universe->quarantine_at, universe->quarantine_at + released,
            (universe->quarantine_len - released) *
                sizeof(*universe->quarantine_at));
    universe->quarantine_len -= released;
}
#endif

/* Take a freed slot for a new entry: its id now names the new term. */
static bool term_universe_take_free_slot(TermUniverse *universe,
                                         size_t *out_index) {
    if (universe->free_slot_len == 0u)
        return false;
    size_t index = universe->free_slots[--universe->free_slot_len];
#if CETTA_BUILD_WITH_TERM_UNIVERSE_COLLECTION_CHECKS
    if ((index >> 6) < universe->collection_dead_words)
        universe->collection_dead[index >> 6] &=
            ~((uint64_t)1u << (index & 63u));
    if (universe->generations)
        universe->generations[index]++;
#endif
    *out_index = index;
    return true;
}

/* A new entry that did not take: the slot is free again. */
static void term_universe_return_free_slot(TermUniverse *universe,
                                           size_t index) {
#if CETTA_BUILD_WITH_TERM_UNIVERSE_COLLECTION_CHECKS
    term_universe_collection_trap_set(universe, index);
#endif
    (void)term_universe_push_free_slot(universe, index);
}

/* Free the entry at physical INDEX: release its children, take it out of
 * the intern, integer and pointer tables, clear its decoded slot, retire its
 * variable support and give its record bytes back.  The entry stays as a
 * tombstone. */
static void term_universe_free_entry(TermUniverse *universe, size_t index,
                                     TermUniverseCollectionReport *report) {
#if CETTA_BUILD_WITH_TERM_UNIVERSE_COLLECTION_CHECKS
    TermUniverseCheckedTrace *trace = term_universe_checked_context(universe);
    if (trace) {
        term_universe_checked_refresh(trace);
        if ((index >> 6) >= trace->words ||
            term_universe_collection_bit(trace->live, index))
            term_universe_counting_trap(universe, index,
                                        "a counting collection frees reachable");
    }
#endif
    TermEntry *entry = tu_entry_mut(universe, index);
    AtomId id = term_universe_physical_index_to_atom_id(universe, index);
    Atom *decoded = term_universe_decoded_at_held(universe, index);
    if (decoded)
        term_universe_ptr_remove(universe, decoded, id);
    /* A count of views goes with the entry too. */
    (void)term_universe_set_decoded_at(universe, index, NULL);
    if (term_universe_entry_has_blob(entry)) {
        term_universe_record_children(universe, index,
                                      term_universe_release_child, universe);
        const CettaTermHdr *hdr =
            (const CettaTermHdr *)tu_record_ptr(universe, entry->record);
        size_t bytes = term_universe_record_bytes(universe, hdr);
        if (hdr->tag == ATOM_GROUNDED && hdr->subtag == GV_INT)
            term_universe_integer_remove(
                universe, term_universe_load_i64((const uint8_t *)(hdr + 1)),
                index);
        else
            term_universe_intern_remove(
                universe, term_universe_intern_tag(entry->coordinate), id);
#if CETTA_PACK_NUMERALS
        if (shared_integer(hdr))
            term_universe_fallback_remove(universe,
                integer_image((const uint8_t *)(hdr + 1)).slot);
#endif
        report->reclaimed_record_bytes += bytes;
        term_universe_free_record_bytes(
            universe, term_universe_entry_offset(entry), (uint32_t)bytes);
    }
    bool reusable = term_universe_variable_support_forget(universe, index);
    if (!term_universe_entry_has_blob(entry) && entry->coordinate) {
        term_universe_fallback_remove(universe, entry->coordinate);
        /* Resource finalizers may grow the entry vector. */
        entry = tu_entry_mut(universe, index);
    }
    *entry = (TermEntry){.record = CETTA_TERM_ENTRY_BLOB_NONE};
    universe->live_entries--;
    report->reclaimed++;
#if CETTA_BUILD_WITH_TERM_UNIVERSE_COLLECTION_CHECKS
    term_universe_collection_trap_set(universe, index);
#endif
    if (reusable) term_universe_give_free_slot(universe, index);
}

static void term_universe_counted_visit_root(void *context, AtomId id) {
    TermUniverseCountedRoots *roots = context;
    if (roots->failed)
        return;
    TermUniverse *universe = roots->universe;
    size_t index = 0u;
    roots->roots++;
    if (!term_universe_count_index(universe, id, &index)) {
        roots->invalid_roots++;
        return;
    }
    if (!term_universe_entry_live(universe, index)) {
#if CETTA_BUILD_WITH_TERM_UNIVERSE_COLLECTION_CHECKS
        term_universe_counting_trap(universe, index, "a root provider lists");
#endif
        roots->invalid_roots++;
        return;
    }
    uint64_t bit = (uint64_t)1u << (index & 63u);
    if ((universe->root_bits[index >> 6] & bit) != 0u)
        return;
    if (roots->listed_len == roots->listed_cap) {
        size_t cap = roots->listed_cap ? roots->listed_cap * 2u : 256u;
        size_t *next = realloc(roots->listed, cap * sizeof(*next));
        if (!next) {
            roots->failed = true;
            return;
        }
        roots->listed = next;
        roots->listed_cap = cap;
    }
    universe->root_bits[index >> 6] |= bit;
    roots->listed[roots->listed_len++] = index;
}

static void term_universe_counted_admit_provider(
        TermUniverse *universe, TermUniverseRootProvider fn, void *ctx) {
    TermUniverseCountedRoots *roots = g_term_universe_counted_roots;
    while (roots && roots->universe != universe)
        roots = roots->previous;
    if (!roots) abort();
#if CETTA_BUILD_WITH_TERM_UNIVERSE_COLLECTION_CHECKS
    TermUniverseCheckedTrace *trace = term_universe_checked_context(universe);
    if (trace) trace->tracing = true;
#endif
    fn(universe, term_universe_counted_visit_root, roots, ctx);
#if CETTA_BUILD_WITH_TERM_UNIVERSE_COLLECTION_CHECKS
    if (trace) {
        trace->tracing = false;
        trace->protected_roots = roots->listed;
        trace->protected_count = roots->listed_len;
        trace->dirty = true;
    }
#endif
    /* Registration succeeded even if temporary sweep protection ran out of
     * memory. Keep the provider installed and stop further reclamation. */
    if (roots->failed)
        term_universe_set_error(universe,
                                TERM_UNIVERSE_ERROR_ALLOCATION_FAILED);
}

#if CETTA_BUILD_WITH_TERM_UNIVERSE_COLLECTION_CHECKS
typedef struct {
    const TermUniverse *universe;
    uint32_t *expect;
} TermUniverseRecount;

static void term_universe_count_expect_child(void *context, size_t parent,
                                             AtomId child) {
    (void)parent;
    TermUniverseRecount *recount = context;
    size_t index = 0u;
    if (term_universe_count_index(recount->universe, child, &index) &&
        recount->expect[index] != UINT32_MAX)
        recount->expect[index]++;
}

static void term_universe_count_expect_listed(void *context, AtomId id) {
    term_universe_count_expect_child(context, 0u, id);
}

/* The check: recount every reference from the records and the counted
 * holders, and compare with the counts kept; every live entry at zero must
 * be a candidate. */
static void term_universe_counts_check(TermUniverse *universe) {
    size_t len = universe->len;
    uint32_t *expect = calloc(len ? len : 1u, sizeof(*expect));
    if (!expect) {
        fputs("CeTTa: no room to check the counts\n", stderr);
        abort();
    }
    TermUniverseRecount recount = {.universe = universe, .expect = expect};
    for (size_t index = 0u; index < len; index++) {
        if (term_universe_entry_live(universe, index))
            term_universe_record_children(universe, index,
                                          term_universe_count_expect_child,
                                          &recount);
    }
    for (size_t i = 0u; i < universe->root_provider_len; i++) {
        TermUniverseRootProviderEntry provider = universe->root_providers[i];
        if (provider.counted)
            provider.fn(universe, term_universe_count_expect_listed, &recount,
                        provider.ctx);
    }
    size_t candidates = 0u;
    for (size_t index = 0u; index < len; index++) {
        bool candidate =
            ((universe->zero_bits[index >> 6] >> (index & 63u)) & 1u) != 0u;
        candidates += candidate;
        if (!term_universe_entry_live(universe, index)) {
            if (candidate)
                term_universe_counting_trap(universe, index,
                                            "the candidates hold a freed");
            continue;
        }
        uint16_t have = universe->counts[index];
        if (have != UINT16_MAX && have != expect[index]) {
            fprintf(stderr, "CeTTa: counted %u references, found %" PRIu32
                    "\n", (unsigned)have, expect[index]);
            term_universe_counting_trap(universe, index, "a miscounted");
        }
        if (have == 0u && !candidate &&
            index < universe->collection_len_after)
            term_universe_counting_trap(universe, index,
                                        "the candidates miss a zero-count");
    }
    if (candidates != universe->zero_len)
        term_universe_counting_trap(universe, 0u,
                                    "the candidate bits disagree with");
    free(expect);
}
#endif

static void term_universe_counted_sweep_leave(TermUniverseCountedRoots **roots) {
    if (*roots) {
        (*roots)->universe->counted_sweep_active = false;
        g_term_universe_counted_roots = (*roots)->previous;
    }
}

static bool term_universe_collect_counted(TermUniverse *universe,
                                          TermUniverseCollectionReport *report) {
    TermUniverseCountedRoots roots = {.universe = universe};
    __attribute__((cleanup(term_universe_counted_sweep_leave)))
    TermUniverseCountedRoots *active_sweep = NULL;
    uint64_t candidates = (uint64_t)universe->len -
                          universe->collection_len_after + universe->zero_len;
    TU_COLLECTION_PROBE_ENTER();
    for (size_t i = 0u; i < universe->root_provider_len && !roots.failed;
         i++) {
        TermUniverseRootProviderEntry provider = universe->root_providers[i];
        if (!provider.counted)
            provider.fn(universe, term_universe_counted_visit_root, &roots,
                        provider.ctx);
    }
#if CETTA_BUILD_WITH_TERM_UNIVERSE_COLLECTION_CHECKS
    TermUniverseCheckedTrace checked = {.universe = universe,
        .protected_roots = roots.listed, .protected_count = roots.listed_len,
        .previous = g_term_universe_checked_trace};
    bool checking = false;
    /* A full check, a recount and a trace, visits every entry made, live
     * or freed: it runs once the entries made and freed since the last
     * reach a share of the entries made, a sixteenth unless
     * CETTA_TERM_UNIVERSE_COLLECTION_CHECK_PACE names another divisor (0
     * checks at every collection).  Its work then stays within that many
     * visits per entry made or freed however often collections run, and
     * the read traps still see each collection. */
    pthread_once(&term_universe_collection_settings_once,
                 term_universe_collection_settings_read);
    uint64_t divisor = term_universe_collection_settings.check_pace;
    universe->collection_unchecked +=
        (uint64_t)universe->len - universe->collection_len_after;
    uint64_t pace = divisor ? universe->len / divisor : 0u;
    if (!roots.failed && universe->collection_unchecked >= pace) {
        universe->collection_unchecked = 0u;
        term_universe_counts_check(universe);
        checking = true;
        checked.dirty = true;
        g_term_universe_checked_trace = &checked;
        term_universe_checked_refresh(&checked);
    }
#endif
    if (!roots.failed) {
        report->entries = universe->len;
        report->roots = roots.roots;
        report->invalid_roots = roots.invalid_roots;
        for (size_t index = universe->collection_len_after;
             index < universe->len; index++) {
            if (universe->counts[index] == 0u &&
                term_universe_entry_live(universe, index))
                term_universe_zero_push(universe, index);
        }
        if (universe->counted_sweep_active) abort();
        roots.previous = g_term_universe_counted_roots;
        g_term_universe_counted_roots = &roots;
        universe->counted_sweep_active = true;
        active_sweep = &roots;
        size_t keep = 0u;
        for (size_t i = 0u; i < universe->zero_len; i++) {
            size_t index = universe->zero[i];
            uint64_t bit = (uint64_t)1u << (index & 63u);
            if (universe->counts[index] != 0u) {
                universe->zero_bits[index >> 6] &= ~bit;
                continue;
            }
            if (roots.failed ||
                (universe->root_bits[index >> 6] & bit) != 0u) {
                universe->zero[keep++] = index;
                continue;
            }
            universe->zero_bits[index >> 6] &= ~bit;
            /* Its children may join the candidates, behind this one. */
            term_universe_free_entry(universe, index, report);
        }
        universe->zero_len = keep;
        if (universe->zero_cap > 4096u && universe->zero_cap / 4u > keep) {
            size_t cap = keep * 2u > 1024u ? keep * 2u : 1024u;
            size_t *next = realloc(universe->zero, cap * sizeof(*next));
            if (next) {
                universe->zero = next;
                universe->zero_cap = cap;
            }
        }
        report->dead = report->reclaimed;
        report->dead_record_bytes = report->reclaimed_record_bytes;
        report->live = universe->live_entries;
        report->roots = roots.roots;
        report->invalid_roots = roots.invalid_roots;
    }
    for (size_t i = 0u; i < roots.listed_len; i++) {
        size_t index = roots.listed[i];
        universe->root_bits[index >> 6] &= ~((uint64_t)1u << (index & 63u));
    }
#if CETTA_BUILD_WITH_TERM_UNIVERSE_COLLECTION_CHECKS
    if (checking) {
        term_universe_checked_refresh(&checked);
        for (size_t index = 0u; !roots.failed && index < universe->len; index++) {
            if (term_universe_entry_live(universe, index) &&
                !term_universe_collection_bit(checked.live, index))
                term_universe_counting_trap(
                    universe, index, "a counting collection keeps unreachable");
        }
        g_term_universe_checked_trace = checked.previous;
    }
    free(checked.live);
#endif
    free(roots.listed);
    /* An incomplete sweep may already have retired entries before a new
     * provider exhausted protection storage. Invalidate their cached IDs. */
    if (report->reclaimed != 0u)
        universe->collection_epoch++;
#if CETTA_BUILD_WITH_TERM_UNIVERSE_COLLECTION_CHECKS
    universe->collection_unchecked += report->reclaimed;
#endif
    if (roots.failed) {
        TU_COLLECTION_PROBE_LEAVE();
        return false;
    }
    /* Compact once the freed bytes reach the live ones: each compaction
     * then moves no more than the bytes freed since the last. */
    uint64_t loose = universe->record_free_bytes + universe->record_hole_bytes;
    if (loose >= TERM_UNIVERSE_COMPACT_FLOOR &&
        loose * 2u >= (uint64_t)universe->blob_len)
        term_universe_compact_records(universe);
    TU_COLLECTION_PROBE_LEAVE();
    universe->collection_len_after = universe->len;
    universe->collection_live_after = universe->live_entries;
    universe->collection_roots_after = roots.listed_len;
    universe->counting_collections++;
    /* A collection that frees less than an eighth of its candidates waits
     * twice as long for the next, up to as many entries as live: the
     * candidates scanned in vain stay within a constant share of the entries
     * made.  One that finds its garbage waits as usual. */
    if (report->reclaimed * 8u < candidates) {
        uint64_t cap = universe->live_entries > TERM_UNIVERSE_COLLECTION_FLOOR
            ? universe->live_entries : TERM_UNIVERSE_COLLECTION_FLOOR;
        uint64_t next = universe->collection_due * 2u;
        universe->collection_backoff = next < cap ? next : cap;
    } else {
        universe->collection_backoff = 0u;
    }
#if CETTA_BUILD_WITH_TERM_UNIVERSE_COLLECTION_CHECKS
    term_universe_release_quarantine(universe);
#endif
    term_universe_set_collection_due(universe, universe->live_entries);
    return true;
}

static void term_universe_collection_claim_leave(TermUniverse **universe) {
    if (*universe)
        __atomic_fetch_sub(&(*universe)->collection_inhibit, 1u, __ATOMIC_RELEASE);
}

bool term_universe_collect(TermUniverse *universe,
                           TermUniverseCollectionReport *out) {
    /* Collection runs where no other thread reads this universe: outside
     * a concurrent scope, or on a branch's private universe. */
    TermUniverseCollectionReport report = {0};
    if (out)
        *out = report;
    uint32_t expected_inhibit = 0u;
    if (!universe || !__atomic_compare_exchange_n(&universe->collection_inhibit,
            &expected_inhibit, 1u, false, __ATOMIC_ACQUIRE, __ATOMIC_RELAXED)) {
        cetta_runtime_stats_inc(
            CETTA_RUNTIME_COUNTER_TERM_UNIVERSE_COLLECTION_INHIBITED);
        return false;
    }
    /* Finalizers can call back into evaluation while records are swept.
     * Retain this admission claim until the entire collection has returned. */
    __attribute__((cleanup(term_universe_collection_claim_leave)))
    TermUniverse *collection_claim = universe;
    /* A reclaiming universe counts nothing until its first collection is
     * due, so a run that never collects pays nothing for counts; that
     * collection counts every reference there is, then frees by the counts. */
    if (universe->collection_mode == TERM_UNIVERSE_COLLECTION_RECLAIM &&
        !universe->counting) {
        term_universe_counting_start(universe);
        if (!universe->counting)
            return false;
    }
    void (*collect_resources)(TermUniverse *) = atomic_load_explicit(
        &universe->resource_collector, memory_order_relaxed);
    if (universe->counting && collect_resources)
        collect_resources(universe);
    bool collected = universe->counting
        ? term_universe_collect_counted(universe, &report)
        : term_universe_collect_traced(universe, &report);
    if (!collected)
        return false;

    static _Thread_local int trace = -1;
    if (trace < 0) {
        const char *flag = getenv("CETTA_TERM_UNIVERSE_COLLECTION_TRACE");
        trace = flag && *flag && strcmp(flag, "0") != 0;
    }
    if (trace)
        fprintf(stderr,
                "term-universe collection %" PRIu64 "%s: entries %" PRIu64
                " roots %" PRIu64 " live %" PRIu64 " dead %" PRIu64
                " reclaimed %" PRIu64 " (%" PRIu64 " record bytes)"
                " records %zu loose %" PRIu64 "+%" PRIu64
                " persistent %zu supports retired %zu\n",
                universe->collection_epoch,
                universe->counting ? " counted" : "", report.entries,
                report.roots, report.live, report.dead, report.reclaimed,
                report.reclaimed_record_bytes, universe->blob_len,
                universe->record_free_bytes, universe->record_hole_bytes,
                arena_accounted_live_bytes(universe->persistent_arena),
                universe->retired_support_len);
    cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_TERM_UNIVERSE_COLLECTION);
    cetta_runtime_stats_add(CETTA_RUNTIME_COUNTER_TERM_UNIVERSE_COLLECTION_ROOT,
                            report.roots);
    cetta_runtime_stats_add(CETTA_RUNTIME_COUNTER_TERM_UNIVERSE_COLLECTION_LIVE,
                            report.live);
    cetta_runtime_stats_add(CETTA_RUNTIME_COUNTER_TERM_UNIVERSE_COLLECTION_DEAD,
                            report.dead);
    cetta_runtime_stats_add(
        CETTA_RUNTIME_COUNTER_TERM_UNIVERSE_COLLECTION_DEAD_BYTES,
        report.dead_record_bytes);
    cetta_runtime_stats_update_max(
        CETTA_RUNTIME_COUNTER_TERM_UNIVERSE_COLLECTION_DEAD_PEAK, report.dead);
    cetta_runtime_stats_add(
        CETTA_RUNTIME_COUNTER_TERM_UNIVERSE_COLLECTION_RECLAIMED,
        report.reclaimed);
    cetta_runtime_stats_add(
        CETTA_RUNTIME_COUNTER_TERM_UNIVERSE_COLLECTION_RECLAIMED_BYTES,
        report.reclaimed_record_bytes);
    if (out)
        *out = report;
    return true;
}

bool term_universe_clearing_due(const TermUniverse *universe) {
    TU_SECTION(universe);
    return universe->collection_eager || term_universe_collection_due(universe) ||
        term_universe_decode_outgrown(universe);
}

bool term_universe_collect_at_safe_point(TermUniverse *universe,
                                         TermUniverseCollectionReport *out) {
    /* Collection runs where no other thread reads this universe: outside
     * a concurrent scope, or on a branch's private universe. */
    if (out)
        *out = (TermUniverseCollectionReport){0};
    if (!universe)
        return false;
    for (size_t i = 0u; i < universe->retired_len; i++)
        free(universe->retired[i]);
    universe->retired_len = 0u;
    if (term_universe_decode_outgrown(universe))
        term_universe_decode_close(universe);
    if (universe->collection_mode == TERM_UNIVERSE_COLLECTION_OFF)
        return false;
    /* An eager universe collects at every safe point a caller offers. */
    if (!universe->collection_eager && !term_universe_collection_due(universe))
        return false;
    return term_universe_collect(universe, out);
}

bool term_universe_clear(TermUniverse *universe) {
    (void)term_universe_collect_at_safe_point(universe, NULL);
    return !term_universe_collection_due(universe) &&
        !term_universe_decode_outgrown(universe);
}

#if CETTA_BUILD_WITH_TERM_UNIVERSE_COLLECTION_CHECKS
static void term_universe_collection_revive_child(void *context,
                                                  size_t parent,
                                                  AtomId child) {
    (void)parent;
    TermUniverseCollectionMark *revive = context;
    size_t index = 0u;
    if (!term_universe_atom_id_to_physical_index_held(revive->universe, child,
                                                 &index) ||
        !term_universe_collection_dead_at(revive->universe, index))
        return;
    revive->universe->collection_dead[index >> 6] &=
        ~((uint64_t)1u << (index & 63u));
    if (revive->pending_len == revive->pending_cap) {
        size_t cap = revive->pending_cap ? revive->pending_cap * 2u : 64u;
        size_t *next = realloc(revive->pending, cap * sizeof(*next));
        if (!next) {
            fputs("CeTTa: could not revive a term found again\n", stderr);
            abort();
        }
        revive->pending = next;
        revive->pending_cap = cap;
    }
    revive->pending[revive->pending_len++] = index;
}

/* A lookup found ID again: the entry is held from now on, and so is
 * everything it reaches, as a collection that had freed them would have
 * interned them anew. */
static void term_universe_collection_revive(const TermUniverse *universe,
                                            AtomId id) {
    if (!universe || !universe->collection_dead || id == CETTA_ATOM_ID_NONE)
        return;
    TermUniverseCollectionMark revive = {.universe = universe};
    TU_COLLECTION_PROBE_ENTER();
    term_universe_collection_revive_child(&revive, 0u, id);
    while (revive.pending_len != 0u)
        term_universe_record_children(
            universe, revive.pending[--revive.pending_len],
            term_universe_collection_revive_child, &revive);
    TU_COLLECTION_PROBE_LEAVE();
    free(revive.pending);
}
#endif


uint64_t term_universe_decode_clock(void) {
    return atomic_load_explicit(&g_decode_clock, memory_order_acquire);
}

bool term_universe_atom_in_decode_epoch(const Atom *atom) {
    return atom && term_universe_identity_is_decoded(atom->arena_id);
}
