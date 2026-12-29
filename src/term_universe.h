#ifndef CETTA_TERM_UNIVERSE_H
#define CETTA_TERM_UNIVERSE_H

#include "atom.h"
#include "shared_transition.h"
#include <stddef.h>
#include <stdatomic.h>
#include <stdint.h>
#include <string.h>

#ifndef CETTA_BUILD_WITH_TERM_UNIVERSE_DIAGNOSTICS
#define CETTA_BUILD_WITH_TERM_UNIVERSE_DIAGNOSTICS 0
#endif

/* A build with collection checks traps every read of an entry the last
 * collection found unreachable, unless a lookup has found it again since. */
#ifndef CETTA_BUILD_WITH_TERM_UNIVERSE_COLLECTION_CHECKS
#define CETTA_BUILD_WITH_TERM_UNIVERSE_COLLECTION_CHECKS 0
#endif

/*
 * TermUniverse isolates persistent term ownership from evaluator-local
 * scratch allocation.
 *
 * Positive example:
 *   - `bind!`, `add-atom`, and persistent space cloning all store atoms
 *     through one policy seam.
 *
 * Negative example:
 *   - Open-coding `persistent ? persistent : a` and copy policy at every
 *     storage boundary in eval.c and backend code.
 */

typedef struct {
    uint64_t direct_constructor_leaf_hits;
    uint64_t direct_constructor_expr_hits;
    uint64_t legacy_top_down_stable_admissions;
    uint64_t direct_lookup_hits;
    uint64_t direct_lookup_misses;
    uint64_t direct_lookup_probes;
    uint64_t direct_lookup_max_probe;
    uint64_t lazy_decode_count;
    uint64_t legacy_hash_recompute_count;
    uint64_t store_format_migrations;
} CettaTermUniverseDiagnostics;

typedef enum {
    TERM_UNIVERSE_ERROR_NONE = 0,
    TERM_UNIVERSE_ERROR_ATOM_ID_EXHAUSTED = 1,
    TERM_UNIVERSE_ERROR_STORAGE_TOO_LARGE = 2,
    TERM_UNIVERSE_ERROR_ALLOCATION_FAILED = 3,
    TERM_UNIVERSE_ERROR_UNSUPPORTED_STORE_FORMAT = 4,
    TERM_UNIVERSE_ERROR_STORE_FORMAT_MIGRATION_FAILED = 5,
} TermUniverseError;

typedef enum {
    TERM_UNIVERSE_STORE_FORMAT_COMPACT32_V1 = 1,
    TERM_UNIVERSE_STORE_FORMAT_WIDE64_V1 = 2,
} TermUniverseStoreFormat;

typedef struct TermUniverse TermUniverse;

typedef uint64_t CettaAtomId;
typedef CettaAtomId AtomId;
typedef uint64_t CettaCount;
typedef uint64_t CettaIndex;

typedef enum {
    CETTA_TERM_VARIABLE_SUPPORT_DENSE64 = 1,
    CETTA_TERM_VARIABLE_SUPPORT_SPARSE64 = 2,
} CettaTermVariableSupportRepresentation;

/* Immutable variable support derived only from an interned term's syntax.
 * Dense terms use a base-relative bitmap; unusually wide supports use the
 * sorted flexible array.  The object is owned by its TermUniverse and remains
 * valid until that universe's storage is reset or freed. */
typedef struct CettaTermVariableSupport {
    uint32_t count;
    uint8_t representation; /* CettaTermVariableSupportRepresentation */
    bool shared_base;       /* distinct variable records use the same source slot */
    uint64_t first_base_id;
    uint64_t dense_mask;
    uint64_t sparse_base_ids[];
} CettaTermVariableSupport;

struct CettaTermVariableSupportBlock;

typedef struct {
    const CettaTermVariableSupport *support;
    uint64_t dense_remaining;
    uint32_t sparse_index;
} CettaTermVariableSupportIterator;

static inline void cetta_term_variable_support_iterator_init(
    CettaTermVariableSupportIterator *iterator,
    const CettaTermVariableSupport *support) {
    if (!iterator)
        return;
    iterator->support = support;
    iterator->dense_remaining =
        support && support->representation ==
                       CETTA_TERM_VARIABLE_SUPPORT_DENSE64
            ? support->dense_mask
            : 0u;
    iterator->sparse_index = 0u;
}

static inline bool cetta_term_variable_support_iterator_next(
    CettaTermVariableSupportIterator *iterator,
    uint64_t *base_id) {
    if (!iterator || !base_id || !iterator->support)
        return false;
    if (iterator->support->representation ==
        CETTA_TERM_VARIABLE_SUPPORT_DENSE64) {
        if (iterator->dense_remaining == 0u)
            return false;
        uint32_t offset =
            (uint32_t)__builtin_ctzll(iterator->dense_remaining);
        iterator->dense_remaining &= iterator->dense_remaining - 1u;
        *base_id = iterator->support->first_base_id + offset;
        return true;
    }
    if (iterator->sparse_index >= iterator->support->count)
        return false;
    *base_id = iterator->support
                   ->sparse_base_ids[iterator->sparse_index++];
    return true;
}

typedef enum {
    CETTA_VAR_SPELLING_SYMBOL = 0,
    CETTA_VAR_SPELLING_NAME_KEY = 1,
} CettaVarSpellingKind;

typedef bool (*TermUniverseStoreFormatObserver)(
    TermUniverse *universe,
    TermUniverseStoreFormat old_format,
    TermUniverseStoreFormat new_format,
    void *ctx);

typedef struct {
    TermUniverseStoreFormatObserver fn;
    void *ctx;
} TermUniverseStoreFormatObserverEntry;

/* Reclamation.  An entry is reachable when a root holds it or a reachable
 * record has it as a child.  Roots are the ids a registered provider lists
 * at a safe point: a space lists its occurrences, and every other structure that
 * keeps ids beyond one call lists its own.
 *
 * Positive example:
 *   - A space registers itself when it attaches to the universe and lists
 *     its occurrences; an atom no occurrence and no other provider reaches is unreachable.
 *
 * Negative example:
 *   - A cache that keeps ids between calls without listing them, or without
 *     keying on collection_epoch, reads entries a collection may reclaim. */
typedef void (*TermUniverseRootVisit)(void *visit_context, AtomId id);
typedef void (*TermUniverseRootProvider)(const TermUniverse *universe,
                                         TermUniverseRootVisit visit,
                                         void *visit_context,
                                         void *provider_context);

typedef struct {
    TermUniverseRootProvider fn;
    void *ctx;
    /* A counted holder keeps a count on each id it holds (as a space does
     * for its occurrences), so a counting collection need not list it; only the
     * tracing check does. */
    bool counted;
    /* Weak owner of the provider's ids. NULL denotes an external root. */
    void *resource_owner;
} TermUniverseRootProviderEntry;

typedef struct TermUniverseResourceOwner TermUniverseResourceOwner;
/* Sparse ownership of opaque stored values. Stable records contain no
 * retained resource owners and take no entries in this ledger. These calls
 * supplement, rather than replace, the universe's ordinary id counts. */
void term_universe_resource_hold(TermUniverse *, AtomId,
                                  TermUniverseResourceOwner **, void *owner);
void term_universe_resource_release(TermUniverse *, AtomId,
                                     TermUniverseResourceOwner *);
void term_universe_resource_owner_move(TermUniverseResourceOwner *, void *);
void term_universe_resource_owner_free(TermUniverseResourceOwner *);
typedef void (*TermUniverseResourceImageVisit)(
    void *context, AtomId id, void *image, const Arena *syntax,
    uint64_t clients, uint64_t owned_references, uint16_t id_references);
typedef void (*TermUniverseResourceOwnerVisit)(void *context, void *owner);
void term_universe_visit_resource_images(const TermUniverse *,
    TermUniverseResourceImageVisit, void *context);
void term_universe_visit_resource_image_owners(void *image,
    TermUniverseResourceOwnerVisit, void *context);
/* The owner callback certifies this image type before its pointer is read.
 * The view is borrowed through the caller's live Arena lease. References
 * include any universe record and all Arena leases; bytes exclude weights
 * of outgoing native-resource edges. */
typedef struct {
    void *image;
    const Arena *syntax;
    uint64_t references;
    size_t bytes;
} TermUniverseResourceImageView;
bool term_universe_resource_image_owner_view(void *owner,
    void (*release)(void *), TermUniverseResourceImageView *out);

/* A registry's index, kept once a registry holds many holders: open
 * addressing from a holder's (function, context) to its slot.  An empty
 * cell has fn 0. */
typedef struct {
    uintptr_t fn;
    void *ctx;
    size_t slot;
} TermUniverseRegistryCell;

typedef struct {
    TermUniverseRegistryCell *cells;
    size_t mask;
} TermUniverseRegistryIndex;

typedef enum {
    TERM_UNIVERSE_COLLECTION_OFF = 0,
    /* Find and report what a collection would reclaim; free nothing. */
    TERM_UNIVERSE_COLLECTION_SHADOW = 1,
    /* Free what it finds dead.  A freed entry stays as a tombstone: no id is
     * named twice, and an id held past the collection names nothing. */
    TERM_UNIVERSE_COLLECTION_RECLAIM = 2,
} TermUniverseCollectionMode;

/* What one collection found.  Entry counts include entries without a
 * record; byte counts are record bytes in the blob pool. */
typedef struct {
    uint64_t entries;
    uint64_t records;
    uint64_t record_bytes;
    uint64_t decoded;
    uint64_t roots;
    /* Listed ids naming no entry of this universe. */
    uint64_t invalid_roots;
    uint64_t live;
    uint64_t live_record_bytes;
    uint64_t dead;
    uint64_t dead_record_bytes;
    /* Entries this collection freed, and their record bytes. */
    uint64_t reclaimed;
    uint64_t reclaimed_record_bytes;
} TermUniverseCollectionReport;

/* Size classes of freed records: eight bytes a class, up to 256 bytes. */
#define TERM_UNIVERSE_RECORD_CLASSES 33u

struct TermUniverse {
    CettaFrameIdentityScope frame_identities;
    /* Process-local identity plus a storage generation make derived pointer
       accelerators unable to revive AtomIds after object reuse or reset. */
    uint64_t instance_id;
    uint64_t storage_epoch;
    Arena *persistent_arena;
    /* Physical lifetime domain of this universe's owned opaque images.
     * Independent universes use NULL; this classification holds no lease. */
    void *resource_scope;
    uint8_t *blob_pool;
    size_t blob_len, blob_cap;
    struct TermEntry *entries;
    size_t len, cap;
    /* A held snapshot may contain equal values with distinct pointer IDs.
     * Structural membership must not use canonical-ID equality in this mode. */
    bool snapshot_entries;
    /* The atom each entry decodes to, in pages made when an entry in them
     * first decodes, so an entry never read as an atom costs nothing here.
     * An entry without a record keeps its atom here alone. */
    Atom ***decoded_pages;
    size_t decoded_page_cap;
    /* Lazily allocated ownership slots for entries without a record. A
     * scoped reader can keep an image after its entry is reclaimed. */
    struct TermUniverseFallbackSlots *fallbacks;
    uint64_t fallback_bytes;
    /* The rules that are ready in the program whose atoms these are
     * (waiting_rules.h); NULL until one waits. */
    _Atomic(struct WaitingLine *) waiting;
    /* Called only at an exclusive universe collection boundary; every space
     * that joins the universe names the same one. */
    _Atomic(void (*)(TermUniverse *)) resource_collector;
    _Atomic(struct CettaTermVariableSupportBlock *)
        *variable_support_blocks;
    size_t variable_support_block_cap;
    uint8_t *intern_slots;
    size_t intern_mask;
    size_t intern_used;
    /* Mixed into every record's home, so crafted terms cannot share one
       (term_universe_intern_index). */
    uint64_t intern_key;
    /* Integer pages retain exact coordinates and physical record positions.
       Positions remain valid when the AtomId storage format changes. */
    struct CettaIntegerInternSlot *integer_slots;
    size_t integer_mask;
    size_t integer_used;
    /* Mixed into every page's home, so crafted integers cannot share one
       (term_universe_integer_home). */
    uint64_t integer_key;
    uint8_t *ptr_slots;
    size_t ptr_mask;
    size_t ptr_used;
    TermUniverseStoreFormatObserverEntry *observers;
    size_t observer_len;
    size_t observer_cap;
    TermUniverseRegistryIndex observer_index;
    TermUniverseRootProviderEntry *root_providers;
    size_t root_provider_len;
    size_t root_provider_cap;
    TermUniverseRegistryIndex root_provider_index;
    TermUniverseCollectionMode collection_mode;
    /* Collect at every safe point offered, and often inside statements: the
     * policy of a build with collection checks, and of tests. */
    bool collection_eager;
    /* Candidates born inside a counted sweep must join its current queue. */
    bool counted_sweep_active;
    /* A qualified variable has been interned since the last reset. This
     * includes scoped terms whose original activation has already ended. */
    bool has_frame_variables;
    /* Open regions of C code holding ids no provider lists.  A safe point
     * collects only when there are none. */
    uint32_t collection_inhibit;
    /* Advanced by every collection.  A structure keeping ids between calls
     * either lists them as roots or keys on this and drops them. */
    uint64_t collection_epoch;
    /* Entries after the last collection, and the live ones among them: the
     * trigger collects once the entries made since reach the live count. */
    uint64_t collection_len_after;
    uint64_t collection_live_after;
    /* Occurrences released since the last collection (spaces report them): an
     * estimate of the garbage made since. */
    _Atomic uint64_t collection_released;
    /* A collection is due once the entries made since the last reach
     * collection_due, the occurrences released reach collection_due_released, or
     * the record bytes held exceed those held after the last by
     * collection_due_bytes. */
    uint64_t collection_due;
    uint64_t collection_due_released;
    uint64_t collection_bytes_after;
    uint64_t collection_due_bytes;
    /* Counting: the least wait for the next collection after one that found
     * little garbage among its candidates, doubled each time; 0 otherwise. */
    uint64_t collection_backoff;
    /* With collection checks: the entries the last collection found dead,
     * one bit each. */
    uint64_t *collection_dead;
    size_t collection_dead_words;
#if CETTA_BUILD_WITH_TERM_UNIVERSE_COLLECTION_CHECKS
    /* With collection checks: the candidates counting collections examined
     * since the last that was checked in full (a recount and a trace). */
    uint64_t collection_unchecked;
#endif
    /* Variable supports of reclaimed terms.  A holder of a decoded atom may
     * keep its support, and the atom outlives its entry, so the support is
     * kept until the storage is reset. */
    CettaTermVariableSupport **retired_supports;
    size_t retired_support_len, retired_support_cap;
    /* Reference counts, while reclamation counts: one per entry, held by
     * each record that has the entry as a child and by counted holders (a
     * space's occurrences).  UINT16_MAX saturates, and such an entry is kept. */
    bool counting;
    uint16_t *counts;
    size_t counts_cap;
    /* Entries whose count has saturated. */
    uint64_t saturated;
    /* The entries whose count fell to zero, each once (its bit set): with
     * the entries made since the last collection, the only candidates a
     * counting collection examines. */
    size_t *zero;
    size_t zero_len, zero_cap;
    uint64_t *zero_bits;
    /* The entries an uncounted holder lists, while a collection runs. */
    uint64_t *root_bits;
    /* Entries holding a term: made and not reclaimed. */
    uint64_t live_entries;
    /* Freed entry slots, which later entries take before the entries grow.
     * A build with collection checks holds a freed slot back for two
     * counting collections first (quarantine, with the collection it was
     * freed at), so a stale read in between still traps, and counts each
     * slot's reuses (generations). */
    size_t *free_slots;
    size_t free_slot_len, free_slot_cap;
    size_t *quarantine;
    uint64_t *quarantine_at;
    size_t quarantine_len, quarantine_cap;
    uint32_t *generations;
    uint64_t counting_collections;
    /* Ids the last counting collection listed from uncounted holders. */
    uint64_t collection_roots_after;
    /* Freed record bytes by size class, eight bytes a class up to 256: each
     * list runs through the freed bytes, as offset + 1.  Larger freed
     * records are holes until the records are compacted. */
    uint64_t record_free[TERM_UNIVERSE_RECORD_CLASSES];
    uint64_t record_free_bytes;
    uint64_t record_hole_bytes;
    TermUniverseError last_error;
    TermUniverseStoreFormat store_format;
#if CETTA_BUILD_WITH_TERM_UNIVERSE_DIAGNOSTICS
    CettaTermUniverseDiagnostics diagnostics;
    uint64_t diag_atom_id_capacity_override;
    uint64_t diag_logical_atom_id_base_override;
#endif
    /* Concurrent use (shared_transition.h).  Interning is monotone: inside a
     * concurrent scope an operation that adds to the universe, decodes into
     * it or searches its tables holds this leaf lock, and the readers of
     * stored terms (record headers, scalar fields, decoded atoms) take no
     * lock.  Those readers reach the entries, the record pool and the
     * decoded pages through pointers published after their contents; an
     * array grown while any thread is in a concurrent scope is replaced and
     * its old copy kept in `retired` until no thread is in one, so a reader
     * holding the old copy reads what it held. */
    CettaLeafRwLock concurrent;
    void **retired;
    size_t retired_len, retired_cap;
    /* Where the decoded copies of record-backed entries live when the
     * universe keeps them in epochs (term_universe_enable_decode_epochs);
     * NULL keeps them in the persistent arena for the universe's life. */
    struct TermUniverseDecodeEpochs *decode_epochs;
    /* The current epoch's storage identity, or 0 without epochs. */
    uint32_t decode_identity;
};

/* A process-local capability for one stored root in one TermUniverse
 * generation.  It does not extend the lifetime of the TermUniverse object;
 * callers validate it against an independently live universe before use.
 * Space revisions may change while this token remains valid.  A collection
 * that frees entries ends it: the root may be gone and its slot reused. */
typedef struct {
    const TermUniverse *universe;
    uint64_t instance_id;
    uint64_t storage_epoch;
    uint64_t collection_epoch;
    AtomId root_id;
} TermUniverseRootToken;

#define CETTA_ATOM_ID_NONE UINT64_MAX
#define CETTA_ATOM_ID_MAX ((AtomId)(UINT64_MAX - 1u))
#define CETTA_TERM_ENTRY_BLOB_NONE UINT32_MAX
/* Records lie in the pool at this alignment, and an entry names its
 * record's place in these units. */
#define CETTA_TERM_ENTRY_ALIGN 8u

static inline size_t cetta_atom_id_storage_width_bytes_from_bits(
    uint32_t bits) {
    switch (bits) {
    case 32u:
        return sizeof(uint32_t);
    case 64u:
        return sizeof(uint64_t);
    }
    return 0;
}

static inline bool cetta_atom_id_fits_width_bits(uint32_t bits, AtomId id) {
    switch (bits) {
    case 32u:
        return id <= (AtomId)UINT32_MAX - 1u;
    case 64u:
        return id != CETTA_ATOM_ID_NONE;
    }
    return false;
}

static inline AtomId cetta_atom_id_storage_load_bits(const uint8_t *src,
                                                     uint32_t bits) {
    if (!src)
        return CETTA_ATOM_ID_NONE;
    switch (bits) {
    case 32u: {
        uint32_t value = UINT32_MAX;
        memcpy(&value, src, sizeof(value));
        return (AtomId)value;
    }
    case 64u: {
        uint64_t value = CETTA_ATOM_ID_NONE;
        memcpy(&value, src, sizeof(value));
        return (AtomId)value;
    }
    }
    return CETTA_ATOM_ID_NONE;
}

static inline bool cetta_atom_id_storage_store_bits(uint8_t *dst,
                                                    uint32_t bits,
                                                    AtomId value) {
    if (!dst || !cetta_atom_id_fits_width_bits(bits, value))
        return false;
    switch (bits) {
    case 32u: {
        uint32_t narrowed = (uint32_t)value;
        memcpy(dst, &narrowed, sizeof(narrowed));
        return true;
    }
    case 64u:
        memcpy(dst, &value, sizeof(value));
        return true;
    }
    return false;
}

typedef struct {
    uint8_t tag;
    uint8_t subtag;
    uint16_t arity_or_len;
    uint32_t sym_or_head;
    uint32_t aux32;
    uint32_t hash32;
} CettaTermHdr;

typedef struct TermEntry {
    /* Where the record lies in the record pool, in units of
     * CETTA_TERM_ENTRY_ALIGN bytes; NONE for an entry without a record.
     * Its length is its header's (term_universe_record_bytes). */
    uint32_t record;
    /* The record's coordinate in the intern table; without a record, the
     * index plus one of its owned fallback image (zero for a tombstone). */
    uint32_t coordinate;
} TermEntry;

/* The byte offset of an entry's record in the record pool. */
static inline size_t term_universe_entry_offset(const TermEntry *entry) {
    return (size_t)entry->record * CETTA_TERM_ENTRY_ALIGN;
}

static inline const TermEntry *tu_entry_at(const TermUniverse *universe,
                                           size_t idx) {
    return &universe->entries[idx];
}

static inline TermEntry *tu_entry_mut(TermUniverse *universe, size_t idx) {
    return &universe->entries[idx];
}

static inline const uint8_t *tu_record_ptr(const TermUniverse *universe,
                                           uint32_t record) {
    return universe->blob_pool + ((size_t)record * CETTA_TERM_ENTRY_ALIGN);
}

static inline uint8_t *tu_record_ptr_mut(TermUniverse *universe,
                                         uint32_t record) {
    return universe->blob_pool + ((size_t)record * CETTA_TERM_ENTRY_ALIGN);
}

static inline bool tu_entry_has_blob_at(const TermUniverse *universe,
                                        AtomId id) {
    if (!universe || id >= __atomic_load_n(&universe->len, __ATOMIC_ACQUIRE))
        return false;
    return __atomic_load_n(&universe->entries, __ATOMIC_ACQUIRE)[id].record !=
           CETTA_TERM_ENTRY_BLOB_NONE;
}

/* Whether any entry has an image instead of a record.  Another thread may
 * be making the first one; who has the id of an image sees it. */
static inline bool tu_has_images(const TermUniverse *universe) {
    return universe && __atomic_load_n(&universe->fallbacks, __ATOMIC_ACQUIRE);
}

_Static_assert(sizeof(AtomId) == 8, "AtomId must remain 64-bit");
_Static_assert(sizeof(TermEntry) == 8, "a term entry is eight bytes");
_Static_assert(CETTA_ATOM_ID_NONE == UINT64_MAX, "AtomId sentinel must stay all-ones");
_Static_assert(sizeof(VarId) == 16, "VarId is two words: base and epoch");
_Static_assert(sizeof(CettaTermHdr) == 16, "CettaTermHdr ABI drifted");
_Static_assert(offsetof(CettaTermHdr, tag) == 0, "CettaTermHdr.tag offset drifted");
_Static_assert(offsetof(CettaTermHdr, subtag) == 1, "CettaTermHdr.subtag offset drifted");
_Static_assert(offsetof(CettaTermHdr, arity_or_len) == 2,
               "CettaTermHdr.arity_or_len offset drifted");
_Static_assert(offsetof(CettaTermHdr, sym_or_head) == 4,
               "CettaTermHdr.sym_or_head offset drifted");
_Static_assert(offsetof(CettaTermHdr, aux32) == 8, "CettaTermHdr.aux32 offset drifted");
_Static_assert(offsetof(CettaTermHdr, hash32) == 12, "CettaTermHdr.hash32 offset drifted");

void term_universe_init(TermUniverse *universe);
bool term_universe_init_with_store_format(TermUniverse *universe,
                                          TermUniverseStoreFormat format);
void term_universe_free(TermUniverse *universe);
void term_universe_storage_census(const TermUniverse *universe, CettaStorageCensus *census);
void term_universe_set_persistent_arena(TermUniverse *universe,
                                        Arena *persistent_arena);
void term_universe_diag_reset(TermUniverse *universe);
void term_universe_diag_snapshot(const TermUniverse *universe,
                                 CettaTermUniverseDiagnostics *out);
#if CETTA_BUILD_WITH_TERM_UNIVERSE_DIAGNOSTICS
void term_universe_diag_set_atom_id_capacity_override(TermUniverse *universe,
                                                      uint64_t capacity);
void term_universe_diag_set_logical_atom_id_base_override(
    TermUniverse *universe, uint64_t base);
#endif
void term_universe_clear_error(TermUniverse *universe);
TermUniverseError term_universe_last_error_code(const TermUniverse *universe);
const char *term_universe_error_name(TermUniverseError error);
TermUniverseStoreFormat term_universe_store_format(const TermUniverse *universe);
const char *term_universe_store_format_name(TermUniverseStoreFormat format);
uint32_t term_universe_store_format_version(TermUniverseStoreFormat format);
uint32_t term_universe_store_format_atom_id_width_bits(TermUniverseStoreFormat format);
bool term_universe_add_store_format_observer(
    TermUniverse *universe,
    TermUniverseStoreFormatObserver fn,
    void *ctx);
void term_universe_remove_store_format_observer(
    TermUniverse *universe,
    TermUniverseStoreFormatObserver fn,
    void *ctx);
bool term_universe_add_root_provider(TermUniverse *universe,
                                     TermUniverseRootProvider fn, void *ctx);
/* Register a weak resource owner for a provider that belongs to a container. */
bool term_universe_add_owned_root_provider(TermUniverse *,
    TermUniverseRootProvider, void *ctx, bool counted, void *resource_owner);
/* Register a holder that counts what it holds through term_universe_hold
 * and term_universe_release; its listing serves the tracing check. */
bool term_universe_add_counted_root_provider(TermUniverse *universe,
                                             TermUniverseRootProvider fn,
                                             void *ctx);
void term_universe_remove_root_provider(TermUniverse *universe,
                                        TermUniverseRootProvider fn,
                                        void *ctx);
void term_universe_set_collection_mode(TermUniverse *universe,
                                       TermUniverseCollectionMode mode);
/* Bracket a region of C code that holds ids no provider lists. */
void term_universe_collection_inhibit_enter(TermUniverse *universe);
void term_universe_collection_inhibit_leave(TermUniverse *universe);
/* Collect now, unless a region inhibits it.  True when a collection ran;
 * `out` (optional) receives what it found.  The caller is the only thread
 * using the universe: a safe point lies outside concurrent evaluation. */
bool term_universe_collect(TermUniverse *universe,
                           TermUniverseCollectionReport *out);
/* Current clock and ownership of an epoch-backed decoded value. */
uint64_t term_universe_decode_clock(void);
bool term_universe_atom_in_decode_epoch(const Atom *atom);

/* A safe point: collect when the trigger asks for it.  The trigger keeps a
 * collection's work proportional to the entries made since the last one.  What was
 * kept for threads that might still read it goes in any case, and an epoch that has
 * outgrown its budget closes: inside a concurrent scope neither can. */
bool term_universe_collect_at_safe_point(TermUniverse *universe,
                                         TermUniverseCollectionReport *out);
/* The same; false where something still waits for such a moment. */
bool term_universe_clear(TermUniverse *universe);

/* ── Decoded-copy epochs ────────────────────────────────────────────────
 *
 * A record's decoded atom is a cache: the record can be decoded again.  The
 * runtime's universe allocates the decoded copies of record-backed entries
 * in its current epoch's own storage instead of the persistent arena, so the
 * copies of collected entries can be freed although a reader may still hold
 * one.
 *
 * - An epoch closes once its storage reaches its budget: at least 1 MB, or a
 *   quarter of the closed epochs still unfreed when that is more.  A close
 *   clears the slots that epoch filled, so later reads decode afresh into the
 *   next epoch, and an epoch's atoms point only into the same epoch or into
 *   the persistent arena.  No close happens inside a decode or while a
 *   thread is in a concurrent scope.
 * - Epochs are the machines' reads.  A holder of decoded copies (a search
 *   machine's run, an open-equation cursor, or the thread itself, below
 *   them) records the epochs whose atoms it may keep, as one bit per epoch:
 *   at most 64 epochs are unfreed at a time.  A read inside a machine adds
 *   the current epoch to the running holder; a reader outside every machine
 *   gets the entry's persistent copy, pinned in its slot, since code outside
 *   the machines keeps what it reads.
 * - A closed epoch is freed once no thread's holders keep it.
 * - Storage that outlives an epoch never shares one of its atoms: stable
 *   and persistent storage copies a decoded child instead.
 *
 * CETTA_DECODE_EPOCHS=0 keeps every decoded copy in the persistent arena.
 * For tests, CETTA_DECODE_EPOCH_KB sets the least budget in KB and
 * CETTA_DECODE_EPOCH_POISON=1 overwrites an epoch's storage when it is
 * freed. */
bool term_universe_enable_decode_epochs(TermUniverse *universe);
/* Whether IDENTITY names an unfreed epoch's storage; without a lock. */
bool term_universe_identity_is_decoded(uint32_t identity);
/* For an unfreed epoch's storage named IDENTITY: its reset epoch, which with
 * the identity names that storage for its life (an epoch's storage is never
 * reset, and a later arena of the same identity has a higher one). */
bool term_universe_decode_arena_epoch(uint32_t identity, uint64_t *reset_epoch);
/* The entry's atom for a holder that keeps it for the entry's life (a rule,
 * a program's definition): a persistent copy, pinned in the entry's slot,
 * never an epoch's. */
Atom *term_universe_get_pinned_atom(const TermUniverse *universe, AtomId id);
/* Free every closed epoch that no thread's holders keep. */
void term_universe_decode_epochs_release(void);

/* A holder of decoded copies: the epochs whose atoms it may keep, epoch e
 * being bit (e mod 64) of its set. */
typedef struct TermUniverseDecodeHolder {
    uint64_t held;
    /* Names the holder's current run among every holder's (its thread's
     * number and the push's), for marks (term_universe_decode_mark_now). */
    uint64_t thread_number, push_number;
    struct TermUniverseDecodeHolder *below;
    /* While it is suspended (it left and lives on): the thread record that
     * counts its set.  Any thread may resume or forget it. */
    void *suspended_on;
    /* A search machine's run: its storage is its machines', whose reclaims
     * may restore its set to a mark (term_universe_decode_mark_now). */
    bool run;
} TermUniverseDecodeHolder;
#define TERM_UNIVERSE_DECODE_HOLDER_INIT { 0u, 0u, 0u, NULL, NULL, false }
/* The calling thread's innermost holder (its own, the thread's base, is the
 * one with nothing below), or NULL before the thread has holders: changed
 * only by the operations below, read by the inline ones. */
extern __attribute__((visibility("hidden"))) _Thread_local
    TermUniverseDecodeHolder *term_universe_decode_innermost;
/* The calling thread's pushes so far: each push's number, for marks. */
extern __attribute__((visibility("hidden"))) _Thread_local uint64_t
    term_universe_decode_pushes;
void term_universe_decode_holder_push_slow(TermUniverseDecodeHolder *holder);
/* HOLDER runs innermost on this thread: reads add to its set.  A holder that
 * keeps nothing yet, on a thread that has holders, changes no published
 * word. */
static inline void term_universe_decode_holder_push(
    TermUniverseDecodeHolder *holder) {
    TermUniverseDecodeHolder *below = term_universe_decode_innermost;
    if (holder && below && !holder->suspended_on && !holder->held) {
        holder->thread_number = below->thread_number;
        holder->push_number = ++term_universe_decode_pushes;
        holder->below = below;
        term_universe_decode_innermost = holder;
        return;
    }
    term_universe_decode_holder_push_slow(holder);
}
/* The holder ends and its results may carry what it read: the holder below
 * keeps its epochs too.  The stack's union, which the thread publishes, is
 * unchanged. */
static inline void term_universe_decode_holder_pop(
    TermUniverseDecodeHolder *holder) {
    if (!holder || term_universe_decode_innermost != holder || !holder->below)
        return;
    TermUniverseDecodeHolder *below = holder->below;
    term_universe_decode_innermost = below;
    holder->below = NULL;
    below->held |= holder->held;
    holder->held = 0u;
}
/* A run holder for the enclosing scope: pushed here, popped where the scope
 * ends. */
#define TERM_UNIVERSE_DECODE_RUN_SCOPE(name)                                 \
    __attribute__((cleanup(term_universe_decode_holder_pop)))               \
    TermUniverseDecodeHolder name = {.run = true};                           \
    term_universe_decode_holder_push(&(name))
void term_universe_decode_holder_leave_slow(TermUniverseDecodeHolder *holder);
/* A holder that lives on (a cursor between steps) stops running.  What it
 * hands out may share its decoded copies, so the holder below keeps its
 * epochs too, until a reclaim restores that holder's set
 * (term_universe_decode_holder_receive); the left holder stays counted on
 * this thread while it is suspended.  One that keeps nothing lends nothing
 * and is counted nowhere until it keeps something. */
static inline void term_universe_decode_holder_leave(
    TermUniverseDecodeHolder *holder) {
    if (holder && !holder->held && term_universe_decode_innermost == holder &&
        holder->below) {
        term_universe_decode_innermost = holder->below;
        holder->below = NULL;
        return;
    }
    term_universe_decode_holder_leave_slow(holder);
}
void term_universe_decode_holder_forget_slow(TermUniverseDecodeHolder *holder);
/* A holder that left ends (a closed cursor): what it kept goes with it. */
static inline void term_universe_decode_holder_forget(
    TermUniverseDecodeHolder *holder) {
    if (holder && (holder->suspended_on || holder->held))
        term_universe_decode_holder_forget_slow(holder);
}
/* The running holder and its set now, when it is a run; otherwise a mark
 * that names no holder.  A host records the mark with a storage mark that a
 * later reclaim may return to. */
typedef struct TermUniverseDecodeMark {
    uint64_t thread_number, push_number, held;
} TermUniverseDecodeMark;
static inline TermUniverseDecodeMark term_universe_decode_mark_now(void) {
    const TermUniverseDecodeHolder *running = term_universe_decode_innermost;
    /* Only a run's storage is its machines' heaps, which a reclaim resets. */
    if (!running || !running->run)
        return (TermUniverseDecodeMark){0u, 0u, UINT64_MAX};
    return (TermUniverseDecodeMark){running->thread_number,
                                    running->push_number, running->held};
}
/* The running holder hands HOLDER (one that left it) values that may share
 * its decoded copies: HOLDER keeps its epochs too.  RECLAIMED: the giver has
 * since returned its storage to the storage mark MARK was taken with,
 * releasing everything it made after it, so, when MARK names it, it keeps
 * only what it kept then. */
void term_universe_decode_holder_receive_slow(TermUniverseDecodeHolder *holder,
                                              bool reclaimed,
                                              TermUniverseDecodeMark mark);
static inline void term_universe_decode_holder_receive(
    TermUniverseDecodeHolder *holder, bool reclaimed,
    TermUniverseDecodeMark mark) {
    /* A giver that keeps nothing gives nothing and drops nothing. */
    const TermUniverseDecodeHolder *giver = term_universe_decode_innermost;
    if (giver && giver->held)
        term_universe_decode_holder_receive_slow(holder, reclaimed, mark);
}
/* The running holder returned its storage to the storage mark MARK was
 * taken with, releasing everything it made after it: when MARK names it, it
 * keeps only what it kept then. */
void term_universe_decode_restore(TermUniverseDecodeMark mark);
/* Whether a collection of HOLDER that copies out every decoded copy it
 * keeps (term_universe_decode_holder_emptied) is due: the closed epochs it
 * alone keeps, which that collection lets be freed, amount to the least
 * budget and to half of COLLECT_BYTES, the storage the collection reaches,
 * or the window of unfreed epochs is full.  Its cost is then repaid by the
 * decoding that filled those epochs. */
bool term_universe_decode_detach_due(const TermUniverseDecodeHolder *holder,
                                     size_t collect_bytes);
/* HOLDER copied out every decoded copy it kept, of every epoch. */
void term_universe_decode_holder_emptied(TermUniverseDecodeHolder *holder);
/* The thread's base forgets what it kept (term_universe_decode_top_level_begin). */
void term_universe_decode_base_clear(void);
/* A top-level form begins on this thread: its earlier results are dead.  If it
 * read UNIVERSE only inside concurrent scopes, the current epoch can have
 * outgrown its budget and closes now. */
void term_universe_decode_top_level_begin(TermUniverse *universe);
/* A parallel worker leaves: what it published has been copied out of the
 * epochs, so its thread keeps none of them. */
void term_universe_decode_worker_leave(void);
/* A holder released COUNT references to entries: occurrences a space removed. */
static inline void term_universe_collection_note_released(
    TermUniverse *universe, uint64_t count) {
    if (universe)
        atomic_fetch_add_explicit(&universe->collection_released, count,
                                  memory_order_relaxed);
}

/* A counted holder takes or drops one reference to ID. */
/* Reserve bookkeeping for at most COUNT reference releases before an
 * allocation-free mutation interval. The universe remains exclusively
 * accessed, with collection inhibited, until those releases finish. */
bool term_universe_prepare_releases(TermUniverse *universe, size_t count);
void term_universe_hold_counted(TermUniverse *universe, AtomId id);
void term_universe_release_counted(TermUniverse *universe, AtomId id);
#if CETTA_BUILD_WITH_TERM_UNIVERSE_COLLECTION_CHECKS || \
    CETTA_BUILD_WITH_TERM_UNIVERSE_DIAGNOSTICS
static inline void term_universe_hold(TermUniverse *universe, AtomId id) {
    if (universe && universe->counting)
        term_universe_hold_counted(universe, id);
}
static inline void term_universe_release(TermUniverse *universe, AtomId id) {
    if (universe && universe->counting)
        term_universe_release_counted(universe, id);
}
#else
/* An id is its entry's index here.  A count that saturates, a release
 * that reaches zero, or an active concurrent scope takes the general path. */
static inline void term_universe_hold(TermUniverse *universe, AtomId id) {
    if (!universe || !universe->counting || id == CETTA_ATOM_ID_NONE)
        return;
    if (CETTA_COORDINATION_ACTIVE()) {
        term_universe_hold_counted(universe, id);
        return;
    }
    if (id >= universe->len)
        return;
    uint16_t count = universe->counts[id];
    if (count >= UINT16_MAX - 1u) {
        term_universe_hold_counted(universe, id);
        return;
    }
    universe->counts[id] = (uint16_t)(count + 1u);
}
static inline void term_universe_release(TermUniverse *universe, AtomId id) {
    if (!universe || !universe->counting || id == CETTA_ATOM_ID_NONE)
        return;
    if (CETTA_COORDINATION_ACTIVE()) {
        term_universe_release_counted(universe, id);
        return;
    }
    if (id >= universe->len)
        return;
    uint16_t count = universe->counts[id];
    if (count <= 1u || count == UINT16_MAX) {
        term_universe_release_counted(universe, id);
        return;
    }
    universe->counts[id] = (uint16_t)(count - 1u);
}
#endif

/* Whether a safe point inside a statement should collect.  Counting, when
 * the candidates, the entries made since the last collection and those
 * whose count fell to zero, reach their due; tracing, when enough entries
 * were made, or enough occurrences released, since the last collection.  Cheap
 * enough to ask at every step. */
/* The record bytes a universe holds: its pool, less the freed records
 * kept for reuse and the holes left until compaction.  Only a collection
 * frees records, so between collections it only grows. */
static inline uint64_t term_universe_held_record_bytes(
    const TermUniverse *universe) {
    uint64_t loose = universe->record_free_bytes + universe->record_hole_bytes;
    return (uint64_t)universe->blob_len > loose
        ? (uint64_t)universe->blob_len - loose : 0u;
}

static inline bool term_universe_collection_due(const TermUniverse *universe) {
    if (universe->collection_mode == TERM_UNIVERSE_COLLECTION_OFF)
        return false;
    uint64_t held = term_universe_held_record_bytes(universe) +
                    universe->fallback_bytes;
    if (held >= universe->collection_bytes_after &&
        held - universe->collection_bytes_after >= universe->collection_due_bytes)
        return true;
    if (universe->counting)
        return (uint64_t)universe->len - universe->collection_len_after +
                   universe->zero_len >=
               universe->collection_due;
    return (uint64_t)universe->len - universe->collection_len_after >=
               universe->collection_due ||
           atomic_load_explicit(&universe->collection_released,
                                memory_order_relaxed) >=
               universe->collection_due_released;
}
/* Whether something waits for a moment in which one thread has the universe to itself:
 * a collection, or decoded copies that have outgrown their epoch.  Asked while other
 * threads may write into it. */
bool term_universe_clearing_due(const TermUniverse *universe);
uint64_t term_universe_atom_id_capacity(const TermUniverse *universe);
bool term_universe_migrate_store_format(TermUniverse *universe,
                                        TermUniverseStoreFormat format);
Atom *term_universe_canonicalize_atom(Arena *dst, Atom *src);
/* True exactly when structural identity is stable enough for find-or-intern
 * lookup. Mutable spaces/state, foreign values, captures, and Prime runtime
 * capabilities deliberately fall outside this fragment. */
bool term_universe_atom_is_stable(Atom *atom);
/* Whether the term is equal only to itself, as atom_equals_only_itself asks
 * of an atom.  False for a term deeper than LEVELS. */
bool term_universe_equals_only_itself(const TermUniverse *universe, AtomId id,
                                      uint32_t levels);
/* Key-only alpha canonicalization: every variable is renamed by
 * first-occurrence ordinal and its presentation is erased.  Unlike
 * term_universe_canonicalize_atom, this is not a presentation-preserving
 * epoch cleanup and must not be used to materialize user-visible terms. */
Atom *term_universe_alpha_canonicalize_atom(Arena *dst, Atom *src);
/* The alpha key of the stored term `id`, read from its record and stored:
 * its variables renamed by first occurrence, left to right, as
 * term_universe_alpha_canonicalize_atom renames an atom's, and each ground
 * part kept as it is.  Nothing is decoded.  CETTA_ATOM_ID_NONE when a part
 * holding a variable is no plain expression (tu_plain_expr), when
 * the term has more distinct variables or deeper nesting than a record walk
 * takes, or when the universe cannot store a part; the caller decodes. */
AtomId term_universe_alpha_key_id(TermUniverse *universe, AtomId id);
/* The alpha key of `atom` when the universe holds it, found by a walk that
 * renames its variables as term_universe_alpha_canonicalize_atom renames
 * them and looks each part up, making nothing and copying nothing.
 * CETTA_ATOM_ID_NONE when the universe does not hold it; then *declined
 * says whether the walk could not answer (a list, a value without a stable
 * record, more variables or deeper nesting than it renames), and the caller
 * copies instead. */
AtomId term_universe_alpha_key_lookup(const TermUniverse *universe,
                                      Atom *atom, bool *declined);
/* The alpha key of `atom`, stored: its variables renamed as
 * term_universe_alpha_key_lookup renames them, and every part made that the
 * universe does not hold.  CETTA_ATOM_ID_NONE when the walk cannot take the
 * atom apart (as the lookup declines) or the universe cannot store a part. */
AtomId term_universe_store_alpha_key(TermUniverse *universe, Atom *atom);
/* An alpha key made part by part: the variables numbered so far, by first
 * occurrence.  A fact cut into a skeleton's holes keeps one across its
 * holes, in preorder, so each hole holds the part the whole key would. */
enum { TERM_UNIVERSE_ALPHA_KEY_VARS = 64u };
typedef struct {
    VarId source[TERM_UNIVERSE_ALPHA_KEY_VARS];
    uint32_t len;
} TermUniverseAlphaParts;
/* The part ATOM of an alpha key under PARTS, stored; CETTA_ATOM_ID_NONE
 * where the key would not form. */
AtomId term_universe_store_alpha_key_part(TermUniverse *universe, Atom *atom,
                                          TermUniverseAlphaParts *parts);
/* As above, looked up only: CETTA_ATOM_ID_NONE when the universe holds no
 * such part, with *DECLINED where the key would not form. */
AtomId term_universe_alpha_key_lookup_part(const TermUniverse *universe,
                                           Atom *atom,
                                           TermUniverseAlphaParts *parts,
                                           bool *declined);
/* Whether term_universe_store_alpha_key forms `atom`'s key, short of the
 * universe's own failures; nothing is stored. */
bool term_universe_alpha_key_forms(Atom *atom);
AtomId term_universe_store_atom_id(TermUniverse *universe, Arena *fallback,
                                   Atom *src);
/* Store a source term owned by one resettable arena.  Reused expression
 * children may retain their AtomIds for the exact universe generation and
 * arena reset epoch; the structural store remains authoritative. */
AtomId term_universe_store_atom_id_from_source_arena(
    TermUniverse *universe, Arena *fallback, const Arena *source_arena,
    Atom *src);
/* Insert the exact already-forwarded Atom into the existing fallback
 * entry representation. The universe's persistent arena must be the actual
 * snapshot destination, held without reset until all universe users retire.
 * Distinct equal images keep distinct IDs; repeated pointers reuse one ID.
 * This admits no resource and does not acquire an arena lifetime. It is for
 * independently owned read-only snapshots, not ordinary canonical ingress.
 * Refusal may retain unpublished metadata but never a partial new entry. */
AtomId term_universe_store_snapshot_image(TermUniverse *universe,
    const AtomDeepCopySession *snapshot, const Atom *source);
/* Store a scoped value with its qualified VarIds intact. */
AtomId term_universe_store_scoped_atom_id(TermUniverse *universe,
    const Arena *source_arena, Atom *src);
AtomId term_universe_lookup_atom_id(const TermUniverse *universe, Atom *src);
/* The entry the view `atom` was read from (term_universe_view_atom), while
 * the universe's instance and epochs are those it was read under, else
 * CETTA_ATOM_ID_NONE. */
AtomId term_universe_view_origin(const TermUniverse *universe,
                                 const Atom *atom);
/* Non-inserting lookup of an expression presented as borrowed child
 * coordinates.  This is structurally identical to lookup of an expression
 * Atom with those children, but it never manufactures that wrapper. */
AtomId term_universe_lookup_expression_coordinates(
    const TermUniverse *universe, Atom *const *coordinates,
    CettaExprLen coordinate_count);
/* Non-inserting lookup of `(head argument...)` without constructing an Atom
 * wrapper for either the symbol head or the application. */
AtomId term_universe_lookup_symbol_application(
    const TermUniverse *universe, SymbolId head,
    Atom *const *arguments, CettaExprLen argument_count);
bool term_universe_root_token_capture(
    const TermUniverse *universe, AtomId root_id,
    TermUniverseRootToken *out);
bool term_universe_root_token_matches_live_universe(
    TermUniverseRootToken token, const TermUniverse *live_universe);
Atom *term_universe_root_token_resolve(
    TermUniverseRootToken token, const TermUniverse *live_universe);
/* Return the write-once support summary for `id`.  A ground term succeeds
 * with `*out == NULL`.  Concurrent first demand is safe while TermUniverse
 * storage is otherwise stable; mutation of the universe remains externally
 * synchronized like every other TermUniverse operation. */
bool term_universe_variable_support(
    TermUniverse *universe, AtomId id,
    const CettaTermVariableSupport **out);
/* Whether opening a stored term in one new frame may identify distinct
 * variables. A positive answer calls for a slot per full source identity. */
bool term_universe_needs_frame_slots(const TermUniverse *universe, AtomId id);
/* Copy a kept decoded term's sorted source ids. The caller supplies
 * inline storage and frees a returned vector when it differs from it. */
bool term_universe_copy_decoded_source_ids(
    TermUniverse *universe, AtomId id, const Atom *view,
    VarId *inline_ids, uint32_t inline_cap, VarId **ids_out,
    uint32_t *count_out);
bool term_universe_atom_id_eq(const TermUniverse *universe, AtomId id,
                              Atom *src);
/* Equality of a closed query with a record, under a fixed interpretation
 * of its grounded leaves. The predicate must be pure for the entire walk.
 * Interning always uses representation equality, including float bits. */
typedef bool (*CettaStoredGroundEqual)(Atom *query, const TermUniverse *universe, AtomId id);
bool term_universe_atom_id_eq_by(const TermUniverse *universe, AtomId id,
                                  Atom *query, CettaStoredGroundEqual ground);
Atom *term_universe_get_atom(const TermUniverse *universe, AtomId id);
/* Memory that lives as long as the universe, from any thread. */
void *term_universe_alloc(TermUniverse *universe, size_t size);
/* Like the getter for record-backed terms, but retaining an opaque image
 * in DST rather than for the universe's whole lifetime. */
Atom *term_universe_scoped_atom(const TermUniverse *universe, Arena *dst,
                                AtomId id);
/* A borrowed read, valid while the entry remains held. It does not promote
 * an opaque image to the persistent arena. A reader keeping the atom past
 * a mutation or safe point uses term_universe_view_atom instead. */
Atom *term_universe_peek_atom(const TermUniverse *universe, AtomId id);
/* The atom the entry ID names has decoded to, without decoding it: NULL
 * until the entry is first read as an atom, except for an entry without a
 * record, whose atom it always is. */
Atom *term_universe_decoded_atom_at(const TermUniverse *universe, AtomId id);
/* The stored term `id` as a view built in `dst`: an expression over the
 * universe's own atoms of its atoms (symbols, numbers, strings) and over
 * its variables, built in `dst` as the universe decodes them, which the
 * owner of `dst` reclaims with it, and which no longer-lived structure may
 * keep.  The universe's atom of `id` instead when it has decoded it, when
 * `dst` interns what it builds, and when `id` is a part a view does not
 * take apart (tu_plain_expr), or one nested too deep. */
Atom *term_universe_view_atom(const TermUniverse *universe, Arena *dst,
                              AtomId id);
/* The same view for a reader that may never have the entry decoded and
 * kept for it, however often it reads: a strict space, which keeps nothing
 * beyond its order.  A decode already kept is still the universe's atom. */
Atom *term_universe_view_atom_rented(const TermUniverse *universe, Arena *dst,
                                     AtomId id);
Atom *term_universe_copy_atom(const TermUniverse *universe, Arena *dst,
                              AtomId id);
/* Read ordinary symbol leaves while copying a form. The callback's meaning
 * stays fixed for the copy. NULL means unchanged;
 * a returned value stays live for the copy and is copied without reading its
 * contents again. Variable name keys and opaque values are not source text. */
typedef Atom *(*TermUniverseSymbolRead)(void *context, SymbolId symbol);
Atom *term_universe_copy_atom_read_symbols(
    const TermUniverse *universe, Arena *dst, AtomId id,
    TermUniverseSymbolRead read, void *context);
Atom *term_universe_copy_atom_epoch(const TermUniverse *universe, Arena *dst,
                                    AtomId id, CettaFrameIdentity epoch);
char *term_universe_atom_to_string(Arena *a, const TermUniverse *universe,
                                   AtomId id);
char *term_universe_atom_to_parseable_string(Arena *a,
                                             const TermUniverse *universe,
                                             AtomId id);
Atom *term_universe_store_atom(TermUniverse *universe, Arena *fallback,
                               Atom *src);
/* A record header's aux word: its data (an expression's arity, a string's
 * length) and whether the term has variables. */
#define CETTA_TERM_HDR_HAS_VARS 0x80000000u
#define CETTA_TERM_HDR_DATA_MASK 0x7fffffffu

/* The accessors below read an id's record header inline when the record is
 * in the blob pool, as nearly every stored term's is; these answer the rest,
 * a term kept only as its decoded atom, and every id in a diagnostics
 * build, whose ids may be offset. */
const CettaTermHdr *term_universe_hdr_checked(const TermUniverse *universe,
                                              AtomId id);
AtomKind term_universe_kind_unrecorded(const TermUniverse *universe,
                                       AtomId id);
CettaExprLen term_universe_arity_unrecorded(const TermUniverse *universe,
                                            AtomId id);
SymbolId term_universe_head_sym_unrecorded(const TermUniverse *universe,
                                           AtomId id);

/* The record header of `id`, or NULL when it has none. */
#if defined(__GNUC__)
__attribute__((always_inline))
#endif
static inline const CettaTermHdr *tu_hdr_read(const TermUniverse *universe,
                                              AtomId id, bool held) {
#if CETTA_BUILD_WITH_TERM_UNIVERSE_DIAGNOSTICS || \
    CETTA_BUILD_WITH_TERM_UNIVERSE_COLLECTION_CHECKS
    (void)held;
    return term_universe_hdr_checked(universe, id);
#else
    /* The sentinel id is past every universe's length.  Unlocked readers
     * observe len, then entries, then blob_pool with acquire ordering;
     * callers holding TU_SECTION read them directly. */
    if (held) {
        if (!universe || id >= universe->len)
            return NULL;
        uint32_t rec = universe->entries[id].record;
        if (rec == CETTA_TERM_ENTRY_BLOB_NONE || !universe->blob_pool)
            return NULL;
        return (const CettaTermHdr *)(universe->blob_pool +
                                      (size_t)rec * CETTA_TERM_ENTRY_ALIGN);
    }
    if (!universe || id >= __atomic_load_n(&universe->len, __ATOMIC_ACQUIRE))
        return NULL;
    uint32_t rec =
        __atomic_load_n(&universe->entries, __ATOMIC_ACQUIRE)[id].record;
    if (rec == CETTA_TERM_ENTRY_BLOB_NONE)
        return NULL;
    const uint8_t *pool =
        __atomic_load_n(&universe->blob_pool, __ATOMIC_ACQUIRE);
    if (!pool)
        return NULL;
    return (const CettaTermHdr *)(pool + (size_t)rec * CETTA_TERM_ENTRY_ALIGN);
#endif
}

static inline const CettaTermHdr *tu_hdr(const TermUniverse *universe,
                                         AtomId id) {
    return tu_hdr_read(universe, id, false);
}

static inline AtomKind tu_kind(const TermUniverse *universe, AtomId id) {
    const CettaTermHdr *hdr = tu_hdr(universe, id);
    return hdr ? (AtomKind)hdr->tag
               : term_universe_kind_unrecorded(universe, id);
}

static inline CettaExprLen tu_arity(const TermUniverse *universe,
                                    AtomId id) {
    const CettaTermHdr *hdr = tu_hdr(universe, id);
    if (!hdr)
        return term_universe_arity_unrecorded(universe, id);
    return hdr->tag == ATOM_EXPR
        ? (CettaExprLen)(hdr->aux32 & CETTA_TERM_HDR_DATA_MASK) : 0u;
}

static inline SymbolId tu_head_sym(const TermUniverse *universe, AtomId id) {
    const CettaTermHdr *hdr = tu_hdr(universe, id);
    if (!hdr)
        return term_universe_head_sym_unrecorded(universe, id);
    return hdr->tag == ATOM_SYMBOL || hdr->tag == ATOM_EXPR
        ? hdr->sym_or_head : SYMBOL_ID_NONE;
}

uint32_t tu_hash32(const TermUniverse *universe, AtomId id);
/* The coordinate in the intern table of the record of `id`: 0 for an
 * entry without one. */
uint32_t term_universe_coordinate_of(const TermUniverse *universe, AtomId id);
/* The bytes the record of `id` takes in the record pool, read from its
 * header: 0 for an entry without one. */
size_t term_universe_record_bytes_of(const TermUniverse *universe, AtomId id);
SymbolId tu_sym(const TermUniverse *universe, AtomId id);
VarId tu_var_id(const TermUniverse *universe, AtomId id);
AtomId tu_var_name_key_id(const TermUniverse *universe, AtomId id);
GroundedKind tu_ground_kind(const TermUniverse *universe, AtomId id);
int64_t tu_int(const TermUniverse *universe, AtomId id);
double tu_float(const TermUniverse *universe, AtomId id);
bool tu_bool(const TermUniverse *universe, AtomId id);
/* The value of an internal tag, or 0 for any other atom. */
int64_t tu_internal_tag(const TermUniverse *universe, AtomId id);
/* The arity of a stored expression as the authored term has it: an
 * elaborated Prime template's own list left out (atom_authored_len). */
CettaExprLen tu_authored_arity(const TermUniverse *universe, AtomId id);
/* Whether the stored term ID is an expression headed by an internal tag,
 * one whose logical shape is not its encoding (atom_is_carrier). */
bool tu_is_carrier(const TermUniverse *universe, AtomId id);
PeTTaValueRepresentation tu_petta_value_representation(
    const TermUniverse *universe, AtomId id);
const char *tu_string_cstr(const TermUniverse *universe, AtomId id);
/* The byte length of a string; its bytes may hold NUL. */
size_t tu_string_len(const TermUniverse *universe, AtomId id);
const char *tu_bigint_cstr(const TermUniverse *universe, AtomId id);
const char *tu_rational_cstr(const TermUniverse *universe, AtomId id);
/* The id of child `idx` of the expression `id`: its payload follows its
 * header, one id per child at the store format's width. A borrowed header
 * must come from this universe and remain valid: no universe mutation may
 * occur between obtaining it and reading its child. */
#if defined(__GNUC__)
__attribute__((always_inline))
#endif
static inline AtomId tu_child_from_header(const TermUniverse *universe,
                                          const CettaTermHdr *hdr,
                                          CettaExprIndex idx) {
    if (!universe || !hdr || hdr->tag != ATOM_EXPR ||
        idx >= (CettaExprIndex)(hdr->aux32 & CETTA_TERM_HDR_DATA_MASK))
        return CETTA_ATOM_ID_NONE;
    const uint8_t *payload = (const uint8_t *)(hdr + 1);
    switch (universe->store_format) {
    case TERM_UNIVERSE_STORE_FORMAT_COMPACT32_V1:
        return cetta_atom_id_storage_load_bits(
            payload + (size_t)idx * sizeof(uint32_t), 32u);
    case TERM_UNIVERSE_STORE_FORMAT_WIDE64_V1:
        return cetta_atom_id_storage_load_bits(
            payload + (size_t)idx * sizeof(uint64_t), 64u);
    }
    return CETTA_ATOM_ID_NONE;
}
#if defined(__GNUC__)
__attribute__((always_inline))
#endif
static inline AtomId tu_child(const TermUniverse *universe, AtomId id,
                              CettaExprIndex idx) {
    return tu_child_from_header(universe, tu_hdr(universe, id), idx);
}

/* tu_is_carrier of a recorded term, read from its header: a head recorded
 * as a symbol decides it without reading the child. */
static inline bool tu_hdr_is_carrier(const TermUniverse *universe,
                                     const CettaTermHdr *hdr) {
    return hdr && hdr->tag == ATOM_EXPR &&
           hdr->sym_or_head == SYMBOL_ID_NONE &&
           (hdr->aux32 & CETTA_TERM_HDR_DATA_MASK) != 0u &&
           tu_internal_tag(universe,
                           tu_child_from_header(universe, hdr, 0u)) != 0;
}

bool tu_has_vars(const TermUniverse *universe, AtomId id);
/* Whether a term is equal only to itself, as far as its own record tells. */
typedef enum {
    CETTA_TERM_INEXACT,
    CETTA_TERM_EXACT,
    CETTA_TERM_EXACT_IF_PARTS, /* a ground expression whose parts all are */
} CettaTermExactness;
static inline CettaTermExactness term_universe_exactness(
    const TermUniverse *universe, AtomId id) {
    const CettaTermHdr *header = tu_hdr(universe, id);
    if (!header)
        return CETTA_TERM_INEXACT;
    if (header->tag == ATOM_SYMBOL)
        return CETTA_TERM_EXACT;
    if (header->tag == ATOM_GROUNDED)
        return header->subtag == GV_INT || header->subtag == GV_BOOL ||
                header->subtag == GV_STRING
            ? CETTA_TERM_EXACT : CETTA_TERM_INEXACT;
    return header->tag == ATOM_EXPR && !tu_has_vars(universe, id)
        ? CETTA_TERM_EXACT_IF_PARTS : CETTA_TERM_INEXACT;
}
/* The record header of `id`, an id read from a record or from a space's
 * occurrences, which name this universe's entries: only an entry without a record
 * has none.  Checked as tu_hdr checks in builds with collection checks. */
static inline const CettaTermHdr *tu_hdr_stored_read(
    const TermUniverse *universe, AtomId id, bool held) {
#if CETTA_BUILD_WITH_TERM_UNIVERSE_DIAGNOSTICS ||     CETTA_BUILD_WITH_TERM_UNIVERSE_COLLECTION_CHECKS
    (void)held;
    return term_universe_hdr_checked(universe, id);
#else
    if (!universe)
        return NULL;
    const TermEntry *entries = held
        ? universe->entries
        : __atomic_load_n(&universe->entries, __ATOMIC_ACQUIRE);
    uint32_t rec = entries[id].record;
    if (rec == CETTA_TERM_ENTRY_BLOB_NONE)
        return NULL;
    const uint8_t *pool = held
        ? universe->blob_pool
        : __atomic_load_n(&universe->blob_pool, __ATOMIC_ACQUIRE);
    return (const CettaTermHdr *)(pool + (size_t)rec * CETTA_TERM_ENTRY_ALIGN);
#endif
}

static inline const CettaTermHdr *tu_hdr_stored(const TermUniverse *universe,
                                                AtomId id) {
    return tu_hdr_stored_read(universe, id, false);
}

/* The value of the integer whose record header is `hdr`: its eight bytes
 * follow the header. */
static inline int64_t tu_int_from_header(const CettaTermHdr *hdr) {
    int64_t value = 0;
    memcpy(&value, hdr + 1, sizeof(value));
    return value;
}

bool tu_plain_expr(const TermUniverse *universe, AtomId id,
                          const CettaTermHdr *hdr);
/* Whether the stored term `id`, with header `hdr` (NULL when it has none),
 * is ground and, when an expression, one a reader may take apart element
 * by element and build again: not empty, headed by no internal tag (lists,
 * cells, compounds and partials are), with an ordinary representation. */
static inline bool tu_plain_ground(const TermUniverse *universe, AtomId id,
                                   const CettaTermHdr *hdr) {
    if (!hdr || (hdr->aux32 & CETTA_TERM_HDR_HAS_VARS) != 0u)
        return false;
    if (hdr->tag != ATOM_EXPR)
        return true;
    uint32_t len = hdr->aux32 & CETTA_TERM_HDR_DATA_MASK;
    if (hdr->sym_or_head != SYMBOL_ID_NONE && len != 3u)
        return len != 0u;
    return tu_plain_expr(universe, id, hdr);
}

/* A decoder may supply one fully resolved leaf at a time. Variable
 * identity is retained. Expressions and live capabilities decline. */
AtomId tu_intern_leaf(TermUniverse *universe, Atom *leaf);
AtomId tu_intern_symbol(TermUniverse *universe, SymbolId sym_id);
AtomId tu_intern_var(TermUniverse *universe, SymbolId sym_id, VarId var_id);
AtomId tu_intern_named_var(TermUniverse *universe, AtomId name_key_id,
                           VarId var_id);
AtomId tu_intern_int(TermUniverse *universe, int64_t value);
/* The id of the integer VALUE when the universe holds it, else NONE. */
AtomId tu_lookup_int(const TermUniverse *universe, int64_t value);
/* Canonical scalar admission in input order, with bounded internal windows.
 * Duplicate values retain the same identity as singular admission. A false
 * result may have interned a prefix, but never publishes occurrences into a Space. */
bool tu_intern_ints(TermUniverse *universe, const int64_t *values,
                    size_t count, AtomId *ids);
AtomId tu_intern_float(TermUniverse *universe, double value);
AtomId tu_intern_bool(TermUniverse *universe, bool value);
AtomId tu_intern_stable_tag(TermUniverse *universe, int64_t tag);
AtomId tu_intern_string_n(TermUniverse *universe, const char *bytes,
                          size_t len);
AtomId tu_intern_string(TermUniverse *universe, const char *value);
AtomId tu_intern_bigint(TermUniverse *universe, const char *value);
AtomId tu_intern_rational(TermUniverse *universe, const char *value);
/* The list [elems...], or [elems... | rest] when rest is not CETTA_ATOM_ID_NONE;
 * a rest that is itself a list or list pattern is spliced in. */
AtomId tu_list_from_ids(TermUniverse *universe, const AtomId *elems,
                        CettaExprLen elem_len, AtomId rest);
/* The braces node {elems...}. */
AtomId tu_braces_from_ids(TermUniverse *universe, const AtomId *elems,
                          CettaExprLen elem_len);
AtomId tu_expr_from_ids(TermUniverse *universe, const AtomId *child_ids,
                        CettaExprLen arity);
/* The expression of these children when the universe holds it; it is never
 * made. */
AtomId tu_expr_lookup_ids(const TermUniverse *universe,
                          const AtomId *child_ids, CettaExprLen arity);
/* Canonical fixed-arity occurrences in input order. An optional presence mask skips
 * occurrences without reading their coordinates and returns NONE in those positions.
 * Failure retains admitted prefix identities, with remaining outputs NONE;
 * no Space occurrences are published. Coordinates must precede the call's admission. */
bool tu_exprs_from_ids(TermUniverse *universe, const AtomId *child_ids,
                       size_t count, CettaExprLen arity, const bool *present,
                       AtomId *ids);

#endif /* CETTA_TERM_UNIVERSE_H */
