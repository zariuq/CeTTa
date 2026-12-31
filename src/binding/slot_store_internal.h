#ifndef CETTA_BINDING_SLOT_STORE_INTERNAL_H
#define CETTA_BINDING_SLOT_STORE_INTERNAL_H

/* Private storage interface shared with closure interpretation and unification.
 * Each frame owns its slot values; the handle table only addresses those frames.
 * Syntax inventories are shared independently of versions and never change
 * while shared. */
#include "../match.h"
#include "../stats.h"
#include "frame_schema_internal.h"
#include <assert.h>

#define BINDINGS_DIRECT_FRAME_SLOT_CAP 64u

typedef struct BindingsFrameIndexEntry {
    /* The places in directories that refer to this frame. It is writable
     * only through bindings_frame_index_own_frame. */
    _Atomic uint32_t references;
    CettaFrameIdentity epoch;
    bool owns_identity;
    bool has_activation_write_boundary;
    /* True only when the schema was admitted from the complete variable
     * inventory of the activation that owns this epoch.  Subterm discovery
     * may extend an incomplete schema, but a complete schema is closed. */
    bool schema_complete;
    /* FrameEscapeOccursCheck.EscapeSound: false promises that no bound value
     * in this store mentions any variable of `epoch`.  Set on every RHS write
     * that may mention `epoch` and cleared only by a logged rollback undo
     * entry (or recomputed from scratch on a newly projected/rebuilt store).
     * A store that keeps values (`keeps_values`) makes no such promise. */
    bool rhs_escaped;
    /* A content can be written here for good, past the undo log
     * (bindings_builder_open_lasting_frame). */
    bool lasting;
    BindingsFrameSchema *schema;
    _Atomic uint32_t *storage_references;
    BindingValue *values;
    uint64_t *write_version;
    uint32_t bound_value_count;
    uint32_t private_value_count;
    uint32_t list_carrier_value_count;
    uint32_t slot_len; /* logical coordinates, including runtime additions */
    uint32_t cap;      /* physical backing; it may cover only a prefix */
    uint64_t activation_write_boundary;
} BindingsFrameIndexEntry;

/* The caller has admitted this coordinate through the logical schema. A
 * slot outside the backing prefix is unbound with version zero; writing it
 * grows the prefix. Checked builds validate that entrance invariant. */
static inline BindingValue bindings_frame_slot_value(
        const BindingsFrameIndexEntry *entry, uint32_t slot) {
#if CETTA_PROVENANCE_ASSERT
    assert(entry && slot < entry->slot_len);
#endif
    return __builtin_expect(slot < entry->cap, 1)
        ? entry->values[slot] : binding_value_from_atom(NULL);
}

static inline uint64_t bindings_frame_slot_version(
        const BindingsFrameIndexEntry *entry, uint32_t slot) {
#if CETTA_PROVENANCE_ASSERT
    assert(entry && slot < entry->slot_len);
#endif
    return __builtin_expect(slot < entry->cap, 1)
        ? entry->write_version[slot] : 0u;
}

struct BindingsFrameUndoEntry {
    BindingValue previous_value;
    uint64_t previous_write_version;
    uint64_t written_write_version;
    BindingsFrameRef frame_ref;
    uint64_t source_id;
    uint32_t slot;
    uint32_t trail_mark;
};

struct BindingsFrameRegistrationUndoEntry {
    CettaFrameIdentity epoch;
    uint32_t trail_mark;
    BindingsFrameSchema *previous_schema;
    bool frame_existed;
    bool previous_schema_complete;
    uint32_t previous_slot_len;
};

/*
 * A contextual frame partitions the binding domain before lookup.  Each
 * slot stores the authoritative current value and its monotone write version;
 * an empty value means that the registered metavariable is unbound.  The
 * generic VarId hash never decides a coordinate owned by one of these frames.
 *
 * Captured binding images share the directory and each frame's slot storage.
 * A write copies the way to the changed frame and leaves the rest shared,
 * matching the versions in BindingVersions.lean. The builder's LIFO undo log
 * records framed update history without manufacturing Binding entries.
 */

/* The directory is a radix tree over the handles of its frames. A node divides
 * by the bits from `shift` on, and at shift zero its children are the frames.
 * `prefix` is what all handles below have above these bits, so no node has
 * only one other node below it. Taking a copy costs one reference, and a write
 * to a copied directory as many nodes as lie above the frame. */
enum {
    BINDINGS_FRAME_NODE_BITS = 4u,
    BINDINGS_FRAME_NODE_WIDTH = 1u << BINDINGS_FRAME_NODE_BITS,
};
typedef struct BindingsFrameNode BindingsFrameNode;
typedef union {
    BindingsFrameNode *node;
    BindingsFrameIndexEntry *frame;
} BindingsFrameChild;
struct BindingsFrameNode {
    _Atomic uint32_t references;
    uint32_t prefix;
    uint8_t shift;
    uint16_t present; /* one bit for each child that is there */
    BindingsFrameChild child[BINDINGS_FRAME_NODE_WIDTH];
};
struct BindingsFrameIndex {
    _Atomic uint32_t references;
    /* No other directory has a part of this tree. True until the first copy. */
    _Atomic bool exclusive;
    /* The last frame that was made writable. It stays so until the next copy. */
    _Atomic(const BindingsFrameIndexEntry *) owned;
    /* Conservative O(1) bound for variable-only dereference walks.  The
     * product of this value and the live frame count bounds the number of
     * frame slots without rescanning every authoritative frame at each
     * matcher coordinate.  It may remain high after a large frame leaves,
     * but it must never be lower than any live schema length. */
    uint32_t max_schema_len;
    uint64_t schema_revision;
    /* Monotone logical time for authoritative slot writes.  Unlike entry
     * coordinates, this remains meaningful when a framed value has no
     * generic Binding entry.  Rollback restores each slot's prior version but
     * never rewinds this clock, so a later write cannot be confused with a
     * discarded branch. */
    uint64_t write_clock;
    /* Counts the changes that are no writes: atoms that moved to another
     * arena, and an open content that a rollback brought back. An order of
     * the variables made before one of them does not hold any more. */
    uint64_t displaced;
    /* Exact summary of nonempty authoritative slots across the directory.
     * It changes with the slot value and its undo, so the dereference fast
     * path never has to rediscover whether any frame contains a binding. */
    size_t bound_value_count;
    size_t private_value_count;
    size_t list_carrier_value_count;
    BindingsFrameNode *root;
    uint32_t len; /* frames */
    /* Removed frames whose slot storage the next ones take over. */
    BindingsFrameIndexEntry **spares;
    uint32_t spare_len;
    uint32_t spare_cap;
    /* A value with variables was stored here for good. It stays when a
     * rollback takes back the registration of a frame that it mentions, or
     * the note `rhs_escaped` there. */
    bool keeps_values;
    /* Contents are not only added here. An undo record can hold one that
     * nothing in the present store leads to. */
    bool replaces;
};

/* Whether no value in the store mentions a variable of `frame`. */
static inline bool bindings_frame_unmentioned(
        const BindingsFrameIndex *index, const BindingsFrameIndexEntry *frame) {
    return !frame->rhs_escaped && !index->keeps_values;
}

static inline bool bindings_frame_index_is_unique(
        const BindingsFrameIndex *index) {
    return index &&
        atomic_load_explicit(&index->references, memory_order_acquire) == 1u;
}


bool bindings_frame_index_entry_detach(
        BindingsFrameIndexEntry *entry);
/* Retained immutable relocation images. Replacing only the backing payload
 * leaves each view's epoch, counts, activation boundary and schema flags intact.
 * The caller establishes equal slot inventories and unchanged logical values. */
void bindings_frame_index_entry_hold(BindingsFrameIndexEntry *image,
                                     const BindingsFrameIndexEntry *source);
void bindings_frame_index_entry_drop(BindingsFrameIndexEntry *image);
void bindings_frame_index_entry_share_payload(BindingsFrameIndexEntry *view,
                                              const BindingsFrameIndexEntry *image);

void bindings_frame_index_retain(BindingsFrameIndex *index);

void bindings_frame_index_release(BindingsFrameIndex *index);

bool bindings_frame_index_grow_slots(Bindings *bindings,
        CettaFrameIdentity identity, uint32_t needed);

/* A directory object of this image alone, for changes to its counts. */
bool bindings_frame_index_detach(Bindings *bindings);

/* The frame as this image alone has it, for changes to its flags and counts,
 * or NULL if there is none or no memory. Other images keep what they have.
 * bindings_frame_index_entry_detach does the same for its slots. */
BindingsFrameIndexEntry *bindings_frame_index_own_frame(
        Bindings *bindings, CettaFrameIdentity epoch);

/* Whether FRAME is in this directory and no other image has it. */
bool bindings_frame_index_owns_shared(
        const BindingsFrameIndex *index, const BindingsFrameIndexEntry *frame);
static inline bool bindings_frame_index_owns(
        const BindingsFrameIndex *index, const BindingsFrameIndexEntry *frame) {
    return bindings_frame_index_is_unique(index) &&
        (atomic_load_explicit(&index->exclusive, memory_order_relaxed) ||
         atomic_load_explicit(&index->owned, memory_order_relaxed) == frame ||
         bindings_frame_index_owns_shared(index, frame));
}

/* own_frame for a frame that was just found in the directory of this image. */
static inline BindingsFrameIndexEntry *bindings_frame_index_own(
        Bindings *bindings, const BindingsFrameIndexEntry *found) {
    return bindings_frame_index_owns(bindings->frame_index, found)
        ? (BindingsFrameIndexEntry *)found
        : bindings_frame_index_own_frame(bindings, found->epoch);
}

bool bindings_frame_index_ensure_presentation_slot(
        Bindings *bindings, BindingsFrameRef ref, uint32_t slot,
        VarId id, SymbolId spelling, Atom *name_key);

bool bindings_frame_index_ensure_presentation(
        Bindings *bindings, VarId id, SymbolId spelling,
        Atom *name_key);

bool bindings_frame_index_replace_slot_value(
        BindingsFrameIndex *index, BindingsFrameIndexEntry *frame,
        uint32_t slot, BindingValue value);

/* Copy a slot's chronology without requiring its implicit unbound tail to
 * have physical backing. A nonzero version acquires storage before writing. */
bool bindings_frame_index_replace_slot_version(
        BindingsFrameIndexEntry *frame, uint32_t slot, uint64_t version);

bool bindings_frame_index_write_slot_ref(
        Bindings *bindings, BindingsFrameRef ref, uint32_t slot,
        BindingValue value, uint64_t *version_out,
        bool *authority_moved_out);

/* A short-lived focus already resolved in bindings->frame_index. No operation
 * that can replace the directory, move entries, or grow a schema may occur
 * between resolving frame and this call. Copy-on-write inside the operation
 * reacquires the entry by its generational identity. The focus never escapes
 * to a continuation or a captured image. */
bool bindings_frame_index_write_resolved_slot(
        Bindings *bindings, const BindingsFrameIndexEntry *frame, uint32_t slot,
        BindingValue value, uint64_t *version_out,
        bool *authority_moved_out);

/* The entry named by `ref`, owned by this image and ready for writes. */
BindingsFrameIndexEntry *bindings_frame_index_detach_entry_ref(
        Bindings *bindings, BindingsFrameRef ref);

/* Write an unbound slot of a detached entry with a fresh version.  Only for
 * an entry registered after the caller's rollback mark: undoing that
 * registration recycles the entry with its values, so the write keeps no
 * inverse record of its own. */
bool bindings_frame_index_fill_slot(
        BindingsFrameIndex *index, BindingsFrameIndexEntry *frame,
        uint32_t slot, BindingValue value);

bool bindings_frame_index_record(
        Bindings *bindings, VarId id, BindingValue value);

bool bindings_frame_index_mark_activation_boundary_ref(
        Bindings *bindings, BindingsFrameRef ref, uint64_t boundary);

bool bindings_frame_index_register_kind(
        Bindings *bindings, const VarId *source_ids,
        uint32_t source_len, CettaFrameIdentity epoch, bool schema_complete,
        BindingsFrameSchema *prepared_schema,
        BindingsFrameRef *ref_out,
        bool registration_change_proved);

bool bindings_frame_index_register(
        Bindings *bindings, const VarId *source_ids,
        uint32_t source_len, CettaFrameIdentity epoch);

bool bindings_frame_index_merge_schemas(
    Bindings *destination, const Bindings *source);

bool bindings_builder_register_frame_kind(
        BindingsBuilder *builder, const VarId *source_ids,
        uint32_t source_len, CettaFrameIdentity epoch, bool schema_complete,
        BindingsFrameSchema *prepared_schema,
        BindingsFrameRef *ref_out);

bool bindings_builder_register_frame(
        BindingsBuilder *builder, const VarId *source_ids,
        uint32_t source_len, CettaFrameIdentity epoch);

bool bindings_builder_register_complete_frame_schema_ref(
        BindingsBuilder *builder, BindingsFrameSchema *schema,
        CettaFrameIdentity epoch, BindingsFrameRef *ref_out);

bool bindings_builder_merge_frame_schemas(
        BindingsBuilder *builder, const Bindings *source);

bool bindings_frame_index_ensure_id(
        Bindings *bindings, VarId id);

bool bindings_builder_frame_index_ensure_id(
        BindingsBuilder *builder, VarId id);

bool bindings_builder_restore_frame_values(
        BindingsBuilder *bb, uint32_t trail_mark);

bool bindings_builder_restore_frame_registrations(
        BindingsBuilder *bb, uint32_t trail_mark);

void bindings_builder_discard_frame_registration_history(
        BindingsBuilder *bb, bool release_storage);

/* The frame at the place of a handle, or NULL. A node does not show which
 * handles lie outside, so the frame can have another one. */
static inline const BindingsFrameIndexEntry *bindings_frame_index_at(
        const BindingsFrameIndex *index, uint32_t handle) {
    const BindingsFrameNode *node = index->root;
    if (!node)
        return NULL;
    for (uint32_t shift; (shift = node->shift);) {
        node = node->child[(handle >> shift) & (BINDINGS_FRAME_NODE_WIDTH - 1u)].node;
        if (!node)
            return NULL;
    }
    return node->child[handle & (BINDINGS_FRAME_NODE_WIDTH - 1u)].frame;
}

/* The frame that has this handle, in any generation, or NULL. */
static inline const BindingsFrameIndexEntry *bindings_frame_index_find_handle(
        const BindingsFrameIndex *index, uint32_t handle) {
    const BindingsFrameIndexEntry *entry = bindings_frame_index_at(index, handle);
    return entry && cetta_frame_handle(entry->epoch) == handle ? entry : NULL;
}

/* The frame with the least handle from `handle` on, or NULL. It enumerates a
 * directory by handles, also while the loop changes frames. */
const BindingsFrameIndexEntry *bindings_frame_index_from(
        const BindingsFrameIndex *index, uint32_t handle);

static inline uint32_t bindings_frame_after(const BindingsFrameIndexEntry *frame) {
    return cetta_frame_handle(frame->epoch) + 1u;
}

/* All frames of a directory that does not change meanwhile. */
#define BINDINGS_EACH_FRAME(frame, index)                                                \
    for (const BindingsFrameIndexEntry *frame = bindings_frame_index_from(index, 0u); frame; \
         frame = bindings_frame_index_from(index, bindings_frame_after(frame)))

static inline const BindingsFrameIndexEntry *bindings_frame_index_find_ref(
        const BindingsFrameIndex *index, BindingsFrameRef ref) {
    if (!index || !bindings_frame_ref_is_valid(ref))
        return NULL;
    const BindingsFrameIndexEntry *entry = bindings_frame_index_at(
        index, cetta_frame_handle(ref.identity));
    return entry && cetta_frame_identity_eq(entry->epoch, ref.identity)
        ? entry : NULL;
}

static inline BindingsFrameRef bindings_frame_ref_from_entry(
        const BindingsFrameIndex *index,
        const BindingsFrameIndexEntry *entry) {
    BindingsFrameRef ref = {
        .identity = entry ? entry->epoch : CETTA_FRAME_IDENTITY_NONE};
    return bindings_frame_index_find_ref(index, ref) == entry
        ? ref : (BindingsFrameRef){0};
}

static inline const BindingsFrameIndexEntry *bindings_frame_index_find_frame(
        const BindingsFrameIndex *index, CettaFrameIdentity identity) {
    return bindings_frame_index_find_ref(index,
        (BindingsFrameRef){.identity = identity});
}

static inline VarId bindings_frame_slot_source_id(const BindingsFrameIndexEntry *frame,
                                          uint32_t slot) {
    return slot < frame->schema->len ? frame->schema->source_ids[slot] : var_id_from_base((uint64_t)slot + 1u);
}

static inline SymbolId bindings_frame_slot_spelling(const BindingsFrameIndexEntry *frame,
                                           uint32_t slot) {
    return slot < frame->schema->len ||
        (slot < frame->schema->cap && frame->schema->spellings[slot] != SYMBOL_ID_NONE)
        ? frame->schema->spellings[slot]
        : g_builtin_syms.petta_machine_spelling;
}

static inline Atom *bindings_frame_slot_name_key(const BindingsFrameIndexEntry *frame,
                                        uint32_t slot) {
    return slot < frame->schema->cap ? frame->schema->name_keys[slot] : NULL;
}

/* The slot already presents the variable: the one condition under which
 * bindings_frame_index_ensure_presentation_slot changes nothing and
 * succeeds.  A caller that has just resolved the coordinate can skip the
 * call; the call itself returns at once.  Pointer identity settles a key's
 * agreement with itself unless the key may hold NaN; then atom_eq decides,
 * as the call's conflict test does. */
static inline bool bindings_frame_slot_presents(
        const BindingsFrameIndexEntry *frame, uint32_t slot, VarId id,
        SymbolId spelling, Atom *name_key) {
    if (slot >= frame->slot_len ||
        !var_id_eq(bindings_frame_slot_source_id(frame, slot), var_source_id(id)))
        return false;
    if (slot >= frame->schema->cap)
        return spelling == SYMBOL_ID_NONE && !name_key;
    return (spelling == SYMBOL_ID_NONE ||
            frame->schema->spellings[slot] != SYMBOL_ID_NONE) &&
        (!name_key || (frame->schema->name_keys[slot] == name_key &&
                       (!atom_structural_may_have_nan(name_key) ||
                        atom_eq(name_key, name_key))));
}

static inline bool bindings_frame_index_find_slot(
        const BindingsFrameIndexEntry *frame, VarId source_id,
        uint32_t *slot_out) {
    if (!frame || !slot_out || var_id_is_none(source_id))
        return false;
    /* Source ids carry no activation: slots are keyed by their bases. */
    if (frame->schema->source_ids_contiguous) {
        if (source_id.base < frame->schema->source_first_id.base)
            return false;
        uint64_t offset = source_id.base - frame->schema->source_first_id.base;
        if (offset >= frame->slot_len)
            return false;
        *slot_out = (uint32_t)offset;
        return true;
    }
    uint32_t low = 0u;
    uint32_t high = frame->schema->len;
    while (low < high) {
        uint32_t middle = low + (high - low) / 2u;
        if (frame->schema->source_ids[middle].base < source_id.base)
            low = middle + 1u;
        else
            high = middle;
    }
    if (low >= frame->schema->len || !var_id_eq(frame->schema->source_ids[low], source_id))
        return false;
    *slot_out = low;
    return true;
}

static inline bool bindings_frame_index_find_coordinate(
        const Bindings *bindings, VarId id,
        const BindingsFrameIndexEntry **frame_out,
        uint32_t *slot_out) {
    if (frame_out)
        *frame_out = NULL;
    if (slot_out)
        *slot_out = 0u;
    if (!bindings || !bindings->frame_index || !frame_out || !slot_out)
        return false;
    CettaFrameIdentity epoch = var_epoch_suffix(id);
    if (cetta_frame_identity_is_none(epoch))
        return false;
    const BindingsFrameIndexEntry *frame =
        bindings_frame_index_find_frame(
            bindings->frame_index, epoch);
    if (!frame)
        return false;
    uint32_t slot = 0u;
    if (!bindings_frame_index_find_slot(
            frame, var_source_id(id), &slot)) {
        /* One activation may contain authored source slots and separately
         * minted destination holes.  Until a hole is explicitly admitted to
         * this frame, the epoch alone cannot assign its coordinate to the
         * source-slot table. */
        return false;
    }
    *frame_out = frame;
    *slot_out = slot;
    return true;
}

static inline bool bindings_frame_index_lookup(
        const Bindings *bindings, VarId id,
        bool *known_out) {
    if (known_out)
        *known_out = false;
    if (!bindings || !known_out || !bindings->frame_index)
        return false;
    const BindingsFrameIndexEntry *frame = NULL;
    uint32_t slot = 0u;
    *known_out = bindings_frame_index_find_coordinate(
        bindings, id, &frame, &slot);
    return true;
}

static inline bool bindings_frame_index_owns_id(
        const Bindings *bindings, VarId id) {
    const BindingsFrameIndexEntry *frame = NULL;
    uint32_t slot = 0u;
    return bindings_frame_index_find_coordinate(
        bindings, id, &frame, &slot);
}

static inline bool bindings_frame_index_epoch_complete(
        const Bindings *bindings, CettaFrameIdentity epoch) {
    const BindingsFrameIndexEntry *frame = bindings
        ? bindings_frame_index_find_frame(
              bindings->frame_index, epoch)
        : NULL;
    return frame && frame->schema_complete;
}

/* Common branch checkpoint allocation; Prime payload interpretation stays with
 * the binding builder. A frame registration reserves its rollback checkpoint. */
bool bindings_builder_trail_reserve(BindingsBuilder *builder, uint32_t needed);
bool bindings_builder_prime_trail_reserve(BindingsBuilder *builder, uint32_t needed);

#endif
