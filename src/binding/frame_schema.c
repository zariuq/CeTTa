#include "frame_schema_internal.h"

#include <assert.h>
#include <stdlib.h>
#include <string.h>

void bindings_frame_schema_release(BindingsFrameSchema *schema) {
    if (!schema)
        return;
    uint32_t previous = atomic_fetch_sub_explicit(
        &schema->references, 1u, memory_order_acq_rel);
    assert(previous > 0u);
    if (previous == 1u) {
        free(schema->spellings);
        free(schema->name_keys);
        free(schema);
    }
}

BindingsFrameSchema *bindings_frame_schema_alloc(uint32_t capacity) {
    BindingsFrameSchema *schema = cetta_malloc(
        sizeof(*schema) + (size_t)capacity * sizeof(*schema->source_ids));
    if (!schema) return NULL;
    atomic_init(&schema->references, 1u);
    schema->len = 0u;
    schema->cap = capacity;
    schema->source_first_id = VAR_ID_NONE;
    schema->source_ids_contiguous = false;
    schema->spellings = capacity > 0u
        ? cetta_malloc((size_t)capacity * sizeof(*schema->spellings))
        : NULL;
    schema->name_keys = capacity > 0u
        ? cetta_malloc((size_t)capacity * sizeof(*schema->name_keys))
        : NULL;
    if (capacity > 0u) {
        if (!schema->spellings || !schema->name_keys) {
            free(schema->spellings); free(schema->name_keys); free(schema);
            return NULL;
        }
        for (uint32_t slot = 0u; slot < capacity; slot++)
            schema->spellings[slot] = SYMBOL_ID_NONE;
        memset(schema->name_keys, 0,
               (size_t)capacity * sizeof(*schema->name_keys));
    }
    return schema;
}

void bindings_frame_schema_publish(
        BindingsFrameSchema *schema, uint32_t len) {
    assert(schema && len <= schema->cap &&
           atomic_load_explicit(&schema->references, memory_order_acquire) == 1u);
    schema->len = len;
    schema->source_first_id = len ? schema->source_ids[0] : VAR_ID_NONE;
    schema->source_ids_contiguous = true;
    for (uint32_t i = 1u; i < len; i++) {
        if (schema->source_ids[i].base != schema->source_ids[i - 1u].base + UINT64_C(1))
            schema->source_ids_contiguous = false;
    }
}

BindingsFrameSchema *bindings_frame_schema_new(
        const VarId *source_ids, uint32_t source_len) {
    if ((source_len > 0u && !source_ids) ||
        (size_t)source_len > (SIZE_MAX - sizeof(BindingsFrameSchema)) / sizeof(VarId))
        return NULL;
    for (uint32_t i = 0u; i < source_len; i++) {
        if (var_id_is_none(source_ids[i]) || !cetta_frame_identity_is_none(var_epoch_suffix(source_ids[i])) ||
            (i > 0u && source_ids[i - 1u].base >= source_ids[i].base))
            return NULL;
    }
    BindingsFrameSchema *schema = bindings_frame_schema_alloc(source_len);
    if (!schema) return NULL;
    if (source_len > 0u)
        memcpy(schema->source_ids, source_ids, (size_t)source_len * sizeof(VarId));
    bindings_frame_schema_publish(schema, source_len);
    return schema;
}

BindingsFrameSchema *bindings_frame_schema_dense(uint32_t count) {
    BindingsFrameSchema *schema = bindings_frame_schema_alloc(count);
    if (!schema)
        return NULL;
    for (uint32_t slot = 0u; slot < count; slot++)
        schema->source_ids[slot] = var_id_from_base((uint64_t)slot + 1u);
    bindings_frame_schema_publish(schema, count);
    return schema;
}

BindingsFrameSchema *bindings_frame_schema_new_presented(
        const VarId *source_ids, Atom *const *source_variables,
        uint32_t source_len) {
    if (source_len > 0u && !source_variables)
        return NULL;
    BindingsFrameSchema *schema = bindings_frame_schema_new(
        source_ids, source_len);
    if (!schema)
        return NULL;
    for (uint32_t slot = 0u; slot < source_len; slot++) {
        Atom *variable = source_variables[slot];
        if (!variable || variable->kind != ATOM_VAR ||
            !var_id_eq(var_source_id(variable->var_id), source_ids[slot])) {
            bindings_frame_schema_release(schema);
            return NULL;
        }
        schema->spellings[slot] = atom_symbol_current_id(variable);
        schema->name_keys[slot] = variable->name_key;
    }
    return schema;
}

void bindings_frame_schema_retain(BindingsFrameSchema *schema) {
    if (!schema)
        return;
    uint32_t previous = atomic_fetch_add_explicit(
        &schema->references, 1u, memory_order_relaxed);
    assert(previous > 0u && previous < UINT32_MAX);
}

const VarId *bindings_frame_schema_source_ids(const BindingsFrameSchema *schema) {
    return schema ? schema->source_ids : NULL;
}

uint32_t bindings_frame_schema_len(const BindingsFrameSchema *schema) {
    return schema ? schema->len : 0u;
}

SymbolId bindings_frame_schema_spelling(const BindingsFrameSchema *schema, uint32_t slot) {
    return schema && slot < schema->len ? schema->spellings[slot] : SYMBOL_ID_NONE;
}

bool bindings_frame_schema_find_slot(
        const BindingsFrameSchema *schema, VarId source_id,
        uint32_t *slot_out) {
    if (!schema || !slot_out || var_id_is_none(source_id))
        return false;
    if (schema->source_ids_contiguous) {
        if (source_id.base < schema->source_first_id.base)
            return false;
        uint64_t offset = source_id.base - schema->source_first_id.base;
        if (offset >= schema->len)
            return false;
        *slot_out = (uint32_t)offset;
        return true;
    }
    uint32_t low = 0u;
    uint32_t high = schema->len;
    while (low < high) {
        uint32_t middle = low + (high - low) / 2u;
        if (schema->source_ids[middle].base < source_id.base)
            low = middle + 1u;
        else
            high = middle;
    }
    if (low >= schema->len || !var_id_eq(schema->source_ids[low], source_id))
        return false;
    *slot_out = low;
    return true;
}

BindingsFrameSchema *bindings_frame_schema_clone_capacity(
        const BindingsFrameSchema *source, uint32_t capacity) {
    if (!source || capacity < source->cap)
        return NULL;
    BindingsFrameSchema *copy = bindings_frame_schema_alloc(capacity);
    if (!copy)
        return NULL;
    if (source->len > 0u) {
        memcpy(copy->source_ids, source->source_ids,
               (size_t)source->len * sizeof(*copy->source_ids));
    }
    /* Manufactured frames can grow positional slots without changing their
     * published source inventory. Their presentation is still owned here. */
    if (source->cap > 0u) {
        memcpy(copy->spellings, source->spellings,
               (size_t)source->cap * sizeof(*copy->spellings));
        memcpy(copy->name_keys, source->name_keys,
               (size_t)source->cap * sizeof(*copy->name_keys));
    }
    bindings_frame_schema_publish(copy, source->len);
    return copy;
}

BindingsFrameSchema *bindings_frame_schema_clone(
        const BindingsFrameSchema *source) {
    return source ? bindings_frame_schema_clone_capacity(source, source->cap) : NULL;
}

static const char bindings_frame_schema_copy_kind;

static void bindings_frame_schema_copy_retain(const void *schema) {
    bindings_frame_schema_retain((BindingsFrameSchema *)schema);
}

static void bindings_frame_schema_copy_release(const void *schema) {
    bindings_frame_schema_release((BindingsFrameSchema *)schema);
}

BindingsFrameSchema *bindings_frame_schema_copy_lookup(
    const BindingsFrameSchema *source, const AtomDeepCopySession *atoms) {
    if (!source || !atoms ||
        !atom_deep_copy_session_object_current(atoms, &bindings_frame_schema_copy_kind, source) ||
        source->len > source->cap ||
        (size_t)source->cap > (SIZE_MAX - sizeof(*source)) / sizeof(*source->source_ids))
        return NULL;
    size_t bytes=sizeof(*source)+(size_t)source->cap*sizeof(*source->source_ids);
    BindingsFrameSchema *known = atom_deep_copy_session_object_forwarded(
        atoms, &bindings_frame_schema_copy_kind, source, bytes);
    if (known) return known;
    /* An image encountered by another root is already in this graph.
     * Inverse lookup validates the same destination/map epoch. */
    return atom_deep_copy_session_object_original(
        atoms, &bindings_frame_schema_copy_kind, source, bytes)
        ? (BindingsFrameSchema *)source : NULL;
}

BindingsFrameSchema *bindings_frame_schema_copy_with_session(
    const BindingsFrameSchema *source, AtomDeepCopySession *atoms) {
    if (!source || !atoms ||
        !atom_deep_copy_session_object_current(atoms, &bindings_frame_schema_copy_kind, source) ||
        source->len > source->cap ||
        (size_t)source->cap > (SIZE_MAX - sizeof(*source)) / sizeof(*source->source_ids))
        return NULL;
    size_t bytes=sizeof(*source)+(size_t)source->cap*sizeof(*source->source_ids);
    BindingsFrameSchema *known=bindings_frame_schema_copy_lookup(source,atoms);
    if(known){bindings_frame_schema_retain(known);return known;}
    BindingsFrameSchema *image=bindings_frame_schema_clone(source);
    if(!image)return NULL;
    for(uint32_t i=0u;i<source->cap;i++) {
        if(!source->name_keys[i])continue;
        image->name_keys[i]=atom_deep_copy_session_copy(atoms,source->name_keys[i]);
        if(!image->name_keys[i])goto fail;
    }
    if(!atom_deep_copy_session_object_record_retained(atoms,&bindings_frame_schema_copy_kind,
            source,image,bytes,bindings_frame_schema_copy_retain,
            bindings_frame_schema_copy_release))goto fail;
    return image;
fail:
    bindings_frame_schema_release(image);
    return NULL;
}
