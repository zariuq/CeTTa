#include "term_canon.h"

#include <stdlib.h>
#include <string.h>

typedef struct {
    CettaAtomRewriteVarFn rewrite;
    void *context;
    bool share;
} RewriteMap;

static Atom *rewrite_map_leaf(Arena *dst, Atom *src, void *context) {
    RewriteMap *map = context;
    if (src->kind == ATOM_VAR)
        return map->rewrite(dst, src, map->context);
    return map->share ? atom_deep_copy_shared(dst, src) : atom_deep_copy(dst, src);
}

static Atom *frame_syntax_create_slot(
        Arena *dst, Atom *source, uint32_t ordinal, void *context) {
    (void)context;
    return ordinal ? atom_var_like(dst, source, var_id_from_base(ordinal)) : NULL;
}

static Atom *frame_syntax_rewrite_variable(Arena *dst, Atom *source, void *context) {
    CettaVarMap *inventory = context;
    if (inventory->len == UINT32_MAX &&
        !cetta_var_map_lookup(inventory, source->var_id))
        return NULL;
    return cetta_var_map_get_or_add(
        inventory, dst, source, frame_syntax_create_slot, NULL);
}

Atom *cetta_compile_frame_syntax(Arena *dst, Atom *src, CettaVarMap *inventory) {
    return inventory ? cetta_atom_rewrite_vars(
        dst, src, frame_syntax_rewrite_variable, inventory, true) : NULL;
}

typedef struct {
    CettaVarMap *inventory;
    CettaFrameIdentity identity;
} FrameSyntaxImport;

static Atom *frame_syntax_import_variable(Arena *dst, Atom *source, void *context) {
    FrameSyntaxImport *import = context;
    if (!cetta_frame_identity_is_none(var_epoch_suffix(source->var_id)))
        return atom_deep_copy_shared(dst, source);
    Atom *slot = frame_syntax_rewrite_variable(dst, source, import->inventory);
    return slot ? atom_var_like(dst, source, var_epoch_id(slot->var_id, import->identity))
                : NULL;
}

Atom *cetta_import_frame_syntax(Arena *dst, Atom *src, CettaVarMap *inventory,
                              CettaFrameIdentity identity) {
    FrameSyntaxImport import = {inventory, identity};
    return inventory && !cetta_frame_identity_is_none(identity)
        ? cetta_atom_rewrite_vars(
        dst, src, frame_syntax_import_variable, &import, true) : NULL;
}

static Atom *frame_instantiate_create_slot(
        Arena *dst, Atom *source, uint32_t ordinal, void *context) {
    (void)ordinal;
    CettaFrameIdentity identity = *(CettaFrameIdentity *)context;
    uint32_t slot;
    return cetta_frame_identity_new_slot(identity, 0u, &slot)
        ? atom_var_like(dst, source,
                       var_epoch_id(var_id_from_base(slot), identity))
        : NULL;
}

static Atom *frame_instantiate_variable(
        Arena *dst, Atom *source, void *context) {
    FrameSyntaxImport *instance = context;
    return cetta_var_map_get_or_add(instance->inventory, dst, source,
        frame_instantiate_create_slot, &instance->identity);
}

bool cetta_instantiate_frame_terms_within(Arena *dst, Atom **terms,
                                          size_t count,
                                          CettaFrameIdentity identity) {
    if (!dst || (count && !terms) || cetta_frame_identity_is_none(identity) ||
        count > SIZE_MAX / sizeof(Atom *))
        return false;
    if (!count)
        return true;
    ArenaMark mark = arena_mark(dst);
    size_t spare_before = dst->spare_bytes;
    Atom *inline_staged[8];
    Atom **staged = count <= 8u ? inline_staged
        : cetta_malloc(count * sizeof(*staged));
    CettaVarMap inventory;
    cetta_var_map_init(&inventory);
    FrameSyntaxImport instance = {&inventory, identity};
    RewriteMap map = {frame_instantiate_variable, &instance, true};
    /* A single root needs the ordinary graph memo, without a separate
     * session for forwarding between roots. Both paths use the same
     * frame inventory and the same all-or-nothing publication. */
    bool ok;
    if (count == 1u) {
        staged[0] = atom_deep_copy_mapped(dst, terms[0], rewrite_map_leaf, &map);
        ok = staged[0] != NULL;
    } else {
        AtomDeepCopySession *session =
            atom_deep_copy_session_new_mapped(dst, rewrite_map_leaf, &map);
        ok = session && staged;
        for (size_t i = 0u; ok && i < count; i++) {
            staged[i] = atom_deep_copy_session_copy(session, terms[i]);
            ok = staged[i] != NULL;
        }
        atom_deep_copy_session_free(session);
    }
    cetta_var_map_free(&inventory);
    if (ok) {
        memcpy(terms, staged, count * sizeof(*terms));
    } else {
        arena_reset(dst, mark);
        arena_release_spare(dst, spare_before);
    }
    if (staged != inline_staged)
        free(staged);
    return ok;
}

bool cetta_instantiate_frame_terms(Arena *dst, Atom **terms, size_t count) {
    if (!dst || (count && !terms))
        return false;
    CETTA_FRAME_IDENTITY_SCOPE(owner);
    CettaFrameIdentity identity;
    if (!cetta_frame_identity_scope_try(&owner, &identity))
        return false;
    return cetta_instantiate_frame_terms_within(dst, terms, count, identity);
}

Atom *cetta_instantiate_frame_syntax(Arena *dst, Atom *source) {
    return cetta_instantiate_frame_terms(dst, &source, 1u) ? source : NULL;
}

void cetta_var_map_init(CettaVarMap *map) {
    if (!map)
        return;
    map->items = NULL;
    map->len = 0;
    map->cap = 0;
    cetta_var_index_init(&map->index);
}

void cetta_var_map_free(CettaVarMap *map) {
    if (!map)
        return;
    cetta_var_index_free(&map->index);
    free(map->items);
    map->items = NULL;
    map->len = 0;
    map->cap = 0;
    cetta_var_index_init(&map->index);
}

bool cetta_var_map_reserve(CettaVarMap *map, uint32_t needed) {
    if (!map)
        return false;
    if (needed <= map->cap)
        return true;
    uint32_t next_cap = map->cap ? map->cap : 8u;
    while (next_cap < needed) {
        if (next_cap > UINT32_MAX / 2u) {
            next_cap = needed;
            break;
        }
        next_cap *= 2u;
    }
    if ((uint64_t)next_cap * sizeof(CettaVarMapEntry) > SIZE_MAX)
        return false;
    CettaVarMapEntry *items = map->items
        ? cetta_realloc(map->items, sizeof(CettaVarMapEntry) * next_cap)
        : cetta_malloc(sizeof(CettaVarMapEntry) * next_cap);
    if (!items) return false;
    map->items = items;
    map->cap = next_cap;
    return true;
}

size_t cetta_var_map_position(const CettaVarMap *map, VarId source_id) {
    return map ? cetta_var_index_find_records(
        &map->index, map->items, sizeof(*map->items), map->len, source_id) : SIZE_MAX;
}

Atom *cetta_var_map_lookup(const CettaVarMap *map, VarId source_id) {
    size_t position = cetta_var_map_position(map, source_id);
    return position == SIZE_MAX ? NULL : map->items[position].mapped_var;
}

bool cetta_var_map_add(CettaVarMap *map, VarId source_id, Atom *mapped_var) {
    Atom *existing = cetta_var_map_lookup(map, source_id);
    if (existing)
        return existing == mapped_var;
    if (!map || !mapped_var || map->len == UINT32_MAX ||
        !cetta_var_map_reserve(map, map->len + 1))
        return false;
    map->items[map->len].source_id = source_id;
    map->items[map->len].mapped_var = mapped_var;
    map->len++;
    if (!cetta_var_index_note_records(
            &map->index, map->items, sizeof(*map->items), map->len)) {
        map->len--;
        return false;
    }
    return true;
}

bool cetta_var_map_clone(CettaVarMap *dst, const CettaVarMap *src) {
    cetta_var_map_init(dst);
    if (!src || src->len == 0)
        return true;
    if (!cetta_var_map_reserve(dst, src->len))
        return false;
    memcpy(dst->items, src->items, sizeof(CettaVarMapEntry) * src->len);
    dst->len = src->len;
    if (!cetta_var_index_note_records(
            &dst->index, dst->items, sizeof(*dst->items), dst->len)) {
        cetta_var_map_free(dst);
        return false;
    }
    return true;
}

bool cetta_var_map_clone_live(Arena *dst, CettaVarMap *out,
                              const CettaVarMap *src) {
    cetta_var_map_init(out);
    if (!src || src->len == 0)
        return true;
    if (!dst || !cetta_var_map_reserve(out, src->len))
        return false;
    for (uint32_t i = 0; i < src->len; i++) {
        Atom *mapped = src->items[i].mapped_var
            ? atom_deep_copy(dst, src->items[i].mapped_var)
            : NULL;
        if (src->items[i].mapped_var && !mapped) {
            cetta_var_map_free(out);
            return false;
        }
        out->items[i].source_id = src->items[i].source_id;
        out->items[i].mapped_var = mapped;
    }
    out->len = src->len;
    if (!cetta_var_index_note_records(
            &out->index, out->items, sizeof(*out->items), out->len)) {
        cetta_var_map_free(out);
        return false;
    }
    return true;
}

Atom *cetta_var_map_get_or_add(CettaVarMap *map, Arena *dst, Atom *src_var,
                               CettaVarMapCreateFn create_var, void *ctx) {
    if (!map || !dst || !src_var || src_var->kind != ATOM_VAR || !create_var)
        return NULL;
    Atom *existing = cetta_var_map_lookup(map, src_var->var_id);
    if (existing)
        return existing;
    Atom *created = create_var(dst, src_var, map->len + 1, ctx);
    if (!created || !cetta_var_map_add(map, src_var->var_id, created))
        return NULL;
    return created;
}

Atom *cetta_atom_rewrite_vars(Arena *dst, Atom *src,
                              CettaAtomRewriteVarFn rewrite_var, void *ctx,
                              bool share_immutable) {
    if (!dst || !src || !rewrite_var)
        return NULL;
    RewriteMap map = {rewrite_var, ctx, share_immutable};
    return atom_deep_copy_mapped(dst, src, rewrite_map_leaf, &map);
}
