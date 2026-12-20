#include "match.h"
#include "term_canon.h"

#include <stdlib.h>
#include <assert.h>
#include <stdatomic.h>

Atom *bindings_capture_images(Arena *arena, Atom *const *variables,
                              Atom *const *values, size_t count, bool renaming) {
    if (renaming)
        return bindings_capture_renaming(arena, variables, values, count);
    Bindings images;
    bindings_init(&images);
    Atom *result = NULL;
    for (size_t i = 0u; i < count; ++i)
        if (!bindings_add_var(&images, variables[i], values[i])) goto done;
    result = bindings_capture_value(arena, &images);
done:
    bindings_free(&images);
    return result;
}


struct BindingsOwners {
    _Atomic size_t references;
    size_t count;
    CettaBindingsValue *values[];
};

void bindings_owners_retain(BindingsOwners *owners) {
    if (owners) {
        size_t previous = atomic_fetch_add_explicit(&owners->references, 1u, memory_order_relaxed);
        assert(previous > 0u && previous < SIZE_MAX);
    }
}

void bindings_owners_release(BindingsOwners *owners) {
    if (!owners) return;
    size_t previous = atomic_fetch_sub_explicit(&owners->references, 1u, memory_order_acq_rel);
    assert(previous > 0u);
    if (previous != 1u) return;
    for (size_t i = 0; i < owners->count; i++)
        owners->values[i]->release(owners->values[i]);
    free(owners);
}

static bool bindings_retain_value_owner(Bindings *bindings, CettaBindingsValue *value) {
    BindingsOwners *old = bindings->owners;
    size_t count = old ? old->count : 0u;
    for (size_t i = 0; i < count; i++)
        if (old->values[i] == value) return true;
    BindingsOwners *next = cetta_malloc(sizeof(*next) + (count + 1u) * sizeof(value));
    if (!next) return false;
    next->references = 1u;
    next->count = count + 1u;
    for (size_t i = 0; i < count; i++) {
        next->values[i] = old->values[i];
        next->values[i]->retain(next->values[i]);
    }
    next->values[count] = value;
    value->retain(value);
    bindings->owners = next;
    bindings_owners_release(old);
    return true;
}

/* False when an owner could not be retained: the destination then holds its
 * own owners and possibly some of the source's, and its holder discards it
 * or rolls it back. */
bool bindings_inherit_owners(Bindings *destination, const Bindings *source) {
    if (!source || !source->owners || destination->owners == source->owners) return true;
    if (!destination->owners) {
        destination->owners = source->owners;
        bindings_owners_retain(destination->owners);
        return true;
    }
    for (size_t i = 0; i < source->owners->count; i++)
        if (!bindings_retain_value_owner(destination, source->owners->values[i])) return false;
    return true;
}

typedef struct {
    CettaBindingsValue value;
    _Atomic size_t references;
    Arena syntax;
    Bindings bindings;
} CapturedBindings;

static void captured_bindings_retain(void *raw) {
    CapturedBindings *captured = raw;
    size_t previous = atomic_fetch_add_explicit(&captured->references, 1u, memory_order_relaxed);
    assert(previous > 0u && previous < SIZE_MAX);
}

static void captured_bindings_release(void *raw) {
    CapturedBindings *captured = raw;
    size_t previous = atomic_fetch_sub_explicit(&captured->references, 1u, memory_order_acq_rel);
    assert(previous > 0u);
    if (previous != 1u) return;
    free((void *)captured->value.support);
    bindings_free(&captured->bindings);
    arena_free(&captured->syntax);
    free(captured);
}

static void captured_bindings_storage(const void *raw, CettaStorageCensus *census) {
    const CapturedBindings *captured = raw;
    if (!cetta_storage_object(census, captured, sizeof(*captured), CETTA_STORAGE_BLOCK)) return;
    cetta_storage_array(census, captured->value.support, captured->value.support_count, sizeof(VarId), 0u);
    arena_storage_census(&captured->syntax, census);
    bindings_storage_census(&captured->bindings, census);
}

static Atom *captured_bindings_observe(
        Arena *arena, const CettaBindingsValue *value) {
    const CapturedBindings *captured = (const CapturedBindings *)value;
    return bindings_to_atom(arena, &captured->bindings);
}

static bool captured_bindings_equal(
        const CettaBindingsValue *left, const CettaBindingsValue *right) {
    if (right->equal != captured_bindings_equal) return false;
    CapturedBindings *a = (CapturedBindings *)left;
    CapturedBindings *b = (CapturedBindings *)right;
    return bindings_eq(&a->bindings, &b->bindings);
}

static Atom *captured_bindings_apply(Arena *arena,
        const CettaBindingsValue *value, Atom *term) {
    CapturedBindings *captured = (CapturedBindings *)value;
    Atom *applied = bindings_apply_graph(&captured->bindings, arena, term);
    /* Application must outlive the saved substitution which supplied leaves. */
    return applied ? atom_deep_copy(arena, applied) : NULL;
}

Atom *bindings_capture_value(Arena *arena, const Bindings *bindings) {
    CapturedBindings *captured = cetta_malloc(sizeof(*captured));
    if (!captured) return NULL;
    *captured = (CapturedBindings){
        .value = {
            .retain = captured_bindings_retain,
            .release = captured_bindings_release,
            .observe = captured_bindings_observe,
            .equal = captured_bindings_equal,
            .storage = captured_bindings_storage,
            .apply = captured_bindings_apply,
        },
        .references = 1u,
    };
    arena_init_detached(&captured->syntax);
    bool cloned = bindings_clone(&captured->bindings, bindings);
    /* A place in a shared computation belongs to the call still reading it.
     * The saved value drops it: a later demand then answers for itself. */
    if (cloned && prime_need_reader_context_can_promote(
            bindings_reader_context_view(&captured->bindings),
            bindings_need_view(&captured->bindings), &captured->syntax) != CETTA_MATCH_MATCHED)
        bindings_reader_context_set(&captured->bindings, NULL);
    if (!cloned ||
        !bindings_promote_atoms_to_arena(&captured->bindings, &captured->syntax)) {
        captured_bindings_release(captured);
        return NULL;
    }
    /* Promotion closes every atom graph in this image over its own arena.
     * Retain nested saved values through that arena, not obsolete ancestor
     * snapshots whose atoms have just been copied. */
    bindings_owners_release(captured->bindings.owners);
    captured->bindings.owners = NULL;
    VarId *support = NULL;
    if (!bindings_collect_support(&captured->bindings, &support,
                                   &captured->value.support_count)) {
        captured_bindings_release(captured);
        return NULL;
    }
    captured->value.support = support;
    Atom *result = atom_bindings_value(arena, &captured->value);
    captured_bindings_release(captured);
    return result;
}

bool bindings_restore_captured_value(const Atom *atom, Bindings *out) {
    if (!atom || atom->kind != ATOM_GROUNDED ||
        atom->ground.gkind != GV_BINDINGS || !atom->ground.ptr)
        return false;
    const CapturedBindings *captured = atom->ground.ptr;
    if (captured->value.retain != captured_bindings_retain) return false;
    if (!bindings_clone(out, &captured->bindings)) return false;
    if (!bindings_retain_value_owner(out, (CettaBindingsValue *)&captured->value)) {
        bindings_free(out); return false;
    }
    return true;
}

Atom *bindings_apply_saved(Arena *arena, const Atom *atom, Atom *term) {
    if (!arena || !term || !atom || atom->kind != ATOM_GROUNDED ||
        atom->ground.gkind != GV_BINDINGS || !atom->ground.ptr) return NULL;
    const CettaBindingsValue *value = atom->ground.ptr;
    return value->apply ? value->apply(arena, value, term) : NULL;
}

typedef struct {
    CettaBindingsValue value;
    size_t references;
    Arena syntax;
    CettaVarMap mapping;
    Atom **variables;
} CapturedRenaming;

static void captured_renaming_retain(void *raw) {
    CapturedRenaming *renaming = raw;
    assert(renaming->references < SIZE_MAX);
    ++renaming->references;
}

static void captured_renaming_release(void *raw) {
    CapturedRenaming *renaming = raw;
    if (--renaming->references) return;
    free((void *)renaming->value.support);
    cetta_var_map_free(&renaming->mapping);
    arena_free(&renaming->syntax);
    free(renaming);
}

static Atom *captured_renaming_observe(Arena *arena, const CettaBindingsValue *value) {
    const CapturedRenaming *renaming = (const CapturedRenaming *)value;
    uint32_t count = renaming->mapping.len;
    Atom **pairs = count ? arena_alloc(arena, sizeof(*pairs) * count) : NULL;
    for (uint32_t i = 0u; i < count; ++i)
        pairs[i] = atom_expr2(arena, atom_deep_copy(arena, renaming->variables[i]),
            atom_deep_copy(arena, renaming->mapping.items[i].mapped_var));
    return atom_expr2(arena, atom_symbol(arena, "pat:renaming"),
                       atom_expr(arena, pairs, count));
}

static bool captured_renaming_equal(const CettaBindingsValue *left,
                                    const CettaBindingsValue *right) {
    if (right->equal != captured_renaming_equal) return false;
    const CapturedRenaming *a = (const CapturedRenaming *)left;
    const CapturedRenaming *b = (const CapturedRenaming *)right;
    if (a->mapping.len != b->mapping.len) return false;
    for (uint32_t i = 0u; i < a->mapping.len; ++i) {
        const CettaVarMapEntry *entry = &a->mapping.items[i];
        Atom *other = cetta_var_map_lookup(&b->mapping, entry->source_id);
        if (!other || !var_id_eq(other->var_id, entry->mapped_var->var_id)) return false;
    }
    return true;
}

static Atom *captured_renaming_variable(Arena *arena, Atom *variable, void *raw) {
    const CapturedRenaming *renaming = raw;
    Atom *mapped = cetta_var_map_lookup(&renaming->mapping, variable->var_id);
    return atom_deep_copy(arena, mapped ? mapped : variable);
}

static Atom *captured_renaming_apply(Arena *arena, const CettaBindingsValue *value,
                                    Atom *term) {
    return cetta_atom_rewrite_vars(arena, term, captured_renaming_variable,
                                   (void *)value, false);
}

Atom *bindings_capture_renaming(Arena *arena, Atom *const *variables,
                                Atom *const *values, size_t count) {
    if (!arena || (count && (!variables || !values)) || count > UINT32_MAX ||
        count > SIZE_MAX / (2u * sizeof(VarId)) ||
        count > SIZE_MAX / sizeof(Atom *)) return NULL;
    CapturedRenaming *renaming = cetta_malloc(sizeof(*renaming));
    *renaming = (CapturedRenaming){
        .value = {.retain = captured_renaming_retain,
                  .release = captured_renaming_release,
                  .observe = captured_renaming_observe,
                  .equal = captured_renaming_equal,
                  .apply = captured_renaming_apply},
        .references = 1u,
    };
    arena_init_detached(&renaming->syntax);
    cetta_var_map_init(&renaming->mapping);
    renaming->variables = count
        ? arena_alloc(&renaming->syntax, count * sizeof(*renaming->variables)) : NULL;
    VarId *support = count ? cetta_malloc(count * 2u * sizeof(*support)) : NULL;
    renaming->value.support = support;
    CettaVarMap inverse;
    cetta_var_map_init(&inverse);
    Atom *result = NULL;
    for (size_t i = 0u; i < count; ++i) {
        if (!variables[i] || variables[i]->kind != ATOM_VAR ||
            !values[i] || values[i]->kind != ATOM_VAR ||
            cetta_var_map_lookup(&renaming->mapping, variables[i]->var_id) ||
            cetta_var_map_lookup(&inverse, values[i]->var_id)) goto done;
        Atom *key = atom_deep_copy(&renaming->syntax, variables[i]);
        Atom *value = atom_deep_copy(&renaming->syntax, values[i]);
        if (!key || !value ||
            !cetta_var_map_add(&renaming->mapping, key->var_id, value) ||
            !cetta_var_map_add(&inverse, value->var_id, key)) goto done;
        renaming->variables[i] = key;
        support[renaming->value.support_count++] = key->var_id;
        support[renaming->value.support_count++] = value->var_id;
    }
    result = atom_bindings_value(arena, &renaming->value);
done:
    cetta_var_map_free(&inverse);
    captured_renaming_release(renaming);
    return result;
}

/* A textual key has no authority until it has a unique identity in the
 * receiver. Repeated occurrences of one identity are harmless; two identities
 * with one spelling are ambiguous, even if their current values coincide. */
typedef struct {
    SymbolId spelling;
    VarId id;
    CettaFrameIdentity epoch;
    bool ambiguous;
} ScopedName;

static bool scoped_name_visit(const Atom *atom, void *raw) {
    ScopedName *name = raw;
    if (atom->kind != ATOM_VAR || atom->name_key || atom_symbol_current_id(atom) != name->spelling)
        return false;
    VarId id = !cetta_frame_identity_is_none(name->epoch)
            ? var_epoch_id(atom->var_id, name->epoch) : atom->var_id;
    if (!var_id_is_none(name->id) && !var_id_eq(name->id, id)) name->ambiguous = true;
    name->id = id;
    return name->ambiguous;
}

static bool scoped_name_resolve(SymbolId spelling, const Atom *scope,
                                const Bindings *receiver, VarId *out) {
    ScopedName name = {.spelling = spelling, .id = VAR_ID_NONE};
    if (scope) atom_tree_any(scope, scoped_name_visit, &name);
    BindingsIterator iterator = {.bindings = receiver};
    Binding binding;
    while (!name.ambiguous && bindings_iterator_next(&iterator, &binding)) {
        if (!binding.name_key && binding.spelling == spelling) {
            if (!var_id_is_none(name.id) && !var_id_eq(name.id, binding.var_id)) name.ambiguous = true;
            name.id = binding.var_id;
        }
        name.epoch = binding_value_is_contextual(binding.value)
            ? binding_value_epoch(binding.value) : CETTA_FRAME_IDENTITY_NONE;
        atom_tree_any(binding.value.skeleton, scoped_name_visit, &name);
    }
    if (name.ambiguous || var_id_is_none(name.id)) return false;
    *out = name.id;
    return true;
}

bool bindings_from_atom_scoped(Atom *atom, const Atom *scope,
                               const Bindings *receiver, Bindings *out) {
    bindings_init(out);
    if (!atom) return false;
    if (atom->kind == ATOM_GROUNDED && atom->ground.gkind == GV_BINDINGS)
        return bindings_restore_captured_value(atom, out);
    if (atom->kind != ATOM_EXPR || atom->expr.len != 3u ||
        !atom_is_symbol_id(atom->expr.elems[0], g_builtin_syms.bindings)) return false;
    Atom *assigns = atom->expr.elems[1], *equalities = atom->expr.elems[2];
    if (assigns->kind != ATOM_EXPR || equalities->kind != ATOM_EXPR) return false;
    for (CettaExprIndex i = 0; i < assigns->expr.len; i++) {
        Atom *assignment = assigns->expr.elems[i];
        if (assignment->kind != ATOM_EXPR || assignment->expr.len != 2u) goto fail;
        Atom *key = assignment->expr.elems[0], *value = assignment->expr.elems[1];
        if (key->kind == ATOM_VAR) {
            if (!bindings_add_var(out, key, value)) goto fail;
        } else if (key->kind == ATOM_SYMBOL) {
            VarId id;
            if (!scoped_name_resolve(atom_symbol_current_id(key), scope, receiver, &id) ||
                !bindings_add_id(out, id, atom_symbol_current_id(key), value)) goto fail;
        } else goto fail;
    }
    for (CettaExprIndex i = 0; i < equalities->expr.len; i++) {
        Atom *pair = equalities->expr.elems[i];
        if (pair->kind != ATOM_EXPR || pair->expr.len != 2u ||
            !bindings_add_constraint(out, pair->expr.elems[0], pair->expr.elems[1])) goto fail;
    }
    if (bindings_has_loop(out)) goto fail;
    return true;
fail:
    bindings_free(out);
    return false;
}

bool bindings_from_atom(Atom *atom, Bindings *out) {
    return bindings_from_atom_scoped(atom, NULL, NULL, out);
}


void bindings_owners_storage_census(const BindingsOwners *owners, CettaStorageCensus *census) {
    if (!owners || !cetta_storage_array(census, owners, owners->count,
            sizeof(*owners->values), sizeof(*owners))) return;
    for (size_t i = 0; i < owners->count; i++) {
        const CettaBindingsValue *value = owners->values[i];
        if (value->storage) value->storage(value, census);
        else cetta_storage_refuse(census, "OpaqueCapturedBindings");
    }
}

static bool owned_syntax_span_array(const BindingsOwnedSyntaxVisitor *visitor,
        const void *pointer, size_t count, size_t width, void *context) {
    if (!count) return true;
    return pointer && width && count <= SIZE_MAX / width &&
        visitor->span(pointer, count * width, context);
}

bool bindings_owners_visit_values(const BindingsOwners *owners,
        bool (*span)(const void *, size_t, void *),
        bool (*provider)(const CettaBindingsValue *, void *), void *context) {
    if (!span || !provider) return false;
    if (!owners) return true;
    if (!span(owners, sizeof(*owners), context) ||
        !atomic_load_explicit(&owners->references, memory_order_acquire) ||
        owners->count > (SIZE_MAX - sizeof(*owners)) / sizeof(*owners->values) ||
        !span(owners, sizeof(*owners) + owners->count * sizeof(*owners->values), context))
        return false;
    for (size_t i = 0u; i < owners->count; i++)
        if (!owners->values[i] || !provider(owners->values[i], context)) return false;
    return true;
}

bool bindings_value_visit_owned_syntax(const CettaBindingsValue *value,
        const BindingsOwnedSyntaxVisitor *visitor, void *context) {
    if (!value || !visitor || !visitor->span || !visitor->arena ||
        !visitor->bindings || !visitor->atom ||
        !visitor->span(value, sizeof(*value), context)) return false;
    bool captured = value->retain == captured_bindings_retain &&
        value->release == captured_bindings_release &&
        value->observe == captured_bindings_observe &&
        value->equal == captured_bindings_equal &&
        value->apply == captured_bindings_apply &&
        value->storage == captured_bindings_storage;
    bool renamed = value->retain == captured_renaming_retain &&
        value->release == captured_renaming_release &&
        value->observe == captured_renaming_observe &&
        value->equal == captured_renaming_equal &&
        value->apply == captured_renaming_apply && !value->storage;
    if (!captured && !renamed) return false;
    if (!owned_syntax_span_array(visitor, value->support, value->support_count,
                                 sizeof(*value->support), context)) return false;
    if (captured) {
        const CapturedBindings *owner = (const CapturedBindings *)value;
        return visitor->span(owner, sizeof(*owner), context) &&
            atomic_load_explicit(&owner->references, memory_order_acquire) > 0u &&
            visitor->arena(&owner->syntax, context) &&
            visitor->bindings(&owner->bindings, context);
    }
    const CapturedRenaming *owner = (const CapturedRenaming *)value;
    const CettaVarMap *map = &owner->mapping;
    if (!visitor->span(owner, sizeof(*owner), context) || !owner->references ||
        map->len > map->cap || map->len > SIZE_MAX / 2u ||
        value->support_count != 2u * (size_t)map->len ||
        map->index.used > map->index.cap ||
        !owned_syntax_span_array(visitor, map->items, map->cap,
                                 sizeof(*map->items), context) ||
        !owned_syntax_span_array(visitor, map->index.slots, map->index.cap,
                                 sizeof(*map->index.slots), context) ||
        !owned_syntax_span_array(visitor, owner->variables, map->len,
                                 sizeof(*owner->variables), context) ||
        !visitor->arena(&owner->syntax, context)) return false;
    for (uint32_t i = 0u; i < map->len; i++)
        if (!owner->variables[i] || !map->items[i].mapped_var ||
            !visitor->atom(owner->variables[i], context) ||
            !visitor->atom(map->items[i].mapped_var, context)) return false;
    return true;
}
