#include "term_canon.h"
#include "generated/cetta_execution_contracts.generated.h"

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

/* What a name stands for at this point of the walk. */
typedef struct {
    VarId id;
    size_t let;      /* the let that binds it here, zero: none does */
    Atom *variable;  /* that let's variable */
} LetName;

typedef struct {
    size_t name;
    LetName outer;
} LetNameChange;

/* The value of a let belongs to the scope around it, so it is walked before
 * the names are bound, and the body after. */
typedef enum {
    LET_NAMES_CODE,
    LET_NAMES_PATTERN,
    LET_NAMES_BUILD,
    LET_NAMES_LEAVE,
} LetNamesStep;

typedef struct {
    LetNamesStep step;
    Atom *term;
    size_t let;   /* PATTERN: whose. LEAVE: how many changes stay */
    Atom **out;
    Atom **parts; /* BUILD */
} LetNamesTask;

typedef struct {
    Arena *dst;
    CettaVarIndex index;
    LetName *names;
    LetNameChange *changes;
    LetNamesTask *tasks;
    size_t name_len, name_cap, change_len, change_cap, task_len, task_cap, lets;
    bool failed;
} LetNames;

static bool let_names_reserve(LetNames *s, void **items, size_t *cap, size_t needed,
                              size_t width) {
    if (needed <= *cap) return true;
    size_t next = *cap ? *cap : 16u;
    while (next < needed) next = next > SIZE_MAX / 2u ? needed : next * 2u;
    void *grown = next > SIZE_MAX / width ? NULL
        : *items ? cetta_realloc(*items, next * width) : cetta_malloc(next * width);
    if (!grown) {
        s->failed = true;
        return false;
    }
    *items = grown;
    *cap = next;
    return true;
}

static void let_names_push(LetNames *s, LetNamesTask task) {
    if (let_names_reserve(s, (void **)&s->tasks, &s->task_cap, s->task_len + 1u,
                          sizeof(*s->tasks)))
        s->tasks[s->task_len++] = task;
}

static Atom *let_names_variable(LetNames *s, Atom *variable, size_t let) {
    size_t at = cetta_var_index_find_records(&s->index, s->names, sizeof(*s->names),
                                             s->name_len, variable->var_id);
    bool known = at != SIZE_MAX;
    if (!let) return known && s->names[at].let ? s->names[at].variable : variable;
    if (!known) {
        if (!let_names_reserve(s, (void **)&s->names, &s->name_cap, s->name_len + 1u,
                               sizeof(*s->names))) return variable;
        at = s->name_len++;
        s->names[at] = (LetName){.id = variable->var_id};
        if (!cetta_var_index_note_records(&s->index, s->names, sizeof(*s->names), s->name_len))
            s->failed = true;
    }
    if (s->names[at].let == let) return s->names[at].variable;
    Atom *own = atom_var_like(s->dst, variable, fresh_var_id());
    if (!own || !let_names_reserve(s, (void **)&s->changes, &s->change_cap, s->change_len + 1u,
                                   sizeof(*s->changes))) {
        s->failed = true;
        return variable;
    }
    s->changes[s->change_len++] = (LetNameChange){at, s->names[at]};
    s->names[at].let = let;
    s->names[at].variable = own;
    return own;
}

/* Walk the parts of TERM, then put it together at OUT. The caller pushes the
 * tasks for the parts, the last one to be done first. */
static Atom **let_names_open(LetNames *s, Atom *term, Atom **out) {
    Atom **parts = arena_alloc(s->dst, sizeof(*parts) * term->expr.len);
    if (parts) memcpy(parts, term->expr.elems, sizeof(*parts) * term->expr.len);
    else s->failed = true;
    let_names_push(s, (LetNamesTask){LET_NAMES_BUILD, term, 0u, out, parts});
    return s->failed ? NULL : parts;
}

static void let_names_part(LetNames *s, LetNamesStep step, Atom **parts, CettaExprIndex i,
                           size_t let) {
    let_names_push(s, (LetNamesTask){step, parts[i], let, &parts[i], NULL});
}

static void let_names_expression(LetNames *s, LetNamesTask task) {
    Atom *term = task.term, **parts = let_names_open(s, term, task.out);
    if (!parts) return;
    CettaControlOperationPlan plan = {0};
    if (task.step == LET_NAMES_CODE)
        cetta_control_operation_decode(atom_head_symbol_id(term), term->expr.len - 1u,
                                       &plan, &g_builtin_syms);
    bool one = plan.operation == CETTA_CONTROL_SEQUENCE;
    Atom **many = plan.operation == CETTA_CONTROL_SEQUENCE_MANY &&
        parts[plan.source + 1u]->kind == ATOM_EXPR ? &parts[plan.source + 1u] : NULL;
    if (!one && !many) {
        for (CettaExprIndex i = term->expr.len; i-- > 0u;)
            let_names_part(s, task.step, parts, i, task.let);
        return;
    }
    let_names_push(s, (LetNamesTask){LET_NAMES_LEAVE, NULL, s->change_len, NULL, NULL});
    let_names_part(s, LET_NAMES_CODE, parts, plan.last + 1u, 0u);
    if (one) {
        let_names_part(s, LET_NAMES_PATTERN, parts, plan.first + 1u, ++s->lets);
        let_names_part(s, LET_NAMES_CODE, parts, plan.source + 1u, 0u);
        return;
    }
    CettaExprIndex count = (*many)->expr.len;
    Atom **pairs = let_names_open(s, *many, many);
    for (CettaExprIndex i = count; pairs && i-- > 0u;) {
        if (pairs[i]->kind != ATOM_EXPR || pairs[i]->expr.len != 2u) {
            let_names_part(s, LET_NAMES_CODE, pairs, i, 0u);
            continue;
        }
        Atom **pair = let_names_open(s, pairs[i], &pairs[i]);
        if (!pair) return;
        let_names_part(s, LET_NAMES_PATTERN, pair, 0u, ++s->lets);
        let_names_part(s, LET_NAMES_CODE, pair, 1u, 0u);
    }
}

static bool let_names_bound(const Atom *term, void *context) {
    (void)context;
    CettaControlOperationPlan plan = {0};
    return term->kind == ATOM_EXPR && term->expr.len &&
        cetta_control_operation_decode(atom_head_symbol_id(term), term->expr.len - 1u,
                                       &plan, &g_builtin_syms) &&
        (plan.operation == CETTA_CONTROL_SEQUENCE ||
         plan.operation == CETTA_CONTROL_SEQUENCE_MANY);
}

Atom *cetta_scope_let_names(Arena *dst, Atom *code) {
    if (!dst || !code) return NULL;
    if (!atom_graph_any_pruned(code, let_names_bound, atom_is_closed, NULL)) return code;
    LetNames s = {.dst = dst};
    cetta_var_index_init(&s.index);
    Atom *scoped = code;
    let_names_push(&s, (LetNamesTask){LET_NAMES_CODE, code, 0u, &scoped, NULL});
    while (s.task_len && !s.failed) {
        LetNamesTask task = s.tasks[--s.task_len];
        Atom *term = task.term;
        if (task.step == LET_NAMES_LEAVE) {
            while (s.change_len > task.let) {
                LetNameChange change = s.changes[--s.change_len];
                s.names[change.name] = change.outer;
            }
        } else if (task.step == LET_NAMES_BUILD) {
            if (memcmp(task.parts, term->expr.elems, sizeof(*task.parts) * term->expr.len))
                *task.out = atom_expr(dst, task.parts, term->expr.len);
            s.failed |= !*task.out;
        } else if (term->kind == ATOM_VAR) {
            *task.out = let_names_variable(&s, term, task.let);
        } else if (term->kind == ATOM_EXPR && atom_has_vars(term)) {
            let_names_expression(&s, task);
        }
    }
    cetta_var_index_free(&s.index);
    free(s.names);
    free(s.changes);
    free(s.tasks);
    return s.failed ? NULL : scoped;
}
