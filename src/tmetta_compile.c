#define _POSIX_C_SOURCE 200809L
#include "tmetta_internal.h"
#include "relay.h"
#include "relay_type.h"
#include "atom_blob.h"
#ifndef CETTA_NO_STDLIB
#include "relay_basis_blob.h"
#endif
#include <stdlib.h>
#include <string.h>

TmDemand tm_type_demand(const Atom *type) {
    if (!type || tm_named(type, "Undefined") || tm_named(type, "%Undefined%"))
        return TM_DEMAND_DEFAULT;
    if (tm_named(type, "Atom") || tm_named(type, "Code") ||
        (type->kind == ATOM_EXPR && type->expr.len == 2u &&
            tm_named(type->expr.elems[0], "Code")))
        return TM_DEMAND_HELD;
    return TM_DEMAND_VALUE;
}

const TmDeclaration *tm_declaration(const TmProgram *program, const Atom *head) {
    uint32_t index;
    return head && head->kind == ATOM_SYMBOL &&
        cetta_u64_index_find(&program->declaration_index, atom_symbol_current_id(head), &index) ?
        &program->declarations[index] : NULL;
}

SymbolId tm_equation_head(const Atom *term) {
    const Atom *head = term->kind == ATOM_EXPR && term->expr.len ? term->expr.elems[0] : term;
    /* ABT presentation and contextual substitution can change the root. */
    return head->kind == ATOM_SYMBOL && !tm_named(head, "ABTBind") && !tm_named(head, "ctx") ?
        atom_symbol_current_id(head) : SYMBOL_ID_NONE;
}

static int compare_equation_keys(const void *left, const void *right) {
    const TmEquationKey *a = left, *b = right;
    if (a->head != b->head) return a->head < b->head ? -1 : 1;
    return (a->ordinal > b->ordinal) - (a->ordinal < b->ordinal);
}

static size_t equation_bound(const TmProgram *program, SymbolId head, bool upper) {
    size_t lo = 0, hi = program->len;
    while (lo < hi) {
        size_t mid = lo + (hi - lo) / 2;
        SymbolId key = program->by_head[mid].head;
        if (key < head || (upper && key == head)) lo = mid + 1;
        else hi = mid;
    }
    return lo;
}

void tm_equation_range(const TmProgram *program, SymbolId head, size_t *begin, size_t *end) {
    *begin = equation_bound(program, head, false);
    *end = equation_bound(program, head, true);
}

typedef struct { CettaVarMap names; bool binder; } TmInventory;

static Atom *inventory_variable(Arena *arena, Atom *variable, void *context) {
    (void)arena;
    TmInventory *inventory = context;
    CettaVarMap *map = &inventory->names;
    if (!inventory->binder && !cetta_frame_identity_is_none(variable->var_id.epoch)) return variable;
    if (!cetta_var_map_lookup(map, variable->var_id) &&
        !cetta_var_map_add(map, variable->var_id, variable)) return NULL;
    return variable;
}

static int compare_variables(const void *left, const void *right) {
    return var_id_cmp(((const CettaVarMapEntry *)left)->source_id,
                      ((const CettaVarMapEntry *)right)->source_id);
}

static BindingsFrameSchema *source_schema(Atom *source, TmCode *binder, Arena *owner) {
    Arena scratch;
    arena_init(&scratch);
    TmInventory inventory = {.binder = binder != NULL};
    CettaVarMap *map = &inventory.names;
    cetta_var_map_init(map);
    BindingsFrameSchema *schema = NULL;
    if (!cetta_atom_rewrite_vars(&scratch, source, inventory_variable, &inventory, false)) goto done;
    if (map->len > 1) qsort(map->items, map->len, sizeof *map->items, compare_variables);
    VarId *ids = map->len ? malloc(map->len * sizeof *ids) : NULL;
    Atom **variables = map->len ? malloc(map->len * sizeof *variables) : NULL;
    if (map->len && (!ids || !variables)) { free(ids); free(variables); goto done; }
    if (binder && map->len) {
        binder->bound_names = malloc(map->len * sizeof *binder->bound_names);
        binder->quote_slots = arena_alloc(owner, map->len * sizeof *binder->quote_slots);
        if (!binder->bound_names || !binder->quote_slots) { free(ids); free(variables); goto done; }
    }
    for (uint32_t i = 0; i < map->len; ++i) {
        VarId name = map->items[i].source_id;
        ids[i] = binder ? var_id_from_base((uint64_t)i + 1) : name;
        variables[i] = map->items[i].mapped_var;
        if (binder) {
            variables[i] = atom_var_like(&scratch, variables[i], ids[i]);
            binder->bound_names[i] = name;
            VarId local = cetta_frame_identity_is_none(name.epoch) ? name : fresh_var_id();
            binder->quote_slots[i] = atom_var_with_literal(owner, "local", local);
            if (!variables[i] || !binder->quote_slots[i]) { free(ids); free(variables); goto done; }
        }
    }
    schema = bindings_frame_schema_new_presented(ids, variables, map->len);
    free(ids);
    free(variables);
done:
    cetta_var_map_free(map);
    arena_free(&scratch);
    return schema;
}

BindingsFrameSchema *tm_schema(Atom *source) { return source_schema(source, NULL, NULL); }

/* An equation's frame contains its pattern slots and free logical
 * variables. A spelling local to a let, iteration or case arm is not a
 * second logical variable of the equation. Walk the compiled lexical
 * structure, including let*'s expansion, not a flattened bag of names. */
static bool relay_binds(const TmCode *code, VarId name) {
    uint32_t count = bindings_frame_schema_len(code->schema);
    for (uint32_t i = 0; i < count; ++i)
        if (var_id_eq(code->bound_names[i], name)) return true;
    return false;
}

static bool relay_free_in(const TmCode *code, VarId name) {
    Atom *source = code->source;
    if (!atom_has_vars(source)) return false;
    if (source->kind == ATOM_VAR) return var_id_eq(source->var_id, name);
    if (!code->head) return false;
    if (code->op == TM_LET_STAR)
        return relay_free_in(code->clause_count ? code->clauses[0] : code->children[1], name);
    if (code->op == TM_CASE) {
        if (relay_free_in(code->children[0], name)) return true;
        for (uint32_t i = 0; i < code->clause_count; ++i) {
            TmCode *arm = code->clauses[i];
            if (!relay_binds(arm, name) && relay_free_in(arm->children[2], name))
                return true;
        }
        return false;
    }
    /* A contextual operand can be read as a single binding problem. */
    if (code->contextual) return true;
    if (relay_free_in(code->head, name)) return true;
    for (uint32_t i = 1; i <= code->arity; ++i) {
        if (i == code->binding || (code->op == TM_FOLDL && i == 4)) continue;
        if (i == code->arity && code->binding && relay_binds(code, name)) continue;
        if (relay_free_in(code->children[i - 1], name)) return true;
    }
    return false;
}

static BindingsFrameSchema *equation_schema(Atom *source, TmCode *body, bool relay) {
    BindingsFrameSchema *whole = tm_schema(source);
    if (!whole || !relay || !body->lexical) return whole;
    BindingsFrameSchema *pattern = tm_schema(source->expr.elems[1]);
    if (!pattern) { bindings_frame_schema_release(whole); return NULL; }
    const VarId *ids = bindings_frame_schema_source_ids(whole);
    uint32_t count = bindings_frame_schema_len(whole);
    for (uint32_t i = 0; i < count; ++i) {
        uint32_t slot;
        if (!bindings_frame_schema_find_slot(pattern, ids[i], &slot) &&
            relay_free_in(body, ids[i])) {
            bindings_frame_schema_release(pattern);
            return whole;
        }
    }
    bindings_frame_schema_release(whole);
    return pattern;
}

/* The allocation list owns code. This index borrows entries, including
 * in-progress nodes so that a back edge still rejects a cyclic input.
 * The key is object identity, not equality of terms or variable names. */
static TmCode **source_slot(TmCode **slots, size_t capacity, const Atom *source) {
    uintptr_t h = (uintptr_t)source >> 3;
    h ^= h >> 17;
    h *= (uintptr_t)0xed5ad4bbu;
    h ^= h >> 11;
    size_t i = h & (capacity - 1);
    while (slots[i] && slots[i]->source != source)
        i = (i + 1) & (capacity - 1);
    return slots + i;
}

static void release_code_index(TmProgram *program) {
    free(program->code_by_source);
    program->code_by_source = NULL;
    program->code_capacity = 0;
}

static bool index_code(TmProgram *program) {
    size_t capacity = program->code_capacity ? program->code_capacity : 64;
    while (program->code_count >= capacity - capacity / 4) {
        if (capacity > SIZE_MAX / 2) return false;
        capacity *= 2;
    }
    if (capacity > SIZE_MAX / sizeof(TmCode *)) return false;
    TmCode **slots = calloc(capacity, sizeof *slots);
    if (!slots) return false;
    for (TmCode *p = program->allocated; p; p = p->allocated_next)
        *source_slot(slots, capacity, p->source) = p;
    release_code_index(program);
    program->code_by_source = slots;
    program->code_capacity = capacity;
    return true;
}

/* The source judgment is available without building an execution tree.
 * In particular, a plan reader may not interpret special forms as calls. */
TmOpcode tm_expression_opcode(const Atom *source, bool relay) {
    if (!source || source->kind != ATOM_EXPR || !source->expr.len ||
        atom_is_list_form(source)) return TM_DATA;
    Atom **items = source->expr.elems;
    if (tm_named(items[0], "ctx") || tm_named(items[0], "Contextual")) return TM_DATA;
    uint64_t n = source->expr.len - 1;
    if (n == 1 && (tm_named(items[0], "hold") || tm_named(items[0], "quote"))) return TM_HOLD;
    if (n == 1 && tm_named(items[0], "copy_term")) return TM_COPY_TERM;
    if (n == 1 && (tm_named(items[0], "run") || tm_named(items[0], "eval"))) return TM_RUN;
    if (n == 1 && (tm_named(items[0], "collapse") || tm_named(items[0], "reify"))) return TM_COLLECT;
    if (n == 1 && (tm_named(items[0], "reflect") || tm_named(items[0], "superpose"))) {
        return TM_REFLECT;
    }
    if ((n == 1 || n == 2) && tm_named(items[0], "serialize")) {
        return TM_SERIALIZE;
    }
    if (n == 1 && (tm_named(items[0], "count") || tm_named(items[0], "size"))) return TM_COUNT;
    if (n == 1 && (tm_named(items[0], "is-empty") || tm_named(items[0], "empty?"))) return TM_EMPTY;
    if (n == 3 && tm_named(items[0], "fold-space")) return TM_FOLD;
    if (n == 1 && tm_named(items[0], "delay")) return TM_DELAY;
    if (n == 1 && tm_named(items[0], "force")) return TM_FORCE;
    if ((relay || n == 2) && tm_named(items[0], "amb"))
        return n ? TM_CHOICE : TM_FAIL;
    if (relay && n == 2 && tm_named(items[0], "in")) return TM_IN;
    if (!n && (tm_named(items[0], "empty") || tm_named(items[0], "fail"))) return TM_FAIL;
    if (n == 3 && tm_named(items[0], "if")) return TM_IF;
    if (n == 2 && tm_named(items[0], "check")) return TM_CHECK;
    if ((n == 2 || n == 4) && tm_named(items[0], "unify")) return TM_UNIFY;
    if (n == 2 && tm_named(items[0], "==")) return TM_EQUAL;
    if (n == 1 && (tm_named(items[0], "get-type") || tm_named(items[0], "get-metatype")))
        return TM_TYPE;
    if (n == 2 && (tm_named(items[0], "let*") || tm_named(items[0], "case"))) {
        bool sequential = tm_named(items[0], "let*");
        Atom *pairs = items[sequential ? 1 : 2];
        bool valid = pairs->kind == ATOM_EXPR && pairs->expr.len <= UINT32_MAX;
        for (CettaExprIndex i = 0; valid && i < pairs->expr.len; ++i) {
            Atom *pair = pairs->expr.elems[i];
            valid = pair->kind == ATOM_EXPR && pair->expr.len == 2;
        }
        if (valid) return sequential ? TM_LET_STAR : TM_CASE;
    }
    if (n == 3 && (tm_named(items[0], "let") || tm_named(items[0], "chain") || tm_named(items[0], "delay")))
        return tm_named(items[0], "delay") ? TM_DELAY : TM_LET;
    if (n == 2 && tm_named(items[0], "new")) return TM_NEW;
    if ((n == 3 && tm_named(items[0], "match")) || (n == 1 && tm_named(items[0], "get-atoms")))
        return TM_MATCH;
    if (tm_named(items[0], "transform") || tm_named(items[0], "add-atom") ||
        tm_named(items[0], "remove-atom") || tm_named(items[0], "new-space") ||
        tm_named(items[0], "import!") || tm_named(items[0], "bind!")) return TM_EFFECT;
    if (n == 3 && tm_named(items[0], "map-atom")) return TM_MAP;
    if (n == 3 && tm_named(items[0], "filter-atom")) return TM_FILTER;
    if (n == 5 && tm_named(items[0], "foldl-atom")) return TM_FOLDL;
    return TM_CALL;
}

static TmCode *compile(TmProgram *program, Atom *source) {
    if (!source) return NULL;
    TmCode **slot = NULL;
    if (program->code_count < 32) {
        for (TmCode *old = program->allocated; old; old = old->allocated_next)
            if (old->source == source) return old->compiled ? old : NULL;
    } else {
        size_t cap = program->code_capacity;
        if (program->code_count >= cap - cap / 4 && !index_code(program)) return NULL;
        slot = source_slot(program->code_by_source, program->code_capacity, source);
        if (*slot) return (*slot)->compiled ? *slot : NULL;
    }
    TmCode *code = calloc(1, sizeof *code);
    if (!code) return NULL;
    if (slot) *slot = code;
    ++program->code_count;
    code->allocated_next = program->allocated;
    program->allocated = code;
    code->source = source;
    code->op = TM_DATA;
    if (source->kind == ATOM_SYMBOL) { code->op = TM_CALL; code->compiled = true; return code; }
    if (source->kind != ATOM_EXPR || !source->expr.len) { code->compiled = true; return code; }
    Atom **items = source->expr.elems;
    uint64_t n = source->expr.len - 1;
    if (n >= UINT32_MAX || n > SIZE_MAX / sizeof *code->children) return NULL;
    code->arity = (uint32_t)n;
    code->head = compile(program, items[0]);
    if (!code->head) return NULL;
    code->lexical = code->head->lexical;
    code->contextual = code->head->contextual || tm_named(items[0], "ctx");
    if (n) {
        code->children = calloc((size_t)n, sizeof *code->children);
        if (!code->children) return NULL;
        for (uint32_t i = 0; i < code->arity; ++i) {
            code->children[i] = compile(program, items[i + 1]);
            if (!code->children[i]) return NULL;
            code->lexical |= code->children[i]->lexical;
            code->contextual |= code->children[i]->contextual;
        }
    }
    code->op = tm_expression_opcode(source, program->relay);
    if (code->op == TM_REFLECT) code->superpose = tm_named(items[0], "superpose");
    if (code->op == TM_SERIALIZE)
        code->order = n == 2 && tm_named(items[1], "canonical") ? TM_ORDER_CANONICAL :
            n == 2 && tm_named(items[1], "any") ? TM_ORDER_ANY : TM_ORDER_INVALID;
    if (code->op == TM_LET_STAR || code->op == TM_CASE) {
        bool sequential = code->op == TM_LET_STAR;
        Atom *pairs = items[sequential ? 1 : 2];
        code->lexical = true;
        code->clause_count = (uint32_t)pairs->expr.len;
        if (code->clause_count) {
            code->clauses = arena_alloc(&program->arena, code->clause_count * sizeof *code->clauses);
            if (!code->clauses) return NULL;
        }
        Atom *let = atom_symbol(&program->arena, "let");
        Atom *body = items[2];
        if (!let) return NULL;
        for (uint32_t i = code->clause_count; i; --i) {
            Atom **pair = pairs->expr.elems[i - 1]->expr.elems;
            Atom *fields[] = {let, pair[0], sequential ? pair[1] : items[1],
                              sequential ? body : pair[1]};
            body = atom_expr(&program->arena, fields, 4);
            code->clauses[i - 1] = compile(program, body);
            if (!code->clauses[i - 1]) return NULL;
        }
    }
    if (code->op == TM_LET || (code->op == TM_DELAY && n == 3))
        code->binding = tm_named(items[0], "chain") ? 2 : 1;
    if (code->op == TM_NEW) code->binding = 1;
    if (code->op == TM_MAP || code->op == TM_FILTER) code->binding = 2;
    if (code->op == TM_FOLDL) {
        code->binding = 3;
        code->pattern = atom_expr2(&program->arena, items[3], items[4]);
        if (!code->pattern) return NULL;
    }
    if (code->binding) {
        code->lexical = true;
        if (!code->pattern) code->pattern = items[code->binding];
        code->schema = source_schema(code->pattern, code, &program->arena);
        if (!code->schema) return NULL;
        code->local = program->relay && tm_local_pattern(code->pattern);
    }
    code->compiled = true;
    return code;
}

static void discard_code(TmProgram *program, TmCode *checkpoint) {
    /* A retry rebuilds from the surviving prefix only. */
    release_code_index(program);
    while (program->allocated != checkpoint) {
        TmCode *code = program->allocated;
        program->allocated = code->allocated_next;
        --program->code_count;
        bindings_frame_schema_release(code->schema);
        free(code->bound_names);
        free(code->children);
        free(code);
    }
}

TmCode *tm_compile(TmProgram *program, Atom *source) {
    TmCode *checkpoint = program->allocated;
    TmCode *code = compile(program, source);
    if (!code) discard_code(program, checkpoint);
    return code;
}

void tm_program_dispose(TmProgram *program) {
    tm_relay_image_drop(program->auto_method);
    if (program->math_declarations)
        relay_admission_free(atomic_load_explicit(&program->math_admission, memory_order_acquire));
    discard_code(program, NULL);
    for (size_t i = 0; i < program->len; ++i)
        bindings_frame_schema_release(program->equations[i].schema);
    free(program->equations);
    free(program->by_head);
    for (uint32_t i = 0; i < program->declaration_count; ++i)
        bindings_frame_schema_release(program->declarations[i].schema);
    free(program->declarations);
    cetta_u64_index_free(&program->declaration_index);
    abt_signature_free(&program->binders);
    abt_signature_free(&program->mixed);
    arena_free(&program->arena);
}

static void free_program(TmProgram *program) {
    tm_program_dispose(program);
    free(program);
}

void tm_program_retain(TmProgram *program) {
    atomic_fetch_add_explicit(&program->refs, 1, memory_order_relaxed);
}

void tm_program_release(TmProgram *program) {
    if (program && atomic_fetch_sub_explicit(&program->refs, 1, memory_order_acq_rel) == 1)
        free_program(program);
}

void cetta_tmetta_runtime_free(struct CettaTmettaRuntime *runtime) {
    if (!runtime) return;
    tm_program_release(runtime->cached_program);
    tm_program_release(runtime->previous_program);
    bindings_free(&runtime->captures);
    for (uint32_t k = 0; k < runtime->slot_schema_cap; ++k)
        bindings_frame_schema_release(runtime->slot_schemas[k]);
    free(runtime->slot_schemas);
    arena_free(&runtime->knowledge);
    cetta_frame_identity_scope_clear(&runtime->capture_scope);
    pthread_mutex_destroy(&runtime->mutex);
    free(runtime);
}

struct CettaTmettaRuntime *tm_runtime(CettaLibraryContext *context) {
    if (!context->nik_runtime_mutex_ready || pthread_mutex_lock(&context->nik_runtime_mutex)) return NULL;
    if (!context->tmetta_runtime) {
        struct CettaTmettaRuntime *runtime = calloc(1, sizeof *runtime);
        pthread_mutexattr_t attributes;
        bool ready = runtime && pthread_mutexattr_init(&attributes) == 0;
        if (ready) {
            ready = pthread_mutexattr_settype(&attributes, PTHREAD_MUTEX_RECURSIVE) == 0 &&
                pthread_mutex_init(&runtime->mutex, &attributes) == 0;
            pthread_mutexattr_destroy(&attributes);
        }
        if (!ready) { free(runtime); pthread_mutex_unlock(&context->nik_runtime_mutex); return NULL; }
        bindings_init(&runtime->captures);
        if (!arena_try_init_detached(&runtime->knowledge) ||
            !cetta_frame_identity_scope_try(&runtime->capture_scope, &runtime->capture_epoch)) {
            cetta_tmetta_runtime_free(runtime);
            pthread_mutex_unlock(&context->nik_runtime_mutex);
            return NULL;
        }
        context->tmetta_runtime = runtime;
    }
    struct CettaTmettaRuntime *runtime = context->tmetta_runtime;
    pthread_mutex_unlock(&context->nik_runtime_mutex);
    return runtime;
}

static bool admit_declaration(TmProgram *program, Atom *head, Atom *type) {
    if (head->kind != ATOM_SYMBOL || type->kind != ATOM_EXPR || type->expr.len < 2)
        return true;
    bool dependent = program->relay && tm_named(type->expr.elems[0], "Pi");
    if (!dependent && !tm_named(type->expr.elems[0], "->")) return true;
    if (dependent) {
        type = relay_scope(&program->binders, &program->arena, type, &program->error);
        if (!type) return program->error != NULL;
    }
    uint32_t last = UINT32_MAX;
    uint32_t first;
    if (cetta_u64_index_find(&program->declaration_index, atom_symbol_current_id(head), &first)) {
        last = first;
        for (;;) {
            const TmDeclaration *decl = &program->declarations[last];
            if (atom_alpha_eq(decl->type, type)) return true;
            if (decl->next == UINT32_MAX) break;
            last = decl->next;
        }
    }
    uint32_t index = program->declaration_count;
    uint64_t count = type->expr.len - 2;
    if (dependent) {
        count = 0;
        for (Atom *p = type; p->kind == ATOM_EXPR && p->expr.len == 3 &&
                tm_named(p->expr.elems[0], "Pi"); p = p->expr.elems[2]) ++count;
        if (!count) {
            program->error = atom_error(&program->arena, type, atom_symbol(&program->arena, "ExpectedPi"));
            return program->error != NULL;
        }
    }
    if (index == UINT32_MAX || count >= UINT32_MAX || count > SIZE_MAX / sizeof(TmDemand) ||
        (size_t)index >= SIZE_MAX / sizeof(TmDeclaration))
        return false;
    TmDeclaration *declarations = realloc(program->declarations,
        ((size_t)index + 1) * sizeof *declarations);
    if (!declarations) return false;
    program->declarations = declarations;
    program->declaration_count++;
    TmDeclaration *decl = &declarations[index];
    *decl = (TmDeclaration){.type = type, .count = (uint32_t)count,
                            .dependent = dependent, .next = UINT32_MAX};
    if (atom_has_vars(type)) {
        decl->schema = tm_schema(type);
        if (!decl->schema) return false;
    }
    if (count && !program->relay) {
        decl->parameters = arena_alloc(&program->arena, count * sizeof *decl->parameters);
        if (!decl->parameters) return false;
        for (uint32_t i = 0; i < decl->count; ++i)
            decl->parameters[i] = tm_type_demand(type->expr.elems[i + 1]);
    }
    if (last != UINT32_MAX) {
        declarations[last].next = index;
        return true;
    }
    return cetta_u64_index_insert(&program->declaration_index, atom_symbol_current_id(head), index) ==
        CETTA_GSLT_U32_INDEX_INSERTED_V1;
}

static bool scalar_pattern(Atom *left) {
    if (left->kind != ATOM_EXPR || !left->expr.len ||
        tm_equation_head(left) == SYMBOL_ID_NONE)
        return false;
    for (CettaExprIndex i = 1; i < left->expr.len; ++i) {
        Atom *arg = left->expr.elems[i];
        if (arg->kind == ATOM_VAR) {
            if (!cetta_frame_identity_is_none(arg->var_id.epoch)) return false;
        } else if (!tm_scalar_leaf(arg)) {
            return false;
        }
    }
    return true;
}

static bool nonlocal(const Atom *term, void *unused) {
    (void)unused;
    if (term->kind == ATOM_VAR)
        return !cetta_frame_identity_is_none(term->var_id.epoch);
    if (term->kind != ATOM_EXPR || !term->expr.len) return false;
    Atom *head = term->expr.elems[0];
    return tm_named(head, "ctx") || tm_named(head, "capture") || tm_named(head, "ABTBind");
}

/* Whether a pattern can be matched by giving each of its names a value.
 * A contextual term, a capture and unread binder notation need the solver. */
bool tm_local_pattern(const Atom *pattern) {
    bool complete = false;
    return !atom_graph_any_checked(pattern, nonlocal, NULL, NULL, SIZE_MAX, &complete) && complete;
}

/* Resolve a sequential strategy against the fields already admitted by
 * the ABT reader. Resolve after collecting declarations, in either order. */
typedef struct TmFields {
    Atom *head;
    Atom *fields;
    struct TmFields *next;
} TmFields;

static bool remember_fields(Arena *arena, Atom *signature, TmFields **fields) {
    if (!signature) return false;
    bool set = tm_named(signature->expr.elems[0], "AbtSignatures");
    CettaExprLen count = set ? signature->expr.len - 1 : 1;
    for (CettaExprIndex i = 0; i < count; ++i) {
        Atom *decl = set ? signature->expr.elems[i + 1] : signature;
        if (!tm_named(decl->expr.elems[0], "AbtSignature")) continue;
        TmFields *entry = arena_alloc(arena, sizeof *entry);
        if (!entry) return false;
        *entry = (TmFields){decl->expr.elems[1], decl->expr.elems[2], *fields};
        *fields = entry;
    }
    return true;
}

static bool strategy_error(TmProgram *program, TmStrategy *strategy, const char *reason) {
    strategy->error = atom_error(&program->arena, strategy->declaration,
                                 atom_symbol(&program->arena, reason));
    return strategy->error != NULL;
}

static bool resolve_strategy(TmProgram *program, TmStrategy *strategy, TmFields *signatures) {
    for (TmStrategy *prior = strategy->next; prior; prior = prior->next)
        if (strategy->head == prior->head)
            return strategy_error(program, strategy, "AmbiguousStrategy");
    Atom *fields = NULL;
    for (TmFields *entry = signatures; entry; entry = entry->next) {
        if (entry->head->kind != ATOM_SYMBOL || atom_symbol_current_id(entry->head) != strategy->head) continue;
        if (fields) return strategy_error(program, strategy, "AmbiguousConstructor");
        fields = entry->fields;
    }
    if (!fields) return strategy_error(program, strategy, "UnknownConstructor");
    uint32_t arity = (uint32_t)(fields->expr.len - 1);
    const AbtSignatureEntry *binding = abt_signature_lookup(&program->binders, strategy->head, arity);
    if (!binding) return strategy_error(program, strategy, "ExpectedFixedFields");
    Atom *word = strategy->declaration->expr.elems[2];
    strategy->arity = arity;
    if (word->expr.len - 1 > arity) return strategy_error(program, strategy, "InvalidFieldSequence");
    strategy->demanded = (uint32_t)(word->expr.len - 1);
    if (!arity) return true;
    strategy->order = arena_alloc(&program->arena, arity * sizeof *strategy->order);
    bool *seen = arena_alloc(&program->arena, arity * sizeof *seen);
    if (!strategy->order || !seen) return false;
    memset(seen, 0, arity * sizeof *seen);
    for (uint32_t i = 0; i < strategy->demanded; ++i) {
        Atom *field = word->expr.elems[i + 1];
        uint32_t j = 0;
        while (j < arity && !atom_eq(field, fields->expr.elems[j + 1])) ++j;
        if (j == arity) return strategy_error(program, strategy, "UnknownField");
        if (seen[j]) return strategy_error(program, strategy, "RepeatedField");
        if (binding->depths[j]) return strategy_error(program, strategy, "BindingField");
        strategy->order[i] = j;
        seen[j] = true;
    }
    uint32_t next = strategy->demanded;
    for (uint32_t j = 0; j < arity; ++j)
        if (!seen[j]) strategy->order[next++] = j;
    return true;
}

/* The boot image contains declarations, not trusted typing judgments.
 * The ordinary admission pass checks them before any local extension. */
static RelayDeclaration **relay_basis(TmProgram *program) {
#ifdef CETTA_NO_STDLIB
    (void)program;
    return NULL;
#else
    Arena *a = &program->arena;
    AtomBlobStatus status = ATOM_BLOB_OK;
    Atom *forms = atom_blob_decode_single_ground(a, RELAY_BASIS_BLOB,
        RELAY_BASIS_BLOB_LEN, &status);
    if (status != ATOM_BLOB_OK || !forms || forms->kind != ATOM_EXPR || forms->expr.len < 2 ||
        !tm_named(forms->expr.elems[0], "Declarations")) return NULL;
    RelayDeclaration **end = &program->math_declarations;
    for (CettaExprIndex i = 1; i < forms->expr.len; ++i) {
        Atom *d = forms->expr.elems[i];
        if (d->kind != ATOM_EXPR || d->expr.len != 3 || !tm_named(d->expr.elems[0], ":"))
            return NULL;
        *end = arena_alloc(a, sizeof **end);
        if (!*end) return NULL;
        **end = (RelayDeclaration){.name = d->expr.elems[1], .spec = d->expr.elems[2]};
        end = &(*end)->next;
    }
    return end;
#endif
}

TmProgram *tm_program(CettaLibraryContext *context, Space *space) {
    struct CettaTmettaRuntime *runtime = context->tmetta_runtime;
    TmProgram *cached = runtime->cached_program;
    SpaceTheoryToken token = space_theory_token(space);
    bool relay = context->session.language_id == CETTA_LANGUAGE_RELAY;
    if (tm_program_matches(cached, relay, token)) return cached;
    /* A Relay call may enter a working Space and then return to the
     * caller. Keep the two most recent distinct theories across calls.
     * A hit moves ownership; no new reference and no saved call result. */
    TmProgram *previous = runtime->previous_program;
    if (relay && tm_program_matches(previous, relay, token)) {
        runtime->previous_program = cached;
        runtime->cached_program = previous;
        return previous;
    }
    TmProgram *program = calloc(1, sizeof *program);
    if (!program) return NULL;
    program->relay = relay;
    atomic_init(&program->math_admission, NULL);
    atomic_init(&program->refs, 1);
    if (!arena_try_init_detached(&program->arena)) { free(program); return NULL; }
    abt_signature_init(&program->binders);
    uint32_t body_depth[] = {1};
    if (!abt_signature_add_defaults(&program->binders, &program->arena) ||
        !abt_signature_add_fixed(&program->binders,
            symbol_intern_cstr(g_symbols, "lam"), 1, body_depth)) goto fail;
    program->token = token;
    TmFields *fields = NULL;
    RelayDeclaration **family = relay ? relay_basis(program) : &program->math_declarations;
    if (!family) goto fail;
    CettaCount occurrence_count = space_view_length64(space);
    for (CettaIndex i = 0; i < occurrence_count; ++i) {
        Atom *atom = space_view_get_at64(space, i);
        if (!atom || atom->kind != ATOM_EXPR || atom->expr.len != 3 || !tm_named(atom->expr.elems[0], ":")) continue;
        Atom *owned = atom_deep_copy(&program->arena, atom);
        if (!owned) goto fail;
        Atom *type = owned->expr.elems[2];
        Atom *subject = owned->expr.elems[1];
        if (relay && type->kind == ATOM_EXPR && type->expr.len &&
            (tm_named(type->expr.elems[0], "Inductive") ||
             tm_named(type->expr.elems[0], "Definition") ||
             tm_named(type->expr.elems[0], "Opaque"))) {
            *family = arena_alloc(&program->arena, sizeof **family);
            if (!*family) goto fail;
            **family = (RelayDeclaration){.name = subject, .spec = type};
            family = &(*family)->next;
        }
        if (!admit_declaration(program, subject, type)) goto fail;
        if (subject->kind == ATOM_EXPR && subject->expr.len == 2 &&
            tm_named(subject->expr.elems[0], "Strategy") &&
            subject->expr.elems[1]->kind == ATOM_SYMBOL &&
            type->kind == ATOM_EXPR && type->expr.len && tm_named(type->expr.elems[0], "seq")) {
            TmStrategy *strategy = arena_alloc(&program->arena, sizeof *strategy);
            if (!strategy) goto fail;
            *strategy = (TmStrategy){.head = atom_symbol_current_id(subject->expr.elems[1]),
                .declaration = owned, .next = program->strategies};
            program->strategies = strategy;
        }
        if (type->kind == ATOM_EXPR && type->expr.len &&
            (tm_named(type->expr.elems[0], "AbtSignature") || tm_named(type->expr.elems[0], "AbtSignatures"))) {
            bool set = tm_named(type->expr.elems[0], "AbtSignatures");
            if (!(set ? abt_signature_add_set(&program->binders, type) :
                    abt_signature_add_decl(&program->binders, type))) {
                program->error = atom_error(&program->arena, owned,
                    atom_symbol(&program->arena, "InvalidBindingSignature"));
                if (!program->error) goto fail;
            } else if (!remember_fields(&program->arena, type, &fields)) goto fail;
        }
    }
    /* The indexed ABT operations accept only fixed field depths. Read
     * declarations once (including overlap checks) before projecting. */
    if (program->binders.in_term_binders) {
        program->mixed = program->binders;
        abt_signature_init(&program->binders);
        for (uint32_t i = 0; i < program->mixed.len; ++i) {
            const AbtSignatureEntry *entry = &program->mixed.entries[i];
            if (entry->kind == ABT_ENTRY_FIXED &&
                !abt_signature_add_fixed(&program->binders, entry->head, entry->arity, entry->depths))
                goto fail;
        }
    }
    for (RelayDeclaration *it = program->math_declarations; it; it = it->next) {
        Atom *scoped = relay_scope(&program->binders, &program->arena, it->spec, &program->error);
        if (!scoped && !program->error) goto fail;
        if (scoped) it->spec = scoped;
    }
    if (program->strategies) {
        if (!remember_fields(&program->arena, abt_default_signature_set(&program->arena), &fields))
            goto fail;
        for (TmStrategy *it = program->strategies; it; it = it->next)
            if (!resolve_strategy(program, it, fields)) goto fail;
    }
    SpaceEquationCursor cursor;
    if (!space_rule_cursor_init(
            space, SYMBOL_ID_NONE, CETTA_RULE_SYNTAX_ORDINARY, &cursor))
        goto fail;
    SpaceEquationOccurrenceId identity;
    SpaceEquationCursorStep next;
    while ((next = space_equation_cursor_next(&cursor, &identity)) == SPACE_EQUATION_CURSOR_ITEM) {
        SpaceEquationOccurrence occurrence;
        if (!space_equation_occurrence_resolve(identity, &occurrence)) goto fail;
        if (program->len == program->cap) {
            if (program->cap > SIZE_MAX / (2 * sizeof *program->equations)) goto fail;
            size_t cap = program->cap ? program->cap * 2 : 16;
            TmEquation *equations = realloc(program->equations, cap * sizeof *equations);
            if (!equations) goto fail;
            program->equations = equations;
            program->cap = cap;
        }
        Atom *source = atom_deep_copy(&program->arena, occurrence.equation);
        if (relay) {
            source = relay_scope(&program->binders, &program->arena, source, &program->error);
            if (!source && program->error) break;
        }
        if (!source) goto fail;
        TmCode *body = tm_compile(program, source->expr.elems[2]);
        if (!body) goto fail;
        BindingsFrameSchema *schema = equation_schema(source, body, relay);
        if (!schema) goto fail;
        Atom *left = source->expr.elems[1];
        TmEquation *rule = &program->equations[program->len++];
        *rule = (TmEquation){.left = left, .body = body, .schema = schema,
                             .scalar_pattern = scalar_pattern(left),
                             .local = relay && tm_local_pattern(left) &&
                                 abt_scope_check(&program->binders, 0, left)};
        if (program->relay && rule->scalar_pattern && left->expr.len > 1 &&
            left->expr.len - 1 == bindings_frame_schema_len(schema)) {
            size_t bytes = (left->expr.len - 1) * sizeof(uint32_t);
            uint32_t *slots = arena_alloc(&program->arena, bytes);
            if (!slots) goto fail;
            memset(slots, 0, bytes);
            for (CettaExprIndex i = 1; i < left->expr.len; ++i) {
                Atom *field = left->expr.elems[i];
                uint32_t slot;
                if (field->kind != ATOM_VAR ||
                    !bindings_frame_schema_find_slot(schema, field->var_id, &slot) || slots[slot]) {
                    slots = NULL;
                    break;
                }
                slots[slot] = (uint32_t)i;
            }
            rule->projection = slots;
        }
    }
    if (next != SPACE_EQUATION_CURSOR_END && !program->error) goto fail;
    if (program->len) {
        if (program->len > SIZE_MAX / sizeof *program->by_head) goto fail;
        program->by_head = malloc(program->len * sizeof *program->by_head);
        if (!program->by_head) goto fail;
        for (size_t i = 0; i < program->len; ++i)
            program->by_head[i] = (TmEquationKey){tm_equation_head(program->equations[i].left), i};
        qsort(program->by_head, program->len, sizeof *program->by_head, compare_equation_keys);
    }
    /* Sealed equation tables do not compile more query syntax. */
    release_code_index(program);
    if (relay && cached && cached->relay && cached->token.space != space &&
        space_theory_token_cacheable(cached->token)) {
        runtime->previous_program = cached;
        cached = previous;
    }
    runtime->cached_program = program;
    tm_program_release(cached);
    return program;
fail:
    free_program(program);
    return NULL;
}
