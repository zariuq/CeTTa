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
 * The key is object identity, not equality of terms or variable names,
 * and the module: a word's one atom occurs in the text of several. */
static TmCode **source_slot(TmCode **slots, size_t capacity, const Atom *source,
                            const Space *home) {
    uintptr_t h = (uintptr_t)source >> 3;
    h ^= h >> 17;
    h *= (uintptr_t)0xed5ad4bbu;
    h ^= h >> 11;
    size_t i = h & (capacity - 1);
    while (slots[i] && (slots[i]->source != source || slots[i]->home != home))
        i = (i + 1) & (capacity - 1);
    return slots + i;
}

static void release_code_index(TmText *text) {
    free(text->code_by_source);
    text->code_by_source = NULL;
    text->code_capacity = 0;
}

static bool index_code(TmText *text) {
    size_t capacity = text->code_capacity ? text->code_capacity : 64;
    while (text->code_count >= capacity - capacity / 4) {
        if (capacity > SIZE_MAX / 2) return false;
        capacity *= 2;
    }
    if (capacity > SIZE_MAX / sizeof(TmCode *)) return false;
    TmCode **slots = calloc(capacity, sizeof *slots);
    if (!slots) return false;
    for (TmCode *p = text->allocated; p; p = p->allocated_next)
        *source_slot(slots, capacity, p->source, p->home) = p;
    release_code_index(text);
    text->code_by_source = slots;
    text->code_capacity = capacity;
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
    if (n == 1 && (tm_named(items[0], "reflect") || tm_named(items[0], "superpose") ||
                   (relay && tm_named(items[0], "emit")))) {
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
        tm_named(items[0], "import!") || tm_named(items[0], "import-as!") ||
        (relay && n == 1 && tm_named(items[0], "include")) ||
        tm_named(items[0], "bind!")) return TM_EFFECT;
    if (n == 3 && tm_named(items[0], "map-atom")) return TM_MAP;
    if (n == 3 && tm_named(items[0], "filter-atom")) return TM_FILTER;
    if (n == 5 && tm_named(items[0], "foldl-atom")) return TM_FOLDL;
    return TM_CALL;
}

/* The names of modules are spelled MODULE::NAME. */
static bool shared_word(const Atom *head) {
    return head->kind == ATOM_SYMBOL && !strstr(symbol_bytes(g_symbols, atom_symbol_current_id(head)), "::");
}

bool tm_calls_shared_word(const Atom *text) {
    if (text->kind != ATOM_EXPR || !text->expr.len) return false;
    const Atom *head = text->expr.elems[0];
    if (tm_named(head, "quote")) return false;
    if (shared_word(head) && !tm_named(head, "Lam") && !tm_named(head, "idx") &&
        !cetta_relay_operation_named(atom_symbol_current_id(head))) return true;
    for (CettaExprIndex i = 0; i < text->expr.len; ++i)
        if (tm_calls_shared_word(text->expr.elems[i])) return true;
    return false;
}

static TmCode *compile(TmText *text, Atom *source) {
    if (!source) return NULL;
    TmCode **slot = NULL;
    if (text->code_count < 32) {
        for (TmCode *old = text->allocated; old; old = old->allocated_next)
            if (old->source == source && old->home == text->home)
                return old->compiled ? old : NULL;
    } else {
        size_t cap = text->code_capacity;
        if (text->code_count >= cap - cap / 4 && !index_code(text)) return NULL;
        slot = source_slot(text->code_by_source, text->code_capacity, source,
                           text->home);
        if (*slot) return (*slot)->compiled ? *slot : NULL;
    }
    TmCode *code = calloc(1, sizeof *code);
    if (!code) return NULL;
    if (slot) *slot = code;
    ++text->code_count;
    code->allocated_next = text->allocated;
    text->allocated = code;
    code->source = source;
    code->home = text->home;
    code->op = TM_DATA;
    if (source->kind == ATOM_SYMBOL) {
        code->op = TM_CALL;
        code->shared = text->home && shared_word(source);
        code->compiled = true;
        return code;
    }
    if (source->kind != ATOM_EXPR || !source->expr.len) { code->compiled = true; return code; }
    Atom **items = source->expr.elems;
    uint64_t n = source->expr.len - 1;
    if (n >= UINT32_MAX || n > SIZE_MAX / sizeof *code->children) return NULL;
    code->arity = (uint32_t)n;
    code->head = compile(text, items[0]);
    if (!code->head) return NULL;
    code->shared = text->home && shared_word(items[0]);
    code->names_module = text->home && tm_named(items[0], "Lam") && tm_calls_shared_word(source);
    code->lexical = code->head->lexical;
    code->contextual = code->head->contextual || tm_named(items[0], "ctx");
    if (n) {
        code->children = calloc((size_t)n, sizeof *code->children);
        if (!code->children) return NULL;
        for (uint32_t i = 0; i < code->arity; ++i) {
            code->children[i] = compile(text, items[i + 1]);
            if (!code->children[i]) return NULL;
            code->lexical |= code->children[i]->lexical;
            code->contextual |= code->children[i]->contextual;
        }
    }
    code->op = tm_expression_opcode(source, text->relay);
    if (code->op == TM_REFLECT) {
        if (tm_named(items[0], "superpose"))
            code->scatter = text->relay ? TM_ALTERNATIVES : TM_HELD_TUPLE;
        else if (tm_named(items[0], "emit")) code->scatter = TM_HELD_TUPLE;
    }
    if (code->op == TM_SERIALIZE)
        code->order = n == 2 && tm_named(items[1], "canonical") ? TM_ORDER_CANONICAL :
            n == 2 && tm_named(items[1], "any") ? TM_ORDER_ANY : TM_ORDER_INVALID;
    if (code->op == TM_LET_STAR || code->op == TM_CASE) {
        bool sequential = code->op == TM_LET_STAR;
        Atom *pairs = items[sequential ? 1 : 2];
        code->lexical = true;
        code->clause_count = (uint32_t)pairs->expr.len;
        if (code->clause_count) {
            code->clauses = arena_alloc(&text->arena, code->clause_count * sizeof *code->clauses);
            if (!code->clauses) return NULL;
        }
        Atom *let = atom_symbol(&text->arena, "let");
        Atom *body = items[2];
        if (!let) return NULL;
        for (uint32_t i = code->clause_count; i; --i) {
            Atom **pair = pairs->expr.elems[i - 1]->expr.elems;
            Atom *fields[] = {let, pair[0], sequential ? pair[1] : items[1],
                              sequential ? body : pair[1]};
            body = atom_expr(&text->arena, fields, 4);
            code->clauses[i - 1] = compile(text, body);
            if (!code->clauses[i - 1]) return NULL;
        }
    }
    if (code->op == TM_LET || (code->op == TM_DELAY && n == 3))
        code->binding = tm_named(items[0], "chain") ? 2 : 1;
    if (code->op == TM_NEW) code->binding = 1;
    if (code->op == TM_MAP || code->op == TM_FILTER) code->binding = 2;
    if (code->op == TM_FOLDL) {
        code->binding = 3;
        code->pattern = atom_expr2(&text->arena, items[3], items[4]);
        if (!code->pattern) return NULL;
    }
    if (code->binding) {
        code->lexical = true;
        if (!code->pattern) code->pattern = items[code->binding];
        code->schema = source_schema(code->pattern, code, &text->arena);
        if (!code->schema) return NULL;
        code->local = text->relay && tm_local_pattern(code->pattern);
    }
    code->compiled = true;
    return code;
}

static void discard_code(TmText *text, TmCode *checkpoint) {
    /* A retry rebuilds from the surviving prefix only. */
    release_code_index(text);
    while (text->allocated != checkpoint) {
        TmCode *code = text->allocated;
        text->allocated = code->allocated_next;
        --text->code_count;
        bindings_frame_schema_release(code->schema);
        free(code->bound_names);
        free(code->children);
        free(code);
    }
}

TmCode *tm_compile(TmText *text, Atom *source) {
    TmCode *checkpoint = text->allocated;
    TmCode *code = compile(text, source);
    if (!code) discard_code(text, checkpoint);
    return code;
}

TmCode *tm_compile_in(TmText *text, const Space *home, Atom *source) {
    const Space *outer = text->home;
    text->home = home;
    TmCode *code = tm_compile(text, source);
    text->home = outer;
    return code;
}

static void release_signature(TmSignature *signature) {
    if (!signature || atomic_fetch_sub_explicit(&signature->refs, 1, memory_order_acq_rel) != 1) return;
    abt_signature_free(&signature->binders);
    abt_signature_free(&signature->mixed);
    arena_free(&signature->arena);
    free(signature);
}

void tm_text_dispose(TmText *text) {
    relay_admission_release(text->admission);
    discard_code(text, NULL);
    for (size_t i = 0; i < text->len; ++i)
        bindings_frame_schema_release(text->equations[i].schema);
    for (uint32_t i = 0; i < text->declaration_count; ++i)
        bindings_frame_schema_release(text->declarations[i].schema);
    release_signature(text->signature);
    arena_free(&text->arena);
}

static TmText *retain_text(TmText *text) {
    atomic_fetch_add_explicit(&text->refs, 1, memory_order_relaxed);
    return text;
}

static void release_text(TmText *text) {
    if (!text || atomic_fetch_sub_explicit(&text->refs, 1, memory_order_acq_rel) != 1) return;
    tm_text_dispose(text);
    free(text);
}

void tm_program_retain(TmProgram *program) {
    atomic_fetch_add_explicit(&program->refs, 1, memory_order_relaxed);
}

void tm_program_release(TmProgram *program) {
    if (!program || atomic_fetch_sub_explicit(&program->refs, 1, memory_order_acq_rel) != 1) return;
    tm_relay_image_drop(program->auto_method);
    relay_admission_release(program->admission);
    for (uint32_t i = 0; i < program->text_count; ++i) release_text(program->texts[i]);
    release_signature(program->signature);
    cetta_u64_index_free(&program->declaration_index);
    arena_free(&program->arena);
    free(program);
}

void cetta_tmetta_runtime_free(struct CettaTmettaRuntime *runtime) {
    if (!runtime) return;
    tm_program_release(runtime->cached_program);
    tm_program_release(runtime->previous_program);
    tm_program_release(runtime->bare_program);
    for (uint32_t i = 0; i < runtime->text_count; ++i) release_text(runtime->texts[i]);
    free(runtime->texts);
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

/* A function type, and what it asks of each argument. */
static bool read_arrow(TmText *text, const Atom *statement) {
    Arena *a = &text->arena;
    Atom *type = statement->expr.elems[2];
    uint64_t count = type->expr.len - 2;
    bool dependent = text->relay && tm_named(type->expr.elems[0], "Pi");
    if (dependent) {
        type = relay_scope(&text->signature->binders, a, type, &text->error);
        if (!type) return text->error != NULL;
        count = 0;
        for (Atom *p = type; p->kind == ATOM_EXPR && p->expr.len == 3 &&
                tm_named(p->expr.elems[0], "Pi"); p = p->expr.elems[2]) ++count;
        if (!count) {
            text->error = atom_error(a, type, atom_symbol(a, "ExpectedPi"));
            return text->error != NULL;
        }
    }
    if (count >= UINT32_MAX || count > SIZE_MAX / sizeof(TmDemand)) return false;
    TmDeclaration *decl = &text->declarations[text->declaration_count++];
    *decl = (TmDeclaration){.head = atom_symbol_current_id(statement->expr.elems[1]), .type = type,
                            .count = (uint32_t)count, .dependent = dependent, .next = UINT32_MAX};
    if (atom_has_vars(type)) {
        decl->schema = tm_schema(type);
        if (!decl->schema) return false;
    }
    if (count && !text->relay) {
        decl->parameters = arena_alloc(a, count * sizeof *decl->parameters);
        if (!decl->parameters) return false;
        for (uint32_t i = 0; i < decl->count; ++i)
            decl->parameters[i] = tm_type_demand(type->expr.elems[i + 1]);
    }
    return true;
}

static bool names_head(const Atom *left) {
    while (tm_equation_head(left) == SYMBOL_ID_NONE && left->kind == ATOM_EXPR && left->expr.len)
        left = left->expr.elems[0];
    return tm_equation_head(left) != SYMBOL_ID_NONE;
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

static bool read_equation(TmText *text, Atom *source) {
    Atom *left = source->expr.elems[1];
    TmCode *body = tm_compile(text, source->expr.elems[2]);
    BindingsFrameSchema *schema = body ? equation_schema(source, body, text->relay) : NULL;
    if (!schema) return false;
    TmEquation *rule = &text->equations[text->len++];
    *rule = (TmEquation){.head = tm_equation_head(left), .left = left, .body = body,
                         .schema = schema, .home = text->home,
                         .names_head = names_head(left),
                         .scalar_pattern = scalar_pattern(left),
                         .local = text->relay && tm_local_pattern(left) &&
                             abt_scope_check(&text->signature->binders, 0, left)};
    if (!text->relay || !rule->scalar_pattern || left->expr.len < 2 ||
        left->expr.len - 1 != bindings_frame_schema_len(schema)) return true;
    size_t bytes = (left->expr.len - 1) * sizeof(uint32_t);
    uint32_t *slots = arena_alloc(&text->arena, bytes);
    if (!slots) return false;
    memset(slots, 0, bytes);
    for (CettaExprIndex i = 1; i < left->expr.len; ++i) {
        Atom *field = left->expr.elems[i];
        uint32_t slot;
        if (field->kind != ATOM_VAR ||
            !bindings_frame_schema_find_slot(schema, field->var_id, &slot) || slots[slot]) return true;
        slots[slot] = (uint32_t)i;
    }
    rule->projection = slots;
    return true;
}

static bool add_statement(Arena *arena, TmStatements *list, Atom *atom) {
    TmStatement *it = arena_alloc(arena, sizeof *it);
    if (!it) return false;
    *it = (TmStatement){.atom = atom};
    if (list->last) list->last->next = it;
    else list->first = it;
    list->last = it;
    ++list->len;
    return true;
}

/* File a declaration under what it declares. */
static bool declare(TmText *text, Atom *atom) {
    const Atom *subject = atom->expr.elems[1], *type = atom->expr.elems[2];
    const Atom *head = type->kind == ATOM_EXPR && type->expr.len ? type->expr.elems[0] : NULL;
    TmStatements *kind = NULL;
    if (tm_named(head, "AbtSignature") || tm_named(head, "AbtSignatures")) kind = &text->binders;
    else if (text->relay && (tm_named(head, "Inductive") || tm_named(head, "Definition") ||
                             tm_named(head, "Opaque"))) kind = &text->families;
    else if (tm_named(head, "->") || (text->relay && tm_named(head, "Pi"))) {
        if (subject->kind == ATOM_SYMBOL && type->expr.len > 1) kind = &text->arrows;
    } else if (tm_named(head, "seq") && subject->kind == ATOM_EXPR && subject->expr.len == 2 &&
               tm_named(subject->expr.elems[0], "Strategy") &&
               subject->expr.elems[1]->kind == ATOM_SYMBOL) kind = &text->strategies;
    return !kind || add_statement(&text->arena, kind, atom);
}

static TmText *new_text(bool relay) {
    TmText *text = calloc(1, sizeof *text);
    if (!text) return NULL;
    if (!arena_try_init_detached(&text->arena)) { free(text); return NULL; }
    arena_set_block_growth(&text->arena, 1024);
    atomic_init(&text->refs, 1);
    text->relay = relay;
    return text;
}

/* Collect what SPACE says there. It is read when all the texts of the
 * program have said which binders they declare. */
static TmText *open_text(Space *space, CettaIndex first, CettaIndex end,
                         const Space *home, bool relay) {
    TmText *text = new_text(relay);
    if (!text) return NULL;
    text->token = space_theory_token(space);
    text->first = first;
    text->end = end;
    text->home = home;
    SpaceEquationOccurrenceId at = {.read = space_read_token(space),
                                    .equation_id = CETTA_ATOM_ID_NONE};
    bool ok = true;
    for (at.logical_index = first; ok && at.logical_index < end; ++at.logical_index) {
        Atom *atom = space_get_at64(space, at.logical_index);
        if (!atom || atom->kind != ATOM_EXPR || atom->expr.len != 3) continue;
        SpaceEquationOccurrence rule;
        bool declares = tm_named(atom->expr.elems[0], ":");
        if (!declares && (!atom_is_symbol_id(atom->expr.elems[0], g_builtin_syms.equals) ||
                          !space_equation_occurrence_resolve(at, &rule))) continue;
        Atom *owned = atom_deep_copy(&text->arena, declares ? atom : rule.equation);
        ok = owned && (declares ? declare(text, owned) :
                                  add_statement(&text->arena, &text->rules, owned));
    }
    if (ok && space_read_token_prefix_intact(at.read)) return text;
    release_text(text);
    return NULL;
}

/* The boot image contains declarations, not trusted typing judgments.
 * The ordinary admission pass checks them before any local extension. */
static TmText *open_basis(void) {
#ifdef CETTA_NO_STDLIB
    return NULL;
#else
    TmText *text = new_text(true);
    if (!text) return NULL;
    AtomBlobStatus status = ATOM_BLOB_OK;
    Atom *forms = atom_blob_decode_single_ground(&text->arena, RELAY_BASIS_BLOB,
        RELAY_BASIS_BLOB_LEN, &status);
    bool ok = status == ATOM_BLOB_OK && forms && forms->kind == ATOM_EXPR && forms->expr.len > 1 &&
        tm_named(forms->expr.elems[0], "Declarations");
    for (CettaExprIndex i = 1; ok && i < forms->expr.len; ++i) {
        Atom *d = forms->expr.elems[i];
        ok = d->kind == ATOM_EXPR && d->expr.len == 3 && tm_named(d->expr.elems[0], ":") &&
            declare(text, d);
    }
    if (ok) return text;
    release_text(text);
    return NULL;
#endif
}

static bool read_text(TmText *text, TmSignature *signature) {
    Arena *a = &text->arena;
    atomic_fetch_add_explicit(&signature->refs, 1, memory_order_relaxed);
    text->signature = signature;
    text->declarations = arena_alloc(a, text->arrows.len * sizeof *text->declarations);
    text->equations = arena_alloc(a, text->rules.len * sizeof *text->equations);
    if (!text->declarations || !text->equations || text->arrows.len >= UINT32_MAX) return false;
    for (const TmStatement *it = text->arrows.first; it; it = it->next)
        if (!read_arrow(text, it->atom)) return false;
    RelayDeclaration **family = &text->math_declarations;
    for (const TmStatement *it = text->families.first; it; it = it->next) {
        Atom *spec = it->atom->expr.elems[2];
        Atom *scoped = relay_scope(&signature->binders, a, spec, &text->error);
        if (!scoped && !text->error) return false;
        *family = arena_alloc(a, sizeof **family);
        if (!*family) return false;
        **family = (RelayDeclaration){.name = it->atom->expr.elems[1], .spec = scoped ? scoped : spec};
        family = &(*family)->next;
    }
    for (const TmStatement *it = text->rules.first; it; it = it->next) {
        Atom *source = text->relay ?
            relay_scope(&signature->binders, a, it->atom, &text->error) : it->atom;
        if (!source && text->error) break;
        if (!source || !read_equation(text, source)) return false;
    }
    /* Sealed equation tables do not compile more query syntax. */
    release_code_index(text);
    return true;
}

static TmSignature *new_signature(TmText *const *texts, uint32_t count) {
    TmSignature *signature = calloc(1, sizeof *signature);
    if (!signature) return NULL;
    Arena *a = &signature->arena;
    if (!arena_try_init_detached(a)) { free(signature); return NULL; }
    atomic_init(&signature->refs, 1);
    AbtSignature *binders = &signature->binders;
    abt_signature_init(binders);
    uint32_t body_depth[] = {1};
    if (!abt_signature_add_defaults(binders, a) ||
        !abt_signature_add_fixed(binders, symbol_intern_cstr(g_symbols, "lam"), 1, body_depth)) goto fail;
    for (uint32_t i = 0; i < count; ++i)
        for (const TmStatement *it = texts[i]->binders.first; it; it = it->next) {
            Atom *owned = atom_deep_copy(a, it->atom);
            if (!owned || !add_statement(a, &signature->declared, owned)) goto fail;
            Atom *type = owned->expr.elems[2];
            bool set = tm_named(type->expr.elems[0], "AbtSignatures");
            if (!(set ? abt_signature_add_set(binders, type) : abt_signature_add_decl(binders, type))) {
                signature->error = atom_error(a, owned, atom_symbol(a, "InvalidBindingSignature"));
                if (!signature->error) goto fail;
            } else if (!remember_fields(a, type, &signature->fields)) goto fail;
        }
    /* The indexed ABT operations accept only fixed field depths. Read
     * declarations once (including overlap checks) before projecting. */
    if (binders->in_term_binders) {
        signature->mixed = *binders;
        abt_signature_init(binders);
        for (uint32_t i = 0; i < signature->mixed.len; ++i) {
            const AbtSignatureEntry *entry = &signature->mixed.entries[i];
            if (entry->kind == ABT_ENTRY_FIXED &&
                !abt_signature_add_fixed(binders, entry->head, entry->arity, entry->depths)) goto fail;
        }
    }
    return signature;
fail:
    release_signature(signature);
    return NULL;
}

static bool declares_same_binders(const TmSignature *signature, TmText *const *texts, uint32_t count) {
    const TmStatement *known = signature->declared.first;
    for (uint32_t i = 0; i < count; ++i)
        for (const TmStatement *it = texts[i]->binders.first; it; it = it->next) {
            if (!known || !atom_eq(known->atom, it->atom)) return false;
            known = known->next;
        }
    return !known;
}

/* The signature that TEXTS give together: that of one already read, if it
 * is the same. */
static TmSignature *texts_signature(TmText *const *texts, uint32_t count) {
    for (uint32_t i = 0; i < count; ++i) {
        TmSignature *signature = texts[i]->signature;
        if (!signature || !declares_same_binders(signature, texts, count)) continue;
        atomic_fetch_add_explicit(&signature->refs, 1, memory_order_relaxed);
        return signature;
    }
    return new_signature(texts, count);
}

static const Space *module_home(const CettaLibraryContext *context, const Space *space, bool relay) {
    return relay && cetta_relay_module_name(context, space) ? space : NULL;
}

/* What a linked module says, or for no space the built-in text. */
static TmText *linked_text(CettaLibraryContext *context, Space *space, bool relay) {
    const struct CettaTmettaRuntime *runtime = context->tmetta_runtime;
    SpaceTheoryToken token = space_theory_token(space);
    for (uint32_t i = 0; i < runtime->text_count; ++i) {
        TmText *text = runtime->texts[i];
        if (text->relay == relay && space_theory_token_eq(text->token, token) &&
            (!space || space_theory_token_cacheable(token))) return retain_text(text);
    }
    return space ? open_text(space, 0, space_rule_occurrences64(space),
                             module_home(context, space, relay), relay) : open_basis();
}

static bool keep_linked(struct CettaTmettaRuntime *runtime, TmText *text) {
    uint32_t i = 0;
    while (i < runtime->text_count && (runtime->texts[i]->token.space != text->token.space ||
                                       runtime->texts[i]->relay != text->relay)) ++i;
    if (i == runtime->text_cap) {
        uint32_t cap = i ? 2 * i : 8;
        TmText **texts = realloc(runtime->texts, cap * sizeof *texts);
        if (!texts) return false;
        runtime->texts = texts;
        runtime->text_cap = cap;
    }
    if (i == runtime->text_count) ++runtime->text_count;
    else release_text(runtime->texts[i]);
    runtime->texts[i] = retain_text(text);
    return true;
}

/* The last version of a program, if its space has only been added to. */
static const TmProgram *earlier_version(const struct CettaTmettaRuntime *runtime,
                                        const TmProgram *program) {
    const TmProgram *last[] = {runtime->cached_program, runtime->previous_program};
    for (uint32_t i = 0; i < 2; ++i)
        if (last[i] && last[i]->relay == program->relay &&
            last[i]->read.space == program->read.space &&
            space_read_token_prefix_intact(last[i]->read)) return last[i];
    return NULL;
}

static bool add_text(TmProgram *program, TmText *text) {
    if (!text) return false;
    program->texts[program->text_count++] = text;
    return true;
}

/* What a space imports is declared before what it declares itself. */
static bool collect_texts(CettaLibraryContext *context, TmProgram *program, Space *space) {
    const TmProgram *earlier = earlier_version(context->tmetta_runtime, program);
    uint32_t linked = space_dependency_count(space), known = earlier ? earlier->text_count : 0;
    program->texts = arena_alloc(&program->arena,
                                 ((size_t)linked + known + 2) * sizeof *program->texts);
    if (!program->texts) return false;
    if (program->relay && !add_text(program, linked_text(context, NULL, true))) return false;
    for (uint32_t i = 0; i < linked; ++i)
        if (!add_text(program, linked_text(context, space_dependency_at(space, i), program->relay)))
            return false;
    program->own = program->text_count;
    CettaIndex first = 0, end = space_rule_occurrences64(space);
    for (uint32_t i = earlier ? earlier->own : 0; i < known; ++i) {
        add_text(program, retain_text(earlier->texts[i]));
        first = earlier->texts[i]->end;
    }
    return first >= end || add_text(program, open_text(space, first, end,
        module_home(context, space, program->relay), program->relay));
}

static bool read_texts(struct CettaTmettaRuntime *runtime, TmProgram *program) {
    TmSignature *signature = texts_signature(program->texts, program->text_count);
    if (!signature) return false;
    program->signature = signature;
    program->binders = signature->binders;
    program->mixed = signature->mixed;
    for (uint32_t i = 0; i < program->text_count; ++i) {
        TmText *text = program->texts[i];
        if (text->signature == signature) continue;
        if (text->signature) {
            /* It was read under other binders. */
            TmText *again = text->token.space ? open_text((Space *)text->token.space, text->first,
                text->end, text->home, text->relay) : open_basis();
            if (!again) return false;
            release_text(text);
            program->texts[i] = text = again;
        }
        if (!read_text(text, signature) || (i < program->own && !keep_linked(runtime, text)))
            return false;
    }
    return true;
}

static void link_equations(TmProgram *program, const TmText *text) {
    for (size_t i = 0; i < text->len; ++i) {
        program->by_head[program->len] = (TmEquationKey){text->equations[i].head, program->len};
        program->equations[program->len++] = &text->equations[i];
    }
    if (!program->error) program->error = text->error;
}

/* Of two equal declarations of a name the later says nothing. */
static bool link_declaration(TmProgram *program, const TmDeclaration *read) {
    uint32_t it, last = UINT32_MAX;
    if (cetta_u64_index_find(&program->declaration_index, read->head, &it))
        for (; it != UINT32_MAX; it = program->declarations[it].next) {
            if (atom_alpha_eq(program->declarations[it].type, read->type)) return true;
            last = it;
        }
    uint32_t index = program->declaration_count++;
    program->declarations[index] = *read;
    if (last == UINT32_MAX)
        return cetta_u64_index_insert(&program->declaration_index, read->head, index) ==
            CETTA_GSLT_U32_INDEX_INSERTED_V1;
    program->declarations[last].next = index;
    return true;
}

static bool link_texts(TmProgram *program) {
    Arena *a = &program->arena;
    TmText **texts = program->texts;
    uint32_t count = program->text_count;
    size_t len = 0, declared = 0;
    for (uint32_t i = 0; i < count; ++i) {
        len += texts[i]->len;
        declared += texts[i]->declaration_count;
    }
    program->equations = arena_alloc(a, len * sizeof *program->equations);
    program->visits = arena_alloc(a, len * sizeof *program->visits);
    program->by_head = arena_alloc(a, len * sizeof *program->by_head);
    program->declarations = arena_alloc(a, declared * sizeof *program->declarations);
    if (!program->equations || !program->visits || !program->by_head || !program->declarations ||
        declared >= UINT32_MAX) return false;
    memset(program->visits, 0, len * sizeof *program->visits);
    /* The space's own equations come before those it links. */
    for (uint32_t i = program->own; i < count; ++i) link_equations(program, texts[i]);
    for (uint32_t i = 0; i < program->own; ++i) link_equations(program, texts[i]);
    qsort(program->by_head, len, sizeof *program->by_head, compare_equation_keys);
    if (!program->error) program->error = program->signature->error;
    for (uint32_t i = 0; i < count; ++i) {
        for (uint32_t j = 0; j < texts[i]->declaration_count; ++j)
            if (!link_declaration(program, &texts[i]->declarations[j])) return false;
        for (const TmStatement *it = texts[i]->strategies.first; it; it = it->next) {
            TmStrategy *strategy = arena_alloc(a, sizeof *strategy);
            if (!strategy) return false;
            *strategy = (TmStrategy){.head = atom_symbol_current_id(it->atom->expr.elems[1]->expr.elems[1]),
                .declaration = it->atom, .next = program->strategies};
            program->strategies = strategy;
        }
    }
    TmFields *fields = program->signature->fields;
    if (program->strategies && !remember_fields(a, abt_default_signature_set(a), &fields))
        return false;
    for (TmStrategy *it = program->strategies; it; it = it->next)
        if (!resolve_strategy(program, it, fields)) return false;
    return true;
}

static TmProgram *compile_program(CettaLibraryContext *context, Space *space,
                                  bool relay, SpaceTheoryToken token) {
    TmProgram *program = calloc(1, sizeof *program);
    if (!program) return NULL;
    if (!arena_try_init_detached(&program->arena)) { free(program); return NULL; }
    arena_set_block_growth(&program->arena, 1024);
    atomic_init(&program->refs, 1);
    program->token = token;
    program->relay = relay;
    program->read = space_read_token(space);
    if (collect_texts(context, program, space) && read_texts(context->tmetta_runtime, program) &&
        link_texts(program)) return program;
    tm_program_release(program);
    return NULL;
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
    TmProgram *program = compile_program(context, space, relay, token);
    if (!program) return NULL;
    if (relay && cached && cached->relay && cached->token.space != space &&
        space_theory_token_cacheable(cached->token)) {
        runtime->previous_program = cached;
        cached = previous;
    }
    runtime->cached_program = program;
    tm_program_release(cached);
    return program;
}

/* Relay's program without any equation or declaration of a space. */
TmProgram *tm_bare_program(CettaLibraryContext *context) {
    struct CettaTmettaRuntime *runtime = context->tmetta_runtime;
    if (!runtime->bare_program) {
        Space nothing;
        space_init_with_universe(&nothing, cetta_library_context_universe(context));
        runtime->bare_program = compile_program(context, &nothing, true, (SpaceTheoryToken){0});
        space_free(&nothing);
    }
    return runtime->bare_program;
}
