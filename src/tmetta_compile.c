#define _POSIX_C_SOURCE 200809L
#include "tmetta_internal.h"
#include "ordered_space.h"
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

/* These written heads can acquire a different root under binding or
 * contextual substitution. A successful absence check for open rules
 * depends on their clocks as well as the store's open-rule clock. */
static const char *const contextual_roots[] = {"ABTBind", "ctx"};

static bool contextual_root(const Atom *head) {
    for (size_t i = 0; i < sizeof contextual_roots / sizeof *contextual_roots; ++i)
        if (tm_named(head, contextual_roots[i])) return true;
    return false;
}

void tm_note_open_equation_heads(SpaceTheoryReads *reads) {
    for (size_t i = 0; i < sizeof contextual_roots / sizeof *contextual_roots; ++i)
        space_theory_reads_note(reads, symbol_intern_cstr(g_symbols, contextual_roots[i]));
}

SymbolId tm_equation_head(const Atom *term) {
    const Atom *head = term->kind == ATOM_EXPR && term->expr.len ? term->expr.elems[0] : term;
    return head->kind == ATOM_SYMBOL && !contextual_root(head) ?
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

static size_t ordinal_bound(const TmProgram *program, size_t lo, size_t hi, size_t ordinal) {
    while (lo < hi) {
        size_t mid = lo + (hi - lo) / 2;
        if (program->by_head[mid].ordinal < ordinal) lo = mid + 1;
        else hi = mid;
    }
    return lo;
}

bool tm_equation_insertion(const void *previous, const void *current,
                            size_t *begin, size_t *end) {
    const TmProgram *before = previous, *after = current;
    /* Each text is immutable and pinned. Equal prefixes certify both
     * the imported texts and the old local chunks, even when the
     * same equation was published twice. A rebuild takes the full path. */
    if (before->own != after->own || before->text_count > after->text_count ||
        before->signature != after->signature || before->relay != after->relay ||
        !space_theory_token_cacheable(before->token) ||
        before->token.space != after->token.space ||
        before->token.instance_id != after->token.instance_id ||
        before->token.base_dependency_epoch != after->token.base_dependency_epoch ||
        before->token.declaration_revision != after->token.declaration_revision ||
        memcmp(before->texts, after->texts, before->text_count * sizeof *before->texts))
        return false;
    /* link_texts orders local equations before imports. The extra rows
     * therefore form a single interval within each head, which may have
     * unchanged rows on BOTH sides. */
    size_t linked = 0;
    for (uint32_t i = 0; i < before->own; ++i) linked += before->texts[i]->len;
    *begin = ordinal_bound(after, *begin, *end, before->len - linked);
    *end = ordinal_bound(after, *begin, *end, after->len - linked);
    return true;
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

static bool relay_free_in(const TmCode *root, VarId name) {
    const TmCode *inline_stack[64];
    const TmCode **stack = inline_stack;
    size_t len = 0, cap = sizeof inline_stack / sizeof *inline_stack;
    const TmCode **seen = NULL;
    size_t seen_cap = 0, seen_len = 0, pops = 0;
    bool found = false;
    stack[len++] = root;
    while (len) {
        const TmCode *code = stack[--len];
        if (!code) continue;
        Atom *source = code->source;
        if (!atom_has_vars(source)) continue;
        if (source->kind == ATOM_VAR) {
            if (var_id_eq(source->var_id, name)) { found = true; break; }
            continue;
        }
        if (!code->head) continue;
        if (++pops > 64) {
            if (!seen || seen_len >= seen_cap - seen_cap / 4) {
                size_t next_cap = seen_cap ? seen_cap * 2 : 256;
                if (next_cap <= seen_cap || next_cap > SIZE_MAX / sizeof *seen) {
                    found = true; break;
                }
                const TmCode **next = calloc(next_cap, sizeof *next);
                if (!next) { found = true; break; }
                for (size_t i = 0; i < seen_cap; ++i) {
                    if (!seen[i]) continue;
                    uintptr_t h = (uintptr_t)seen[i] >> 3;
                    h ^= h >> 17; h *= (uintptr_t)0xed5ad4bbu; h ^= h >> 11;
                    size_t pos = h & (next_cap - 1);
                    while (next[pos]) pos = (pos + 1) & (next_cap - 1);
                    next[pos] = seen[i];
                }
                free(seen);
                seen = next;
                seen_cap = next_cap;
            }
            uintptr_t h = (uintptr_t)code >> 3;
            h ^= h >> 17; h *= (uintptr_t)0xed5ad4bbu; h ^= h >> 11;
            size_t pos = h & (seen_cap - 1);
            while (seen[pos] && seen[pos] != code) pos = (pos + 1) & (seen_cap - 1);
            if (seen[pos]) continue;
            seen[pos] = code;
            ++seen_len;
        }
        if (code->op == TM_LET_STAR) {
            const TmCode *next = code->clause_count ? code->clauses[0] : code->children[1];
            if (len == cap) {
                size_t next_cap = cap * 2;
                if (next_cap <= cap || next_cap > SIZE_MAX / sizeof *stack) { found = true; break; }
                const TmCode **grown = stack == inline_stack
                    ? malloc(next_cap * sizeof *grown)
                    : realloc(stack, next_cap * sizeof *grown);
                if (!grown) { found = true; break; }
                if (stack == inline_stack) memcpy(grown, inline_stack, len * sizeof *grown);
                stack = grown; cap = next_cap;
            }
            stack[len++] = next;
            continue;
        }
        if (code->op == TM_CASE) {
            size_t need = (size_t)code->clause_count + 1;
            if (need > SIZE_MAX - len) { found = true; break; }
            if (len + need > cap) {
                size_t next_cap = cap;
                while (next_cap < len + need) {
                    if (next_cap > SIZE_MAX / 2) { next_cap = 0; break; }
                    next_cap *= 2;
                }
                if (!next_cap || next_cap > SIZE_MAX / sizeof *stack) { found = true; break; }
                const TmCode **grown = stack == inline_stack
                    ? malloc(next_cap * sizeof *grown)
                    : realloc(stack, next_cap * sizeof *grown);
                if (!grown) { found = true; break; }
                if (stack == inline_stack) memcpy(grown, inline_stack, len * sizeof *grown);
                stack = grown; cap = next_cap;
            }
            for (uint32_t i = code->clause_count; i; --i) {
                TmCode *arm = code->clauses[i - 1];
                if (!relay_binds(arm, name)) stack[len++] = arm->children[2];
            }
            stack[len++] = code->children[0];
            continue;
        }
        /* A contextual operand can be read as a single binding problem. */
        if (code->contextual) { found = true; break; }
        /* A later definition can turn a default binder into an ordinary
         * call. Keep its lexical inputs available in the shared equation. */
        if (!code->home && code->binding && (code->op == TM_NEW || code->op == TM_DELAY) &&
            relay_binds(code, name)) { found = true; break; }
        size_t need = (size_t)code->arity + 1;
        if (need > SIZE_MAX - len) { found = true; break; }
        if (len + need > cap) {
            size_t next_cap = cap;
            while (next_cap < len + need) {
                if (next_cap > SIZE_MAX / 2) { next_cap = 0; break; }
                next_cap *= 2;
            }
            if (!next_cap || next_cap > SIZE_MAX / sizeof *stack) { found = true; break; }
            const TmCode **grown = stack == inline_stack
                ? malloc(next_cap * sizeof *grown)
                : realloc(stack, next_cap * sizeof *grown);
            if (!grown) { found = true; break; }
            if (stack == inline_stack) memcpy(grown, inline_stack, len * sizeof *grown);
            stack = grown; cap = next_cap;
        }
        for (uint32_t i = code->arity; i >= 1; --i) {
            if (i == code->binding || (code->op == TM_FOLDL && i == 4)) continue;
            if (i == code->arity && code->binding && relay_binds(code, name)) continue;
            stack[len++] = code->children[i - 1];
        }
        stack[len++] = code->head;
    }
    free(seen);
    if (stack != inline_stack) free(stack);
    return found;
}

/* The walk of relay_free_in for many names at once. */
typedef struct {
    const TmCode *code;
    enum { RELAY_READ, RELAY_ENTER, RELAY_LEAVE } what;
} RelayFreeStep;

typedef struct {
    BindingsFrameSchema *schema; /* the names, by their slots */
    uint32_t *around;            /* the binders of each around this place, or
                                    UINT32_MAX for one that is not asked for */
    uint32_t open;               /* the names that none binds here */
    RelayFreeStep *steps;
    size_t len, cap;
} RelayFreeWalk;

static bool relay_free_push(RelayFreeWalk *walk, const TmCode *code, int what) {
    if (walk->len == walk->cap) {
        size_t cap = walk->cap ? walk->cap * 2 : 64;
        RelayFreeStep *grown = cap > walk->cap && cap <= SIZE_MAX / sizeof *grown
            ? realloc(walk->steps, cap * sizeof *grown) : NULL;
        if (!grown) return false;
        walk->steps = grown;
        walk->cap = cap;
    }
    walk->steps[walk->len++] = (RelayFreeStep){.code = code, .what = what};
    return true;
}

/* A part that is read with the names that BINDER binds. */
static bool relay_free_push_scope(RelayFreeWalk *walk, const TmCode *binder, const TmCode *part) {
    return relay_free_push(walk, binder, RELAY_LEAVE) && relay_free_push(walk, part, RELAY_READ) &&
           relay_free_push(walk, binder, RELAY_ENTER);
}

/* Whether NAME is asked for and nothing binds it here. */
static bool relay_free_here(const RelayFreeWalk *walk, VarId name) {
    uint32_t slot;
    return bindings_frame_schema_find_slot(walk->schema, name, &slot) && walk->around[slot] == 0u;
}

/* Whether one of the names that WALK asks for is free in ROOT, as relay_free_in
 * says it for one: 1 or 0, or -1 without memory, or after MOST steps, since code
 * that stands in many places is read in each of them. */
static int relay_any_free_in(RelayFreeWalk *walk, const TmCode *root, size_t most) {
    if (!walk->open) return 0;
    if (!relay_free_push(walk, root, RELAY_READ)) return -1;
    for (size_t steps = 0; walk->len; ++steps) {
        const RelayFreeStep step = walk->steps[--walk->len];
        const TmCode *code = step.code;
        if (!code) continue;
        if (step.what != RELAY_READ) {
            for (uint32_t i = 0; i < bindings_frame_schema_len(code->schema); ++i) {
                uint32_t slot;
                if (!bindings_frame_schema_find_slot(walk->schema, code->bound_names[i], &slot) ||
                    walk->around[slot] == UINT32_MAX) continue;
                if (step.what == RELAY_ENTER) walk->open -= walk->around[slot]++ == 0u;
                else walk->open += --walk->around[slot] == 0u;
            }
            continue;
        }
        if (steps > most) return -1;
        const Atom *source = code->source;
        if (!atom_has_vars(source)) continue;
        if (source->kind == ATOM_VAR) {
            if (relay_free_here(walk, source->var_id)) return 1;
            continue;
        }
        if (!code->head) continue;
        if (code->op == TM_LET_STAR) {
            if (!relay_free_push(walk, code->clause_count ? code->clauses[0] : code->children[1],
                                 RELAY_READ)) return -1;
            continue;
        }
        if (code->op == TM_CASE) {
            for (uint32_t i = code->clause_count; i; --i)
                if (!relay_free_push_scope(walk, code->clauses[i - 1], code->clauses[i - 1]->children[2]))
                    return -1;
            if (!relay_free_push(walk, code->children[0], RELAY_READ)) return -1;
            continue;
        }
        if (code->contextual) {
            if (walk->open) return 1;
            continue;
        }
        if (!code->home && code->binding && (code->op == TM_NEW || code->op == TM_DELAY))
            for (uint32_t i = 0; i < bindings_frame_schema_len(code->schema); ++i)
                if (relay_free_here(walk, code->bound_names[i])) return 1;
        for (uint32_t i = code->arity; i >= 1; --i) {
            if (i == code->binding || (code->op == TM_FOLDL && i == 4)) continue;
            if (!(i == code->arity && code->binding
                      ? relay_free_push_scope(walk, code, code->children[i - 1])
                      : relay_free_push(walk, code->children[i - 1], RELAY_READ))) return -1;
        }
        if (!relay_free_push(walk, code->head, RELAY_READ)) return -1;
    }
    return 0;
}

/* Whether a variable of WHOLE that PATTERN does not have is free in BODY, code
 * of CODES nodes. */
static bool relay_more_than_pattern(BindingsFrameSchema *whole, BindingsFrameSchema *pattern,
                                    const TmCode *body, size_t codes) {
    const VarId *ids = bindings_frame_schema_source_ids(whole);
    uint32_t count = bindings_frame_schema_len(whole);
    RelayFreeWalk walk = {.schema = whole, .around = malloc((count ? count : 1) * sizeof *walk.around)};
    int any = -1;
    if (walk.around) {
        for (uint32_t i = 0; i < count; ++i) {
            uint32_t slot;
            walk.around[i] = bindings_frame_schema_find_slot(pattern, ids[i], &slot) ? UINT32_MAX : 0u;
            walk.open += walk.around[i] == 0u;
        }
        any = relay_any_free_in(&walk, body, codes < SIZE_MAX / 16 ? 16 * codes + 64 : codes);
    }
    for (uint32_t i = 0; any < 0 && i < count; ++i) {
        uint32_t slot;
        if (!bindings_frame_schema_find_slot(pattern, ids[i], &slot) && relay_free_in(body, ids[i]))
            any = 1;
    }
    free(walk.around);
    free(walk.steps);
    return any > 0;
}

static BindingsFrameSchema *equation_schema(Atom *source, TmCode *body, bool relay, size_t codes) {
    BindingsFrameSchema *whole = tm_schema(source);
    if (!whole || !relay || !body->lexical) return whole;
    BindingsFrameSchema *pattern = tm_schema(source->expr.elems[1]);
    if (!pattern) { bindings_frame_schema_release(whole); return NULL; }
    bool more = relay_more_than_pattern(whole, pattern, body, codes);
    bindings_frame_schema_release(more ? pattern : whole);
    return more ? whole : pattern;
}

/* A value reaching a type check can contain an unentered let or case.
 * The variables a caller can supply are the free ones under the same
 * binding rules used to construct equation frames. */
bool tm_lexical_inputs(Atom *term, VarId *variables, uint32_t *count) {
    TmText scratch = {.relay = true};
    if (!arena_try_init_detached(&scratch.arena)) return false;
    TmCode *code = tm_compile(&scratch, term);
    bool ok = code != NULL;
    if (ok && code->lexical) {
        uint32_t used = 0;
        for (uint32_t i = 0; i < *count; ++i)
            if (relay_free_in(code, variables[i])) variables[used++] = variables[i];
        *count = used;
    }
    tm_text_dispose(&scratch);
    return ok;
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
    if (relay && n == 1 && tm_named(items[0], "work:once")) return TM_FIRST;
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
    if ((n == 3 && tm_named(items[0], "match")) || (n == 1 && tm_named(items[0], "get-atoms")) ||
        (relay && (n == 3 || n == 4) && tm_named(items[0], "transform")))
        return TM_MATCH;
    if (tm_named(items[0], "transform") || (relay && tm_named(items[0], "transform:commit-one")) ||
        tm_named(items[0], "add-atom") ||
        tm_named(items[0], "remove-atom") || tm_named(items[0], "new-space") ||
        tm_named(items[0], "import!") || tm_named(items[0], "import-as!") ||
        (relay && n == 1 && tm_named(items[0], "include")) ||
        tm_named(items[0], "bind!")) return TM_EFFECT;
    if (n == 3 && tm_named(items[0], "map-atom")) return TM_MAP;
    if (n == 3 && tm_named(items[0], "filter-atom")) return TM_FILTER;
    if (n == 5 && tm_named(items[0], "foldl-atom")) return TM_FOLDL;
    return TM_CALL;
}

/* These operations supply a default meaning for an ordinary word.
 * The structural forms that introduce a program, quotation or a lexical
 * clause have fixed syntax. */
bool tm_relay_default(TmOpcode op, const Atom *head) {
    switch (op) {
    case TM_COPY_TERM: case TM_RUN: case TM_CHOICE: case TM_FAIL:
    case TM_COLLECT: case TM_REFLECT: case TM_SERIALIZE: case TM_COUNT:
    case TM_EMPTY: case TM_MATCH: case TM_TYPE: case TM_CHECK: case TM_UNIFY:
    case TM_FOLD: case TM_DELAY: case TM_FORCE: case TM_NEW:
        return true;
    case TM_EFFECT:
        return tm_named(head, "transform");
    case TM_CALL:
        if (head && head->kind == ATOM_SYMBOL && (atom_symbol_current_id(head) == g_builtin_syms.space_len ||
            eval_ordered_space_operation(atom_symbol_current_id(head), NULL) != ORDERED_SPACE_NONE)) return true;
        return tm_named(head, "search") || tm_named(head, "take") ||
               tm_named(head, "propose") || tm_named(head, "preview") || tm_named(head, "commit");
    default:
        return false;
    }
}

/* The names of modules are spelled MODULE::NAME. */
static bool shared_word(const Atom *head) {
    return head->kind == ATOM_SYMBOL && !strstr(symbol_bytes(g_symbols, atom_symbol_current_id(head)), "::");
}

bool tm_calls_shared_word(const Atom *root) {
    if (!root || root->kind != ATOM_EXPR || !root->expr.len) return false;
    const Atom *inline_stack[64];
    const Atom **stack = inline_stack;
    size_t len = 0, cap = sizeof inline_stack / sizeof *inline_stack;
    bool found = false;
    stack[len++] = root;
    while (len) {
        const Atom *text = stack[--len];
        if (!text || text->kind != ATOM_EXPR || !text->expr.len) continue;
        const Atom *head = text->expr.elems[0];
        if (tm_named(head, "quote")) continue;
        if (shared_word(head) && !tm_named(head, "Lam") && !tm_named(head, "idx") &&
            !cetta_relay_operation_named(atom_symbol_current_id(head))) {
            found = true;
            break;
        }
        for (CettaExprIndex i = text->expr.len; i; --i) {
            const Atom *child = text->expr.elems[i - 1];
            if (!child || child->kind != ATOM_EXPR || !child->expr.len) continue;
            if (len == cap) {
                size_t next_cap = cap * 2;
                if (next_cap <= cap || next_cap > SIZE_MAX / sizeof *stack) {
                    found = true;
                    goto done;
                }
                const Atom **grown = stack == inline_stack
                    ? malloc(next_cap * sizeof *grown)
                    : realloc(stack, next_cap * sizeof *grown);
                if (!grown) { found = true; goto done; }
                if (stack == inline_stack) memcpy(grown, inline_stack, len * sizeof *grown);
                stack = grown; cap = next_cap;
            }
            stack[len++] = child;
        }
    }
done:
    if (stack != inline_stack) free(stack);
    return found;
}

typedef enum {
    TM_COMPILE_HEAD,
    TM_COMPILE_CHILDREN,
    TM_COMPILE_CLAUSES,
} TmCompileStage;

typedef struct {
    TmCode *code;
    Atom *source;
    TmCompileStage stage;
    uint32_t index;
    Atom *let_sym;
    Atom *clause_body;
    Atom *pairs;
    bool sequential;
} TmCompileFrame;

/* Returns 0 on failure (or cycle), 1 when *done_out is already compiled,
 * 2 when a new frame was pushed onto *stack for compound compilation. */
static int compile_enter(TmText *text, Atom *source, TmCode **done_out,
                         TmCompileFrame **stack, TmCompileFrame *inline_stack,
                         size_t *sp, size_t *cap) {
    if (!source) return 0;
    TmCode **slot = NULL;
    if (text->code_count < 32) {
        for (TmCode *old = text->allocated; old; old = old->allocated_next)
            if (old->source == source && old->home == text->home) {
                if (!old->compiled) return 0;
                *done_out = old;
                return 1;
            }
    } else {
        size_t table_cap = text->code_capacity;
        if (text->code_count >= table_cap - table_cap / 4 && !index_code(text)) return 0;
        slot = source_slot(text->code_by_source, text->code_capacity, source,
                           text->home);
        if (*slot) {
            if (!(*slot)->compiled) return 0;
            *done_out = *slot;
            return 1;
        }
    }
    TmCode *code = calloc(1, sizeof *code);
    if (!code) return 0;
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
        *done_out = code;
        return 1;
    }
    if (source->kind != ATOM_EXPR || !source->expr.len) {
        code->compiled = true;
        *done_out = code;
        return 1;
    }
    uint64_t n = source->expr.len - 1;
    if (n >= UINT32_MAX || n > SIZE_MAX / sizeof *code->children) return 0;
    code->arity = (uint32_t)n;
    if (*sp == *cap) {
        size_t next_cap = *cap * 2;
        if (next_cap <= *cap || next_cap > SIZE_MAX / sizeof **stack) return 0;
        TmCompileFrame *grown = *stack == inline_stack
            ? malloc(next_cap * sizeof *grown)
            : realloc(*stack, next_cap * sizeof *grown);
        if (!grown) return 0;
        if (*stack == inline_stack) memcpy(grown, inline_stack, (*sp) * sizeof *grown);
        *stack = grown;
        *cap = next_cap;
    }
    (*stack)[(*sp)++] = (TmCompileFrame){
        .code = code,
        .source = source,
        .stage = TM_COMPILE_HEAD,
        .index = 0,
    };
    return 2;
}

static TmCode *compile(TmText *text, Atom *root) {
    TmCompileFrame inline_stack[64];
    TmCompileFrame *stack = inline_stack;
    size_t sp = 0, cap = sizeof inline_stack / sizeof *inline_stack;
    TmCode *child_result = NULL;
    bool has_child = false;
    int first = compile_enter(text, root, &child_result, &stack, inline_stack, &sp, &cap);
    if (first == 0) return NULL;
    if (first == 1) return child_result;
    while (sp) {
        TmCompileFrame *frame = &stack[sp - 1];
        TmCode *code = frame->code;
        Atom *source = frame->source;
        Atom **items = source->expr.elems;
        if (frame->stage == TM_COMPILE_HEAD) {
            if (!has_child) {
                int r = compile_enter(text, items[0], &child_result,
                                      &stack, inline_stack, &sp, &cap);
                if (r == 0) goto fail;
                if (r == 2) continue;
                frame = &stack[sp - 1];
            }
            has_child = false;
            code->head = child_result;
            code->shared = text->home && shared_word(items[0]);
            code->names_module = text->home && tm_named(items[0], "Lam") &&
                tm_calls_shared_word(source);
            code->lexical = code->head->lexical;
            code->contextual = code->head->contextual || tm_named(items[0], "ctx");
            if (code->arity) {
                code->children = calloc(code->arity, sizeof *code->children);
                if (!code->children) goto fail;
            }
            frame->stage = TM_COMPILE_CHILDREN;
            frame->index = 0;
        }
        if (frame->stage == TM_COMPILE_CHILDREN) {
            if (has_child) {
                has_child = false;
                code->children[frame->index] = child_result;
                code->lexical |= child_result->lexical;
                code->contextual |= child_result->contextual;
                ++frame->index;
            }
            bool pushed = false;
            while (frame->index < code->arity) {
                uint32_t idx = frame->index;
                int r = compile_enter(text, items[idx + 1], &child_result,
                                      &stack, inline_stack, &sp, &cap);
                if (r == 0) goto fail;
                if (r == 2) { pushed = true; break; }
                frame = &stack[sp - 1];
                code->children[idx] = child_result;
                code->lexical |= child_result->lexical;
                code->contextual |= child_result->contextual;
                ++frame->index;
            }
            if (pushed) continue;
            code->op = tm_expression_opcode(source, text->relay);
            if (code->op == TM_REFLECT) {
                if (tm_named(items[0], "superpose"))
                    code->scatter = text->relay ? TM_ALTERNATIVES : TM_HELD_TUPLE;
                else if (tm_named(items[0], "emit")) code->scatter = TM_HELD_TUPLE;
            }
            if (code->op == TM_SERIALIZE)
                code->order = code->arity == 2 && tm_named(items[1], "canonical") ? TM_ORDER_CANONICAL :
                    code->arity == 2 && tm_named(items[1], "any") ? TM_ORDER_ANY : TM_ORDER_INVALID;
            if (code->op == TM_LET_STAR || code->op == TM_CASE) {
                bool sequential = code->op == TM_LET_STAR;
                Atom *pairs = items[sequential ? 1 : 2];
                code->lexical = true;
                code->clause_count = (uint32_t)pairs->expr.len;
                if (code->clause_count) {
                    code->clauses = arena_alloc(&text->arena, code->clause_count * sizeof *code->clauses);
                    if (!code->clauses) goto fail;
                }
                Atom *let = atom_symbol(&text->arena, "let");
                if (!let) goto fail;
                frame->stage = TM_COMPILE_CLAUSES;
                frame->index = code->clause_count;
                frame->let_sym = let;
                frame->clause_body = items[2];
                frame->pairs = pairs;
                frame->sequential = sequential;
                if (code->clause_count) continue;
            }
        }
        if (frame->stage == TM_COMPILE_CLAUSES) {
            if (has_child) {
                has_child = false;
                code->clauses[frame->index - 1] = child_result;
                --frame->index;
            }
            bool pushed = false;
            while (frame->index) {
                uint32_t idx = frame->index;
                Atom **pair = frame->pairs->expr.elems[idx - 1]->expr.elems;
                Atom *fields[] = {frame->let_sym, pair[0],
                                  frame->sequential ? pair[1] : items[1],
                                  frame->sequential ? frame->clause_body : pair[1]};
                frame->clause_body = atom_expr(&text->arena, fields, 4);
                int r = compile_enter(text, frame->clause_body, &child_result,
                                      &stack, inline_stack, &sp, &cap);
                if (r == 0) goto fail;
                if (r == 2) { pushed = true; break; }
                frame = &stack[sp - 1];
                code->clauses[idx - 1] = child_result;
                --frame->index;
            }
            if (pushed) continue;
        }
        if (code->op == TM_LET || (code->op == TM_DELAY && code->arity == 3))
            code->binding = tm_named(items[0], "chain") ? 2 : 1;
        if (code->op == TM_NEW) code->binding = 1;
        if (code->op == TM_MAP || code->op == TM_FILTER) code->binding = 2;
        if (code->op == TM_FOLDL) {
            code->binding = 3;
            code->pattern = atom_expr2(&text->arena, items[3], items[4]);
            if (!code->pattern) goto fail;
        }
        if (code->binding) {
            code->lexical = true;
            if (!code->pattern) code->pattern = items[code->binding];
            code->schema = source_schema(code->pattern, code, &text->arena);
            if (!code->schema) goto fail;
            code->local = text->relay && tm_local_pattern(code->pattern);
        }
        code->compiled = true;
        child_result = code;
        has_child = true;
        --sp;
    }
    if (stack != inline_stack) free(stack);
    return child_result;
fail:
    if (stack != inline_stack) free(stack);
    return NULL;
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
        free(code->own_names);
        free(code->children);
        free(code);
    }
}

/* How often names are written in a term. Terms share their parts, so the
 * count of a part is kept: the time is that of the shared term, whatever the
 * length of its text. */
typedef struct {
    const Atom *term;
    CettaExprIndex next;
    uint64_t times;
} TmWritten;

typedef struct {
    CettaU64Index known;      /* a part, to its place in TIMES */
    uint64_t *times;
    uint32_t len, cap;
    TmWritten *stack;
    size_t stack_cap;
} TmNameCount;

static uint64_t written_sum(uint64_t a, uint64_t b) { return a > UINT64_MAX - b ? UINT64_MAX : a + b; }

static bool times_written(TmNameCount *count, const Atom *source, VarId name, uint64_t *times) {
    size_t len = 0;
    uint64_t last = 0;
    bool done = false;
    if (!source || !atom_has_vars(source)) return true;
    for (const Atom *enter = source; !done;) {
        if (enter) {
            uint32_t at;
            if (enter->kind == ATOM_VAR) last = var_id_eq(enter->var_id, name);
            else if (enter->kind != ATOM_EXPR || !atom_has_vars(enter)) last = 0;
            else if (cetta_u64_index_find(&count->known, (uintptr_t)enter, &at)) last = count->times[at];
            else {
                if (len == count->stack_cap) {
                    size_t cap = len ? len * 2u : 64u;
                    TmWritten *grown = realloc(count->stack, cap * sizeof *grown);
                    if (!grown) return false;
                    count->stack = grown;
                    count->stack_cap = cap;
                }
                count->stack[len++] = (TmWritten){.term = enter};
                enter = enter->expr.len ? enter->expr.elems[0] : NULL;
                last = 0;
                if (enter) continue;
            }
        }
        /* LAST is the count of a part that is complete. */
        for (enter = NULL; !enter && !done;) {
            if (!len) { done = true; break; }
            TmWritten *top = &count->stack[len - 1u];
            top->times = written_sum(top->times, last);
            if (++top->next < top->term->expr.len) enter = top->term->expr.elems[top->next];
            else {
                if (count->len == count->cap) {
                    uint32_t cap = count->cap ? count->cap * 2u : 64u;
                    uint64_t *grown = cap > count->cap ? realloc(count->times, cap * sizeof *grown) : NULL;
                    if (!grown) return false;
                    count->times = grown;
                    count->cap = cap;
                }
                count->times[count->len] = last = top->times;
                if (cetta_u64_index_insert(&count->known, (uintptr_t)top->term, count->len) !=
                    CETTA_GSLT_U32_INDEX_INSERTED_V1) return false;
                ++count->len;
                --len;
            }
        }
    }
    *times = written_sum(*times, last);
    return true;
}

static void forget_counts(TmNameCount *count) {
    cetta_u64_index_free(&count->known);
    count->len = 0;
}

/* Find the names in PATTERN that LEFT and SOURCE have in the collection WHOLE
 * and nowhere else. */
typedef struct {
    TmNameCount count;
    const Atom *whole, *left, *source;
    VarId *names;
    uint32_t len, cap;
} TmOwnNames;

static bool own_names_in(TmOwnNames *own, const Atom *pattern) {
    if (pattern->kind == ATOM_VAR) {
        VarId name = pattern->var_id;
        uint64_t all = 0, here = 0;
        if (!cetta_frame_identity_is_none(name.epoch)) return true;
        for (uint32_t i = 0; i < own->len; ++i) if (var_id_eq(own->names[i], name)) return true;
        bool counted = times_written(&own->count, own->left, name, &all) &&
            times_written(&own->count, own->source, name, &all) &&
            times_written(&own->count, own->whole, name, &here);
        forget_counts(&own->count);
        if (!counted) return false;
        /* The largest count stands for all that are larger. */
        if (all != here || all == UINT64_MAX) return true;
        if (own->len == own->cap) {
            uint32_t cap = own->cap ? own->cap * 2u : 8u;
            VarId *grown = realloc(own->names, (size_t)cap * sizeof *grown);
            if (!grown) return false;
            own->names = grown;
            own->cap = cap;
        }
        own->names[own->len++] = name;
        return true;
    }
    if (pattern->kind != ATOM_EXPR || atom_is_list_form(pattern) || !atom_has_vars(pattern)) return true;
    for (CettaExprIndex i = 0; i < pattern->expr.len; ++i)
        if (!own_names_in(own, pattern->expr.elems[i])) return false;
    return true;
}

/* MATCH keeps the names that are its own in every place it stands in. */
static void keep_own_names(TmCode *match, TmOwnNames *own) {
    if (!match->names_read) {
        match->names_read = true;
        match->own_names = own->names;
        match->own_count = own->len;
        own->names = NULL;
        own->cap = 0;
    } else {
        uint32_t kept = 0;
        for (uint32_t i = 0; i < match->own_count; ++i)
            for (uint32_t k = 0; k < own->len; ++k)
                if (var_id_eq(match->own_names[i], own->names[k])) {
                    match->own_names[kept++] = match->own_names[i];
                    break;
                }
        match->own_count = kept;
    }
    own->len = 0;
}

static bool collects_a_match(const TmCode *code, const TmCode *part) {
    return code->op == TM_COLLECT && part->arity == 3 && part->head &&
        tm_named(part->head->source, "match") && part->children[0]->source->kind != ATOM_EXPR &&
        part->children[1]->source->kind == ATOM_EXPR;
}

/* Say of each match in a compiled text, LEFT and SOURCE being all of it,
 * which names nobody can ask its answers for. Equations share the code of a
 * term they share, so each place where a match stands has a say. */
bool tm_mark_collections(TmText *text, TmCode *root, const Atom *left, const Atom *source) {
    uint32_t visit = ++text->marking;
    TmCode **stack = NULL;
    size_t len = 0, cap = 0;
    bool ok = true;
    TmOwnNames own = {.left = left, .source = source};
    for (TmCode *code = root; ok && code; code = len ? stack[--len] : NULL) {
        if (code->marked == visit) continue;
        code->marked = visit;
        size_t next = (size_t)code->arity + code->clause_count + 1u;
        if (next > cap - len) {
            size_t more = (cap + next) * 2u;
            TmCode **grown = realloc(stack, more * sizeof *grown);
            if (!grown) { ok = false; break; }
            stack = grown;
            cap = more;
        }
        for (size_t i = 0; i < next; ++i) {
            TmCode *part = i < code->arity ? code->children[i] :
                i + 1u < next ? code->clauses[i - code->arity] : code->head;
            if (!part) continue;
            if (part->op == TM_MATCH) {
                own.whole = code->source;
                if (!collects_a_match(code, part)) part->names_asked = true;
                else if (own_names_in(&own, part->children[1]->source)) keep_own_names(part, &own);
                else ok = false;
            }
            stack[len++] = part;
        }
    }
    if (root && root->op == TM_MATCH) root->names_asked = true;
    free(own.count.times);
    free(own.count.stack);
    free(own.names);
    free(stack);
    return ok;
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
    tm_relay_pure_drop(program->pure_cache);
    relay_admission_release(program->admission);
    for (uint32_t i = 0; i < program->text_count; ++i) release_text(program->texts[i]);
    release_signature(program->signature);
    cetta_u64_index_free(&program->declaration_index);
    cetta_u64_index_free(&program->overrides);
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
    return contextual_root(head) || tm_named(head, "capture");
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

static bool order_fields(TmProgram *program, TmStrategy *strategy, Atom *fields) {
    uint32_t arity = (uint32_t)(fields->expr.len - 1);
    const AbtSignatureEntry *binding = abt_signature_lookup(&program->binders, strategy->head, arity);
    if (!binding) return strategy_error(program, strategy, "ExpectedFixedFields");
    Atom *word = strategy->declaration->expr.elems[2];
    strategy->capture = tm_named(word->expr.elems[0], "demand");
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

/* A single demand declaration can refer to a field common to several
 * arities. Look up its position in each constructor independently. */
static bool resolve_strategy(TmProgram *program, TmStrategy *strategy, TmFields *signatures) {
    for (TmStrategy *prior = strategy->next; prior; prior = prior->next)
        if (strategy->head == prior->head)
            return strategy_error(program, strategy, "AmbiguousStrategy");
    bool found = false;
    for (TmFields *entry = signatures; entry; entry = entry->next) {
        if (entry->head->kind != ATOM_SYMBOL || atom_symbol_current_id(entry->head) != strategy->head) continue;
        TmStrategy *order = strategy;
        if (found) {
            if (!program->relay) return strategy_error(program, strategy, "AmbiguousConstructor");
            order = arena_alloc(&program->arena, sizeof *order);
            if (!order) return false;
            *order = (TmStrategy){.head = strategy->head, .declaration = strategy->declaration,
                                  .next = program->strategies};
            program->strategies = order;
        }
        if (!order_fields(program, order, entry->fields)) return false;
        found = true;
    }
    return found || strategy_error(program, strategy, "UnknownConstructor");
}

static bool read_equation(TmText *text, Atom *source, uint64_t publication) {
    Atom *left = source->expr.elems[1];
    TmCode *body = tm_compile(text, source->expr.elems[2]);
    BindingsFrameSchema *schema = body ? equation_schema(source, body, text->relay, text->code_count) : NULL;
    if (!schema) return false;
    if (text->relay && !tm_mark_collections(text, body, left, source->expr.elems[2])) return false;
    TmEquation *rule = &text->equations[text->len++];
    *rule = (TmEquation){.head = tm_equation_head(left), .publication = publication,
                         .left = left, .body = body,
                         .schema = schema, .home = text->home,
                         .names_head = names_head(left),
                         .scalar_pattern = scalar_pattern(left),
                         .local = text->relay && tm_local_pattern(left) &&
                             abt_scope_check(&text->signature->binders, 0, left)};
    /* A bijection is a property of the equation. The caller separately
     * decides whether the current demand supplies values for its slots. */
    if (!rule->scalar_pattern || left->expr.len < 2 ||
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
                             tm_named(head, "Opaque") || tm_named(head, "FromParameter")))
        kind = &text->families;
    else if (tm_named(head, "->") || (text->relay && tm_named(head, "Pi"))) {
        if (subject->kind == ATOM_SYMBOL && type->expr.len > 1) kind = &text->arrows;
    } else if ((tm_named(head, "seq") || (text->relay && tm_named(head, "demand"))) &&
               subject->kind == ATOM_EXPR && subject->expr.len == 2 &&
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
        if (ok && relay && !declares)
            text->rules.last->publication = space_occurrence_number_at64(space, at.logical_index);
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
        if (!source || !read_equation(text, source, it->publication)) return false;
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

/* A declaration can introduce binders, constructors or an evaluation
 * strategy under a name other than that of the operation being checked.
 * Compare the declaration streams independently of incremental text cuts. */
static const TmStatement *context_statement(const TmProgram *p, uint32_t *next, bool families) {
    while (*next < p->text_count) {
        const TmText *t = p->texts[(*next)++];
        const TmStatement *it = families ? t->families.first : t->strategies.first;
        if (it) return it;
    }
    return NULL;
}

bool tm_same_typing_context(const TmProgram *before, const TmProgram *after) {
    if (before->signature != after->signature &&
        !declares_same_binders(before->signature, after->texts, after->text_count)) return false;
    for (unsigned group = 0; group < 2; ++group) {
        uint32_t i = 0, j = 0;
        const TmStatement *a = NULL, *b = NULL;
        for (;;) {
            if (!a) a = context_statement(before, &i, group == 0);
            if (!b) b = context_statement(after, &j, group == 0);
            if (!a || !b) {
                if (a != b) return false;
                break;
            }
            if (!atom_eq(a->atom, b->atom)) return false;
            a = a->next;
            b = b->next;
        }
    }
    return true;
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

/* Prefer the caller's own reading of an unchanged import. A temporary
 * program may have read the same declarations under other binders.
 * read_texts still checks the combined signature before using any text. */
static TmText *linked_text(CettaLibraryContext *context, Space *space,
                           const TmProgram *program, const TmProgram *earlier) {
    const struct CettaTmettaRuntime *runtime = context->tmetta_runtime;
    SpaceTheoryToken token = space_theory_token(space);
    bool relay = program->relay;
    if (!space || space_theory_token_cacheable(token)) {
        if (earlier && program->text_count < earlier->own) {
            TmText *text = earlier->texts[program->text_count];
            if (space_theory_token_eq(text->token, token)) return retain_text(text);
        }
        for (uint32_t i = 0; i < runtime->text_count; ++i) {
            TmText *text = runtime->texts[i];
            if (text->relay == relay && space_theory_token_eq(text->token, token))
                return retain_text(text);
        }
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
    if (program->relay && !add_text(program, linked_text(context, NULL, program, earlier))) return false;
    for (uint32_t i = 0; i < linked; ++i)
        if (!add_text(program, linked_text(context, space_dependency_at(space, i), program, earlier)))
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

/* Whether a value of the function or given to it is held against this type.
 * A type with variables of its own or with Pi never waits for a declaration. */
static bool checks_values(const TmDeclaration *read) {
    const Atom *type = read->type;
    if (read->dependent || read->schema || type->kind != ATOM_EXPR || !type->expr.len ||
        !tm_named(type->expr.elems[0], "->")) return false;
    for (CettaExprIndex i = 1; i < type->expr.len; ++i)
        if (!tm_named(type->expr.elems[i], "Atom") && !tm_named(type->expr.elems[i], "%Undefined%")) return true;
    return false;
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
    if (checks_values(read)) program->checks_values = true;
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
    for (size_t i = 0; program->relay && i < program->len; ++i) {
        const TmEquation *eq = program->equations[i];
        const Atom *left = eq->left;
        if (eq->home || !eq->head || left->kind != ATOM_EXPR || !left->expr.len ||
            left->expr.len - 1 >= UINT32_MAX ||
            !tm_relay_default(tm_expression_opcode(left, true), left->expr.elems[0])) continue;
        uint64_t key = tm_call_key(eq->head, (uint32_t)(left->expr.len - 1));
        CettaGsltU32IndexInsertResultV1 status = cetta_u64_index_insert(&program->overrides, key, 1);
        if (status != CETTA_GSLT_U32_INDEX_INSERTED_V1 &&
            status != CETTA_GSLT_U32_INDEX_DUPLICATE_V1) return false;
    }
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
