#include "atoms.h"
#include "eval.h"
#include "activation.h"
#include "delay_service.h"
#include "term_constructors.h"
#include "petta_semantics.h"
#include "scalar_trie.h"
#include "u64_index.h"
#include "var_index.h"
#include <assert.h>

typedef struct PlInput {
    VarId id;
    Term *term;
    Atom *source;
} PlInput;
typedef struct {
    Arena arena;
    CettaTermGraphAssumptions keys;
    CettaTermConstructors names;
} GraphViews;
typedef struct {
    Pl *p;
    bool petta;
    CettaVarIndex index;
    PlInput *vars;
    size_t len, cap;
    CettaU64Index seen;
    Term **nodes;
    GraphViews *views;
    size_t used, capacity;
} Import;

/* A Prolog name needs a stable spelling. Register a runtime symbol at
 * the crossing, whether it is an atom, a nested functor or the call. */
static Term *import_symbol(Pl *p, SymbolId id, unsigned arity) {
    if (id == SYMBOL_ID_NONE)
        return NULL;
    const char *s = symbol_bytes(g_symbols, id);
    size_t n = symbol_len(g_symbols, id);
    /* Reject invalid byte strings before escaping embedded zeros.
     * Otherwise two different host symbols could denote the same atom. */
    if (!cetta_scalar_trie_valid_utf8((const uint8_t *)s, n))
        return NULL;
    if (!memchr(s, 0, n)) {
        return g_symbols == p->symbols ? pl_named(p, s, arity) : functor(p, s, arity);
    }
    char *text = pl_raw(p->heap, 2 * n + 1), *dst = text;
    for (size_t i = 0; i < n; i++) {
        if (s[i])
            *dst++ = s[i];
        else {
            *dst++ = (char)0xc0;
            *dst++ = (char)0x80;
        }
    }
    *dst = 0;
    return functor(p, text, arity);
}

Name pl_symbol_spelling(Pl *p, SymbolId id) {
    Name text = symbol_bytes(p->symbols, id);
    if (strlen(text) == symbol_len(p->symbols, id))
        return text;
    Term *escaped = import_symbol(p, id, 0);
    if (!escaped)
        pl_exhausted();
    return pl_name(escaped);
}

/* Only the reader and string operations need a zero-terminated spelling.
 * Intern the actual byte span, including embedded NUL, in the term domain. */
SymbolId pl_spelling_id(SymbolTable *symbols, Arena *pool, Name s) {
    if (!strchr(s, 0xc0)) {
        SymbolId id = symbol_try_intern_bytes(symbols, (const uint8_t *)s, strlen(s));
        if (!id)
            pl_exhausted();
        return id;
    }
    ArenaMark mark = arena_mark(pool);
    uint8_t *bytes = pl_raw(pool, strlen(s));
    size_t n = 0;
    while (*s) {
        if (!strncmp(s, "\xc0\x80", 2)) {
            bytes[n++] = 0;
            s += 2;
        } else
            bytes[n++] = (uint8_t)*s++;
    }
    SymbolId id = symbol_try_intern_bytes(symbols, bytes, n);
    arena_reset(pool, mark);
    if (!id)
        pl_exhausted();
    return id;
}
typedef struct PlEscapedName {
    struct PlEscapedName *next;
    SymbolId symbol;
    char spelling[];
} EscapedName;
Name pl_escaped_name(Pl *p, Name s) {
    SymbolId id = pl_spelling_id(p->symbols, &p->scratch, s);
    for (EscapedName *e = p->escaped; e; e = e->next)
        if (e->symbol == id)
            return e->spelling;
    size_t size = strlen(s) + 1;
    EscapedName *e = pl_raw(&p->db, sizeof(*e) + size);
    memcpy(e->spelling, s, size);
    e->symbol = id;
    e->next = p->escaped;
    p->escaped = e;
    return e->spelling;
}
static SymbolId host_symbol(Arena *pool, Name s) {
    return pl_spelling_id(g_symbols, pool, s);
}
/* A name is the address of a spelling that lives as long as the session:
 * the symbol table's, or an escaped spelling in the session's database.
 * Intern each name once per session instead of on every conversion,
 * remembering its symbol in an open-addressed table keyed by address. */
static size_t name_slot(const PlNameSymbol *slots, size_t mask, Name name) {
    size_t i = (size_t)(((uintptr_t)name >> 3) * UINT64_C(0x9e3779b97f4a7c15) >> 32) & mask;
    while (slots[i].name && slots[i].name != name)
        i = (i + 1) & mask;
    return i;
}
#ifndef NDEBUG
static bool interned(const Pl *p, Name name, SymbolId id) {
    if (symbol_bytes(p->symbols, id) == name)
        return true;
    for (const EscapedName *e = p->escaped; e; e = e->next)
        if (e->spelling == name)
            return true;
    return false;
}
#endif
SymbolId pl_name_symbol(Pl *p, Name name) {
    size_t mask = p->name_capacity - 1;
    if (p->name_capacity) {
        size_t i = name_slot(p->name_symbols, mask, name);
        if (p->name_symbols[i].name)
            return p->name_symbols[i].symbol;
    }
    SymbolId id = pl_spelling_id(p->symbols, &p->scratch, name);
    /* Every key is an interned name, so no address is reused for another
     * spelling while the session lives and each later hit is exact. */
    assert(interned(p, name, id));
    if (2 * (p->name_count + 1) > p->name_capacity) {
        size_t capacity = p->name_capacity ? 2 * p->name_capacity : 256;
        PlNameSymbol *slots = calloc(capacity, sizeof(*slots));
        if (!slots)
            return id;
        for (size_t i = 0; i < p->name_capacity; i++)
            if (p->name_symbols[i].name)
                slots[name_slot(slots, capacity - 1, p->name_symbols[i].name)] =
                    p->name_symbols[i];
        free(p->name_symbols);
        p->name_symbols = slots;
        p->name_capacity = capacity;
        mask = capacity - 1;
    }
    p->name_symbols[name_slot(p->name_symbols, mask, name)] =
        (PlNameSymbol){.name = name, .symbol = id};
    p->name_count++;
    return id;
}

/* What else a name leads to. NULL if the table does not have it. */
static PlNameSymbol *name_entry(const Pl *p, Name name) {
    if (!p->name_capacity)
        return NULL;
    PlNameSymbol *known =
        p->name_symbols + name_slot(p->name_symbols, p->name_capacity - 1, name);
    return known->name ? known : NULL;
}
Operator **pl_operators_of(const Pl *p, Name name) {
    PlNameSymbol *known = name_entry(p, name);
    return known ? &known->operators : NULL;
}
struct PlModule **pl_module_of(const Pl *p, Name name) {
    PlNameSymbol *known = name_entry(p, name);
    return known ? &known->module : NULL;
}

/* A symbol has no mutable fields. Its session spelling and its constant
 * term have the same lifetime. Compounds, including f(), never enter
 * this table. */
Term *pl_shared_symbol(Pl *p, Name name) {
    size_t i = p->name_capacity ? name_slot(p->name_symbols, p->name_capacity - 1, name) : 0;
    if (!p->name_capacity || !p->name_symbols[i].name) {
        pl_name_symbol(p, name);
        if (!p->name_capacity)
            return NULL;
        i = name_slot(p->name_symbols, p->name_capacity - 1, name);
        if (!p->name_symbols[i].name)
            return NULL;
    }
    if (!p->name_symbols[i].constant)
        p->name_symbols[i].constant = pl_constant(p, name);
    return p->name_symbols[i].constant;
}
/* The spelling dictionary belongs to the term domain. A name in the Prolog
 * session is observable while somebody holds it. In a private domain, newly
 * interned names are also observable until the next sweep. Never enumerate
 * another client's private names in a shared domain. */
typedef struct {
    Pl *p;
    const PlCall *call;
    PlMap visited, names;
    PlAnswers found;
    bool functors; /* instead of the names */
} NameView;

static void visit_name(NameView *v, Name name) {
    if (!name || v->functors || pl_lookup(&v->names, name))
        return;
    pl_remember(v->p, &v->names, name, v);
    pl_answer(v->p, v->call, &v->found, pl_symbol_atom(v->p, name), NULL, NULL);
}

void pl_functor_in_use(Pl *p, SymbolId name, uint32_t arity) {
    uint64_t key = (uint64_t)name << 32 | arity;
    switch (cetta_u64_index_insert(&p->names.functors_seen, key, 0)) {
    case CETTA_GSLT_U32_INDEX_INSERTED_V1: break;
    case CETTA_GSLT_U32_INDEX_DUPLICATE_V1: return;
    default: pl_exhausted();
    }
    PUSH(p->names.functors, p->names.functor_count, p->names.functor_room, key);
}
static void visit_functor(NameView *v, Name name, unsigned arity) {
    if (v->functors)
        pl_functor_in_use(v->p, pl_name_symbol(v->p, name), arity);
    visit_name(v, name);
}
static void visit_term_names(NameView *v, Term *term) {
    if (!term)
        return;
    Term *local[16], **todo = local;
    size_t n = 1, cap = 16;
    local[0] = term;
    while (n) {
        Term *t = deref(todo[--n]);
        if (pl_tag(t) != FUNCTOR && pl_tag(t) != PL_NULLARY)
            continue;
        if (pl_arity(t) || pl_tag(t) == PL_NULLARY)
            visit_functor(v, pl_name(t), pl_arity(t));
        else
            visit_name(v, pl_name(t));
        if (!pl_arity(t) || pl_lookup(&v->visited, t))
            continue;
        pl_remember(v->p, &v->visited, t, t);
        for (unsigned i = 0; i < pl_arity(t); ++i) {
            if (n == cap)
                todo = pl_spill(todo, local, &cap, sizeof(*todo));
            todo[n++] = raw_arg(t, i);
        }
    }
    if (todo != local)
        pl_drop(todo);
}

static void visit_value_name(PlValue *value, void *data) {
    NameView *v = data;
    if (value->kind == PL_HELD_SYMBOL)
        visit_name(v, pl_symbol_spelling(v->p, value->symbol));
}

static void visit_program(NameView *v) {
    Pl *p = v->p;
    Name name;
    unsigned arity;
    for (uint32_t at = 0; pl_next_builtin(p, &at, &name, &arity);)
        visit_functor(v, name, arity);
    for (Operator *op = p->ops; op; op = op->next)
        if (op->priority > 0)
            visit_name(v, op->name);
    for (Pred *pred = p->predicates.first; pred; pred = pred->later) {
        if (!pred->defined) continue;
        visit_functor(v, pred->name, pred->arity);
        visit_name(v, pred->module);
        for (Link *link = pred->all.first; link; link = link->next) {
            Clause *c = link->clause;
            if (c->died == UINT64_MAX || p->transactions) {
                if (c->source) {
                    visit_name(v, c->source->file);
                    visit_name(v, c->source->unit);
                }
                visit_term_names(v, c->head);
                visit_term_names(v, pl_pattern(c));
                visit_term_names(v, c->code->term);
            }
        }
    }
}
/* How many functors the program and the terms have that a collection has met. */
size_t pl_functor_count(Pl *p) {
    NameView v = {.p = p, .functors = true};
    visit_program(&v);
    return p->names.functor_count;
}
/* How many names there are for current_atom/1. Those from before the session all count. */
size_t pl_names_in_view(const Pl *p) {
    SymbolId end = atomic_load_explicit(&p->symbols->entry_len, memory_order_acquire);
    if (!p->owns_domain || !p->names.sweeps)
        return end - 1;
    size_t n = p->names.first - 1 + (end - p->names.since);
    for (SymbolId i = p->names.first; i < p->names.since; ++i)
        n += p->names.held[i / 64] >> i % 64 & 1;
    return n;
}
/* '$current_functor'(?Name, ?Arity): the same for functors. The values of global
 * variables are among the terms that the collection has met. */
bool pl_current_functor(Pl *p, const PlCall *call) {
    NameView v = {.p = p, .call = call, .functors = true};
    visit_program(&v);
    const Atom *name = pl_scan_resolve(p, call->args[0]), *arity = pl_scan_resolve(p, call->args[1]);
    for (size_t i = 0; i < p->names.functor_count; ++i) {
        uint64_t key = p->names.functors[i];
        SymbolId id = (SymbolId)(key >> 32);
        uint32_t n = (uint32_t)key;
        if ((name->kind == ATOM_VAR || (name->kind == ATOM_SYMBOL && atom_symbol_current_id(name) == id)) &&
            (arity->kind == ATOM_VAR || (pl_is_int64(arity) && arity->ground.ival == n)))
            pl_answer(p, call, &v.found, pl_symbol_atom(p, pl_symbol_spelling(p, id)),
                      pl_integer_atom(p, n), NULL);
    }
    return pl_answers(p, call, &v.found);
}
/* '$current_atom'(-Name): the collection before this goal has looked. */
bool pl_current_atom(Pl *p, const PlCall *call) {
    NameView v = {.p = p, .call = call};
    visit_program(&v);
    if (p->globals) {
        for (Global *e = p->globals->names; e; e = e->next)
            visit_name(&v, e->name);
        pl_each_value(p->globals, visit_value_name, &v);
    }
    for (SymbolId i = 0; p->names.held && i < p->names.since; ++i)
        if (p->names.held[i / 64] >> i % 64 & 1)
            visit_name(&v, pl_symbol_spelling(p, i));
    if (p->owns_domain) {
        SymbolId end = atomic_load_explicit(&p->symbols->entry_len, memory_order_acquire);
        for (SymbolId i = p->names.since; i < end; ++i)
            visit_name(&v, pl_symbol_spelling(p, i));
    }
    return pl_answers(p, call, &v.found);
}

/* A constructor can be reached from several roots of the same
 * sealed graph. Open only visited nodes and identify a node together
 * with the actual parameters it sees. The views live for one import. */
static GraphViews *views(Import *scope) {
    if (scope->views)
        return scope->views;
    GraphViews *v = calloc(1, sizeof(*v));
    if (!v || !arena_try_init_detached(&v->arena)) {
        free(v);
        return NULL;
    }
    v->names = (CettaTermConstructors){
        symbol_try_intern_cstr(g_symbols, "[]"),
        symbol_try_intern_cstr(g_symbols, pl_swi(scope->p) ? "[|]" : "."), pl_swi(scope->p)};
    if (!v->names.nil || !v->names.cell) {
        arena_free(&v->arena);
        free(v);
        return NULL;
    }
    scope->views = v;
    return v;
}
/* A bare parameterized node has no actuals. Give its missing
 * parameters fresh identities, shared by every edge of this root. */
static Atom *parameters(GraphViews *v, const Atom *a, const CettaTermGraphRef *ref,
                        Atom *const *values, uint32_t count) {
    uint32_t required;
    term_graph_node_params(ref->graph, ref->node, &required);
    if (count == required)
        return (Atom *)a;
    if (count > required || required > UINT32_MAX - 2)
        return NULL;
    Atom *carrier = atom_expr_builder_begin(&v->arena, required + 2u);
    if (!carrier)
        return NULL;
    Atom **fields = carrier->expr.elems;
    fields[0] = atom_internal_tag(&v->arena, CETTA_INTERNAL_TAG_RATIONAL);
    if (!fields[0])
        return NULL;
    fields[1] = atom_is_rational_node(a) ? (Atom *)a : a->expr.elems[1];
    for (uint32_t i = 0; i < required; i++) {
        fields[i + 2] =
            i < count ? values[i] : atom_var_with_literal(&v->arena, "_", fresh_var_id());
        if (!fields[i + 2])
            return NULL;
    }
    return atom_expr_builder_finish(&v->arena, carrier);
}
static Term *import_leaf(Import *scope, const Atom *a) {
    Pl *p = scope->p;
    if (a->kind == ATOM_VAR) {
        /* Parameters supplied by the importer have no host binding
         * to export. The node memo retains their repeated occurrences. */
        if (scope->views && a->arena_id == scope->views->arena.identity)
            return variable(p);
        size_t i = cetta_var_index_find_records(&scope->index, scope->vars, sizeof(PlInput),
                                                scope->len, a->var_id);
        if (i != SIZE_MAX)
            return scope->vars[i].term;
        Term *t = variable(p);
        PUSH(scope->vars, scope->len, scope->cap, ((PlInput){a->var_id, t, (Atom *)a}));
        if (!cetta_var_index_note_records(&scope->index, scope->vars, sizeof(PlInput), scope->len))
            return NULL;
        return t;
    }
    if (a->kind == ATOM_SYMBOL)
        return import_symbol(p, atom_symbol_register_id(a), 0);
    if (a->kind == ATOM_GROUNDED) {
        if (pl_is_opaque(a) ||
            (pl_swi(p) && (a->ground.gkind == GV_BIGINT || a->ground.gkind == GV_RATIONAL ||
                           a->ground.gkind == GV_FOREIGN)))
            return pl_owned_leaf(p, atom_deep_copy(p->heap, (Atom *)a));
        if ((scope->petta || pl_swi(p)) && a->ground.gkind == GV_STRING &&
            cetta_scalar_trie_valid_utf8((const uint8_t *)a->ground.sval, atom_string_len(a)))
            return pl_string(p, (Atom *)a);
        if (a->ground.gkind == GV_INT) {
            if (a->structural_facts & ATOM_STRUCTURAL_HAS_NATIVE_HANDLE_ID)
                return pl_owned_leaf(p, atom_int_copy(p->heap, a));
            return integer(p, a->ground.ival);
        }
        if (a->ground.gkind == GV_FLOAT && (pl_swi(p) || isfinite(a->ground.fval)))
            return real(p, a->ground.fval);
        return NULL;
    }
    return NULL;
}

/* A template with scalar inputs can be read in its original shape.
 * Open or nested fields require the general graph inventory. */
Term *pl_observe_tuple(Pl *p, Term *t, PlFrame *frame) {
    if (pl_tag(t) != FUNCTOR)
        return NULL;
    if (pl_template_use(t) == PL_TEMPLATE_GROUND)
        return t;
    Term *result = pl_named(p, pl_name(t), pl_arity(t));
    for (unsigned i = 0; i < pl_arity(t); ++i) {
        Term *field = raw_arg(t, i);
        if (pl_tag(field) == VARIABLE) {
            const Atom *a = pl_scan_resolve(p, frame->slots[pl_variable_id(field)]);
            if (a->kind == ATOM_VAR || a->kind == ATOM_EXPR || atom_is_rational_value(a))
                return NULL;
            field = import_leaf(&(Import){.p = p}, a);
            if (!field)
                return NULL;
        } else if (pl_template_use(field) != PL_TEMPLATE_GROUND)
            return NULL;
        *pl_arg_slot(result, i) = field;
    }
    return result;
}
/* One worklist covers syntax, graph edges and their parameters.
 * Publish the empty term before traversing its arguments. */
static Term *from_atom(Import *scope, const Atom *root) {
    /* Variables already have an identity index. No graph worklist
     * or duplicate address entry is needed for a single slot. */
    if (root && root->kind == ATOM_VAR)
        return import_leaf(scope, root);
    typedef struct {
        const Atom *atom;
        Term **out;
    } Edge;
    Edge *todo = NULL;
    size_t n = 0, cap = 0;
    Term *result = NULL;
    PUSH_TEMP(todo, n, cap, ((Edge){root, &result}));
    while (n) {
        Edge edge = todo[--n];
        const Atom *a = edge.atom;
        if (!a)
            goto fail;
        uint32_t index;
        if (cetta_u64_index_find(&scope->seen, (uintptr_t)a, &index)) {
            *edge.out = scope->nodes[index];
            continue;
        }
        Term *t;
        const void *source = a;
        Atom *body = NULL;
        bool compound = scope->petta && atom_petta_prolog_compound_body((Atom *)a, &body);
        bool nullary = false;
        if (compound)
            a = body;
        if (atom_is_rational_value(a)) {
            GraphViews *v = views(scope);
            const CettaTermGraphRef *ref;
            Atom *const *actuals;
            uint32_t count;
            if (!v || !term_graph_value_node(a, &ref, &actuals, &count))
                goto fail;
            Atom *value = parameters(v, a, ref, actuals, count);
            if (!value)
                goto fail;
            source = term_graph_assumption_key(&v->keys, value, 0);
            if (!source)
                goto fail;
            if (cetta_u64_index_find(&scope->seen, (uintptr_t)source, &index)) {
                *edge.out = scope->nodes[index];
                continue;
            }
            CettaTermGraphKind kind = term_graph_kind(ref->graph, ref->node);
            if (kind == CETTA_TERM_GRAPH_PARAM || kind == CETTA_TERM_GRAPH_LEAF) {
                const Atom *leaf =
                    kind == CETTA_TERM_GRAPH_LEAF
                        ? term_graph_leaf(ref->graph, ref->node)
                        : term_graph_value_param(value, term_graph_param(ref->graph, ref->node));
                if (!leaf)
                    goto fail;
                if (leaf->kind != ATOM_VAR) {
                    PUSH_TEMP(todo, n, cap, ((Edge){leaf, edge.out}));
                    continue;
                }
                a = leaf;
            } else {
                if (term_graph_arity(ref->graph, ref->node) > PL_MAX_ARITY)
                    goto fail;
                nullary = kind == CETTA_TERM_GRAPH_COMPOUND && !term_graph_arity(ref->graph, ref->node);
                a = term_graph_open_compound(&v->arena, value, v->names);
                if (!a)
                    goto fail;
                if (!v->names.nil_is_term && a->kind == ATOM_EXPR && a->expr.len == 1)
                    a = a->expr.elems[0];
            }
            compound = true;
        }
        if (scope->petta && !compound && petta_semantics_is_open_cons_value(a)) {
            t = cons(scope->p, NULL, NULL);
            PUSH_TEMP(todo, n, cap, ((Edge){a->expr.elems[2], pl_arg_slot(t, 1)}));
            PUSH_TEMP(todo, n, cap, ((Edge){a->expr.elems[1], pl_arg_slot(t, 0)}));
        } else if (scope->petta && a->kind == ATOM_EXPR && !compound) {
            /* The PeTTa boundary distinguishes a predicate carrier from a
             * sequence. Read the latter as a list, preserving element ids. */
            t = nil(scope->p);
            for (CettaExprIndex j = a->expr.len; j; j--) {
                t = cons(scope->p, NULL, t);
                PUSH_TEMP(todo, n, cap, ((Edge){a->expr.elems[j - 1], pl_arg_slot(t, 0)}));
            }
        } else if (!nullary && pl_swi(scope->p) && a->kind == ATOM_EXPR && a->expr.len == 1 &&
                   atom_is_symbol(a->expr.elems[0], "[]")) {
            t = nil(scope->p);
        } else if (a->kind == ATOM_EXPR) {
            if (!a->expr.len || (a->expr.len == 1 && !pl_swi(scope->p)) ||
                a->expr.len > PL_MAX_ARITY + 1 || !a->expr.elems[0] ||
                a->expr.elems[0]->kind != ATOM_SYMBOL)
                goto fail;
            t = import_symbol(scope->p, atom_symbol_register_id(a->expr.elems[0]), a->expr.len - 1);
            if (!t)
                goto fail;
            if (a->expr.len == 1)
                t = pl_application(scope->p, pl_name(t), 0);
            for (unsigned i = pl_arity(t); i; i--)
                PUSH_TEMP(todo, n, cap, ((Edge){a->expr.elems[i], pl_arg_slot(t, i - 1)}));
        } else {
            t = import_leaf(scope, a);
            if (!t)
                goto fail;
        }
        if (!t || scope->used >= UINT32_MAX ||
            cetta_u64_index_insert(&scope->seen, (uintptr_t)source, scope->used) !=
                CETTA_GSLT_U32_INDEX_INSERTED_V1)
            goto fail;
        if (source != edge.atom &&
            cetta_u64_index_insert(&scope->seen, (uintptr_t)edge.atom, scope->used) !=
                CETTA_GSLT_U32_INDEX_INSERTED_V1)
            goto fail;
        PUSH(scope->nodes, scope->used, scope->capacity, t);
        *edge.out = t;
    }
    pl_drop(todo);
    return result;
fail:
    pl_drop(todo);
    return NULL;
}
static void release_import(Import *scope) {
    if (scope->views) {
        term_graph_assumptions_free(&scope->views->keys);
        arena_free(&scope->views->arena);
        free(scope->views);
    }
    free(scope->vars);
    free(scope->nodes);
    cetta_u64_index_free(&scope->seen);
    cetta_var_index_free(&scope->index);
}
static bool open_terms(Pl *p, Term *goal, Term *projection);
static Term *read_petta(Import *scope, Arena *dst, Atom *value, bool function, PlArguments *args) {
    PlGuard guard;
    Pl *p = scope->p;
    pl_enter(p, &guard);
    if (setjmp(guard.jump)) {
        pl_memory_fault(p, &guard);
        pl_leave(&guard);
        return NULL;
    }
    Term *call = NULL;
    if (value && value->kind == ATOM_EXPR && value->expr.len &&
        value->expr.len <= PL_MAX_ARITY + 1u - function &&
        value->expr.elems[0]->kind == ATOM_SYMBOL) {
        call = import_symbol(p, atom_symbol_register_id(value->expr.elems[0]), value->expr.len - 1 + function);
        for (CettaExprIndex i = 1; call && i < value->expr.len; i++) {
            Term *arg = from_atom(scope, value->expr.elems[i]);
            if (!arg)
                call = NULL;
            else
                *pl_arg_slot(call, i - 1) = arg;
        }
        if (call) {
            if (function)
                *pl_arg_slot(call, pl_arity(call) - 1) = variable(p);
            Term *carried = args->carried ? from_atom(scope, args->carried) : NULL;
            if (args->carried && !carried) {
                pl_leave(&guard);
                return NULL;
            }
            /* Project just the caller's variables and the optional
             * result slot. */
            if (scope->len >= UINT32_MAX)
                pl_exhausted();
            args->count = scope->len;
            args->names = scope->len ? pl_raw(dst, scope->len * sizeof(Atom *)) : NULL;
            Term *packet = functor(p, "$arguments", scope->len + function);
            for (size_t j = 0; j < scope->len; j++) {
                args->names[j] = scope->vars[j].source;
                *pl_arg_slot(packet, j) = scope->vars[j].term;
            }
            if (function)
                *pl_arg_slot(packet, scope->len) = raw_arg(call, pl_arity(call) - 1);
            Term *query = carried ? binary(p, ",", carried, call) : call;
            if (pl_acyclic(p, query))
                pl_open_parsed(p, query, packet, false, true);
            else if (!open_terms(p, query, packet))
                call = NULL;
        }
    }
    pl_leave(&guard);
    return call;
}
bool pl_petta_open(Pl *p, Arena *dst, Atom *value, bool function, PlArguments *args) {
    if (p->active)
        return false;
    cetta_prolog_close(p);
    Import scope = {.p = p, .petta = true};
    bool ok = read_petta(&scope, dst, value, function, args) && !p->error;
    release_import(&scope);
    if (!ok)
        cetta_prolog_close(p);
    else
        p->run.scan->observe_residue = true;
    return ok;
}
static bool assert_import(Import *scope, const Atom *clause, bool front) {
    Pl *p = scope->p;
    PlGuard guard;
    pl_enter(p, &guard);
    if (setjmp(guard.jump)) {
        pl_memory_fault(p, &guard);
        pl_leave(&guard);
        return false;
    }
    Term *value = from_atom(scope, clause);
    bool ok = value && pl_add(p, value, front, PL_HOST_ASSERT);
    pl_leave(&guard);
    return ok;
}
static bool assert_atom(Pl *p, const Atom *clause, bool front, PlClauseRef *out, bool petta) {
    if (!p || !clause || !g_symbols || p->halt)
        return false;
    Import scope = {.p = p, .petta = petta};
    Term *saved = p->error;
    p->error = NULL;
    Mark before = mark(p);
    bool ok = assert_import(&scope, clause, front);
    release_import(&scope);
    pl_reset(p, before);
    p->error = saved;
    if (ok && out)
        *out = (PlClauseRef){pl_space_identity(p), p->generation};
    return ok;
}

bool cetta_prolog_assert_atom(Pl *p, const Atom *clause, bool front, PlClauseRef *out) {
    return assert_atom(p, clause, front, out, false);
}
bool pl_petta_assert(Pl *p, Atom *clause, bool front, PlClauseRef *out) {
    return assert_atom(p, clause, front, out, true);
}
/* The reader already owns the variables used for ISO output and by
 * write_term/3. Link the projected values to those cells in lexical
 * order. A choice trails these links just like any other binding. */
static void name_answers(Pl *p, Term *values) {
    if (p->run.vars.len == 1) {
        if (!unify(p, p->run.vars.items[0].var, values))
            pl_exhausted();
        return;
    }
    for (size_t i = 0; i < p->run.vars.len; i++) {
        if (!pl_is_cell(p, values) || !unify(p, p->run.vars.items[i].var, raw_arg(values, 0)))
            pl_exhausted();
        values = arg(values, 1);
    }
}
/* What prints before the answer sees only those that are still free. */
static void name_query(Import *scope, const Atom *values) {
    Pl *p = scope->p;
    size_t n = p->run.vars.len;
    for (size_t i = 0; i < n; i++) {
        const Atom *value = values;
        if (n > 1) {
            assert(values->kind == ATOM_EXPR && values->expr.len == 3);
            value = values->expr.elems[1];
            values = values->expr.elems[2];
        }
        value = pl_scan_resolve(p, value);
        if (value->kind != ATOM_VAR)
            continue;
        Term *cell = import_leaf(scope, value);
        if (!cell || !unify(p, p->run.vars.items[i].var, cell))
            pl_exhausted();
    }
}
static void bind_images(Pl *p, Import *scope) {
    /* Use the computed substitution once, including any sealed back
     * edges. Binding these slots also trails writes to caller variables. */
    for (size_t i = 0; i < scope->len; i++) {
        PlInput v = scope->vars[i];
        Atom *image = pl_scan_image(p, v.id);
        if (!image)
            continue;
        Term *term = from_atom(scope, image);
        if (!term || !unify(p, v.term, term))
            pl_exhausted();
    }
}

/* The same variables can have images on both sides of a choice. They need
 * stable ages and printed names even though each image has fresh cells. The
 * age of a cell is its serial number: the new cells exchange theirs. Only the
 * writer uses the names. */
typedef struct {
    Term *cell;
    uint32_t age;
    uint64_t label;
} Aged;
static int by_age(const void *a, const void *b) {
    const Aged *x = a, *y = b;
    if (x->age != y->age)
        return x->age < y->age ? -1 : 1;
    uint64_t i = pl_variable_id(x->cell), j = pl_variable_id(y->cell);
    return (i > j) - (i < j);
}
static int by_serial(const void *a, const void *b) {
    uint64_t i = *(const uint64_t *)a, j = *(const uint64_t *)b;
    return (i > j) - (i < j);
}
static void order_cells(Import *scope, uint64_t serial) {
    Pl *p = scope->p;
    p->labels.first = serial + 1;
    p->labels.count = 0;
    while (p->labels.count < p->serial - serial)
        PUSH(p->labels.items, p->labels.count, p->labels.capacity, 0);
    ArenaMark mark = arena_mark(&p->scratch);
    Aged *open = NULL;
    size_t n = 0;
    struct PlVariableOrder *ages = NULL;
    for (size_t i = 0; i < scope->len; ++i) {
        PlInput v = scope->vars[i];
        Term *t = deref(v.term);
        /* One that refers to another variable has the cell of that one. */
        if (pl_tag(t) != VARIABLE || pl_variable_id(t) <= serial || pl_scan_image(p, v.id))
            continue;
        if (!open)
            open = pl_raw(&p->scratch, (scope->len - i) * sizeof(*open));
        open[n].cell = t;
        open[n].label = pl_variable_label(p, &ages, v.id, &open[n].age);
        ++n;
    }
    if (n > 1)
        qsort(open, n, sizeof(*open), by_age);
    uint64_t *ids = n ? pl_raw(&p->scratch, n * sizeof(*ids)) : NULL;
    for (size_t i = 0; i < n; ++i)
        ids[i] = pl_variable_id(open[i].cell);
    if (n > 1)
        qsort(ids, n, sizeof(*ids), by_serial);
    for (size_t i = 0; i < n; ++i) {
        open[i].cell->id = ids[i];
        p->labels.items[ids[i] - p->labels.first] = open[i].label;
    }
    arena_reset(&p->scratch, mark);
}
/* The query names and the offending term or cyclic projection must
 * share a single renaming. Close each back edge at its original
 * equation, so an observer sees the same first repeated constructor. */
static Term *observe(Import *scope, Atom *projection, Atom *value, bool printed) {
    Pl *p = scope->p;
    PlGuard guard;
    pl_enter(p, &guard);
    if (setjmp(guard.jump)) {
        pl_leave(&guard);
        return NULL;
    }
    uint64_t serial = p->serial;
    if (projection && projection != value && p->run.vars.len)
        name_query(scope, projection);
    Term *result = from_atom(scope, value);
    if (result && projection == value && p->run.vars.len)
        name_answers(p, result);
    if (result && projection)
        bind_images(p, scope);
    bool numbered = p->run.scan && !cetta_frame_identity_is_none(p->run.scan->fields);
    if (result && scope->len && (printed || numbered))
        order_cells(scope, serial);
    pl_leave(&guard);
    return result;
}
Term *pl_output_term(Pl *p, Atom *projection, Atom *value, bool printed) {
    Import scope = {.p = p};
    Term *result = observe(&scope, projection, value, printed);
    release_import(&scope);
    if (!result)
        pl_exhausted();
    return deref(result);
}
Term *pl_observe_term(Pl *p, Atom *projection, Atom *value) {
    return pl_output_term(p, projection, value, false);
}

/* A term in another form, or with the names of another symbol table, is
 * read as cells under that table and then opened in the session's domain. */
static bool open_query(Import *scope, CettaTermDomainScope *domain, const Atom *goal,
                       const Atom *projection) {
    Pl *p = scope->p;
    PlGuard guard;
    pl_enter(p, &guard);
    bool ok = false;
    if (setjmp(guard.jump))
        pl_memory_fault(p, &guard);
    else if (pl_reads_directly(p, goal, projection))
        ok = pl_open_scan(p, goal, projection);
    else {
        Term *call = from_atom(scope, goal), *answer = from_atom(scope, projection);
        ok = call && answer && pl_tag(call) == FUNCTOR &&
             (p->symbols == g_symbols || cetta_term_domain_enter(p->domain, domain)) &&
             open_terms(p, call, answer);
    }
    pl_leave(&guard);
    return ok;
}
bool cetta_prolog_query_atoms(Pl *p, const Atom *goal, const Atom *projection) {
    if (!p || !g_symbols || p->active)
        return false;
    cetta_prolog_close(p);
    Import scope = {.p = p};
    CettaTermDomainScope domain = {0};
    bool ok = open_query(&scope, &domain, goal, projection);
    cetta_term_domain_leave(&domain);
    release_import(&scope);
    if (!ok)
        cetta_prolog_close(p);
    else
        p->run.scan->observe_residue = true;
    return ok;
}
typedef struct {
    Arena *pool;
    CettaU64Index index;
    Atom **values;
    size_t len, cap;
    CettaTermGraph *graph;
    bool petta, swi;
    PlMap *originals;
    Import *returning;
    PlFrame *frame;
    Vars *reader;
    Pl *session;
    /* New variables become slots of the search, in this frame. */
    bool slots;
    bool text; /* a reader made the term */
    PlMade made;
} Export;
static SymbolId name_symbol(Export *ctx, Name s) {
    Pl *p = ctx->session;
    return p && p->symbols == g_symbols ? pl_name_symbol(p, s) : host_symbol(ctx->pool, s);
}
/* A constructor or symbol in compiled syntax has the lifetime
 * of its term domain. The reader and exported answers can cross
 * domains and still use the destination arena. */
static inline Atom *template_symbol(Export *ctx, Name name) {
    SymbolId id = name_symbol(ctx, name);
    if (ctx->frame && !ctx->reader && ctx->session->symbols == g_symbols) {
        Atom *symbol = atom_symbol_canonical(id);
        if (!symbol)
            pl_exhausted();
        return symbol;
    }
    return atom_symbol_id(ctx->pool, id);
}
/* A closed image older than the constructor being built will be
 * unchanged throughout its lifetime, including on retry. Keep an
 * open slot or cyclic equation in its original form. */
static Atom *closed_slot(Pl *p, Atom *a) {
    if (a && a->kind == ATOM_VAR && !p->names_stay) {
        const Atom *image = pl_scan_resolve(p, a);
        if (!atom_has_vars(image) && !atom_structural_has_rational(image))
            return (Atom *)image;
    }
    return a;
}
static Atom **frame_slot(Export *ctx, Term *x) {
    uint64_t slot = pl_variable_id(x);
    if (ctx->reader) {
        Vars *v = ctx->reader;
        if (!v->len)
            pl_exhausted();
        slot -= pl_variable_id(v->items[0].var);
        if (slot >= v->len || v->items[slot].var != x) {
            slot = 0;
            while (slot < v->len && v->items[slot].var != x)
                ++slot;
            if (slot == v->len)
                pl_exhausted();
        }
    }
    return &ctx->frame->slots[slot];
}
/* A compound without arguments. ([]) is the public empty list, so one that is
 * called '[]' needs the graph's explicit constructor to stay distinct. */
Atom *pl_nullary_atom(Arena *pool, Atom *name) {
    if (!atom_is_symbol(name, "[]"))
        return atom_expr(pool, &name, 1);
    CettaTermGraph *graph = term_graph_new();
    if (!graph)
        return NULL;
    uint32_t node = term_graph_add_compound(graph, atom_symbol_current_id(name), 0);
    Atom *result = node != CETTA_TERM_GRAPH_NO_NODE && term_graph_seal(graph)
                       ? term_graph_node_value(pool, graph, node, NULL) : NULL;
    term_graph_release(graph);
    return result;
}
static Atom *scalar(Export *ctx, Term *x) {
    Arena *pool = ctx->pool;
    if (ctx->frame && !pl_arity(x)) {
        Atom *kept = pl_kept_atom(x);
        if (kept)
            return kept;
    }
    if (ctx->frame && pl_tag(x) == VARIABLE) {
        Atom *value = *frame_slot(ctx, x);
        Pl *p = ctx->session;
        return !ctx->reader && p && p->run.scan && pool == &p->run.scan->terms
                   ? closed_slot(p, value) : value;
    }
    if (ctx->originals && pl_tag(x) == VARIABLE) {
        Atom *name = pl_lookup(ctx->originals, x);
        if (name)
            return name;
    }
    switch (pl_tag(x)) {
    case VARIABLE: {
        if (ctx->slots)
            return pl_new_variable(ctx->session, pool, &ctx->made);
        Atom *v = atom_var_with_id(pool, "_", fresh_var_id());
        if (ctx->returning) {
            Import *in = ctx->returning;
            PUSH(in->vars, in->len, in->cap, ((PlInput){v->var_id, x, v}));
            if (!cetta_var_index_note_records(&in->index, in->vars, sizeof(PlInput), in->len))
                pl_exhausted();
        }
        return v;
    }
    case PL_NIL: {
        Atom *name = atom_symbol(pool, "[]");
        return name ? atom_expr(pool, &name, 1) : NULL;
    }
    case PL_NULLARY: {
        Atom *name = template_symbol(ctx, pl_name(x));
        return name ? pl_nullary_atom(pool, name) : NULL;
    }
    case INTEGER: {
        Atom *held = pl_kept_atom(x);
        return held ? atom_int_copy(pool, held) : atom_int(pool, pl_i64(x));
    }
    case REAL: return atom_float(pool, pl_f64(x));
    case PL_OPAQUE:
    case PL_BIGINT:
    case PL_FRACTION:
    case PL_TEXT_STRING: return atom_deep_copy(pool, pl_leaf_atom(x));
    case FUNCTOR: return template_symbol(ctx, pl_name(x));
    }
    return NULL;
}
/* Build a small template in the activation arena. Repeated variables
 * name one frame slot. A budget bounds work on a shared DAG and sends
 * larger branches to the iterative traversal. */
static Atom *small_template(Export *ctx, Term *x, unsigned *remaining) {
    Atom *kept = pl_kept_atom(x);
    if (kept)
        return kept;
    if (!*remaining)
        return NULL;
    --*remaining;
    if (!pl_arity(x))
        return scalar(ctx, x);
    unsigned n = pl_arity(x);
    if (n > *remaining)
        return NULL;
    Atom *draft = atom_expr_builder_begin(ctx->pool, n + 1);
    if (!draft)
        pl_exhausted();
    draft->expr.elems[0] = template_symbol(ctx, pl_name(x));
    for (unsigned i = 0; i < n; i++) {
        Atom *child = small_template(ctx, raw_arg(x, i), remaining);
        if (!child)
            return NULL;
        draft->expr.elems[1 + i] = child;
    }
    return atom_expr_builder_finish(ctx->pool, draft);
}
/* The atom that a closed part of a clause stands for. It is built once, in the
 * storage POOL of the clause. Session constants may be shared by
 * static clauses and clauses that have since become movable. */
Atom *pl_closed_atom(Pl *p, Arena *pool, Term *root) {
    typedef struct {
        Term *term;
        Atom *draft;
        unsigned next;
    } Part;
    Part few[32], *open = few;
    size_t n = 0, cap = sizeof(few) / sizeof(*few);
    Export out = {.pool = pool, .session = p};
    for (Term *t = root;;) {
        Atom *whole = pl_kept_atom(t);
        if (!whole && pl_arity(t)) {
            if (n == cap)
                open = pl_spill(open, few, &cap, sizeof(*open));
            Part part = {.term = t, .draft = atom_expr_builder_begin(pool, pl_arity(t) + 1)};
            Atom *name = atom_symbol_canonical(pl_name_symbol(p, pl_name(t)));
            if (!part.draft || !name)
                pl_exhausted();
            part.draft->expr.elems[0] = name;
            open[n++] = part;
            t = raw_arg(t, 0);
            continue;
        }
        if (!whole) {
            whole = is_atom(t)         ? atom_symbol_canonical(pl_name_symbol(p, pl_name(t)))
                    : t == p->empty_list ? cetta_term_nil(&p->db, p->lists)
                    : pool != &p->db && pl_session_integer(p, t) ? atom_int(&p->db, pl_i64(t))
                    : scalar(&out, t);
            if (!whole)
                pl_exhausted();
            pl_keep_atom(t, whole);
        }
        while (n) {
            Part *top = &open[n - 1];
            top->draft->expr.elems[++top->next] = whole;
            if (top->next < pl_arity(top->term)) {
                t = raw_arg(top->term, top->next);
                break;
            }
            if (!(whole = atom_expr_builder_finish(pool, top->draft)))
                pl_exhausted();
            pl_keep_atom(top->term, whole);
            --n;
        }
        if (n)
            continue;
        if (open != few)
            pl_drop(open);
        return whole;
    }
}
/* Do so for the closed parts of T, an argument of a goal or of a head. Terms
 * that can change in place are built anew for each use. */
void pl_keep_closed(Pl *p, Arena *pool, Term *t) {
    if (pl_tag(t) == VARIABLE)
        return;
    ArenaMark before = arena_mark(&p->scratch);
    PlMap shared = {0};
    Term **todo = NULL;
    size_t n = 0, cap = 0;
    for (;; t = todo[--n]) {
        if (pl_template_use(t) == PL_TEMPLATE_GROUND) {
            if (!pl_arity(t) || !pl_assigns(p))
                pl_closed_atom(p, pool, t);
        } else if (pl_arity(t) && (pl_template_use(t) != PL_TEMPLATE_SHARED ||
                                   pl_first_visit(p, &shared, t, NULL)))
            for (unsigned i = pl_arity(t); i; --i)
                PUSH_TEMP(todo, n, cap, raw_arg(t, i - 1));
        if (!n)
            break;
    }
    pl_drop(todo);
    arena_reset(&p->scratch, before);
}
/* Build immutable expressions after their children. Reachable cycles use
 * term_graph instead, where a node can be reserved before filling edges. */
static Atom *to_atom(Export *ctx, Term *root) {
    typedef struct {
        Term *term;
        Atom **out, **items;
        size_t list;
    } Frame;
    Frame *todo = NULL;
    size_t n = 0, cap = 0;
    Atom *answer = NULL;
    PUSH_TEMP(todo, n, cap, ((Frame){root, &answer, NULL, 0}));
    while (n) {
        Frame f = todo[--n];
        Term *x = deref(f.term);
        uint32_t index;
        if (ctx->frame && (*f.out = pl_kept_atom(x)))
            continue;
        if (cetta_u64_index_find(&ctx->index, (uintptr_t)x, &index)) {
            *f.out = ctx->values[index];
            continue;
        }
        if (ctx->petta && !f.items && has(x, ctx->swi ? "[|]" : ".", 2)) {
            Term *tail = pl_list_tail(x, &f.list, ctx->swi);
            if (tail && (ctx->swi ? pl_tag(tail) == PL_NIL : has(tail, "[]", 0))) {
                f.items = pl_raw(ctx->pool, f.list * sizeof(*f.items));
                PUSH_TEMP(todo, n, cap, f);
                for (size_t j = 0; j < f.list; j++, x = arg(x, 1))
                    PUSH_TEMP(todo, n, cap, ((Frame){raw_arg(x, 0), &f.items[j], NULL, 0}));
                continue;
            }
            f.list = 0;
        }
        if (pl_arity(x) && !f.items) {
            f.items = pl_raw(ctx->pool, (pl_arity(x) + 1) * sizeof(*f.items));
            f.items[0] = scalar(ctx, x);
            PUSH_TEMP(todo, n, cap, f);
            for (unsigned i = pl_arity(x); i; i--)
                PUSH_TEMP(todo, n, cap, ((Frame){raw_arg(x, i - 1), &f.items[i], NULL, 0}));
            continue;
        }
        Atom *value;
        if (f.list)
            value = atom_expr(ctx->pool, f.items, f.list);
        else if (ctx->petta && (ctx->swi ? pl_tag(x) == PL_NIL : has(x, "[]", 0)))
            value = atom_expr(ctx->pool, NULL, 0);
        else if (ctx->petta && has(x, ctx->swi ? "[|]" : ".", 2))
            value = petta_semantics_open_cons_value(ctx->pool, f.items[1], f.items[2]);
        else if (f.items) {
            value = atom_expr(ctx->pool, f.items, pl_arity(x) + 1);
            if (ctx->petta)
                value = atom_petta_prolog_compound(ctx->pool, value);
        } else
            value = scalar(ctx, x);
        if (!value) {
            pl_drop(todo);
            return NULL;
        }
        if (ctx->len >= UINT32_MAX || cetta_u64_index_insert(&ctx->index, (uintptr_t)x, ctx->len) !=
                                          CETTA_GSLT_U32_INDEX_INSERTED_V1) {
            pl_drop(todo);
            return NULL;
        }
        PUSH(ctx->values, ctx->len, ctx->cap, value);
        *f.out = value;
    }
    pl_drop(todo);
    return answer;
}
/* The same in a program that assigns arguments. A constructor that can be
 * assigned gives each argument a place, and an argument that is a new
 * variable is that place. In any other term the variables among the
 * arguments are used. The places and variables of a term are numbered when
 * it is opened, those of a term that was read when its parts are built, and
 * those of a list cell that was read when its item is. */
typedef struct {
    Term *term;
    Atom *draft;
    uint32_t before; /* the numbers given out before it was opened */
    unsigned next, turn; /* to be numbered before the argument TURN */
    bool places;
} Layer;
/* NULL stands for a variable that has not been met yet: one of the cells, or
 * a slot of the frame that is empty. */
static Atom *layer_leaf(Export *ctx, Term *x, PlMap *seen) {
    if (pl_tag(x) != VARIABLE || ctx->frame)
        return scalar(ctx, x);
    Atom *known = ctx->originals ? pl_lookup(ctx->originals, x) : NULL;
    return known ? known : pl_lookup(seen, x);
}
static void layer_variable(Export *ctx, Term *x, Atom *value, PlMap *seen) {
    if (ctx->frame)
        *frame_slot(ctx, x) = value;
    else
        pl_remember(ctx->session, seen, x, value);
}
static void number_layer(Export *ctx, Layer *l, PlMap *seen) {
    Pl *p = ctx->session;
    Scan *s = p->run.scan;
    Atom **v = l->draft->expr.elems + 1;
    unsigned n = pl_arity(l->term);
    uint32_t first = l->places ? pl_new_fields(s, n) : 0;
    bool part_before = false;
    for (unsigned i = 0; i < n; ++i) {
        Term *a = deref(raw_arg(l->term, i));
        bool leaf = pl_tag(a) == VARIABLE;
        if (l->places) {
            Atom *place = pl_field(s, ctx->pool, first + i);
            Atom *part = i >= l->next ? NULL : leaf ? layer_leaf(ctx, a, seen) : v[i];
            v[i] = place;
            if (part)
                pl_into_place(p, place, part);
            else if (i < l->next)
                layer_variable(ctx, a, place, seen);
        } else if (leaf) {
            Atom *known = layer_leaf(ctx, a, seen);
            if (known)
                known = pl_scan_resolve(p, known);
            if (known && !pl_is_new(p, known)) {
                v[i] = known;
                continue;
            }
            v[i] = pl_field(s, ctx->pool, pl_new_fields(s, 1));
            if (part_before)
                v[i] = pl_pend(v[i]);
            else if (known)
                pl_into_place(p, v[i], known);
            else
                layer_variable(ctx, a, v[i], seen);
        } else
            part_before |= i >= l->next && pl_arity(a);
    }
}
static Layer open_layer(Export *ctx, Term *x, PlMap *seen) {
    Pl *p = ctx->session;
    unsigned n = pl_arity(x);
    Layer l = {.term = x, .before = p->run.scan->placed, .places = pl_assigned(p, pl_name(x), n)};
    l.turn = !ctx->text ? 0 : n == 2 && pl_name(x) == p->list_cons ? 1 : n;
    if (!(l.draft = atom_expr_builder_begin(ctx->pool, n + 1)))
        pl_exhausted();
    l.draft->expr.elems[0] = template_symbol(ctx, pl_name(x));
    memset(l.draft->expr.elems + 1, 0, n * sizeof(Atom *));
    if (!l.turn)
        number_layer(ctx, &l, seen);
    return l;
}
static Atom *placed_term(Export *ctx, Term *root) {
    Pl *p = ctx->session;
    ArenaMark before = arena_mark(&p->scratch);
    PlMap seen = {0};
    Layer local[16], *layers = local;
    size_t n = 0, cap = 16, visits = 0;
    Term *x = deref(root);
    Atom *value = ctx->originals ? pl_lookup(ctx->originals, x) : NULL;
    if (value)
        return value;
    for (;;) {
        value = pl_arity(x) ? pl_lookup(&seen, x) : layer_leaf(ctx, x, &seen);
        if (pl_arity(x) && !value && ctx->originals)
            value = pl_lookup(ctx->originals, x);
        if (pl_arity(x) && !value) {
            if (n == cap)
                layers = pl_spill(layers, local, &cap, sizeof(*layers));
            layers[n++] = open_layer(ctx, x, &seen);
            ++visits;
        }
        for (bool closed = value || !pl_arity(x); ; closed = true) {
            Layer *l = &layers[n - 1];
            Atom **at = l->draft->expr.elems + 1;
            unsigned arity = pl_arity(l->term);
            if (closed) {
                Atom *own = at[l->next];
                bool reserved = pl_pending(own);
                if (reserved)
                    own = at[l->next] = pl_pend(own);
                if (!own)
                    at[l->next] = value;
                else if (!value)
                    layer_variable(ctx, x, own, &seen);
                else if (reserved)
                    at[l->next] = pl_claim(p, own, value);
                else
                    pl_into_place(p, own, value);
                ++l->next;
            }
            for (;; ++l->next) {
                if (l->next == l->turn && l->turn) {
                    number_layer(ctx, l, &seen);
                    l->turn = 0;
                }
                if (l->next == arity)
                    break;
                x = deref(raw_arg(l->term, l->next));
                if (l->next < l->turn ? pl_tag(x) != VARIABLE
                                      : l->places || !at[l->next] || pl_pending(at[l->next]))
                    break;
            }
            if (l->next < arity)
                break;
            if (!(value = atom_expr_builder_finish(ctx->pool, l->draft)))
                pl_exhausted();
            /* Parts of one value stay shared. A clause writes a term anew for
             * each occurrence, unless nothing can tell the two apart. */
            bool shared = ctx->slots || ctx->reader;
            if (!shared && l->before == p->run.scan->placed) {
                uint64_t use = pl_template_use(l->term);
                shared = use == PL_TEMPLATE_SHARED || (use == PL_TEMPLATE_GROUND && visits > 64);
            }
            if (shared)
                pl_remember(p, &seen, l->term, value);
            x = l->term;
            if (!--n)
                goto done;
        }
    }
done:
    if (layers != local)
        pl_drop(layers);
    arena_reset(&p->scratch, before);
    return value;
}
static Atom *copy_template(Pl *p, Export *out, Term *term) {
    PlGuard guard;
    pl_enter(p, &guard);
    if (setjmp(guard.jump)) {
        pl_memory_fault(p, &guard);
        pl_leave(&guard);
        return NULL;
    }
    Atom *result = to_atom(out, term);
    pl_leave(&guard);
    return result;
}
static Atom *frame_value(Pl *p, Arena *arena, Term *term, PlFrame *frame, Vars *reader) {
    Export out = {.pool = arena, .frame = frame, .reader = reader, .session = p, .text = reader};
    if (!pl_arity(term)) {
        Atom *leaf = scalar(&out, term);
        if (!leaf && pl_assigns(p))
            leaf = *frame_slot(&out, term) =
                pl_field(p->run.scan, arena, pl_new_fields(p->run.scan, 1));
        if (!leaf)
            pl_exhausted();
        return leaf;
    }
    if (pl_assigns(p) && !p->names_stay && p->run.scan && arena == &p->run.scan->terms)
        return placed_term(&out, term);
    ArenaMark before = arena_mark(arena);
    unsigned remaining = 32;
    Atom *result = small_template(&out, term, &remaining);
    if (result)
        return result;
    arena_reset(arena, before);
    result = copy_template(p, &out, term);
    cetta_u64_index_free(&out.index);
    free(out.values);
    if (!result)
        pl_exhausted();
    return result;
}
Atom *pl_frame_atom(Pl *p, Arena *arena, Term *term, PlFrame *frame) {
    bool live = p->run.scan && arena == &p->run.scan->terms && !p->names_stay;
    if (pl_tag(term) == VARIABLE) {
        Atom *value = frame->slots[pl_variable_id(term)];
        return live ? pl_settle(p, value) : value;
    }
    Atom *kept = pl_kept_atom(term);
    if (kept && !(live && pl_arity(term) && pl_assigns(p)))
        return kept;
    /* The symbol table owns both list constructors for the lifetime
     * of the term domain. Neither needs interning for each activation. */
    if (pl_is_nil(p, term)) {
        Atom *nil = p->lists.nil_is_term ? cetta_term_nil(arena, p->lists)
                                         : atom_symbol_canonical(p->lists.nil);
        if (!nil)
            pl_exhausted();
        return nil;
    }
    if (pl_arity(term) == 2 && pl_name(term) == p->list_cons &&
        pl_tag(raw_arg(term, 0)) == VARIABLE && !(live && pl_assigns(p))) {
        Term *rest = raw_arg(term, 1);
        Atom *tail;
        if (pl_tag(rest) == VARIABLE)
            tail = frame->slots[pl_variable_id(rest)];
        else if (pl_is_nil(p, rest))
            tail = p->lists.nil_is_term ? cetta_term_nil(arena, p->lists)
                                        : atom_symbol_canonical(p->lists.nil);
        else
            return frame_value(p, arena, term, frame, NULL);
        Atom *head = atom_symbol_canonical(p->lists.cell);
        Atom *item = frame->slots[pl_variable_id(raw_arg(term, 0))];
        if (live) {
            item = closed_slot(p, item);
            tail = closed_slot(p, tail);
        }
        Atom *value = head && tail ? atom_expr3(arena, head, item, tail) : NULL;
        if (!value)
            pl_exhausted();
        return value;
    }
    return frame_value(p, arena, term, frame, NULL);
}
Atom *pl_reader_atom(Pl *p, Arena *arena, Term *term, PlFrame *frame) {
    return frame_value(p, arena, term, frame, &p->run.vars);
}
static uint32_t add_node(Export *ctx, Term *x) {
    uint32_t index;
    if (pl_tag(x) == VARIABLE) {
        index = term_graph_add_param(ctx->graph, ctx->len);
        PUSH(ctx->values, ctx->len, ctx->cap, scalar(ctx, x));
    } else if (ctx->swi ? pl_tag(x) == PL_NIL : has(x, "[]", 0))
        index = term_graph_add_nil(ctx->graph);
    else if (has(x, ctx->swi ? "[|]" : ".", 2))
        index = term_graph_add_cell(ctx->graph);
    else if (!pl_compound(x))
        index = term_graph_add_leaf(ctx->graph, scalar(ctx, x));
    else
        index =
            term_graph_add_compound(ctx->graph, name_symbol(ctx, pl_name(x)), pl_arity(x));
    if (index == CETTA_TERM_GRAPH_NO_NODE ||
        cetta_u64_index_insert(&ctx->index, (uintptr_t)x, index) !=
            CETTA_GSLT_U32_INDEX_INSERTED_V1)
        return CETTA_TERM_GRAPH_NO_NODE;
    return index;
}
static uint32_t to_graph(Export *ctx, Term *root) {
    typedef struct {
        Term *term;
        uint32_t parent, index;
    } Edge;
    Edge *todo = NULL;
    size_t n = 0, cap = 0;
    uint32_t answer = CETTA_TERM_GRAPH_NO_NODE;
    PUSH_TEMP(todo, n, cap, ((Edge){root, CETTA_TERM_GRAPH_NO_NODE, 0}));
    while (n) {
        Edge e = todo[--n];
        Term *t = deref(e.term);
        uint32_t id;
        if (!cetta_u64_index_find(&ctx->index, (uintptr_t)t, &id)) {
            id = add_node(ctx, t);
            if (id == CETTA_TERM_GRAPH_NO_NODE)
                goto fail;
            for (unsigned i = pl_arity(t); i; i--)
                PUSH_TEMP(todo, n, cap, ((Edge){raw_arg(t, i - 1), id, i - 1}));
        }
        if (e.parent == CETTA_TERM_GRAPH_NO_NODE)
            answer = id;
        else if (!term_graph_set_child(ctx->graph, e.parent, e.index, id))
            goto fail;
    }
    pl_drop(todo);
    return answer;
fail:
    pl_drop(todo);
    return CETTA_TERM_GRAPH_NO_NODE;
}
static Term *bindings(Pl *p, Term *values) {
    Term *list = nil(p), **tail = &list;
    for (size_t i = 0; i < p->run.vars.len; ++i) {
        Variable v = p->run.vars.items[i];
        Term *value = values ? values : v.var;
        if (values && p->run.vars.len > 1) {
            value = arg(values, 0);
            values = arg(values, 1);
        }
        if (strcmp(v.name, "_")) {
            *tail = cons(p, binary(p, "=", atom(p, v.name), value), *tail);
            tail = &(*tail)->args[1];
        }
    }
    return list;
}
static Atom *export_value(Pl *p, Term *term, Export *ctx) {
    ctx->swi = pl_swi(p);
    PlGuard guard;
    pl_enter(p, &guard);
    if (setjmp(guard.jump)) {
        pl_leave(&guard);
        return NULL;
    }
    Term *value = term ? term : bindings(p, NULL);
    Atom *result = NULL;
    if (pl_acyclic(p, value))
        result = ctx->slots && pl_assigns(p) ? placed_term(ctx, value) : to_atom(ctx, value);
    else if ((ctx->graph = term_graph_new())) {
        uint32_t root = to_graph(ctx, value);
        if (root != CETTA_TERM_GRAPH_NO_NODE && term_graph_seal(ctx->graph))
            result = term_graph_node_value(ctx->pool, ctx->graph, root, ctx->values);
    }
    pl_leave(&guard);
    return result;
}
/* A host read can be outside the query's recovery scope. Release the
 * partial graph and return failure without consuming the current yield. */
static Atom *try_export_named(Pl *p, Term *term, Arena *pool, PlMap *originals) {
    Export ctx = {.pool = pool, .session = p, .originals = originals};
    ArenaMark scratch = arena_mark(&p->scratch);
    Atom *result = export_value(p, term, &ctx);
    if (ctx.graph)
        term_graph_release(ctx.graph);
    cetta_u64_index_free(&ctx.index);
    free(ctx.values);
    arena_reset(&p->scratch, scratch);
    return result;
}
static Atom *try_export_term(Pl *p, Term *term, Arena *pool) {
    return try_export_named(p, term, pool, NULL);
}
static Atom *export_term(Pl *p, Term *term, Arena *pool) {
    Atom *result = try_export_term(p, term, pool);
    if (!result)
        pl_exhausted();
    return result;
}
/* Open a search for terms that are still cells. One pair carries both, so
 * they keep their variables, shared parts and cycles in common. */
static bool open_terms(Pl *p, Term *goal, Term *projection) {
    ArenaMark mark = arena_mark(p->heap);
    Atom *both = export_term(p, binary(p, "-", goal, projection), p->heap);
    both = term_graph_open_compound(p->heap, both, p->lists);
    Atom *call = both ? term_graph_open_compound(p->heap, both->expr.elems[1], p->lists) : NULL;
    if (!call)
        pl_exhausted();
    bool ok = pl_open_scan(p, call, both->expr.elems[2]);
    arena_reset(p->heap, mark);
    return ok;
}
/* The collector already has a recovery scope. A scalar has no
 * back edges or shared children that would need a graph inventory. */
Atom *pl_capture_term(Pl *p, Term *term, Arena *pool) {
    Term *value = deref(term);
    if (pl_arity(value))
        return export_term(p, value, pool);
    Atom *image = scalar(&(Export){.pool = pool, .session = p}, value);
    if (!image)
        pl_exhausted();
    return image;
}
/* Cells that an operation found become the values of atoms. They share
 * their parts and their new variables. KNOWN maps the variables and terms
 * that are atoms already. */
static Atom *open_value(Pl *p, Term *value, PlMap *known) {
    Export ctx = {.pool = &p->run.scan->terms, .session = p, .originals = known, .slots = true,
                  .text = p->read_text};
    Atom *image = pl_arity(value) ? export_value(p, value, &ctx) : scalar(&ctx, value);
    if (ctx.graph)
        term_graph_release(ctx.graph);
    cetta_u64_index_free(&ctx.index);
    free(ctx.values);
    if (!image)
        pl_exhausted();
    return image;
}
bool pl_match_terms(Pl *p, Atom *const *dest, Term *const *terms, size_t n, PlMap *known) {
    if (!n)
        return true;
    Scan *s = p->run.scan;
    ArenaMark heap = arena_mark(p->heap), scratch = arena_mark(&p->scratch);
    Term *value = deref(*terms);
    Atom *to = *dest;
    if (n > 1) {
        Atom *dot = atom_symbol_id(&s->terms, s->constructors.cell);
        value = nil(p);
        to = cetta_term_nil(&s->terms, s->constructors);
        for (size_t i = n; i--;) {
            value = cons(p, terms[i], value);
            if (!dot || !to || !(to = atom_expr3(&s->terms, dot, dest[i], to)))
                pl_exhausted();
        }
    }
    Atom *image = open_value(p, value, known);
    arena_reset(&p->scratch, scratch);
    arena_reset(p->heap, heap);
    return meet(p, to, image);
}
static PlImage image_of(Pl *p, Atom *call, bool text) {
    Import scope = {.p = p};
    Atom *value = pl_ordered_image(p, call);
    text = text && atom_has_vars(value);
    if (text)
        p->run.scan->printed = true;
    PlImage image = {.call = call,
                     .goal = observe(&scope, NULL, value, text)};
    size_t bytes = scope.len * sizeof(*image.inputs);
    bool ok = image.goal && (!bytes || arena_try_reserve(p->heap, bytes));
    if (ok) {
        image.goal = deref(image.goal);
        image.count = scope.len;
        if (bytes)
            image.inputs = memcpy(arena_alloc(p->heap, bytes), scope.vars, bytes);
        for (size_t i = 0; p->run.delays.service && i < image.count; i++)
            if (cetta_delay_watches(p->run.delays.service, image.inputs[i].source->var_id))
                image.inputs[i].term->watched = true;
    }
    release_import(&scope);
    if (!ok)
        pl_exhausted();
    return image;
}
PlImage pl_image(Pl *p, Atom *call) {
    return image_of(p, call, false);
}
PlImage pl_printed_image(Pl *p, Atom *call) {
    return image_of(p, call, true);
}
/* The compounds of a live term, by the CELLS that stand for them. */
static void note_terms(Pl *p, Atom *term, Term *cells, PlMap *known) {
    typedef struct {
        Atom *term;
        Term *cells;
    } Pair;
    Pair local[16], *todo = local;
    size_t n = 1, cap = 16;
    todo[0] = (Pair){term, cells};
    while (n) {
        Pair x = todo[--n];
        Atom *live = (Atom *)pl_scan_resolve(p, x.term);
        Atom *a = pl_open_term(p->run.scan, live);
        if (a->kind != ATOM_EXPR || a->expr.len < 2 || pl_lookup(known, x.cells))
            continue;
        pl_remember(p, known, x.cells, a);
        if (!atom_has_vars(live))
            continue; /* no argument inside can be assigned */
        for (unsigned i = pl_arity(x.cells); i; --i) {
            if (n == cap)
                todo = pl_spill(todo, local, &cap, sizeof(*todo));
            todo[n++] = (Pair){a->expr.elems[i], deref(raw_arg(x.cells, i - 1))};
        }
    }
    if (todo != local)
        pl_drop(todo);
}
/* An operation bound some variables of its image. A variable of the call
 * inside such a value is still that variable, and a term of the call whose
 * arguments can be assigned is still that term. */
bool pl_return_image(Pl *p, const PlImage *image) {
    size_t bound = 0;
    for (size_t i = 0; i < image->count; i++)
        bound += deref(image->inputs[i].term) != image->inputs[i].term;
    if (!bound)
        return true;
    ArenaMark mark = arena_mark(&p->scratch);
    Atom **dest = pl_raw(&p->scratch, bound * sizeof(*dest));
    Term **terms = pl_raw(&p->scratch, bound * sizeof(*terms));
    PlMap known = {0};
    size_t n = 0;
    bool parts = false;
    for (size_t i = 0; i < image->count; i++) {
        PlInput v = image->inputs[i];
        if (deref(v.term) == v.term)
            pl_remember(p, &known, v.term, v.source);
        else {
            dest[n] = v.source;
            terms[n++] = v.term;
            parts |= pl_arity(deref(v.term)) != 0;
        }
    }
    if (parts && pl_assigns(p))
        note_terms(p, image->call, image->goal, &known);
    bool ok = pl_match_terms(p, dest, terms, n, &known);
    arena_reset(&p->scratch, mark);
    return ok;
}
/* A term built from IMAGE, without binding any variable of it. */
Atom *pl_image_term(Pl *p, const PlImage *image, Term *t) {
    ArenaMark mark = arena_mark(&p->scratch);
    PlMap known = {0};
    for (size_t i = 0; i < image->count; i++)
        pl_remember(p, &known, image->inputs[i].term, image->inputs[i].source);
    Atom *value = open_value(p, deref(t), &known);
    arena_reset(&p->scratch, mark);
    return value;
}
/* The provider compares translated argument keys up to a single
 * bijection. Its floating point identity also observes signed zero. */
bool pl_host_variant(Pl *p, Term *a, Term *b) {
    ArenaMark saved = arena_mark(p->heap);
    Atom *left = export_term(p, a, p->heap);
    Atom *right = export_term(p, b, p->heap);
    if (!left || !right)
        pl_exhausted();
    bool result = pl_variant(p, left, right);
    arena_reset(p->heap, saved);
    return result;
}
bool pl_variant(Pl *p, Atom *left, Atom *right) {
    CettaTermMatchStatus status = term_graph_variants(left, right, p->lists, exact_leaf);
    if (status == CETTA_TERM_MATCH_OK)
        return true;
    if (status == CETTA_TERM_MATCH_MISMATCH)
        return false;
    pl_exhausted();
}
/* An answer can have multiple cyclic components below an ordinary root.
 * The embedding API publishes a single sealed graph and interns its names
 * in the recipient's domain. */
static Term *graph_value(Import *scope, Atom *value) {
    Pl *p = scope->p;
    PlGuard guard;
    pl_enter(p, &guard);
    Term *result = NULL;
    if (!setjmp(guard.jump))
        result = from_atom(scope, value);
    pl_leave(&guard);
    return result;
}
void pl_publish_variables(Pl *p, Atom *value) {
    Import scope = {.p = p};
    Term *images = value->kind == ATOM_EXPR || atom_is_rational_value(value)
                       ? graph_value(&scope, value)
                       : import_leaf(&scope, value);
    release_import(&scope);
    if (!images)
        pl_exhausted();
    name_answers(p, images);
}
Atom *pl_transport_graph(Pl *p, Atom *value, Arena *arena) {
    CettaTermDomainScope domain = {0};
    if (g_symbols != p->symbols && !cetta_term_domain_enter(p->domain, &domain))
        return NULL;
    ArenaMark mark = arena_mark(p->heap);
    Import scope = {.p = p};
    Term *term = graph_value(&scope, value);
    release_import(&scope);
    cetta_term_domain_leave(&domain);
    Atom *out = term ? try_export_term(p, term, arena) : NULL;
    arena_reset(p->heap, mark);
    return out;
}
static Atom *plain_answer(Pl *p, Arena *pool) {
    if (p->run.vars.len)
        return export_term(p, NULL, pool);
    CettaNativeMemoryScope scope;
    bool selected = pl_select_memory(p, &scope);
    Atom *answer = pl_scan_answer(p, pool);
    if (selected)
        cetta_native_memory_leave(&scope);
    return answer;
}

/* Text queries omit anonymous variables. A restriction on a variable
 * shared with a named value is still reachable from that value. */
static Atom *visible_values(Pl *p, Atom *value) {
    size_t n = p->run.vars.len;
    for (size_t i = 0; i < n; ++i) {
        if (strcmp(p->run.vars.items[i].name, "_"))
            continue;
        if (n == 1)
            return pl_atom_list(p, NULL, 0, NULL);
        Atom **items = pl_raw(&p->scratch, n * sizeof(*items));
        PlListWalk values = pl_walk_list(value);
        size_t used = 0;
        for (size_t j = 0; j < n; ++j) {
            Atom *v;
            if (pl_next_item(p, &values, &v) != PL_ITEM)
                pl_exhausted();
            if (strcmp(p->run.vars.items[j].name, "_"))
                items[used++] = v;
        }
        return pl_atom_list(p, items, used, NULL);
    }
    return value;
}

/* A closed payload may still have an open proof. Reading both together
 * also keeps restrictions reachable only through a proof variable. */
Term *pl_open_answer(Pl *p, bool printing) {
    if (!p->run.conditioned && !cetta_delay_watching(p->run.delays.service))
        return NULL;
    Scan *s = p->run.scan;
    Atom *value = s->answer ? s->answer : s->projection;
    Atom *condition = pl_answer_support(p, printing);
    Atom *root = visible_values(p, value);
    if (condition)
        root = pl_term(p, "-", root, condition);
    Atom *goals = pl_answer_goals(p, printing ? root : pl_proof_root(p, root));
    if (!condition && cetta_term_is_nil(goals, s->constructors))
        return NULL;
    Atom *packet = pl_term(p, "$answer", value, goals,
                           condition ? condition : pl_symbol_atom(p, "true"));
    Term *parts = pl_output_term(p, NULL, pl_ordered_image(p, packet), printing && s->printed);
    if (p->run.vars.len) {
        if (printing)
            name_answers(p, arg(parts, 0));
        else
            parts->args[0] = bindings(p, arg(parts, 0));
    }
    return parts;
}

/* Enter the owner for inspection and the destination for publication.
 * A single graph transport preserves aliases and back edges across
 * the boundary between the projection and its conditions. */
static bool inspect_answer(Pl *p, Term **parts) {
    PlGuard guard;
    pl_enter(p, &guard);
    if (setjmp(guard.jump)) {
        pl_leave(&guard);
        return false;
    }
    *parts = pl_open_answer(p, false);
    pl_leave(&guard);
    return true;
}

/* A surviving caller variable keeps its identity in the result and
 * in a reported obligation. Two aliased arguments agree on the first. */
static void caller_names(Pl *p, PlMap *names, Term *packet, const PlArguments *args) {
    for (size_t i = 0; i < args->count; i++) {
        Term *t = arg(packet, i);
        if (pl_tag(t) == VARIABLE && !pl_lookup(names, t))
            pl_remember(p, names, t, args->names[i]);
    }
}

static PlProjectionStatus project(Pl *p, Arena *pool, PlAnswerParts *out, bool plain_only,
                                  const PlArguments *args) {
    if (plain_only && p->run.conditioned)
        return PL_PROJECTION_OPEN;
    Term *parts = NULL;
    if (p->run.conditioned || p->run.delays.service) {
        CettaTermDomainScope domain = {0};
        if (p->symbols != g_symbols && !cetta_term_domain_enter(p->domain, &domain))
            return PL_PROJECTION_FAILED;
        ArenaMark scratch = arena_mark(&p->scratch);
        PlTemporary terms = pl_temporary(p->run.scan);
        bool ok = inspect_answer(p, &parts);
        pl_release_temporary(p->run.scan, terms);
        arena_reset(&p->scratch, scratch);
        cetta_term_domain_leave(&domain);
        if (!ok)
            return PL_PROJECTION_FAILED;
    }
    if (!parts) {
        out->value = plain_answer(p, pool);
        return out->value ? PL_PROJECTION_PLAIN : PL_PROJECTION_FAILED;
    }
    if (plain_only)
        return PL_PROJECTION_OPEN;
    PlMap names = {0};
    if (args)
        caller_names(p, &names, arg(parts, 0), args);
    Atom *packet = try_export_named(p, parts, pool, args ? &names : NULL);
    if (!packet)
        return PL_PROJECTION_FAILED;
    packet = term_graph_open_compound(pool, packet, (CettaTermConstructors){0});
    if (!packet || packet->kind != ATOM_EXPR || packet->expr.len != 4)
        return PL_PROJECTION_FAILED;
    out->value = packet->expr.elems[1];
    if (!pl_is_nil(p, arg(parts, 1)))
        out->goals = packet->expr.elems[2];
    if (!has(arg(parts, 2), "true", 0))
        out->condition = packet->expr.elems[3];
    return PL_PROJECTION_OPEN;
}

static PlProjectionStatus observe_answer(Pl *p, Arena *pool, PlAnswerParts *out, bool plain_only,
                                         const PlArguments *args) {
    if (!out)
        return PL_PROJECTION_FAILED;
    *out = (PlAnswerParts){0};
    if (!p || !g_symbols || !pool || !p->active || !p->run.yielded)
        return PL_PROJECTION_FAILED;
    if (!p->run.vars.len && !p->run.conditioned && !p->run.delays.service) {
        out->value = plain_answer(p, pool);
        return out->value ? PL_PROJECTION_PLAIN : PL_PROJECTION_FAILED;
    }
    ArenaMark heap = arena_mark(p->heap), scratch = arena_mark(&p->scratch);
    PlGuard guard;
    pl_enter(p, &guard);
    PlProjectionStatus status;
    if (setjmp(guard.jump))
        status = PL_PROJECTION_FAILED;
    else
        status = project(p, pool, out, plain_only, args);
    pl_leave(&guard);
    arena_reset(&p->scratch, scratch);
    arena_reset(p->heap, heap);
    return status;
}

bool pl_petta_conditions(Pl *p, Arena *pool, const PlArguments *args, Atom **goals, Atom **condition) {
    PlAnswerParts parts;
    PlProjectionStatus status = observe_answer(p, pool, &parts, false, args);
    *goals = parts.goals;
    *condition = parts.condition;
    return status != PL_PROJECTION_FAILED;
}

PlProjectionStatus cetta_prolog_answer_parts(Pl *p, Arena *pool, PlAnswerParts *out) {
    return observe_answer(p, pool, out, false, NULL);
}

PlProjectionStatus cetta_prolog_answer_plain(Pl *p, Arena *pool, Atom **value) {
    if (!value)
        return PL_PROJECTION_FAILED;
    PlAnswerParts out;
    PlProjectionStatus status = observe_answer(p, pool, &out, true, NULL);
    *value = out.value;
    return status;
}

Atom *cetta_prolog_answer_atom(Pl *p, Arena *pool) {
    Atom *value;
    cetta_prolog_answer_plain(p, pool, &value);
    return value;
}
Atom *cetta_prolog_exception_atom(Pl *p, Arena *pool) {
    if (!p || !g_symbols || !pool || !p->error)
        return NULL;
    return try_export_term(p, p->error, pool);
}
/* Each answer transports one simultaneous substitution. Unbound aliases
 * retain one of the source identities. A cyclic component alone requires
 * a carrier, even when other components are ordinary finite values. */
static Atom **images(Pl *p, Export *ctx, const PlArguments *args, Atom **delayed, bool *detached) {
    PlGuard guard;
    pl_enter(p, &guard);
    if (setjmp(guard.jump)) {
        pl_leave(&guard);
        return NULL;
    }
    Term *packet, *goals = NULL;
    Scan *s = p->run.scan;
    if (delayed && p->run.delays.service) {
        /* The goals share the variables of the answer. */
        Atom *dot = pl_require_atom(atom_symbol_canonical(s->constructors.cell));
        Atom *waits = pl_residual_goals(p, s->projection, detached);
        if (!waits) {
            pl_leave(&guard);
            return NULL;
        }
        Atom *both = atom_expr3(&s->terms, dot, s->projection, waits);
        if (!both)
            pl_exhausted();
        goals = pl_observe_term(p, NULL, pl_ordered_image(p, both));
        packet = arg(goals, 0);
        goals = arg(goals, 1);
    } else
        packet = pl_observe_term(p, NULL, pl_ordered_image(p, s->projection));
    size_t n = pl_arity(packet);
    Atom **values = pl_raw(ctx->pool, (n + 1) * sizeof(*values));
    caller_names(p, ctx->originals, packet, args);
    for (size_t i = 0; i < n; i++) {
        Term *t = arg(packet, i);
        if (pl_acyclic(p, t)) {
            values[i] = to_atom(ctx, t);
        } else {
            Export graph = {.pool = ctx->pool, .petta = true, .originals = ctx->originals};
            values[i] = export_value(p, t, &graph);
            if (graph.graph)
                term_graph_release(graph.graph);
            cetta_u64_index_free(&graph.index);
            free(graph.values);
        }
        if (!values[i]) {
            pl_leave(&guard);
            return NULL;
        }
    }
    if (goals) {
        /* Use the same variable map as the answer, including variables
         * introduced by the predicate and shared by more than one goal. */
        *delayed = to_atom(ctx, goals);
        if (!*delayed)
            values = NULL;
    }
    pl_leave(&guard);
    return values;
}
Atom **pl_petta_images(Pl *p, Arena *a, const PlArguments *args, Atom **delayed, bool *detached) {
    ArenaMark mark = arena_mark(&p->scratch);
    ArenaMark heap = arena_mark(p->heap);
    Scan *s = p->run.scan;
    PlTemporary terms = pl_temporary(s);
    PlMap originals = {0};
    Export output = {.pool = a, .petta = true, .swi = pl_swi(p), .originals = &originals, .session = p};
    Atom **values = images(p, &output, args, delayed, detached);
    cetta_u64_index_free(&output.index);
    free(output.values);
    arena_reset(&p->scratch, mark);
    pl_release_temporary(s, terms);
    arena_reset(p->heap, heap);
    return values;
}

/* A host relation's answer bag is computed once. Each row is an
 * ordinary continuation alternative. The input variable map survives
 * the callback, including when a result aliases an input variable. */
static bool host_rows(Import *scope, Goal *g, ResultSet *values, bool returned) {
    Pl *p = scope->p;
    PlGuard guard;
    pl_enter(p, &guard);
    if (setjmp(guard.jump)) {
        pl_memory_fault(p, &guard);
        pl_leave(&guard);
        return false;
    }
    Rows rows = {0};
    Term *arg0 = raw_arg(deref(g->term), 0);
    if (!returned && values->len == 1) {
        Atom *error = values->items[0];
        if (error->kind == ATOM_EXPR && (error->expr.len == 2 || error->expr.len == 3)) {
            Term *ball = from_atom(scope, error->expr.elems[1]);
            if (ball && error->expr.len == 3) {
                Term *ctx = from_atom(scope, error->expr.elems[2]);
                ball = ctx ? binary(p, "error", ball, ctx) : NULL;
            }
            if (ball)
                p->error = ball;
        }
    }
    for (size_t i = 0; returned && i < values->len; ++i) {
        Term *t = from_atom(scope, values->items[i]);
        if (!t) {
            pl_leave(&guard);
            return false;
        }
        pl_add_row(p, &rows, arg0, t, NULL);
    }
    bool ok = returned && pl_rows(g, rows);
    pl_leave(&guard);
    return ok;
}

bool pl_host_answers(Pl *p, Goal *g, Arena *a, PlHostOperation invoke) {
    Term *call = deref(g->term);
    Import in = {.p = p, .petta = true};
    Export output = {.pool = a, .petta = true, .returning = &in, .session = p};
    Atom *input = export_value(p, arg(call, 0), &output);
    ResultSet results = {0};
    bool returned = input && invoke(a, pl_name(call), input, &results);
    bool ok = input && host_rows(&in, g, &results, returned);
    result_set_free(&results);
    if (output.graph)
        term_graph_release(output.graph);
    cetta_u64_index_free(&output.index);
    free(output.values);
    release_import(&in);
    return ok;
}
