#include "atoms.h"
#include "eval.h"
#include "activation.h"
#include "term_constructors.h"
#include "petta_semantics.h"
#include "scalar_trie.h"
#include "u64_index.h"
#include "var_index.h"
#include <assert.h>

typedef struct {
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

static Term *import_symbol(Pl *p, SymbolId id, unsigned arity) {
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

/* A symbol has no mutable fields. Its session spelling and its constant
 * term have the same lifetime. Compounds, including f(), never enter
 * this table. */
Term *pl_shared_symbol(Pl *p, Name name, bool publish) {
    size_t i = p->name_capacity ? name_slot(p->name_symbols, p->name_capacity - 1, name) : 0;
    if (!p->name_capacity || !p->name_symbols[i].name) {
        if (!publish)
            return NULL;
        pl_name_symbol(p, name);
        if (!p->name_capacity)
            return NULL;
        i = name_slot(p->name_symbols, p->name_capacity - 1, name);
        if (!p->name_symbols[i].name)
            return NULL;
    }
    if (publish && !p->name_symbols[i].constant)
        p->name_symbols[i].constant = pl_constant(p, name);
    return p->name_symbols[i].constant;
}
/* The spelling dictionary belongs to the term domain. An atom in the
 * Prolog session is observable while a live root uses it. In a private
 * domain, newly interned names are also observable until the next sweep.
 * Never enumerate another client's private names in a shared domain. */
typedef struct {
    PlMap visited, names;
    Rows rows;
} NameView;

static void visit_name(Pl *p, NameView *v, Name name) {
    if (!name || pl_lookup(&v->names, name))
        return;
    Term *a = pl_named(p, name, 0);
    pl_remember(p, &v->names, name, a);
    pl_add_row(p, &v->rows, a, NULL, NULL);
}

static void visit_term_names(Pl *p, NameView *v, Term *term) {
    if (!term)
        return;
    Term *local[16], **todo = local;
    size_t n = 1, cap = 16;
    local[0] = term;
    while (n) {
        Term *t = deref(todo[--n]);
        if (pl_tag(t) != FUNCTOR && pl_tag(t) != PL_NULLARY)
            continue;
        visit_name(p, v, pl_name(t));
        if (!pl_arity(t) || pl_lookup(&v->visited, t))
            continue;
        pl_remember(p, &v->visited, t, t);
        for (unsigned i = 0; i < pl_arity(t); ++i) {
            if (n == cap)
                todo = pl_spill(todo, local, &cap, sizeof(*todo));
            todo[n++] = raw_arg(t, i);
        }
    }
    if (todo != local)
        pl_drop(todo);
}

static void visit_goals(Pl *p, NameView *v, Goal *g) {
    for (; g && !pl_lookup(&v->visited, g); g = g->next) {
        pl_remember(p, &v->visited, g, g);
        visit_term_names(p, v, g->term);
        if (!g->term && (pl_branch(g->op) || pl_binary_term_op(g->op) ||
                         g->op == ARITHMETIC) && g->compiled.code && !g->compiled.frame)
            visit_term_names(p, v, pl_instance(p, g->compiled.code->term, g->compiled.slots));
        if (g->op == NEXT_ROW)
            for (Row *r = g->row; r; r = r->next)
                for (unsigned i = 0; i < 3; ++i)
                    visit_term_names(p, v, r->values[i]);
        for (Handler *h = g->handler; h && !pl_lookup(&v->visited, h); h = h->outer) {
            pl_remember(p, &v->visited, h, h);
            if (h->finalizer == CATCH_EXCEPTION && !h->checkpoint) {
                visit_term_names(p, v, h->pattern);
                visit_term_names(p, v, h->recovery);
            }
        }
    }
}

bool pl_current_atom(Pl *p, Goal *g, Term *arg) {
    if (pl_tag(arg) != VARIABLE)
        return is_atom(arg);
    ArenaMark m = arena_mark(&p->scratch);
    NameView v = {0};
    Rows builtin = {0};
    pl_builtin_rows(p, &builtin, variable(p));
    for (Row *r = builtin.first; r; r = r->next)
        visit_term_names(p, &v, r->values[0]);
    for (Operator *op = p->ops; op; op = op->next)
        if (op->priority)
            visit_name(p, &v, op->name);
    for (size_t i = 0; i < PL_PRED_BUCKETS; ++i) {
        for (Pred *pred = p->preds[i]; pred; pred = pred->next) {
            if (!pred->defined) continue;
            visit_name(p, &v, pred->name);
            visit_name(p, &v, pred->module);
            for (Link *link = pred->all.first; link; link = link->next) {
                Clause *c = link->clause;
                if (c->died == UINT64_MAX || c->held) {
                    if (c->source) {
                        visit_name(p, &v, c->source->file);
                        visit_name(p, &v, c->source->unit);
                    }
                    visit_term_names(p, &v, c->head);
                    visit_term_names(p, &v, c->code->term);
                }
            }
        }
    }
    visit_goals(p, &v, g);
    for (size_t i = 0; i < p->run.depth; ++i)
        visit_goals(p, &v, p->run.choices[i].resume);
    visit_term_names(p, &v, p->run.projection);
    for (size_t i = 0; i < p->run.vars.len; ++i)
        visit_term_names(p, &v, p->run.vars.items[i].var);
    for (size_t i = 0; i < p->run.trailed; ++i)
        visit_term_names(p, &v, p->run.trail[i]);
    for (size_t i = 0; i < p->run.delays.mark.count; ++i)
        visit_term_names(p, &v, p->run.delays.roots[i]);
    if (p->globals) {
        for (Global *e = p->globals->names; e; e = e->next) {
            visit_name(p, &v, e->name);
            visit_term_names(p, &v, e->value);
        }
        for (size_t i = 0; i < p->globals->assignments; ++i)
            visit_term_names(p, &v, p->globals->history[i].previous);
    }
    if (p->owns_domain) {
        SymbolId end = atomic_load_explicit(&p->symbols->entry_len, memory_order_acquire);
        for (SymbolId i = p->atom_epoch; i < end; ++i)
            visit_name(p, &v, pl_symbol_spelling(p, i));
    }
    arena_reset(&p->scratch, m);
    return pl_rows(p, g, v.rows);
}

void pl_collect_atoms(Pl *p, Goal *rest) {
    p->run.todo = pl_compact_tail(p, rest, true);
    if (p->owns_domain)
        term_universe_collect_at_safe_point(cetta_term_domain_universe(p->domain), NULL);
    p->atom_epoch = atomic_load_explicit(&p->symbols->entry_len, memory_order_acquire);
    /* Release purely derived spelling lookups. A template's shared leaf
     * is pinned for the lifetime of the program. */
    size_t live = 0;
    for (size_t i = 0; i < p->name_capacity; ++i)
        live += p->name_symbols[i].constant != NULL;
    if (live == p->name_count)
        return;
    size_t capacity = 16;
    while (capacity < 2 * live)
        capacity *= 2;
    PlNameSymbol *slots = calloc(capacity, sizeof(*slots));
    if (!slots)
        return;
    for (size_t i = 0; i < p->name_capacity; ++i)
        if (p->name_symbols[i].constant)
            slots[name_slot(slots, capacity-1, p->name_symbols[i].name)] = p->name_symbols[i];
    free(p->name_symbols);
    p->name_symbols = slots;
    p->name_capacity = capacity;
    p->name_count = live;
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
        return import_symbol(p, atom_symbol_current_id(a), 0);
    if (a->kind == ATOM_GROUNDED) {
        if (pl_swi(p) &&
            (a->ground.gkind == GV_BIGINT || a->ground.gkind == GV_FOREIGN || pl_is_reference(a)))
            return pl_owned_leaf(p, atom_deep_copy(p->heap, (Atom *)a));
        if ((scope->petta || pl_swi(p)) && a->ground.gkind == GV_STRING &&
            cetta_scalar_trie_valid_utf8((const uint8_t *)a->ground.sval, atom_string_len(a)))
            return pl_string(p, (Atom *)a);
        if (a->ground.gkind == GV_INT)
            return integer(p, a->ground.ival);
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
            t = import_symbol(scope->p, atom_symbol_current_id(a->expr.elems[0]), a->expr.len - 1);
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
static bool import_query(Import *scope, const Atom *goal, const Atom *projection, bool first) {
    Pl *p = scope->p;
    PlGuard guard;
    pl_enter(p, &guard);
    if (setjmp(guard.jump)) {
        pl_memory_fault(p, &guard);
        pl_leave(&guard);
        return false;
    }
    Term *target = from_atom(scope, goal);
    p->run.projection = from_atom(scope, projection);
    bool ok = target && pl_tag(target) == FUNCTOR && p->run.projection;
    if (ok)
        pl_begin(p, target, first);
    pl_leave(&guard);
    return ok && !p->error;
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
        call = import_symbol(p, atom_symbol_current_id(value->expr.elems[0]), value->expr.len - 1 + function);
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
            Term *carried = args && args->carried ? from_atom(scope, args->carried) : NULL;
            if (args && args->carried && !carried) {
                pl_leave(&guard);
                return NULL;
            }
            /* The packet is a heap root through compaction. Project just
             * the caller's variables and the optional result slot. */
            if (scope->len >= UINT32_MAX)
                pl_exhausted();
            Term *packet = NULL;
            if (args) {
                args->count = scope->len;
                args->names = scope->len ? pl_raw(dst, scope->len * sizeof(Atom *)) : NULL;
                packet = functor(p, "$arguments", scope->len + function);
                for (size_t j = 0; j < scope->len; j++) {
                    args->names[j] = scope->vars[j].source;
                    *pl_arg_slot(packet, j) = scope->vars[j].term;
                }
                if (function)
                    *pl_arg_slot(packet, scope->len) = raw_arg(call, pl_arity(call) - 1);
            }
            Term *query = carried ? binary(p, ",", carried, call) : call;
            if (!packet || !pl_acyclic(p, query) ||
                !pl_open_parsed(p, query, packet, false, true)) {
                p->run.projection = packet;
                pl_begin(p, query, false);
            }
        }
    }
    pl_leave(&guard);
    return call;
}
bool pl_petta_open(Pl *p, Arena *dst, Atom *value, bool function, PlArguments *args) {
    if (p->active)
        return false;
    cetta_prolog_close(p);
    PL_OBSERVE_BEGIN_ATOM(p, PL_ENTRY_PROVIDER, value);
    Import scope = {.p = p, .petta = true};
    bool ok = read_petta(&scope, dst, value, function, args) && !p->error;
    release_import(&scope);
    if (!ok)
        cetta_prolog_close(p);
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
PlFrame **pl_frame_order(Pl *p, PlFrame *top, size_t *count) {
    size_t depth = 0;
    for (PlFrame *f = top; f; f = f->parent)
        ++depth;
    *count = depth;
    if (!depth)
        return NULL;
    PlFrame **frames = pl_raw(&p->scratch, depth * sizeof(*frames));
    for (PlFrame *f = top; f; f = f->parent)
        frames[--depth] = f;
    return frames;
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

/* The query names and the offending term or cyclic projection must
 * share a single renaming. Close each back edge at its original
 * equation, so an observer sees the same first repeated constructor. */
static void display_slots(Pl *, PlFrame **, size_t, uint64_t, Import *);
static Term *observe(Import *scope, Atom *projection, Atom *value, PlFrame *printed) {
    Pl *p = scope->p;
    PlGuard guard;
    pl_enter(p, &guard);
    if (setjmp(guard.jump)) {
        pl_leave(&guard);
        return NULL;
    }
    uint64_t serial = p->serial;
    if (projection && p->run.vars.len) {
        Term *images = from_atom(scope, projection);
        if (!images)
            pl_exhausted();
        name_answers(p, images);
    }
    Term *result = from_atom(scope, value);
    if (result && projection)
        bind_images(p, scope);
    if (result && printed && scope->len) {
        size_t depth;
        ArenaMark mark = arena_mark(&p->scratch);
        PlFrame **frames = pl_frame_order(p, printed, &depth);
        display_slots(p, frames, depth, serial, scope);
        arena_reset(&p->scratch, mark);
    }
    pl_leave(&guard);
    return result;
}
Term *pl_output_term(Pl *p, Atom *projection, Atom *value, PlFrame *printed) {
    Import scope = {.p = p};
    Term *result = observe(&scope, projection, value, printed);
    release_import(&scope);
    if (!result)
        pl_exhausted();
    return deref(result);
}
Term *pl_observe_term(Pl *p, Atom *projection, Atom *value) {
    return pl_output_term(p, projection, value, NULL);
}
/* The same activation can cross into cells on both sides of a
 * choice. Its unbound variables need stable printed names even though
 * a retry allocates fresh cells. A cell keeps its actual creation
 * serial for order and reclamation. Only the writer uses these labels. */
static void display_slots(Pl *p, PlFrame **frames, size_t depth, uint64_t serial, Import *printed) {
    p->labels.first = serial + 1;
    p->labels.count = 0;
    while (p->labels.count < p->serial - serial)
        PUSH(p->labels.items, p->labels.count, p->labels.capacity, 0);
    for (size_t j = 0; j < depth; j++) {
        PlFrame *f = frames[j];
        for (uint32_t i = f->inherited; i < f->count; i++) {
            Term *t;
            if (printed) {
                const Atom *a = f->slots[i];
                if (!a || a->kind != ATOM_VAR)
                    continue;
                /* An older member of this alias class may not appear in
                 * the printed term. Its binding still names the class. */
                a = pl_scan_resolve(p, a);
                if (a->kind != ATOM_VAR)
                    continue;
                size_t k = cetta_var_index_find_records(&printed->index, printed->vars,
                                                        sizeof(PlInput), printed->len, a->var_id);
                if (k == SIZE_MAX)
                    continue;
                /* The declaration order of the activation determines
                 * which name survives an alias, independently of the
                 * order in which the printer visits the arguments. */
                t = deref(printed->vars[k].term);
            } else
                t = f->cells[i];
            if (pl_tag(t) != VARIABLE)
                continue;
            uint64_t id = pl_variable_id(t) - p->labels.first;
            if (id >= p->labels.count || p->labels.items[id])
                continue;
            uint64_t label = pl_slot_label(p->run.scan, f, i);
            if (!label) {
                f->label_base = p->serial + 1;
                p->serial += f->count;
                label = f->label_base + i;
            }
            p->labels.items[id] = label;
        }
    }
}

/* A pending instruction needs the cells of its own activation. Other
 * activations contribute only the age of a surviving free variable. */
static void require_cells(Pl *p, Goal *g) {
    if (!g || !g->compiled.code)
        return;
    PlFrame *f = g->compiled.frame;
    if (!f->cells && f->count)
        f->cells = pl_raw(p->heap, (size_t)f->count * sizeof(Term *));
}

/* Build a single simultaneous substitution only at the first instruction
 * that requires cells. The older query variable holds the packet through
 * compaction. Retrying a shared choice undoes its binding. */
static bool materialize(Import *scope, const Atom *goal, const Atom *projection, PlFrame *top) {
    Pl *p = scope->p;
    PlGuard guard;
    pl_enter(p, &guard);
    if (setjmp(guard.jump)) {
        pl_memory_fault(p, &guard);
        pl_leave(&guard);
        return false;
    }
    uint64_t serial = p->serial;
    /* After evacuation, the oldest frame already holds the live
     * variables in age order. The original caller is no longer needed. */
    if (goal && (!from_atom(scope, goal) || !from_atom(scope, projection)))
        pl_exhausted();
    size_t depth, at = 0;
    ArenaMark mark = arena_mark(&p->scratch);
    PlFrame **frames = pl_frame_order(p, top, &depth);
    for (size_t i = 0; i < depth; i++)
        frames[i]->cells = NULL;
    for (Goal *g = p->run.todo; g; g = g->next)
        if (g->op == ENTER_ATOMS || g->op == ARITHMETIC || pl_branch(g->op))
            require_cells(p, g);
    if (pl_swi(p))
        for (Handler *h = p->run.step_handler; h; h = h->outer)
            if (h->live_pattern)
                require_cells(p, h->scope);
    while (at < depth) {
        PlFrame *f = frames[at++];
        if (!f->cells) {
            for (uint32_t i = f->inherited; i < f->count; ++i) {
                Atom *a = f->slots[i];
                if (!a || a->kind != ATOM_VAR)
                    continue;
                const Atom *v = pl_scan_resolve(p, a);
                if (v->kind == ATOM_VAR && !import_leaf(scope, v))
                    pl_exhausted();
            }
            continue;
        }
        for (uint32_t i = 0; i < f->count; i++) {
            /* An instruction after a guard may still have its own
             * private, as yet uninitialized, arithmetic output. */
            f->cells[i] = f->slots[i] ? from_atom(scope, f->slots[i]) : variable(p);
            if (!f->cells[i])
                pl_exhausted();
        }
    }
    /* Pending dynamic goals share the same variable map as compiled
     * frames. Install their syntax before any of the images below. */
    for (Goal *g = p->run.todo; g; g = g->next) {
        if (g->op == SAVE_SOLUTION || g->op == TABLE_SAVE || g->op == TABLE_JOIN) {
            g->imported_capture = from_atom(scope, g->capture);
            if (!g->imported_capture)
                pl_exhausted();
        } else if ((g->op == ENTER_ATOMS || pl_branch(g->op)) && !g->compiled.code) {
            g->compiled.imported = from_atom(scope, g->compiled.syntax);
            if (!g->compiled.imported)
                pl_exhausted();
        }
    }
    /* SWI selects the catcher while the protected bindings are
     * visible. Retain the same variables when crossing to cells.
     * The trailed box is undone along with this activation. */
    if (pl_swi(p))
        for (Handler *h = p->run.step_handler; h; h = h->outer)
            if (h->live_pattern) {
                Goal *g = h->scope;
                Term *value = g->compiled.code
                                  ? pl_instance(p, raw_arg(g->compiled.code->term, 1),
                                                g->compiled.frame->cells)
                                  : from_atom(scope, g->compiled.syntax->expr.elems[2]);
                if (!value || !unify(p, h->live_pattern, unary(p, "$catcher", value)))
                    pl_exhausted();
            }
    Term *answer = from_atom(scope, projection);
    if (!answer || !unify(p, p->run.projection, unary(p, "$projection", answer)))
        pl_exhausted();
    name_answers(p, answer);
    bind_images(p, scope);
    display_slots(p, frames, depth, serial, scope);
    arena_reset(&p->scratch, mark);
    pl_leave(&guard);
    return true;
}
void pl_import_frames(Pl *p, const Atom *goal, const Atom *projection, PlFrame *top) {
    Import scope = {.p = p};
    bool ok = materialize(&scope, goal, projection, top);
    release_import(&scope);
    if (!ok)
        pl_exhausted();
}

bool pl_import_goal(Pl *p, const Atom *goal, const Atom *projection, bool first) {
    Import scope = {.p = p};
    bool ok = import_query(&scope, goal, projection, first);
    release_import(&scope);
    return ok;
}

bool cetta_prolog_query_atoms(Pl *p, const Atom *goal, const Atom *projection) {
    if (!p || !g_symbols || p->active)
        return false;
    cetta_prolog_close(p);
    PL_OBSERVE_BEGIN_ATOM(p, PL_ENTRY_STRUCTURED, goal);
    PlGuard guard;
    pl_enter(p, &guard);
    bool ok = false;
    if (setjmp(guard.jump))
        pl_memory_fault(p, &guard);
    else
        ok = pl_open_scan(p, goal, projection) || pl_import_goal(p, goal, projection, false);
    pl_leave(&guard);
    if (!ok)
        cetta_prolog_close(p);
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
    if (a && a->kind == ATOM_VAR) {
        const Atom *image = pl_scan_resolve(p, a);
        if (!atom_has_vars(image) && !atom_structural_has_rational(image))
            return (Atom *)image;
    }
    return a;
}
static Atom *scalar(Export *ctx, Term *x) {
    Arena *pool = ctx->pool;
    if (ctx->frame && pl_tag(x) == VARIABLE) {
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
        Atom *value = ctx->frame->slots[slot];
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
        if (!name || !atom_is_symbol(name, "[]"))
            return name ? atom_expr(pool, &name, 1) : NULL;
        /* ([]) is the public empty list. A nullary compound called '[]'
         * needs the graph's explicit compound constructor to stay distinct. */
        CettaTermGraph *graph = term_graph_new();
        if (!graph)
            return NULL;
        uint32_t node = term_graph_add_compound(graph, atom_symbol_current_id(name), 0);
        Atom *result = node != CETTA_TERM_GRAPH_NO_NODE && term_graph_seal(graph)
                           ? term_graph_node_value(pool, graph, node, NULL) : NULL;
        term_graph_release(graph);
        return result;
    }
    case INTEGER: return atom_int(pool, pl_i64(x));
    case REAL: return atom_float(pool, pl_f64(x));
    case PL_OPAQUE:
    case PL_BIGINT:
    case PL_TEXT_STRING: return atom_deep_copy(pool, pl_leaf_atom(x));
    case FUNCTOR: return template_symbol(ctx, pl_name(x));
    case FORWARDED: abort();
    }
    return NULL;
}
/* Build a small template in the activation arena. Repeated variables
 * name one frame slot. A budget bounds work on a shared DAG and sends
 * larger branches to the iterative traversal. */
static Atom *small_template(Export *ctx, Term *x, unsigned *remaining) {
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
Atom *pl_ground_view(Arena *pool, Term *head) {
    unsigned remaining = 32;
    return small_template(&(Export){.pool = pool}, head, &remaining);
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
    Export out = {.pool = arena, .frame = frame, .reader = reader, .session = p};
    if (!pl_arity(term)) {
        Atom *leaf = scalar(&out, term);
        if (!leaf)
            pl_exhausted();
        return leaf;
    }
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
    if (pl_tag(term) == VARIABLE)
        return frame->slots[pl_variable_id(term)];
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
        pl_tag(raw_arg(term, 0)) == VARIABLE) {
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
        if (p->run.scan && arena == &p->run.scan->terms) {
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
static Term *bindings(Pl *p) {
    Term *list = nil(p);
    for (size_t i = p->run.vars.len; i; i--) {
        Variable v = p->run.vars.items[i - 1];
        if (strcmp(v.name, "_"))
            list = cons(p, binary(p, "=", atom(p, v.name), v.var), list);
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
    Term *value = term ? term : bindings(p);
    Atom *result = NULL;
    if (pl_acyclic(p, value))
        result = to_atom(ctx, value);
    else if ((ctx->graph = term_graph_new())) {
        uint32_t root = to_graph(ctx, value);
        if (root != CETTA_TERM_GRAPH_NO_NODE && term_graph_seal(ctx->graph))
            result = term_graph_node_value(ctx->pool, ctx->graph, root, ctx->values);
    }
    pl_leave(&guard);
    return result;
}
static Atom *export_term(Pl *p, Term *term, Arena *pool) {
    Export ctx = {.pool = pool, .session = p};
    ArenaMark heap = arena_mark(p->heap), scratch = arena_mark(&p->scratch);
    Atom *result = export_value(p, term, &ctx);
    if (ctx.graph)
        term_graph_release(ctx.graph);
    cetta_u64_index_free(&ctx.index);
    free(ctx.values);
    arena_reset(&p->scratch, scratch);
    if (!term)
        arena_reset(p->heap, heap);
    return result;
}
/* The collector already has a recovery scope. A scalar has no
 * back edges or shared children that would need a graph inventory. */
Atom *pl_capture_term(Pl *p, Term *term, Arena *pool) {
    Term *value = deref(term);
    if (!pl_arity(value))
        return scalar(&(Export){.pool = pool, .session = p}, value);
    return export_term(p, value, pool);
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
    CettaTermMatchPair pair = {left, right};
    ArenaMark mark = arena_mark(&p->scratch);
    CettaTermMatch images;
    CettaTermMatchStatus status = term_graph_match_compounds(
        &p->scratch, &pair, 1, CETTA_TERM_MATCH_VARIANT, p->lists, exact_leaf, &images);
    arena_reset(&p->scratch, mark);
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
    Atom *out = term ? export_term(p, term, arena) : NULL;
    arena_reset(p->heap, mark);
    return out;
}
Atom *cetta_prolog_answer_atom(Pl *p, Arena *pool) {
    if (!p || !g_symbols || !pool || !p->active || !p->run.yielded)
        return NULL;
    if (p->run.vars.len)
        return export_term(p, NULL, pool);
    if (!p->run.scan)
        return export_term(p, p->run.projection, pool);
    Term *packet = p->run.projection ? deref(p->run.projection) : NULL;
    if (packet && pl_tag(packet) != VARIABLE)
        return export_term(p, arg(packet, 0), pool);
    CettaNativeMemoryScope scope;
    bool selected = pl_select_memory(p, &scope);
    Atom *answer = pl_scan_answer(p, pool);
    if (selected)
        cetta_native_memory_leave(&scope);
    return answer;
}
Atom *cetta_prolog_exception_atom(Pl *p, Arena *pool) {
    if (!p || !g_symbols || !pool || !p->error)
        return NULL;
    return export_term(p, p->error, pool);
}
/* Each answer transports one simultaneous substitution. Unbound aliases
 * retain one of the source identities. A cyclic component alone requires
 * a carrier, even when other components are ordinary finite values. */
static Atom **images(Pl *p, Export *ctx, const PlArguments *args, Atom **delayed) {
    PlGuard guard;
    pl_enter(p, &guard);
    if (setjmp(guard.jump)) {
        pl_leave(&guard);
        return NULL;
    }
    Term *packet = p->run.projection;
    if (p->run.scan) {
        if (packet && pl_tag(deref(packet)) != VARIABLE)
            packet = arg(deref(packet), 0);
        else
            packet = pl_observe_term(p, NULL, pl_ordered_image(p, p->run.scan->projection));
    }
    size_t n = pl_arity(packet);
    Atom **values = pl_raw(ctx->pool, (n + 1) * sizeof(*values));
    for (size_t i = 0; i < args->count; i++) {
        Term *t = arg(packet, i);
        if (pl_tag(t) == VARIABLE && !pl_lookup(ctx->originals, t))
            pl_remember(p, ctx->originals, t, args->names[i]);
    }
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
    if (delayed && p->run.delays.service) {
        /* Use the same variable map as the answer, including variables
         * introduced by the predicate and shared by more than one goal. */
        *delayed = to_atom(ctx, pl_residuals(p, packet));
        if (!*delayed)
            values = NULL;
    }
    pl_leave(&guard);
    return values;
}
Atom **pl_petta_images(Pl *p, Arena *a, const PlArguments *args, Atom **delayed) {
    ArenaMark mark = arena_mark(&p->scratch);
    ArenaMark heap = arena_mark(p->heap);
    Scan *s = p->run.scan;
    ArenaMark terms = s ? arena_mark(&s->terms) : (ArenaMark){0};
    PlMap originals = {0};
    Export output = {.pool = a, .petta = true, .swi = pl_swi(p), .originals = &originals, .session = p};
    Atom **values = images(p, &output, args, delayed);
    cetta_u64_index_free(&output.index);
    free(output.values);
    arena_reset(&p->scratch, mark);
    if (s)
        arena_reset(&s->terms, terms);
    arena_reset(p->heap, heap);
    return values;
}

/* A host relation sees one call, including its output positions. Reuse
 * the inverse variable inventory across every output, so a heap payload
 * that returns an input variable still denotes that live variable. */
static PlRelationResult host_outputs(Import *in, Term *call, Atom *body, Atom **values) {
    PlGuard guard;
    Pl *p = in->p;
    pl_enter(p, &guard);
    if (setjmp(guard.jump)) {
        pl_memory_fault(p, &guard);
        pl_leave(&guard);
        return PL_RELATION_MEMORY;
    }
    PlRelationResult result = PL_RELATION_OK;
    for (unsigned i = 1; i <= pl_arity(call); i++) {
        if (values[i] == body->expr.elems[i])
            continue;
        Term *t = from_atom(in, values[i]);
        if (!t || !unify(p, raw_arg(call, i - 1), t)) {
            result = t ? PL_RELATION_FAIL : PL_RELATION_MEMORY;
            break;
        }
    }
    pl_leave(&guard);
    return result;
}
PlRelationResult pl_petta_relation(Pl *p, Arena *a, Term *call, PlRelation operation) {
    Import in = {.p = p, .petta = true};
    Export output = {.pool = a, .petta = true, .returning = &in, .session = p};
    ArenaMark mark = arena_mark(&p->scratch);
    Atom *value = export_value(p, call, &output);
    Atom *body = NULL;
    PlRelationResult status = PL_RELATION_MEMORY;
    if (value && atom_petta_prolog_compound_body(value, &body)) {
        unsigned n = pl_arity(call) + 1;
        Atom **items = arena_alloc(a, n * sizeof(*items));
        memcpy(items, body->expr.elems, n * sizeof(*items));
        status = operation(a, items, n);
        if (status == PL_RELATION_OK)
            status = host_outputs(&in, call, body, items);
    }
    if (output.graph)
        term_graph_release(output.graph);
    cetta_u64_index_free(&output.index);
    free(output.values);
    release_import(&in);
    if (!p->error)
        arena_reset(&p->scratch, mark);
    return status;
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
    bool ok = returned && pl_rows(p, g, rows);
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
