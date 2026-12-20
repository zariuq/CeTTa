#include "activation.h"
#include "term_canon.h"

/* An outer findall can save a solution while an inner bagof still
 * has more groups. The two sets of answers have independent lifetimes.
 * Keep one reusable arena per simultaneously open collection. */
typedef struct {
    void *items;
    size_t len, cap;
} Vector;
/* Bound the pairwise distinctness and repeated-variable checks. */
enum { PROJECTION_ARITY = 8 };
struct PlCollector {
    Collector *parent, *next;
    Arena saved;
    size_t depth;
    Term *packet, *output;
    CettaAnswerStorage *answers;
    Atom *key;
    Atom *destination;
    CettaFrameIdentity identity;
    Goal *retry;
    Atom *row;
    Atom *const *inputs;
    Vector records, representatives;
    size_t owned_begin;
    bool findall, set, open_records;
};
static Collector *open_collection(Pl *p) {
    Collector **slot = p->run.collecting ? &p->run.collecting->next : &p->collections;
    if (!*slot) {
        Collector *c = pl_alloc(pl_local(p), sizeof(Collector));
        c->parent = p->run.collecting;
        if (!arena_try_init_detached(&c->saved))
            pl_exhausted();
        arena_set_block_growth(&c->saved, 512);
        *slot = c;
    }
    Collector *c = p->run.collecting = *slot;
    c->destination = NULL;
    c->open_records = false;
    c->key = NULL;
    c->retry = NULL;
    c->row = NULL;
    c->depth = p->run.depth + 1;
    c->records = c->representatives = (Vector){0};
    return c;
}

/* FINISH_BAG and its successor TRY_BAG occupy the same choice slot.
 * Drop the answers when the last group returns or a cut or throw
 * discards the slot. Normal backtracking needs it until dispatch. */
static void close_answers(Collector *c) {
    if (!cetta_frame_identity_is_none(c->identity)) {
        cetta_frame_identity_release(c->identity);
        c->identity = CETTA_FRAME_IDENTITY_NONE;
    }
    if (c->answers) {
        cetta_answer_storage_release(c->answers);
        c->answers = NULL;
    }
}
void pl_prune(Pl *p, size_t depth) {
    if (p->run.work_depth > depth)
        pl_work_end(p);
    if (p->run.producer)
        pl_tables_prune(p, depth);
    while (p->run.collecting && p->run.collecting->depth > depth) {
        Collector *c = p->run.collecting;
        close_answers(c);
        if (p->error == p->memory_error)
            arena_reset_for_reuse(&c->saved, 0, false);
        else
            arena_reset(&c->saved, (ArenaMark){0});
        p->run.collecting = c->parent;
    }
    p->run.depth = depth;
}
size_t pl_collected_bytes(const Collector *active) {
    size_t bytes = 0;
    for (const Collector *c = active; c; c = c->parent) {
        bytes += arena_accounted_live_bytes(&c->saved);
        if (c->answers && !c->destination)
            bytes += arena_accounted_live_bytes(&c->answers->arena);
    }
    return bytes;
}
void pl_free_collections(Pl *p) {
    for (Collector *c = p->collections; c; c = c->next) {
        close_answers(c);
        arena_free(&c->saved);
    }
}

static void *reserve_record(Collector *c, Vector *v, size_t width) {
    if (v->len == v->cap) {
        if (v->cap > SIZE_MAX / 2 / width)
            pl_exhausted();
        v->cap = v->cap ? v->cap * 2 : 8;
        void *grown = pl_raw(&c->saved, v->cap * width);
        if (v->len)
            memcpy(grown, v->items, v->len * width);
        v->items = grown;
    }
    return v->items;
}
static void append(Collector *c, Vector *v, Term *x) {
    Term **cells = reserve_record(c, v, sizeof(*cells));
    cells[v->len++] = x;
}
static void append_image(Collector *c, Vector *v, Atom *x) {
    Atom **images = reserve_record(c, v, sizeof(*images));
    images[v->len++] = x;
}
static int compare(Pl *p, Term *a, Term *b, bool key) {
    return key ? pl_compare(p, arg(a, 0), arg(b, 0)) : pl_compare(p, a, b);
}
/* All variables of a grouped collection are allocated in one frame,
 * in first-occurrence order. Its slot order is their standard order. */
static int label_rank(CettaTermLabel label, Pl *p) {
    Atom *v = label.leaf;
    if (label.kind == CETTA_TERM_GRAPH_NIL)
        return p->lists.nil_is_term ? 7 : 8;
    if (!v)
        return 9;
    if (v->kind == ATOM_SYMBOL)
        return 8;
    if (v->kind == ATOM_VAR)
        return 0;
    if (v->ground.gkind == GV_BIGINT) {
        Name digits = atom_bigint_cstr(v);
        if (!digits)
            pl_exhausted();
        return *digits == '-' ? 2 : 4;
    }
    if (v->ground.gkind == GV_STRUCTURAL || v->ground.gkind == GV_FOREIGN)
        return 6;
    return v->ground.gkind == GV_FLOAT ? 1 : v->ground.gkind == GV_INT ? 3 : 5;
}
typedef struct {
    Pl *p;
    struct PlVariableOrder *ages;
    bool active;
    Atom *earlier, *later;
} TermOrder;
static const Atom *order_input(void *ctx, const Atom *x) {
    return pl_scan_resolve(((TermOrder *)ctx)->p, x);
}
static int compare_labels(CettaTermLabel a, CettaTermLabel b, void *ctx) {
    TermOrder *order = ctx;
    Pl *p = order->p;
    int rank = label_rank(a, p), other = label_rank(b, p);
    if (rank != other)
        return rank - other;
    Atom *x = a.leaf, *y = b.leaf;
    switch (rank) {
    case 0: {
        if (order->active && !var_id_eq(x->var_id, y->var_id)) {
            /* The first unequal leaves decide. Observe their ages
             * after returning the graph traversal's scratch storage. */
            order->earlier = x;
            order->later = y;
            return 1;
        }
        if (!order->ages)
            return var_id_cmp(x->var_id, y->var_id);
        size_t i = pl_variable_age(order->ages, x->var_id);
        size_t j = pl_variable_age(order->ages, y->var_id);
        return (i > j) - (i < j);
    }
    case 1: return pl_real_order(p, x->ground.fval, y->ground.fval);
    case 2:
    case 4: return cetta_bigint_compare_cstr(atom_bigint_cstr(x), atom_bigint_cstr(y));
    case 6: return pl_opaque_compare(x, y);
    case 3: return (x->ground.ival > y->ground.ival) - (x->ground.ival < y->ground.ival);
    case 5: return atom_string_compare(x, y);
    default:
        if (a.arity != b.arity)
            return a.arity > b.arity ? 1 : -1;
        return symbol_compare(p->symbols, x ? atom_symbol_current_id(x) : a.name, y ? atom_symbol_current_id(y) : b.name);
    }
}
static int compare_images(TermOrder *order, Atom *a, Atom *b) {
    if (a == b)
        return 0;
    if (a->kind != ATOM_EXPR && b->kind != ATOM_EXPR && !atom_is_rational_value(a) &&
        !atom_is_rational_value(b))
        return compare_labels((CettaTermLabel){.leaf = a}, (CettaTermLabel){.leaf = b}, order);
    CettaTermOrder r = term_graph_compare_under(
        a, b, order->p->lists, PL_ORDER_PREFIX, compare_labels,
        order->active ? order_input : NULL, order);
    if (r < CETTA_TERM_ORDER_LESS || r > CETTA_TERM_ORDER_GREATER) {
        pl_exhausted();
    }
    return r;
}
int pl_compare_images(Pl *p, Atom *a, Atom *b) {
    return compare_images(&(TermOrder){.p = p}, a, b);
}
int pl_compare_active(Pl *p, Atom *a, Atom *b) {
    if (p->run.scan->equations) {
        a = pl_ordered_image(p, a);
        b = pl_ordered_image(p, b);
    } else {
        if (a->kind == ATOM_VAR)
            a = (Atom *)pl_scan_resolve(p, a);
        if (b->kind == ATOM_VAR)
            b = (Atom *)pl_scan_resolve(p, b);
    }
    if (a == b || (!atom_has_vars(a) && !atom_has_vars(b)))
        return pl_compare_images(p, a, b);
    TermOrder order = {.p = p, .active = true};
    int result = compare_images(&order, a, b);
    if (!order.earlier)
        return result;
    struct PlVariableOrder *ages = pl_variable_order(p);
    uint32_t i = pl_variable_age(ages, order.earlier->var_id);
    uint32_t j = pl_variable_age(ages, order.later->var_id);
    return (i > j) - (i < j);
}
static int compare_cells(TermOrder *ctx, const void *left, const void *right, bool key) {
    return compare(ctx->p, *(Term *const *)left, *(Term *const *)right, key);
}
static int compare_records(TermOrder *ctx, const void *left, const void *right, bool key) {
    Atom *a = *(Atom *const *)left, *b = *(Atom *const *)right;
    return key ? compare_images(ctx, a->expr.elems[1], b->expr.elems[1]) : compare_images(ctx, a, b);
}
typedef int (*Compare)(TermOrder *, const void *, const void *, bool);

/* One stable merge for term vectors and answer vectors. A key sort
 * preserves proof order within each group. */
static inline size_t order(Pl *p, void *items, size_t n, size_t size, Compare cmp, bool key,
                           bool unique, bool live) {
    if (n < 2)
        return n;
    unsigned char *a = items;
    unsigned char *work = pl_raw(p->heap, n * size);
    TermOrder ctx = {.p = p};
    /* A sort observes one substitution. Rank its variables once for
     * the entire merge, preserving the original values and aliases. */
    if (live)
        ctx.ages = pl_variable_order(p);
    for (size_t width = 1; width < n; width *= 2) {
        for (size_t l = 0; l < n; l += 2 * width) {
            size_t mid = l + width < n ? l + width : n, end = l + 2 * width < n ? l + 2 * width : n;
            size_t i = l, j = mid;
            for (size_t k = l; k < end; k++) {
                size_t at = j == end || (i < mid && cmp(&ctx, a + i * size, a + j * size, key) <= 0)
                                ? i++
                                : j++;
                memcpy(work + k * size, a + at * size, size);
            }
        }
        memcpy(a, work, n * size);
    }
    size_t used = unique ? 1 : n;
    for (size_t i = used; i < n; i++)
        if (cmp(&ctx, a + (used - 1) * size, a + i * size, false)) {
            if (used != i)
                memcpy(a + used * size, a + i * size, size);
            ++used;
        }
    return used;
}
size_t pl_sort(Pl *p, Term **a, size_t n, bool key, bool unique) {
    return order(p, a, n, sizeof(*a), compare_cells, key, unique, false);
}
size_t pl_sort_active(Pl *p, Atom **a, size_t n, bool key, bool unique) {
    bool live = false;
    for (size_t i = 0; i < n && !live; ++i)
        live = atom_has_vars(key ? a[i]->expr.elems[1] : a[i]);
    return order(p, a, n, sizeof(*a), compare_records, key, unique, live);
}

/* The finishing alternative precedes every choice of the generator.
 * A cut inside the generator keeps that alternative, and returning
 * through it undoes all generator bindings before exposing the list. */
static Goal *save_point(Pl *p, Goal *g, Collector *c) {
    Goal *done = pl_goal(p, FINISH_BAG, NULL, g->next, g->handler, g->cut);
    done->collector = c;
    pl_choice(p, done);
    Goal *save = pl_goal(p, SAVE_SOLUTION, NULL, NULL, g->handler, p->run.depth);
    save->collector = c;
    return save;
}
static Atom *free_key(Pl *p, Atom *generator, Atom *hidden) {
    Scan *s = p->run.scan;
    PlFrame *vars = pl_variable_frame(s, pl_ordered_image(p, generator));
    CettaVarMap excluded;
    Atom *skip = pl_ordered_image(p, hidden);
    if (term_graph_compound_variables(skip, s->constructors, &excluded) != CETTA_TERM_MATCH_OK)
        pl_exhausted();
    size_t n = 0;
    for (uint32_t i = 0; i < vars->count; i++)
        if (!cetta_var_map_lookup(&excluded, vars->slots[i]->var_id))
            vars->slots[n++] = vars->slots[i];
    cetta_var_map_free(&excluded);
    /* The tuple contributes one constructor visit, regardless of
     * width. A list here would change the traversal of cyclic keys. */
    if (n > PL_MAX_ARITY)
        return NULL;
    SymbolId id = symbol_try_intern_cstr(p->symbols, "$key");
    Atom *head = id ? atom_symbol_id(&s->terms, id) : NULL;
    if (!head)
        pl_exhausted();
    if (!n)
        return head;
    Atom *key = atom_expr_builder_begin(&s->terms, n + 1);
    if (!key)
        pl_exhausted();
    key->expr.elems[0] = head;
    memcpy(key->expr.elems + 1, vars->slots, n * sizeof(Atom *));
    key = atom_expr_builder_finish(&s->terms, key);
    if (!key)
        pl_exhausted();
    return key;
}

Goal *pl_collect_shared(Pl *p, Goal *g, Name name, Atom *pattern, Atom *generator, Atom *output,
                        Atom *hidden) {
    if (!pl_list_output(p, output))
        return pl_goal(p, FAIL, NULL, NULL, g->handler, g->cut);
    Atom *key = hidden ? free_key(p, generator, hidden) : NULL;
    if (hidden && !key)
        return NULL;
    Collector *c = open_collection(p);
    PL_OBSERVE(p, PL_SEEN_SHARED_COLLECT);
    c->answers = cetta_answer_storage_new(&p->run.scan->answers);
    if (!c->answers)
        pl_exhausted();
    c->destination = output;
    c->findall = !hidden;
    c->set = !strcmp(name, "setof");
    /* With no free variables there is at most one group. There is
     * no key to copy or sort. Empty bagof and setof still fail. */
    if (key && key->kind == ATOM_EXPR) {
        Scan *s = p->run.scan;
        c->key = key;
        Atom *dot = atom_symbol_id(&s->terms, s->constructors.cell);
        if (!dot || !(pattern = atom_expr3(&s->terms, dot, c->key, pattern)))
            pl_exhausted();
    }
    Goal *save = save_point(p, g, c);
    save->capture = pattern;
    Goal *next = pl_syntax_goal(p, generator, save, p->run.depth);
    return pl_goal(p, SUCCEED, NULL, next, g->handler, g->cut);
}

/* A closed fact can supply the last call's distinct free arguments
 * directly. No binding, allocation in the search arena or intervening
 * goal needs undoing. Keep the original cursor until the capture
 * transition, including across a discharged ground test. */
bool pl_project_fact(Pl *p, Goal *g, Atom *const *args, Clause *clause, bool more) {
    Goal *save = g->next;
    if (save->op == SUCCEED)
        save = save->next;
    if (!save || save->op != SAVE_SOLUTION)
        return false;
    Collector *c = save->collector;
    unsigned n = clause->owner->arity;
    if (c->key || n > PROJECTION_ARITY || !n || atom_structural_has_rational(save->capture) ||
        !bindings_logically_empty(&p->run.scan->search.bindings.current))
        return false;
    for (unsigned i = 0; i < n; ++i) {
        if (args[i]->kind != ATOM_VAR)
            return false;
        for (unsigned j = 0; j < i; ++j)
            if (var_id_eq(args[i]->var_id, args[j]->var_id))
                return false;
    }
    if (!clause->syntax) {
        ArenaMark scratch = arena_mark(&p->scratch);
        if (!pl_clause_head(p, clause, &p->scratch))
            pl_exhausted();
        arena_reset(&p->scratch, scratch);
        if (!clause->syntax)
            return false;
    }
    c->row = clause->syntax;
    c->inputs = args;
    c->retry = more ? g : NULL;
    return true;
}
typedef struct {
    Collector *collector;
    CettaVarMap variables;
} AnswerCopy;
static Atom *fresh_answer(Arena *pool, Atom *var, uint32_t ordinal, void *ctx) {
    (void)ordinal;
    Collector *c = ctx;
    if (cetta_frame_identity_is_none(c->identity) && !cetta_frame_identity_acquire(&c->identity))
        return NULL;
    uint32_t slot;
    if (!cetta_frame_identity_new_slot(c->identity, 0, &slot))
        return NULL;
    return atom_var_like(pool, var, var_epoch_id(var_id_from_base(slot), c->identity));
}
static Atom *project_leaf(Arena *pool, Atom *a, void *ctx) {
    AnswerCopy *copy = ctx;
    Collector *c = copy->collector;
    if (a->kind != ATOM_VAR)
        return atom_deep_copy(pool, a);
    if (c->row)
        for (unsigned i = 1; i < c->row->expr.len; ++i)
            if (var_id_eq(a->var_id, c->inputs[i - 1]->var_id))
                return atom_deep_copy(pool, c->row->expr.elems[i]);
    return cetta_var_map_get_or_add(&copy->variables, pool, a, fresh_answer, c);
}

/* A single layer has no internal graph to memoize. A repeated slot
 * still names the same answer variable, even across argument positions. */
static Atom *flat_record(Collector *c, Atom *pattern) {
    Arena *pool = &c->answers->arena;
    Atom **v = pattern->expr.elems;
    Atom *args[PROJECTION_ARITY + 1];
    unsigned n = pattern->expr.len;
    for (unsigned i = 1; i < n; i++)
        if (v[i]->kind != ATOM_VAR)
            return NULL;
    args[0] = atom_symbol_canonical(atom_symbol_current_id(v[0]));
    if (!args[0])
        pl_exhausted();
    for (unsigned i = 1; i < n; i++) {
        unsigned j = 1;
        while (j < i && !var_id_eq(v[i]->var_id, v[j]->var_id))
            j++;
        if (j < i) {
            args[i] = args[j];
            continue;
        }
        for (j = 1; j < c->row->expr.len; j++)
            if (var_id_eq(v[i]->var_id, c->inputs[j - 1]->var_id))
                break;
        args[i] = j < c->row->expr.len ? atom_deep_copy(pool, c->row->expr.elems[j])
                                       : fresh_answer(pool, v[i], 0, c);
        if (!args[i])
            pl_exhausted();
    }
    Atom *out = atom_expr(pool, args, n);
    if (!out)
        pl_exhausted();
    return out;
}

/* Corresponding free variables of variant keys get one representative.
 * The remainder of each solution is fresh. Both parts are copied with
 * the same map, so a key can share an unbound variable with the answer. */
static Atom *copy_record(Pl *p, Collector *c, Atom *pattern) {
    Arena *pool = &c->answers->arena;
    if (c->row && pattern->kind == ATOM_EXPR && pattern->expr.len <= PROJECTION_ARITY + 1) {
        Atom *flat = flat_record(c, pattern);
        if (flat)
            return flat;
    }
    PlFrame *keys = NULL, *values = NULL;
    if (c->key) {
        Scan *s = p->run.scan;
        pattern = term_graph_open_compound(&s->terms, pattern, s->constructors);
        if (!pattern || pattern->kind != ATOM_EXPR || pattern->expr.len != 3)
            pl_exhausted();
        if (atom_has_vars(pattern)) {
            keys = pl_variable_frame(s, pattern->expr.elems[1]);
            values = pl_variable_frame(s, pattern->expr.elems[2]);
            while (c->representatives.len < keys->count) {
                Atom *v = fresh_answer(pool, keys->slots[c->representatives.len], 0, c);
                if (!v)
                    pl_exhausted();
                append_image(c, &c->representatives, v);
            }
        }
    }
    AnswerCopy copy = {.collector = c};
    bool ok = true;
    if (!c->key && c->set && atom_structural_has_rational(pattern) && atom_has_vars(pattern))
        values = pl_variable_frame(p->run.scan, pattern);
    if (values) {
        Atom **reps = c->representatives.items;
        for (uint32_t i = 0; keys && i < keys->count && ok; ++i)
            ok = cetta_var_map_add(&copy.variables, keys->slots[i]->var_id, reps[i]);
        /* The physical order of a graph's parameters can differ from
         * that of the variables in the term. */
        for (uint32_t i = 0; i < values->count && ok; ++i)
            ok = project_leaf(pool, values->slots[i], &copy) != NULL;
    }
    Atom *result = NULL;
    if (ok)
        result = pattern->kind == ATOM_EXPR
                     ? atom_deep_copy_mapped(pool, pattern, project_leaf, &copy)
                     : project_leaf(pool, pattern, &copy);
    cetta_var_map_free(&copy.variables);
    return result;
}
static void capture(Pl *p, Goal *g, Collector *c) {
    cetta_answer_storage_prepare(c->answers);
    Atom *value;
    if (c->row) {
        value = copy_record(p, c, g->capture);
        c->row = NULL;
    } else if (g->term && c->findall) {
        value = pl_capture_term(p, g->term, &c->answers->arena);
    } else {
        Arena *terms = &p->run.scan->terms;
        ArenaMark mark = arena_mark(terms);
        Atom *pattern =
            g->term ? pl_capture_term(p, g->term, terms) : pl_ordered_image(p, g->capture);
        if (!pattern)
            pl_exhausted();
        value = copy_record(p, c, pattern);
        arena_reset(terms, mark);
    }
    if (!value)
        pl_exhausted();
    append_image(c, &c->records, value);
}
static void record_variables(Scan *s, Atom *value) {
    if (atom_has_vars(value)) {
        PlFrame *vars = pl_variable_frame(s, value);
        vars->parent = s->frames;
        s->frames = vars;
    }
}

static bool emit_images(Pl *p, Goal *g, Collector *c, size_t first) {
    Scan *s = p->run.scan;
    Arena *pool = &s->terms;
    Atom **a = c->records.items;
    size_t n = c->records.len;
    if (!c->findall && !n)
        return false;
    size_t end = n;
    Atom *key = NULL;
    if (c->key) {
        if (g->op == FINISH_BAG)
            order(p, a, n, sizeof(*a), compare_records, true, false, false);
        key = a[first]->expr.elems[1];
        end = first + 1;
        while (end < n && !pl_compare_images(p, key, a[end]->expr.elems[1]))
            ++end;
        if (end < n) {
            Goal *more =
                g->op == TRY_BAG ? g : pl_goal(p, TRY_BAG, NULL, g->next, g->handler, g->cut);
            more->retry.data = c;
            more->retry.pos = end;
            pl_choice(p, more);
        }
    }
    /* Every packet owns its freshly renamed variables. Only the current
     * group escapes to the continuation. A retry drops that ownership
     * before it acquires a different group's values. */
    if (n) {
        size_t bytes = arena_accounted_live_bytes(&c->answers->arena);
        if (bytes > SIZE_MAX - s->retained || !cetta_answer_storage_retain_into(c->answers, pool))
            pl_exhausted();
        s->retained += bytes;
    }
    if (key) {
        record_variables(s, key);
        for (size_t i = first; i < end; i++)
            a[i] = a[i]->expr.elems[2];
    }
    if (c->set)
        end = first + order(p, a + first, end - first, sizeof(*a), compare_records, false, true, false);
    for (size_t i = first; i < end; i++)
        record_variables(s, a[i]);
    Atom *list = cetta_term_nil(pool, s->constructors);
    Atom *dot = atom_symbol_id(pool, s->constructors.cell);
    if (!list || !dot)
        pl_exhausted();
    while (end > first)
        if (!(list = atom_expr3(pool, dot, a[--end], list)))
            pl_exhausted();
    return (!key || meet(s, c->key, key, CETTA_CYCLE_CLOSE)) &&
           meet(s, c->destination, list, CETTA_CYCLE_CLOSE);
}

static bool start(Pl *p, Goal *g) {
    PL_OBSERVE(p, PL_SEEN_CELL_COLLECT);
    Term *call = deref(g->term), *templ = arg(call, 0), *generator = arg(call, 1);
    bool findall = has(call, "findall", 3);
    Term *key = NULL;
    if (!findall) {
        Term *hidden = templ, *slow = generator;
        size_t depth = 0;
        while (has(generator, "^", 2)) {
            hidden = cons(p, arg(generator, 0), hidden);
            generator = arg(generator, 1);
            if (++depth % 2 == 0)
                slow = arg(slow, 1);
            if (generator == slow)
                return pl_error(p, "representation_error", "cyclic_term", NULL);
        }
        size_t count;
        Term **keys = pl_vars(p, generator, hidden, &count);
        key = functor(p, "$key", count);
        if (count)
            pl_fill(key, 0, keys, count);
        pl_drop(keys);
    }
    if (!pl_callable(generator))
        return pl_type(p, "callable", generator);
    generator = pl_goal_term(p, generator);
    Term *output = arg(call, 2);
    if (!generator || !pl_items(p, output, true, NULL, NULL))
        return false;
    Collector *c = open_collection(p);
    c->findall = findall;
    c->set = has(call, "setof", 3);
    c->output = output;
    c->packet = findall ? templ : binary(p, "-", key, templ);
    Goal *save = save_point(p, g, c);
    p->run.todo = pl_goal(p, pl_opcode(p, generator), generator, save, g->handler, p->run.depth);
    return true;
}
/* Keep small collections in the reusable scratch arena. Beyond one
 * block, give each fresh solution its own graph in a common answer
 * store. Ground answers can move into the result as a single owner.
 * Open answers must be freshened at publication in proof order. */
static Term *save_packet(Pl *p, Collector *c) {
    if (!c->findall || c->open_records || c->saved.live_bytes < ARENA_BLOCK_SIZE)
        return pl_copy(p, &c->saved, c->packet, false);
    if (!c->answers) {
        CettaAnswerStorageAccount *account = NULL;
        c->answers = cetta_answer_storage_new(&account);
        cetta_answer_storage_account_release(account);
        if (!c->answers)
            pl_exhausted();
        arena_set_block_growth(&c->answers->arena, ARENA_BLOCK_SIZE);
        c->owned_begin = c->records.len;
    }
    uint64_t before = p->serial;
    Term *packet = pl_copy_answer(p, &c->answers->arena, c->packet,
                                  &p->run.choices[c->depth - 1].mark);
    c->open_records = before != p->serial;
    return packet;
}

static bool emit(Pl *p, Goal *g, Collector *c, size_t first) {
    Term **a = c->records.items;
    size_t n = c->records.len;
    if (c->findall) {
        size_t copy = n;
        if (c->answers && !c->open_records) {
            size_t bytes = arena_accounted_live_bytes(&c->answers->arena);
            if (!arena_retain_owner_sized(p->heap, c->answers, cetta_answer_storage_retain,
                                          cetta_answer_storage_release, bytes))
                pl_exhausted();
            copy = c->owned_begin;
        }
        Term *list, **tail = &list;
        for (size_t i = 0; i < n; i++) {
            *tail = cons(p, i < copy ? pl_copy(p, p->heap, a[i], false) : a[i], NULL);
            tail = pl_arg_slot(*tail, 1);
        }
        *tail = nil(p);
        return unify(p, c->output, list);
    }
    if (!n)
        return false;
    size_t end = first + 1;
    while (end < n && (!compare(p, a[first], a[end], true)))
        end++;
    if (end < n) {
        Goal *more = pl_alternative(p, g, TRY_BAG, g->cut);
        more->retry.data = c;
        more->retry.pos = end;
    }
    Term **items = pl_raw(p->heap, (end - first) * sizeof(Term *));
    for (size_t i = first; i < end; i++)
        items[i - first] = arg(a[i], 1);
    size_t len = end - first;
    if (c->set)
        len = pl_sort(p, items, len, false, true);
    Term *packet = binary(p, "-", arg(a[first], 0), pl_list(p, items, len));
    Term *result = pl_copy(p, p->heap, packet, false);
    return unify(p, arg(c->packet, 0), arg(result, 0)) && unify(p, c->output, arg(result, 1));
}
bool pl_collection(Pl *p, Goal *g) {
    if (g->op == COLLECT)
        return start(p, g);
    Collector *c = g->op == TRY_BAG ? g->retry.data : g->collector;
    if (g->op == SAVE_SOLUTION) {
        if (c->destination) {
            capture(p, g, c);
            p->run.todo = c->retry;
            c->retry = NULL;
            return p->run.todo != NULL;
        }
        Term *packet = save_packet(p, c);
        if (!c->findall) {
            size_t count;
            Term **vars = pl_vars(p, arg(packet, 0), NULL, &count);
            for (size_t i = 0; i < count; i++) {
                if (i == c->representatives.len)
                    append(c, &c->representatives, vars[i]);
                else
                    pl_alias_fresh(vars[i], ((Term **)c->representatives.items)[i]);
            }
            pl_drop(vars);
        }
        append(c, &c->records, packet);
        return false;
    }
    if (!c->destination && g->op == FINISH_BAG && !c->findall)
        pl_sort(p, c->records.items, c->records.len, true, false);
    size_t first = g->op == TRY_BAG ? g->retry.pos : 0;
    size_t before = p->heap->live_bytes;
    bool success = c->destination ? emit_images(p, g, c, first) : emit(p, g, c, first);
    if (success && !c->destination && !p->run.answers_end &&
        p->heap->live_bytes > before && p->heap->live_bytes - before >= (1u << 20))
        p->run.answers_end = p->heap->live_bytes;
    if (p->run.depth < c->depth)
        pl_prune(p, p->run.depth);
    return success;
}
