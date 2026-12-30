#include "activation.h"
#include "gc_budget.h"
#include "term_blocks.h"
#include "term_canon.h"

/* An outer findall can save a solution while an inner bagof still
 * has more groups. The two sets of answers have independent lifetimes.
 * Keep one reusable arena per simultaneously open collection. */
typedef struct {
    void *items;
    size_t len, cap;
} Vector;
typedef struct {
    Atom *record, *goals;
} PlWaiting;
/* Bound the pairwise distinctness and repeated-variable checks. */
enum { PROJECTION_ARITY = 8 };
/* What the answers come to: how many they are, a sum, the greatest or least value, or
 * that with a witness. */
typedef enum {
    NO_FOLD, COUNT, SUM, GREATEST, LEAST, GREATEST_OF, LEAST_OF
} Fold;
static const char *const folds[] = {[COUNT] = "count",       [SUM] = "sum",
                                    [GREATEST] = "max",      [LEAST] = "min",
                                    [GREATEST_OF] = "max_of", [LEAST_OF] = "min_of"};
struct PlCollector {
    Collector *parent, *next;
    Arena saved;
    size_t depth, charged;
    CettaAnswerStorage *answers;
    union {
        /* The result, for findall/4 what follows the answers in it, and
         * what bagof/3 and setof/3 group them by. */
        struct {
            Atom *destination, *key, *rest;
        };
        Atom *roots[3];
    };
    CettaFrameIdentity identity;
    Goal *retry;
    Atom *fact;
    Atom *const *inputs;
    /* A closed prefix in arrival order. The first non-scalar starts
     * the ordinary records, including any associated delayed goals. */
    CettaMamBlockBuilder prefix;
    /* A possible count of a private bag. Keep the actual closed
     * answers until the continuation has been checked at delivery. */
    CettaMamPlace packed;
    size_t images;
    bool count_candidate;
    Vector records, representatives;
    /* What waits for the variables of some records, as a PlWaiting. In the
     * end each record's list, in the order of the records. */
    Vector waiting;
    Atom **lists;
    bool findall, set;
    /* A fold has only the value so far: WHOLE if that is a machine integer, and else
     * TOTAL, in SAVED. SOME: there is one. */
    Fold fold;
    bool some, whole;
    int64_t number;
    Atom *total;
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
    c->destination = c->rest = NULL;
    c->key = NULL;
    c->retry = NULL;
    c->fact = NULL;
    c->depth = p->run.depth + 1;
    c->charged = 0;
    c->prefix = (CettaMamBlockBuilder){0};
    c->packed = (CettaMamPlace){0};
    c->images = 0;
    c->count_candidate = false;
    c->records = c->representatives = c->waiting = (Vector){0};
    c->lists = NULL;
    c->fold = NO_FOLD;
    c->total = NULL;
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
    /* A cancellation can cross a suspended depth observation without
     * running either its success continuation or its last alternative. */
    while (p->run.nesting.observer > depth)
        pl_leave_observer(p, p->run.nesting.observer);
    if (p->run.work)
        pl_work_prune(p, depth);
    if (p->run.producer)
        pl_tables_prune(p, depth);
    while (p->run.collecting && p->run.collecting->depth > depth) {
        Collector *c = p->run.collecting;
        p->run.captured -= c->charged;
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
    for (const Collector *c = active; c; c = c->parent)
        bytes += arena_accounted_live_bytes(&c->saved);
    return bytes;
}
Atom **pl_collected_roots(Collector *c) {
    return c->roots;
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
static void append(Collector *c, Vector *v, void *x) {
    void **images = reserve_record(c, v, sizeof(*images));
    images[v->len++] = x;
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
    if (v->ground.gkind == GV_RATIONAL)
        return 4;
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
    const Collector *answers; /* that the terms are records of */
    bool active, ranked;
    bool demanded; /* the program asks for this order, so there must be one */
    Atom *earlier, *later;
} TermOrder;
/* The answers of a collection come into being from the last to the first. So
 * a later record has the older variables. Those that the keys of a group have
 * in common are older than all others. */
static bool of_key(const Collector *c, uint64_t slot) {
    Atom **known = c->representatives.items;
    size_t low = 0, high = c->representatives.len;
    while (low < high) {
        size_t mid = low + (high - low) / 2;
        if (known[mid]->var_id.base < slot)
            low = mid + 1;
        else
            high = mid;
    }
    return low < c->representatives.len && known[low]->var_id.base == slot;
}
static int compare_answer_variables(const Collector *c, VarId x, VarId y) {
    bool in_key = of_key(c, x.base), other = of_key(c, y.base);
    if (in_key != other)
        return in_key ? -1 : 1;
    return in_key ? var_id_cmp(x, y) : var_id_cmp(y, x);
}
static const Atom *order_input(void *ctx, const Atom *x) {
    return pl_read_variable(((TermOrder *)ctx)->p, x);
}
static int compare_labels(CettaTermLabel a, CettaTermLabel b, void *ctx) {
    TermOrder *order = ctx;
    Pl *p = order->p;
    int rank = label_rank(a, p), other = label_rank(b, p);
    Atom *x = a.leaf, *y = b.leaf;
    if (pl_swi(p) && 1 <= rank && rank <= 4 && 1 <= other && other <= 4)
        return pl_number_image_order(p, x, y);
    if (rank != other)
        return rank - other;
    switch (rank) {
    case 0: {
        if ((order->active || order->ranked) && !var_id_eq(x->var_id, y->var_id)) {
            /* The first unequal leaves decide. Observe their ages
             * after returning the graph traversal's scratch storage. */
            order->earlier = x;
            order->later = y;
            return 1;
        }
        if (order->answers)
            return compare_answer_variables(order->answers, x->var_id, y->var_id);
        return var_id_cmp(x->var_id, y->var_id);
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
/* With the flag incomparable at error, two cyclic terms must have an order. */
static void demand_order(const TermOrder *order, Atom *a, Atom *b) {
    Pl *p = order->p;
    TermOrder labels = *order;
    Atom *cycle[2];
    CettaTermOrder r = term_graph_order_under(a, b, p->lists, compare_labels,
                                              order->active ? order_input : NULL, &labels,
                                              &p->run.scan->terms, cycle);
    if (r == CETTA_TERM_ORDER_NO_MEMORY)
        pl_exhausted();
    if (r == CETTA_TERM_ORDER_INCOMPARABLE)
        pl_fault(p, unary(p, "representation_error",
                          binary(p, "standard_order", pl_fault_culprit(p, cycle[0]),
                                 pl_fault_culprit(p, cycle[1]))));
}
static int compare_structure(TermOrder *order, Atom *a, Atom *b) {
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
    if (r && order->demanded && order->p->needs_order && !order->p->error)
        demand_order(order, a, b);
    return r;
}
static int compare_images(TermOrder *order, Atom *a, Atom *b) {
    int result = compare_structure(order, a, b);
    if (!order->earlier)
        return result;
    VarId x = order->earlier->var_id, y = order->later->var_id;
    order->earlier = order->later = NULL;
    return pl_compare_variables(order->p, &order->ages, x, y);
}
int pl_compare_images(Pl *p, Atom *a, Atom *b) {
    return compare_images(&(TermOrder){.p = p}, a, b);
}
int pl_compare_active(Pl *p, Atom *a, Atom *b) {
    a = pl_scan_resolve(p, a);
    b = pl_scan_resolve(p, b);
    bool open = a != b && (atom_has_vars(a) || atom_has_vars(b));
    return compare_images(&(TermOrder){.p = p, .active = open, .demanded = true}, a, b);
}
static int compare_cells(TermOrder *ctx, const void *left, const void *right, bool key) {
    Term *a = *(Term *const *)left, *b = *(Term *const *)right;
    return key ? pl_compare(ctx->p, arg(a, 0), arg(b, 0)) : pl_compare(ctx->p, a, b);
}
static int compare_records(TermOrder *ctx, const void *left, const void *right, bool key) {
    Atom *a = *(Atom *const *)left, *b = *(Atom *const *)right;
    return key ? compare_images(ctx, a->expr.elems[1], b->expr.elems[1]) : compare_images(ctx, a, b);
}
typedef int (*Compare)(TermOrder *, const void *, const void *, bool);

/* One stable merge for term vectors and answer vectors. A key sort
 * preserves proof order within each group. */
static inline size_t order(TermOrder *ctx, void *items, size_t n, size_t size, Compare cmp,
                           bool key, bool unique) {
    if (n < 2)
        return n;
    unsigned char *a = items;
    unsigned char *work = pl_raw(ctx->p->heap, n * size);
    for (size_t width = 1; width < n; width *= 2) {
        for (size_t l = 0; l < n; l += 2 * width) {
            size_t mid = l + width < n ? l + width : n, end = l + 2 * width < n ? l + 2 * width : n;
            size_t i = l, j = mid;
            for (size_t k = l; k < end; k++) {
                size_t at = j == end || (i < mid && cmp(ctx, a + i * size, a + j * size, key) <= 0)
                                ? i++
                                : j++;
                memcpy(work + k * size, a + at * size, size);
            }
        }
        memcpy(a, work, n * size);
    }
    size_t used = unique ? 1 : n;
    for (size_t i = used; i < n; i++)
        if (cmp(ctx, a + (used - 1) * size, a + i * size, false)) {
            if (used != i)
                memcpy(a + used * size, a + i * size, size);
            ++used;
        }
    return used;
}
size_t pl_sort(Pl *p, Term **a, size_t n, bool key, bool unique) {
    return order(&(TermOrder){.p = p}, a, n, sizeof(*a), compare_cells, key, unique);
}
/* Records of WIDTH bytes that begin with the term that decides. */
size_t pl_sort_active(Pl *p, Atom **a, size_t n, size_t width, bool key, bool unique) {
    /* A sort compares images of one substitution. Share the age index
     * across the merge if any comparison asks for an earlier name. */
    TermOrder ctx = {.p = p, .ranked = true, .demanded = true};
    return order(&ctx, a, n, width, compare_records, key, unique);
}

/* The finishing alternative precedes every choice of the generator.
 * A cut inside the generator keeps that alternative, and returning
 * through it undoes all generator bindings before exposing the list. */
static Goal *save_point(Pl *p, Goal *g, Collector *c) {
    Goal *done = pl_goal(p, FINISH_BAG, g->next, g->handler, g->cut);
    done->collector = c;
    pl_choice(p, done);
    Goal *save = pl_goal(p, SAVE_SOLUTION, NULL, g->handler, p->run.depth);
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

static bool capture(Pl *p, Collector *c, Atom *pattern);
static bool fold(Pl *p, Collector *c, Atom *x);
/* What the collector's FACT gives for X, which is a variable of the call or closed. */
static Atom *in_fact(const Collector *c, Atom *x) {
    for (CettaExprIndex i = 1; c->fact && x->kind == ATOM_VAR && i < c->fact->expr.len; ++i)
        if (var_id_eq(x->var_id, c->inputs[i - 1]->var_id))
            return c->fact->expr.elems[i];
    return x;
}
/* If GOAL calls a predicate that has only facts, all of them closed, and each argument is
 * closed or a variable of its own, its answers are the facts that the index leaves for it
 * and that have the closed arguments. They need no search. False if the goal is another
 * one; what was collected then is dropped. */
static bool each_fact(Pl *p, Collector *c, Atom *goal, Atom *pattern) {
    PlQualified q = pl_qualified(goal);
    Name module = NULL;
    for (Atom *m; (m = pl_next_module(p, &q));) {
        if (m->kind != ATOM_SYMBOL)
            return false;
        module = pl_module_name(p, m);
    }
    goal = pl_value(p, q.value);
    if (goal->kind != ATOM_EXPR || goal->expr.elems[0]->kind != ATOM_SYMBOL ||
        goal->expr.len < 2 || goal->expr.len > PROJECTION_ARITY + 1 ||
        atom_is_rational_value(goal) || pl_waits(p) || p->run.counted || p->budget >= 0)
        return false;
    unsigned n = goal->expr.len - 1;
    Name name = pl_symbol_spelling(p, atom_symbol_register_id(goal->expr.elems[0]));
    Pred *pred = pl_lookup_procedure(p, module, name, n);
    if (!pred || !pred->defined || pred->rules || pred->matches || pred->enclosed || pred->tabled ||
        pred->wrapping || pred->meta_arguments)
        return false;
    Atom **args = pl_raw(&p->scratch, n * sizeof(*args));
    uint32_t closed = 0;
    for (unsigned i = 0; i < n; ++i) {
        Atom *a = args[i] = pl_value(p, goal->expr.elems[i + 1]);
        if (a->kind != ATOM_VAR) {
            if (atom_has_vars(a) || atom_structural_has_rational(a))
                return false;
            closed |= pl_column(i);
        } else if (pl_is_awaited(p, a))
            return false;
        for (unsigned j = 0; a->kind == ATOM_VAR && j < i; ++j)
            if (args[j]->kind == ATOM_VAR && var_id_eq(a->var_id, args[j]->var_id))
                return false;
    }
    if (c->fold >= GREATEST_OF)
        return false;
    pattern = c->fold ? pl_value(p, pattern) : pl_ordered_image(p, pattern);
    if (c->fold > COUNT ? pattern->kind != ATOM_VAR && !pl_is_int64(pattern)
                        : atom_structural_has_rational(pattern))
        return false;
    c->inputs = args;
    Cursor facts;
    pl_atom_inputs(p, pred, args, &facts);
    uint64_t seen = 0;
    for (Clause *k; (k = pl_take(p, &facts));) {
        ArenaMark before = arena_mark(&p->scratch);
        Atom *fact = k->slots ? NULL : pl_kept_atom(k->head);
        if (!fact && !k->slots) {
            pl_clause_head(p, k, &p->scratch);
            fact = pl_kept_atom(k->head);
            arena_reset(&p->scratch, before);
        }
        bool fits = fact != NULL;
        for (unsigned i = 0; fits && i < n; ++i) {
            fits = !(closed & pl_column(i)) || pl_identical(p, args[i], fact->expr.elems[i + 1]);
            if (!fits)
                pl_refuted_column(pred, &facts, i);
        }
        if (!fact || (!(++seen & 1023) && pl_waiting_event(p))) {
            c->prefix = (CettaMamBlockBuilder){0};
            c->records.len = 0;
            c->some = c->whole = c->fold == COUNT || c->fold == SUM;
            c->number = 0;
            return false;
        }
        if (!fits)
            continue;
        c->fact = fact;
        if (!c->fold) {
            if (!capture(p, c, pattern))
                break;
        } else {
            Atom *x = in_fact(c, pattern);
            c->fact = NULL;
            if (!fold(p, c, x))
                break;
        }
    }
    p->run.steps += seen;
    return true;
}
static bool over_facts(Pl *p, Collector *c, Atom *goal, Atom *pattern) {
    ArenaMark before = arena_mark(&p->scratch);
    bool all = each_fact(p, c, goal, pattern);
    c->inputs = NULL;
    arena_reset(&p->scratch, before);
    return all;
}

/* In findall(N, (findall(X,G,L), length(L,N)), Ns) the outer
 * collector observes only N. Retry restores the bindings before
 * anyone else can see L. Inspect the live slots on each side of G:
 * an intervening collection can have changed their identities, and
 * user code can have changed the meaning of the call. */
static Atom *private_length(Pl *p, Collector *c, Goal *use) {
    Collector *outer = c->parent;
    if (!outer || !outer->findall || outer->fold || !pl_swi(p) || p->debug ||
        p->run.counted || p->budget >= 0 || p->run.producer || p->run.undos ||
        !use || use->op != ENTER_ATOMS || use->compiled.code || use->returns_context ||
        !use->next || use->next->op != SAVE_SOLUTION || use->next->collector != outer ||
        pl_waits(p) || ppn_auto_mode() == PPN_AUTO_OFF)
        return NULL;
    Atom *goal = pl_scan_resolve(p, use->compiled.syntax);
    if (!pl_has(goal, "length", 2))
        return NULL;
    Name name = pl_symbol_spelling(p, atom_symbol_current_id(goal->expr.elems[0]));
    const Pred *actual = pl_lookup_procedure(p, NULL, name, 2);
    if (!pl_protected(p, name, 2) ||
        (actual && (pl_settles(actual) || actual->enclosed || actual->local_name)))
        return NULL;
    Atom *list = pl_scan_resolve(p, c->destination);
    Atom *input = pl_scan_resolve(p, goal->expr.elems[1]);
    Atom *n = pl_scan_resolve(p, goal->expr.elems[2]);
    Atom *saved = pl_scan_resolve(p, use->next->capture);
    return list->kind == ATOM_VAR && input->kind == ATOM_VAR && n->kind == ATOM_VAR &&
           saved->kind == ATOM_VAR && var_id_eq(list->var_id, input->var_id) &&
           var_id_eq(n->var_id, saved->var_id) && !var_id_eq(n->var_id, list->var_id) ? n : NULL;
}

Goal *pl_collect_shared(Pl *p, Goal *g, Name name, unsigned arity, Atom *const *args,
                        Atom *generator, Atom *hidden) {
    Atom *pattern = args[0], *output = args[2];
    Fold fold = NO_FOLD;
    if (*name == '$')
        for (fold = COUNT; !atom_is_symbol(pl_value(p, args[3]), folds[fold]);)
            ++fold;
    else if (!pl_list_output(p, output))
        return pl_goal(p, FAIL, NULL, g->handler, g->cut);
    Atom *key = hidden ? free_key(p, generator, hidden) : NULL;
    if (hidden && !key)
        return NULL;
    Collector *c = open_collection(p);
    c->answers = cetta_answer_storage_new(&p->run.scan->answers);
    if (!c->answers)
        pl_exhausted();
    c->destination = output;
    c->rest = arity == 4 && !fold ? args[3] : NULL;
    c->fold = fold;
    c->some = c->whole = fold == COUNT || fold == SUM;
    c->number = 0;
    c->findall = !hidden;
    c->set = !strcmp(name, "setof");
    c->count_candidate = c->findall && arity == 3 && !fold && private_length(p, c, g->next);
    /* With no free variables there is at most one group. There is
     * no key to copy or sort. Empty bagof and setof still fail. */
    if (key && key->kind == ATOM_EXPR) {
        Scan *s = p->run.scan;
        c->key = key;
        Atom *dot = pl_require_atom(atom_symbol_canonical(s->constructors.cell));
        if (!(pattern = atom_expr3(&s->terms, dot, c->key, pattern)))
            pl_exhausted();
    }
    if (!p->debug && !c->key && over_facts(p, c, generator, pattern)) {
        if (p->error)
            return pl_goal(p, FAIL, NULL, g->handler, g->cut);
        Goal *done = pl_goal(p, FINISH_BAG, g->next, g->handler, g->cut);
        done->collector = c;
        return done;
    }
    uint64_t entered = p->choices_made;
    Goal *save = save_point(p, g, c);
    save->capture = pattern;
    Goal *next = pl_syntax_goal(p, generator, save, p->run.depth);
    /* A direct generator call runs inside the collecting clause.
     * A compound goal has its own entry after the finishing alternative. */
    if (next->op == ENTER_ATOMS)
        next->compiled.entered = entered;
    next->fixed = pl_swi(p);
    return pl_goal(p, SUCCEED, next, g->handler, g->cut);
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
    if (c->fold > COUNT && (c->fold >= GREATEST_OF || save->capture->kind != ATOM_VAR))
        return false;
    if (c->key || p->run.delays.service || n > PROJECTION_ARITY || !n ||
        atom_structural_has_rational(save->capture) ||
        !bindings_logically_empty(&p->run.scan->search.bindings.current))
        return false;
    for (unsigned i = 0; i < n; ++i) {
        if (args[i]->kind != ATOM_VAR)
            return false;
        for (unsigned j = 0; j < i; ++j)
            if (var_id_eq(args[i]->var_id, args[j]->var_id))
                return false;
    }
    if (!pl_kept_atom(clause->head)) {
        ArenaMark scratch = arena_mark(&p->scratch);
        pl_clause_head(p, clause, &p->scratch);
        arena_reset(&p->scratch, scratch);
        if (!pl_kept_atom(clause->head))
            return false;
    }
    c->fact = pl_kept_atom(clause->head);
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
    if (c->fact)
        for (unsigned i = 1; i < c->fact->expr.len; ++i)
            if (var_id_eq(a->var_id, c->inputs[i - 1]->var_id))
                return atom_deep_copy(pool, c->fact->expr.elems[i]);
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
        for (j = 1; j < c->fact->expr.len; j++)
            if (var_id_eq(v[i]->var_id, c->inputs[j - 1]->var_id))
                break;
        args[i] = j < c->fact->expr.len ? atom_deep_copy(pool, c->fact->expr.elems[j])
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
    if (c->fact && pattern->kind == ATOM_EXPR && pattern->expr.len <= PROJECTION_ARITY + 1) {
        Atom *flat = flat_record(c, pattern);
        if (flat)
            return flat;
    }
    const Atom *supplied = in_fact(c, pattern);
    if (supplied != pattern)
        return atom_deep_copy(pool, (Atom *)supplied);
    if (!c->key && !atom_has_vars(pattern))
        return atom_deep_copy(pool, pattern);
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
                append(c, &c->representatives, v);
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
/* A record takes along what waits for its variables. Both are copied as one
 * term and then kept apart, so that the order of records does not see it. */
static Atom *with_goals(Pl *p, Collector *c, Atom *pattern, Atom *goals) {
    Scan *s = p->run.scan;
    Atom *dot = pl_require_atom(atom_symbol_canonical(s->constructors.cell));
    Atom *both = atom_expr3(&s->terms, dot, c->key ? pattern->expr.elems[2] : pattern, goals);
    if (both && c->key)
        both = atom_expr3(&s->terms, dot, pattern->expr.elems[1], both);
    if (!both)
        pl_exhausted();
    return pl_ordered_image(p, both);
}
static Atom *without_goals(Pl *p, Collector *c, Atom *value) {
    Arena *pool = &c->answers->arena;
    CettaTermConstructors names = p->run.scan->constructors;
    Atom *keyed = c->key ? term_graph_open_compound(pool, value, names) : NULL;
    Atom *both = !value       ? NULL
                 : !c->key    ? term_graph_open_compound(pool, value, names)
                 : keyed      ? term_graph_open_compound(pool, keyed->expr.elems[2], names)
                              : NULL;
    if (!both)
        pl_exhausted();
    PlWaiting *w = pl_raw(&c->saved, sizeof(*w));
    *w = (PlWaiting){both->expr.elems[1], both->expr.elems[2]};
    append(c, &c->waiting, w);
    return keyed ? atom_expr3(pool, keyed->expr.elems[0], keyed->expr.elems[1], w->record)
                 : w->record;
}
static bool charge_records(Pl *p, Collector *c) {
    /* A generator can keep answering without another call or GC safe
     * point. Every active record is live. Replace this collection's
     * charge even when a nested collection is waiting for its next group. */
    if (p->stack_limit != SIZE_MAX) {
        size_t used = cetta_gc_budget_add(c->saved.live_bytes, c->answers->arena.live_bytes);
        size_t others = p->run.captured - c->charged;
        if (used > p->stack_limit || others > p->stack_limit - used)
            return pl_stack_exhausted(p);
        p->run.captured = others + used;
        c->charged = used;
    }
    return true;
}

static bool capture(Pl *p, Collector *c, Atom *pattern) {
    if (!c->key && !c->set && !c->fold && !c->records.len && !c->images && !pl_waits(p)) {
        Atom *leaf = c->fact ? in_fact(c, pattern) : pl_scan_resolve(p, pattern);
        uint64_t word;
        if (cetta_term_block_word(leaf, &word)) {
            if (!cetta_mam_block_append(&c->prefix, cetta_term_block_alloc, &c->saved, word))
                pl_exhausted();
            c->fact = NULL;
            return charge_records(p, c);
        }
    }
    cetta_answer_storage_prepare(c->answers);
    Atom *value;
    if (c->fact) {
        value = copy_record(p, c, pattern);
        c->fact = NULL;
    } else {
        PlTemporary temporary = pl_temporary(p->run.scan);
        Atom *goals = pl_waiting_for(p, pattern);
        Atom *image = goals ? with_goals(p, c, pattern, goals) : pl_ordered_image(p, pattern);
        if (c->count_candidate && !c->records.len && !goals) {
            CettaBlockResult saved = cetta_term_block_save(&c->saved, image, &c->packed);
            if (saved == CETTA_BLOCK_REFUSED)
                pl_exhausted();
            if (saved == CETTA_BLOCK_SAVED) {
                ++c->images;
                pl_release_temporary(p->run.scan, temporary);
                return charge_records(p, c);
            }
        }
        value = copy_record(p, c, image);
        if (goals)
            value = without_goals(p, c, value);
        pl_release_temporary(p->run.scan, temporary);
    }
    if (!value)
        pl_exhausted();
    append(c, &c->records, value);
    return charge_records(p, c);
}
static Atom *total(Pl *p, const Collector *c) {
    return c->whole ? pl_integer_atom(p, c->number) : c->total;
}
static void keep_total(Collector *c, const Atom *x) {
    c->some = true;
    c->whole = pl_is_int64(x);
    if (c->whole)
        c->number = x->ground.ival;
    else {
        if (c->fold < GREATEST_OF)
            arena_reset(&c->saved, (ArenaMark){0});
        if (!(c->total = atom_deep_copy(&c->saved, (Atom *)x)))
            pl_exhausted();
    }
}
/* One answer more, whose value is X. Of several greatest or least ones the first is the
 * witness, and only that is copied. */
static bool fold(Pl *p, Collector *c, Atom *x) {
    if (c->fold == COUNT)
        return ++c->number;
    bool least = c->fold == LEAST || c->fold == LEAST_OF;
    p->context = "is";
    p->context_arity = 2;
    if (c->fold >= GREATEST_OF) {
        Atom *pair = pl_open_term(p->run.scan, pl_scan_resolve(p, x));
        Atom *value = pl_evaluated(p, pair->expr.elems[1]);
        if (!value)
            return false;
        Atom *both[] = {value, c->some ? total(p, c) : NULL};
        if (c->some && pl_atom_arithmetic(p, least ? ">=" : "=<", both))
            return true;
        if (p->error)
            return false;
        keep_total(c, value);
        cetta_answer_storage_release(c->answers);
        if (!(c->answers = cetta_answer_storage_new(&p->run.scan->answers)))
            pl_exhausted();
        c->records.len = c->waiting.len = 0;
        return capture(p, c, pl_term(p, "-", value, pair->expr.elems[2]));
    }
    x = pl_scan_resolve(p, x);
    int64_t sum;
    if (c->some && c->whole && pl_is_int64(x) &&
        !(c->fold == SUM && __builtin_add_overflow(c->number, x->ground.ival, &sum))) {
        if (c->fold == SUM)
            c->number = sum;
        else if (least ? x->ground.ival < c->number : x->ground.ival > c->number)
            c->number = x->ground.ival;
        return true;
    }
    const char *function = c->fold == SUM ? "+" : least ? "min" : "max";
    x = pl_evaluated(p, c->some ? pl_term(p, function, total(p, c), x) : x);
    if (x)
        keep_total(c, x);
    return x != NULL;
}
static bool folded(Pl *p, const Collector *c) {
    if (!c->some)
        return false;
    Atom *result = c->whole ? pl_integer_atom(p, c->number)
                            : atom_deep_copy(&p->run.scan->terms, c->total);
    if (!result)
        pl_exhausted();
    return meet(p, c->destination, result);
}
static void order_waiting(Pl *p, Collector *c) {
    ArenaMark before = arena_mark(&p->scratch);
    PlMap lists = {0};
    for (size_t i = 0; i < c->waiting.len; i++) {
        PlWaiting *w = ((PlWaiting **)c->waiting.items)[i];
        pl_remember(p, &lists, w->record, w->goals);
    }
    c->lists = pl_raw(&c->saved, c->records.len * sizeof(*c->lists));
    for (size_t i = 0; i < c->records.len; i++) {
        const Atom *a = ((Atom **)c->records.items)[i];
        c->lists[i] = pl_lookup(&lists, c->key ? a->expr.elems[2] : a);
    }
    arena_reset(&p->scratch, before);
}
static void record_variables(Scan *s, Atom *value) {
    if (atom_has_vars(value)) {
        PlFrame *vars = pl_variable_frame(s, value);
        vars->parent = s->frames;
        s->frames = vars;
    }
}

static void restore_record(Pl *p, Atom **record) {
    if (!pl_assigns(p))
        record_variables(p->run.scan, *record);
    else if (atom_has_vars(*record) || atom_structural_has_rational(*record) ||
             pl_has_places(p, *record))
        pl_build_images(p, record, 1, 0);
}

/* The caller takes an ordinary list with its original tail. Only the
 * block positions need reversing. A mixed suffix keeps all its variables. */
static Atom *prepend_assignable(void *context, CettaMamPlace at, Atom *list) {
    Pl *p = context;
    Atom *items[CETTA_MAM_BLOCK_WORDS];
    const uint64_t *words = cetta_mam_block_words(at);
    uint32_t count = cetta_mam_block_count(at);
    for (uint32_t i = 0; i < count; ++i)
        items[i] = pl_require_atom(cetta_term_block_atom(&p->run.scan->terms, words[i]));
    return pl_atom_list(p, items, count, list);
}

/* The returned spine and its answer storage have just become live. */
static Atom *result_list(Pl *p, Collector *c, Atom **items, size_t count, size_t bytes) {
    Scan *s = p->run.scan;
    size_t before = s->terms.live_bytes;
    Atom *list = pl_atom_list(p, items, count, c->rest);
    if (!list)
        pl_exhausted();
    if (c->prefix.length) {
        if (c->prefix.length > INT32_MAX / 2 - count)
            pl_exhausted();
        count += c->prefix.length;
        CettaMamPlace prefix = cetta_mam_block_finish(&c->prefix, (CettaMamPlace){0});
        list = pl_require_atom(pl_assigned(p, p->list_cons, 2)
            ? cetta_term_blocks_fold(&c->saved, prefix, list, prepend_assignable, p)
            : cetta_term_blocks_list(&s->terms, &c->saved, s->constructors, prefix, list));
    }
    if (count)
        pl_list_delivered(p, before, bytes);
    return list;
}

static bool emit(Pl *p, Goal *g, Collector *c, size_t first) {
    Scan *s = p->run.scan;
    Arena *pool = &s->terms;
    Atom **a = c->records.items;
    size_t n = c->records.len;
    if (!c->findall && !n && !c->prefix.length)
        return false;
    size_t end = n;
    Atom *key = NULL;
    TermOrder ctx = {.p = p, .answers = c, .demanded = true};
    if (c->key) {
        if (g->op == FINISH_BAG)
            order(&ctx, a, n, sizeof(*a), compare_records, true, false);
        if (p->error)
            return false;
        key = a[first]->expr.elems[1];
        end = first + 1;
        while (end < n && !pl_compare_images(p, key, a[end]->expr.elems[1]))
            ++end;
        if (end < n) {
            Goal *more =
                g->op == TRY_BAG ? g : pl_goal(p, TRY_BAG, g->next, g->handler, g->cut);
            more->retry.data = c;
            more->retry.pos = end;
            pl_choice(p, more);
        }
    }
    if (g->op == FINISH_BAG && c->waiting.len)
        order_waiting(p, c);
    /* Every packet owns its freshly renamed variables. Only the current
     * group escapes to the continuation. A retry drops that ownership
     * before it acquires a different group's values. */
    size_t bytes = 0;
    if (n) {
        bytes = arena_accounted_live_bytes(&c->answers->arena);
        if (bytes > SIZE_MAX - s->retained || !cetta_answer_storage_retain_into(c->answers, pool))
            pl_exhausted();
        s->retained += bytes;
    }
    /* A single unsorted group with no delayed goals already occupies
     * the result order. Restore variables from the last answer as usual.
     * The record vector belongs to this final delivery, with no retry. */
    if (!key && !c->set && !c->waiting.len) {
        assert(!first && end == n);
        for (size_t i = n; i; --i)
            restore_record(p, &a[i-1]);
        return meet(p, c->destination, result_list(p, c, a, n, bytes));
    }
    for (size_t i = first; key && i < end; i++)
        a[i] = a[i]->expr.elems[2];
    ArenaMark before = arena_mark(&p->scratch);
    size_t count = end - first, used = count;
    /* The key, the answers and what waits for each share their variables.
     * The last answer comes first. */
    Atom **group = pl_alloc(&p->scratch, (2 * count + 1) * sizeof(*group));
    Atom **answers = group + 1, **waiting = answers + count;
    group[0] = key;
    struct { Atom *record; size_t at; } *items = pl_raw(&p->scratch, count * sizeof(*items));
    for (size_t i = 0; i < count; i++) {
        items[i].at = count - 1 - i;
        answers[count - 1 - i] = items[i].record = a[first + i];
    }
    if (c->set)
        used = order(&ctx, items, count, sizeof(*items), compare_records, false, true);
    if (p->error)
        return false;
    for (size_t i = 0; c->lists && i < count; i++)
        waiting[count - 1 - i] = c->lists[first + i];
    if (!pl_assigns(p)) {
        for (size_t i = 0; i < 2 * count + 1; i++)
            if (group[i])
                record_variables(s, group[i]);
    } else if (key || c->waiting.len)
        pl_build_images(p, group, 2 * count + 1, count);
    else
        /* These answers have no part in common, and one without variables and
         * places is a term of the program already. */
        for (size_t i = 0; i < count; i++)
            restore_record(p, &answers[i]);
    Atom **listed = pl_raw(&p->scratch, used * sizeof(*listed));
    for (size_t i = 0; i < used; i++)
        listed[i] = answers[items[i].at];
    Atom *list = result_list(p, c, listed, used, bytes);
    bool ok = true;
    if (key && c->waiting.len) {
        Goal *found = pl_equation(p, c->destination, list, g->next);
        found = pl_equation(p, c->key, group[0], found);
        p->run.todo = pl_wait_in_group(p, group[0], waiting, count, found);
    } else {
        for (size_t i = 0; i < count; i++)
            if (waiting[i])
                pl_wait_again(p, waiting[i], false);
        ok = (!key || meet(p, c->key, group[0])) &&
             meet(p, c->destination, list);
    }
    arena_reset(&p->scratch, before);
    return ok;
}

/* A later non-compact answer or a changed continuation needs the
 * original list. Each block has its own local offsets. Restore the
 * shared subterms within it, keeping different occurrences distinct. */
static void restore_images(Collector *c) {
    size_t n = c->images + c->records.len;
    if (n < c->images || n > INT32_MAX / 2)
        pl_exhausted();
    Atom **all = pl_raw(&c->saved, n * sizeof(*all));
    if (c->records.len)
        memcpy(all + c->images, c->records.items, c->records.len * sizeof(*all));
    CettaMamPlace at = c->packed;
    for (size_t i = c->images; i; --i) {
        all[i - 1] = pl_require_atom(cetta_term_block_restore(&c->answers->arena, at));
        at = cetta_mam_block_tail(at);
    }
    c->records = (Vector){all, n, n};
    c->images = 0;
    c->packed = (CettaMamPlace){0};
}

bool pl_collection(Pl *p, Goal *g) {
    Collector *c = g->op == TRY_BAG ? g->retry.data : g->collector;
    if (g->op == SAVE_SOLUTION) {
        bool ok = true;
        if (c->fold) {
            Atom *x = in_fact(c, g->capture), *fact = c->fact;
            c->fact = NULL;
            ok = fold(p, c, x);
            if (!ok && p->run.interrupted) {
                p->run.interrupted = false;
                c->fact = fact;
                p->run.todo = g;
                return true;
            }
        } else
            ok = capture(p, c, g->capture);
        p->run.todo = c->retry;
        c->retry = NULL;
        return ok && p->run.todo != NULL;
    }
    Atom *length = c->count_candidate && !c->records.len ? private_length(p, c, g->next) : NULL;
    bool success;
    if (length) {
        if (c->images > INT32_MAX / 2 || c->prefix.length > INT32_MAX / 2 - c->images)
            pl_exhausted();
        if (ppn_debug_enabled())
            fprintf(stderr, "prolog: private length of %zu scalars and %zu expressions\n",
                    c->prefix.length, c->images);
        p->run.todo = g->next->next;
        ++p->run.steps;
        success = pl_gives_count(p, length, c->prefix.length + c->images);
    } else {
        if (c->images)
            restore_images(c);
        success = c->fold && c->fold < GREATEST_OF
                      ? folded(p, c)
                      : emit(p, g, c, g->op == TRY_BAG ? g->retry.pos : 0);
    }
    if (p->run.depth < c->depth)
        pl_prune(p, p->run.depth);
    return success;
}
