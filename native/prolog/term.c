#include "internal.h"
#include "delay_service.h"

/* A cursor can be entered from a source initializer. A guard owns only
 * transient C buffers acquired inside it. Session vectors (choices and
 * trail) remain usable for undo. Each thread has its own guard stack. */
typedef struct PlBuffer {
    struct PlBuffer **prev, *next;
} Buffer;
static _Thread_local PlGuard *active;
static _Thread_local Buffer *buffers;

/* An embedding engine owns its allocator and limit. Standalone
 * sessions select their own recoverable allocator at the outer boundary. */
bool pl_select_memory(Pl *p, CettaNativeMemoryScope *scope) {
    if (cetta_native_memory_current())
        return false;
    cetta_native_memory_clear_failure(p->recovery);
    cetta_native_memory_enter(scope, p->recovery);
    return true;
}
void pl_enter(Pl *p, PlGuard *g) {
    g->selected = pl_select_memory(p, &g->memory);
    g->outer = active;
    g->base = buffers;
    active = g;
}
void pl_keep(void *ptr) {
    if (!ptr)
        return;
    Buffer *b = (Buffer *)ptr - 1;
    if (b->prev) {
        *b->prev = b->next;
        if (b->next)
            b->next->prev = b->prev;
        b->prev = NULL;
    }
}
void pl_drop(void *ptr) {
    if (ptr) {
        pl_keep(ptr);
        free((Buffer *)ptr - 1);
    }
}
static void unwind(PlGuard *g) {
    while (buffers != g->base)
        pl_drop(buffers + 1);
}
void pl_memory_fault(Pl *p, PlGuard *g) {
    unwind(g);
    if (p->globals && p->globals->moving) {
        p->globals->rescued = true;
        pl_freeze_values(p);
        pl_forget_updates(p->globals);
    }
    if (p->opening) {
        fclose(p->opening);
        p->opening = NULL;
    }
    pl_discard_build(p);
    cetta_u64_index_free(&p->reader_names);
    if (p->caller)
        arena_reset(&p->scratch, pl_scratch_floor(p));
    else
        arena_reset_for_reuse(&p->scratch, 0, false);
    arena_release_spare(p->saved, 0);
    p->error = p->memory_error;
}
void pl_leave(PlGuard *g) {
    unwind(g);
    active = g->outer;
    if (g->selected)
        cetta_native_memory_leave(&g->memory);
}
_Noreturn void pl_exhausted(void) {
    if (active)
        longjmp(active->jump, 1);
    cetta_oom(0);
}
void *pl_grow(void *old, size_t *capacity, size_t size, bool transient) {
    size_t next = *capacity ? *capacity * 2 : 16;
    size_t header = transient ? sizeof(Buffer) : 0;
    if (next < *capacity || next > (SIZE_MAX - header) / size)
        pl_exhausted();
    bool first = old == NULL;
    void *ptr = realloc(old ? (char *)old - header : NULL, header + next * size);
    if (!ptr)
        pl_exhausted();
    *capacity = next;
    if (!transient)
        return ptr;
    Buffer *b = ptr;
    if (first)
        *b = active ? (Buffer){&buffers, buffers} : (Buffer){0};
    if (b->prev) {
        *b->prev = b;
        if (b->next)
            b->next->prev = &b->next;
    }
    return b + 1;
}

static void undo(Pl *p, size_t n) {
    while (p->run.trailed > n)
        p->run.trail[--p->run.trailed]->ref = NULL;
}
void pl_reset(Pl *p, Mark m) {
    undo(p, m.trail);
    if (p->globals && p->globals->assignments > m.assignments)
        pl_finish_assignments(p->globals, m.assignments, false);
    if (p->run.delays.service)
        pl_reset_delays(p, m.wake, m.trail);
    /* Roll back bindings even when a non-backtrackable update made a
     * younger object reachable through an older slot. */
    if (p->globals && p->globals->frozen.heap.live_bytes > m.heap.live_bytes) {
        m.heap = p->globals->frozen.heap;
        if (m.epoch < p->globals->frozen.epoch)
            m.epoch = p->globals->frozen.epoch;
    }
    /* This heap holds only plain cells. A ground fact can add bindings
     * to the trail without consuming any heap space. */
    if (p->heap->live_bytes != m.heap.live_bytes || p->heap->head != m.heap.head)
        arena_reset(p->heap, m.heap);
    if (p->heap->live_bytes < p->run.answers_end)
        p->run.answers_end = 0;
    p->borrowed_epoch = m.epoch;
    p->run.snapshot = m.snapshot;
    if (p->clauses->older)
        pl_release_older(p, m.epoch);
}

typedef struct PlEntry {
    const void *a, *b;
    void *value;
} Entry;
static Entry *slot(PlMap *m, const void *x, const void *y) {
    uint64_t key = ((uintptr_t)x >> 3) ^ ((uintptr_t)y * UINT64_C(0x9e3779b97f4a7c15));
    key = (key ^ (key >> 27)) * UINT64_C(0x94d049bb133111eb);
    size_t i = (key ^ (key >> 31)) & (m->cap - 1);
    while (m->slots[i].a && (m->slots[i].a != x || m->slots[i].b != y))
        i = (i + 1) & (m->cap - 1);
    return &m->slots[i];
}
static Entry *entry(Pl *p, PlMap *m, const void *x, const void *y) {
    if (m->len * 2 >= m->cap) {
        PlMap old = *m;
        m->cap = old.cap ? old.cap * 2 : 16;
        m->slots = pl_alloc(&p->scratch, m->cap * sizeof(Entry));
        for (size_t i = 0; i < old.cap; i++) {
            Entry item = old.slots[i];
            if (item.a)
                *slot(m, item.a, item.b) = item;
        }
    }
    Entry *e = slot(m, x, y);
    if (!e->a) {
        m->len++;
        e->a = x;
        e->b = y;
    }
    return e;
}

void *pl_lookup(PlMap *m, const void *key) {
    return m->cap ? slot(m, key, NULL)->value : NULL;
}
void pl_remember(Pl *p, PlMap *m, const void *key, void *value) {
    entry(p, m, key, NULL)->value = value;
}
bool pl_first_visit(Pl *p, PlMap *m, const void *node, const void *context) {
    Entry *e = entry(p, m, node, context);
    if (e->value)
        return false;
    e->value = m;
    return true;
}

/* Visits are paired by physical node identity. A shared subtree does not
 * constitute a cycle, only a back edge to the current path does. */
typedef struct {
    Term *t;
    unsigned pos;
} Walk;
static bool walk(Pl *p, Term *t, Term *needle) {
    ArenaMark saved = arena_mark(&p->scratch);
    PlMap seen = {0};
    Term finished = {0};
    Walk *stack = NULL;
    size_t n = 0, cap = 0;
    bool found = false;
    for (;;) {
        t = deref(t);
        if (t == needle) {
            found = true;
            break;
        }
        if (t->arity) {
            Entry *e = entry(p, &seen, t, NULL);
            if (!needle && e->value == t) {
                found = true;
                break;
            }
            if (!e->value) {
                e->value = t;
                PUSH_TEMP(stack, n, cap, ((Walk){t, 0}));
            }
        }
        while (n && stack[n - 1].pos == stack[n - 1].t->arity) {
            Term *last = stack[--n].t;
            slot(&seen, last, NULL)->value = &finished;
        }
        if (!n)
            break;
        Walk *frame = &stack[n - 1];
        t = frame->t->args[frame->pos++];
    }
    pl_drop(stack);
    arena_reset(&p->scratch, saved);
    return found;
}
/* A left-to-right graph walk serves term_variables, ground, subsumption
 * and the free variables of a collection. Visiting the excluded roots first
 * removes their variables even when the arguments share whole subgraphs. */
static Term **variables(Pl *p, Term *root, Term *exclude, size_t *len, size_t *words,
                        bool singletons) {
    ArenaMark m = arena_mark(&p->scratch);
    PlMap seen = {0};
    Term **vars = NULL, **todo = NULL;
    size_t n = 0, cap = 0, used = 0, room = 0;
    for (int pass = exclude ? 0 : 1; pass < 2; pass++) {
        PUSH_TEMP(todo, n, cap, pass ? root : exclude);
        while (n) {
            Term *x = deref(todo[--n]);
            if (x->tag != VARIABLE && !x->arity && !(words && x->tag == REAL))
                continue;
            Entry *e = entry(p, &seen, x, NULL);
            /* A repeated subtree repeats every variable below it. Propagate
             * that fact once, even in a graph with exponentially many paths. */
            if (e->value && (!singletons || e->value != x))
                continue;
            bool first = !e->value;
            e->value = first ? (void *)x : (void *)&seen;
            if (words && x->tag != VARIABLE)
                *words += x->arity ? 1u + x->arity : 3u;
            if (first && !words && pass && x->tag == VARIABLE)
                PUSH_TEMP(vars, used, room, x);
            for (unsigned i = x->arity; i; i--)
                PUSH_TEMP(todo, n, cap, x->args[i - 1]);
        }
    }
    pl_drop(todo);
    if (singletons) {
        size_t kept = 0;
        for (size_t i = 0; i < used; ++i)
            if (pl_lookup(&seen, vars[i]) == vars[i])
                vars[kept++] = vars[i];
        used = kept;
    }
    arena_reset(&p->scratch, m);
    *len = used;
    return vars;
}
Term **pl_vars(Pl *p, Term *root, Term *exclude, size_t *len) {
    return variables(p, root, exclude, len, NULL, false);
}
bool pl_term_singletons(Pl *p, Term *root, Term *out) {
    if (!pl_acyclic(p, root))
        return pl_error(p, "representation_error", "acyclic_term", NULL);
    size_t n;
    Term **vars = variables(p, root, NULL, &n, NULL, true);
    bool ok = unify(p, out, pl_list(p, vars, n));
    pl_drop(vars);
    return ok;
}
size_t pl_term_size(Pl *p, Term *root) {
    size_t words = 0, n;
    pl_drop(variables(p, root, NULL, &n, &words, false));
    return words;
}
bool pl_subsumes(Pl *p, Term *general, Term *specific) {
    size_t n;
    Term **vars = pl_vars(p, specific, NULL, &n);
    size_t trail = p->run.trailed;
    ArenaMark saved = arena_mark(&p->scratch);
    bool ok = pl_unify(p, general, specific, true);
    PlMap distinct = {0};
    for (size_t i = 0; ok && i < n; i++) {
        Term *v = deref(vars[i]);
        Entry *e = entry(p, &distinct, v, NULL);
        ok = v->tag == VARIABLE && !e->value;
        e->value = v;
    }
    pl_drop(vars);
    undo(p, trail);
    arena_reset(&p->scratch, saved);
    return ok;
}
bool pl_contains(Pl *p, Term *t, Term *var) {
    return walk(p, t, var);
}
bool pl_acyclic(Pl *p, Term *t) {
    t = deref(t);
    /* A cycle must leave the root through a compound child. */
    for (unsigned i = 0; i < t->arity; ++i)
        if (deref(t->args[i])->arity)
            return !walk(p, t, NULL);
    return true;
}

typedef struct {
    Term *a, *b;
    unsigned pos;
    bool pattern;
} Pair;
static int rank_term(Term *x) {
    if (x->tag == VARIABLE)
        return 0;
    if (x->tag == REAL)
        return 1;
    if (x->tag == INTEGER)
        return 3;
    if (x->tag == PL_BIGINT)
        return *pl_big_text(x) == '-' ? 2 : 4;
    if (x->tag == PL_TEXT_STRING)
        return 5;
    if (x->tag == PL_OPAQUE)
        return 6;
    if (x->tag == PL_NIL)
        return 7;
    return pl_compound(x) ? 9 : 8;
}
/* UTF-8 byte order agrees with character codes except for the private
 * spelling of U+0000. An exhausted name precedes every continuation. */
static int compare_name(Name left, Name right) {
    if (left == right)
        return 0;
    const unsigned char *a = (const unsigned char *)left;
    const unsigned char *b = (const unsigned char *)right;
    while (*a && *a == *b) {
        a++;
        b++;
    }
    if (*a && *b) {
        if (*a == 0xc0)
            return -1;
        if (*b == 0xc0)
            return 1;
    }
    return (int)*a - (int)*b;
}
static int compare_cell(const Pl *p, Term *a, Term *b) {
    if (a->tag != b->tag) {
        int order = rank_term(a) - rank_term(b);
        /* A nullary application and a compound with children share
         * a category. Compare their arities before traversing edges. */
        if (order)
            return order;
        return (a->arity > b->arity) - (a->arity < b->arity);
    }
    switch (a->tag) {
    case VARIABLE: return (a->id > b->id) - (a->id < b->id);
    case INTEGER: return (a->i > b->i) - (a->i < b->i);
    case REAL: return pl_real_order(p, a->f, b->f);
    case PL_BIGINT: return cetta_bigint_compare_cstr(pl_big_text(a), pl_big_text(b));
    case PL_OPAQUE: return pl_opaque_compare(a->text, b->text);
    case PL_TEXT_STRING: return atom_string_compare(a->text, b->text);
    case PL_NIL: return 0;
    case FORWARDED: abort();
    case PL_NULLARY:
    case FUNCTOR:
        if (a->arity != b->arity)
            return a->arity > b->arity ? 1 : -1;
        return compare_name(a->name, b->name);
    }
    abort();
}

/* All functor names belong to one symbol domain, including the escaped
 * spelling of U+0000. Unification needs identity, while standard term
 * order needs lexical comparison. Variables are handled by the caller. */
static inline bool same_constructor(const Pl *p, Term *a, Term *b) {
    if (a->tag != b->tag)
        return false;
    switch (a->tag) {
    case PL_NIL: return true;
    case PL_NULLARY:
    case FUNCTOR: return a->name == b->name && a->arity == b->arity;
    case INTEGER: return a->i == b->i;
    case REAL: return !pl_real_order(p, a->f, b->f);
    case PL_BIGINT: return atom_eq(a->text, b->text);
    case PL_OPAQUE: return !pl_opaque_compare(a->text, b->text);
    case PL_TEXT_STRING: return atom_string_equal(a->text, b->text);
    default: abort();
    }
}

/* Slots belong to one candidate. A first head occurrence can borrow
 * the caller's cell. Fill all remaining slots in template order before
 * exposing a constructed subterm or saving a body choice point. */
typedef struct {
    Term **slots;
    unsigned remaining;
} Activation;
static void complete(Pl *p, Activation *frame) {
    for (unsigned i = 0; i < frame->remaining; i++)
        if (!frame->slots[i])
            frame->slots[i] = variable(p);
    frame->remaining = 0;
}

static bool bind_output(Pl *p, Term *slot, Term *value) {
    PUSH(p->run.trail, p->run.trailed, p->run.trail_cap, slot);
    slot->ref = value;
    return true;
}

/* A first attribute gives a variable a new place in standard order.
 * Trail the link so a retry recovers both the old age and the old value. */
Term *pl_attribute_variable(Pl *p, Term *plain) {
    Term *v = variable(p);
    bind_output(p, plain, v);
    return v;
}

static inline bool bind_variable(Pl *p, Term *a, Term *b, bool occurs) {
    if (a->tag != VARIABLE || (b->tag == VARIABLE && a->id < b->id)) {
        Term *tmp = a;
        a = b;
        b = tmp;
    }
    /* Keep an attributed representative when aliasing a plain variable.
     * Two watched variables still select the older, running the younger
     * variable's hooks against it. */
    CettaDelayService *service = p->run.delays.service;
    if (service && b->tag == VARIABLE && a->ever_watched &&
        cetta_delay_watches(service, var_id_from_base(a->id)) &&
        !cetta_delay_watches(service, var_id_from_base(b->id)))
        return bind_output(p, b, a);
    if (occurs && b->arity && pl_contains(p, b, a))
        return false;
    /* Ground syntax in a clause is immutable even in a profile
     * where destructive updates of live compound terms are allowed. */
    if (b->arity && b->id == PL_TEMPLATE_GROUND && pl_swi(p))
        b = pl_copy(p, p->heap, b, false);
    return bind_output(p, a, b);
}

typedef enum { ORDER, UNIFICATION, PROJECTION } Traversal;
/* Both unification and standard order visit arguments left to right.
 * Memoize after a few node visits so that even shallow shared subtrees
 * cannot make a comparison expand exponentially. */
static int traverse(Pl *p, Term *a, Term *b, Traversal mode, bool occurs, Activation *frame) {
    bool bind = mode != ORDER;
    Pair local[24], *stack = local;
    size_t n = 0, cap = 24;
    PlMap seen = {0};
    ArenaMark saved;
    int result = 0;
    unsigned visits = 0;
    for (;;) {
        a = deref(a);
        if (!frame)
            b = deref(b);
        else if (b->tag == VARIABLE) {
            Term **location = &frame->slots[b->id];
            if (!*location)
                *location = a;
            else if (*location != a && !unify(p, a, *location)) {
                result = 1;
                break;
            }
            goto advance;
        } else if (a->tag == VARIABLE && b->arity && b->id != PL_TEMPLATE_GROUND) {
            complete(p, frame);
            b = pl_instance(p, b, frame->slots);
        }
        if (a != b) {
            if (bind && (a->tag == VARIABLE || b->tag == VARIABLE)) {
                if (mode == PROJECTION && a->tag == VARIABLE && b->tag == VARIABLE && n) {
                    const Pair *at = &stack[n - 1];
                    if (at->pattern && at->a->args[at->pos - 1] == a &&
                        pl_introduces_local(at->a, at->pos - 1)) {
                        bind_output(p, a, b);
                        goto advance;
                    }
                }
                if (!bind_variable(p, a, b, occurs)) {
                    result = 1;
                    break;
                }
            } else {
                result = bind ? !same_constructor(p, a, b) : compare_cell(p, a, b);
                if (result)
                    break;
                if (a->arity) {
                    if (visits >= PL_ORDER_PREFIX) {
                        if (!seen.cap)
                            saved = arena_mark(&p->scratch);
                        Entry *e = entry(p, &seen, a, b);
                        if (e->value)
                            goto advance;
                        e->value = a;
                    } else
                        visits++;
                    if (n == cap) {
                        cap *= 2;
                        Pair *next = pl_raw(&p->scratch, cap * sizeof(Pair));
                        memcpy(next, stack, n * sizeof(Pair));
                        stack = next;
                    }
                    bool syntax = mode == PROJECTION &&
                                  (!n || (stack[n - 1].pattern &&
                                          stack[n - 1].a->args[stack[n - 1].pos - 1] == a));
                    stack[n++] = (Pair){a, b, 0, syntax};
                }
            }
        }
    advance:
        while (n && stack[n - 1].pos == stack[n - 1].a->arity)
            n--;
        if (!n)
            break;
        Pair *pair = &stack[n - 1];
        a = pair->a->args[pair->pos];
        b = pair->b->args[pair->pos++];
    }
    if (seen.cap)
        arena_reset(&p->scratch, saved);
    return result;
}
static bool meet(Pl *p, Term *x, Term *y, bool occurs, Traversal mode) {
    x = deref(x);
    y = deref(y);
    if (x == y)
        return true;
    if (x->tag == VARIABLE || y->tag == VARIABLE)
        return bind_variable(p, x, y, occurs);
    if (!x->arity || !y->arity)
        return same_constructor(p, x, y);
    size_t before = p->run.trailed;
    if (!traverse(p, x, y, mode, occurs, NULL))
        return true;
    undo(p, before);
    return false;
}
bool pl_unify(Pl *p, Term *x, Term *y, bool occurs) {
    return meet(p, x, y, occurs, UNIFICATION);
}

/* A variable first introduced by a compiled output pattern borrows
 * the location in the subject, regardless of frame allocation order.
 * Following an older reference ends the pattern. */
bool pl_unify_argument(Pl *p, Term *goal, unsigned i, Term *out, Term *value, bool occurs) {
    if (out->tag == VARIABLE && !out->ref && value->tag == VARIABLE && out != value &&
        pl_introduces_local(goal, i) && raw_arg(goal, i)->tag == VARIABLE)
        return bind_output(p, out, value);
    bool pattern = out->arity && out->slot_limit && pl_arity(raw_arg(goal, i));
    return meet(p, out, value, occurs, pattern ? PROJECTION : UNIFICATION);
}

bool pl_unify_operands(Pl *p, Term *root, Term *a, Term *b, bool occurs) {
    if (pl_swi(p)) {
        if (pl_tag(raw_arg(root, 0)) == VARIABLE)
            return pl_unify_argument(p, root, 1, b, deref(a), occurs);
        if (pl_tag(raw_arg(root, 1)) == VARIABLE)
            return pl_unify_argument(p, root, 0, a, deref(b), occurs);
    }
    return pl_unify(p, a, b, occurs);
}
int pl_compare(Pl *p, Term *x, Term *y) {
    return traverse(p, x, y, ORDER, false, NULL);
}

/* Copy graphs across lifetimes, preserving sharing and rational cycles.
 * A clause template numbers unbound cells by first occurrence. */
typedef struct {
    Term *from;
    Term **to;
    Term *parent;
} Copy;
typedef enum { FRESH, TEMPLATE, COMPACT, MOVE_SUFFIX, RETURN_COMPACT, EVACUATE } CopyMode;

/* Every caller fills the children. Copy the header once and leave
 * the unpublished argument vector uninitialized. */
static inline Term *copy_shape(Arena *pool, Term *t, bool preserve) {
    Term *out = pl_raw(pool, pl_cell_bytes(t->arity));
    *out = *t;
    if (!preserve) {
        out->locations = 0;
        out->slot_limit = 0;
        if (t->arity > 8)
            memset(out->args + t->arity, 0, pl_field_bytes(t->arity));
    } else if (t->arity > 8)
        memcpy(out->args + t->arity, t->args + t->arity, pl_field_bytes(t->arity));
    return out;
}

static Term *copy_cell(Arena *pool, Term *t, CopyMode mode) {
    Term *out = copy_shape(pool, t, mode != FRESH && mode != TEMPLATE);
    if (pl_held_leaf(t->tag)) {
        out->text = atom_deep_copy(pool, t->text);
        if (!out->text)
            pl_exhausted();
    }
    if (t->tag != VARIABLE)
        out->id = mode == TEMPLATE && !t->arity ? PL_TEMPLATE_GROUND : PL_TEMPLATE_NEW;
    return out;
}

/* A young trailed variable may escape through a non-backtrackable
 * write. Relocate its undo record if the graph still reaches it.
 * The trail alone is not a root for discarded temporaries. */
typedef struct {
    Term **items;
    size_t count;
} MovedTrail;
static Term *copy_graph(Pl *p, Arena *pool, Term *root, CopyMode mode, const Mark *base, Term *keep,
                        MovedTrail *trail) {
    bool keep_order = mode != TEMPLATE && mode != FRESH;
    bool preserve_links = trail || pl_swi(p);
    bool forward = keep_order && mode != COMPACT;
    PlMap seen = {0};
    Term *result = NULL;
    ArenaMark saved = arena_mark(&p->scratch);
    Copy local[8], *todo = local;
    size_t n = 1, cap = sizeof(local) / sizeof(*local);
    uint64_t slots = 0;
    local[0] = (Copy){root, &result, NULL};
    while (n) {
        Copy work = todo[--n];
        Term *t = keep_order ? work.from : deref(work.from);
        /* A cleared but trailed location still carries an obligation
         * at a saved choice. Keep its empty edge across relocation. */
        if (!t || t == keep) {
            *work.to = t;
            continue;
        }
        if ((mode == TEMPLATE || (mode == FRESH && base)) && !t->arity) {
            if (t->tag == PL_NIL) {
                if (!p->empty_list)
                    p->empty_list = copy_cell(&p->db, t, TEMPLATE);
                *work.to = p->empty_list;
                continue;
            }
            if (t->tag == FUNCTOR && (*work.to = pl_shared_symbol(p, t->name, mode == TEMPLATE)))
                continue;
        }
        Entry *e = NULL;
        /* Only the disposable source of a move may carry forwarding
         * pointers. On the way back from the scratch copy its only
         * external edges are the pinned variables and compounds that
         * COMPACT left in the older segment. Never write into those. */
        if (forward && t->tag == FORWARDED) {
            *work.to = t->ref;
            continue;
        }
        if (mode == EVACUATE) {
            if (t->tag != VARIABLE && t->id == PL_TEMPLATE_GROUND) {
                *work.to = t;
                continue;
            }
        } else if (keep_order && ((t->tag == VARIABLE && t->id <= base->serial) ||
                                  (pl_swi(p) && t->arity && t->id > PL_TEMPLATE_SHARED &&
                                   t->id <= base->heap.live_bytes))) {
            *work.to = t;
            continue;
        }
        /* A live variable has a creation serial, and a live compound
         * records its heap position. Both survived the prefix test above
         * only if young. A scalar has no age: copy plain scalars by value
         * and use the map for retained leaves and template storage. */
        if (mode == MOVE_SUFFIX && t->tag != VARIABLE && !t->arity && !pl_held_leaf(t->tag)) {
            *work.to = copy_cell(pool, t, mode);
            continue;
        }
        if (!forward || (mode == MOVE_SUFFIX && t->tag != VARIABLE &&
                         (!t->arity || t->id <= PL_TEMPLATE_SHARED || t->id == PL_TEMPLATE_GROUND))) {
            e = entry(p, &seen, t, NULL);
            if (e->value) {
                *work.to = e->value;
                continue;
            }
        }
        Term *out = copy_cell(pool, t, mode);
        if (t->arity && mode == FRESH && base)
            out->id = base->heap.live_bytes + 1;
        else if (t->arity && mode != TEMPLATE && !(keep_order && pool != p->heap && base->heap.live_bytes))
            out->id = pool->live_bytes;
        *work.to = out;
        /* A later update can replace a variable's field even after
         * ordinary binding. Preserve intermediate mutable locations. */
        if (keep_order && t->tag == VARIABLE && t->ref)
            todo[n++] = (Copy){preserve_links ? t->ref : deref(t), &out->ref, NULL};
        if (!keep_order && t->tag == VARIABLE) {
            out->id = mode == TEMPLATE ? slots++ : ++p->serial;
            if (work.parent && pl_swi(p))
                pl_locate(work.parent, work.to - work.parent->args);
        }
        if (e)
            e->value = out;
        else {
            t->tag = FORWARDED;
            t->ref = out;
        }
        for (unsigned i = t->arity; i > 0; i--) {
            if (n == cap)
                todo = pl_spill(todo, local, &cap, sizeof(*todo));
            todo[n++] = (Copy){t->args[i - 1], &out->args[i - 1], out};
        }
    }
    if (trail) {
        size_t used = 0;
        for (size_t i = 0; i < trail->count; ++i) {
            Term *moved = pl_lookup(&seen, trail->items[i]);
            if (moved)
                trail->items[used++] = moved;
        }
        trail->count = used;
    }
    if (todo != local)
        pl_drop(todo);
    arena_reset(&p->scratch, saved);
    return result;
}

/* The generator is delimited by the collection choice. A completed
 * batch is younger than that mark and older than every subsequent
 * consumer. No intervening rollback mark can survive publication. */
Term *pl_copy_answer(Pl *p, Arena *pool, Term *root, const Mark *boundary) {
    return copy_graph(p, pool, deref(root), FRESH, boundary, NULL, NULL);
}

Term *pl_copy(Pl *p, Arena *pool, Term *root, bool templ) {
    root = deref(root);
    CopyMode mode = templ ? TEMPLATE : FRESH;
    if (!root->arity) {
        Term *leaf = copy_cell(pool, root, mode);
        if (root->tag == VARIABLE)
            leaf->id = templ ? 0 : ++p->serial;
        return leaf;
    }
    /* A tuple of scalars has no variable classes or compound sharing
     * to reconstruct. Preserve the usual ownership of each leaf. */
    for (unsigned i = 0; i < root->arity; ++i) {
        Term *t = deref(root->args[i]);
        if (t->tag == VARIABLE || t->arity)
            return copy_graph(p, pool, root, mode, NULL, NULL, NULL);
    }
    Term *tuple = copy_cell(pool, root, mode);
    for (unsigned i = 0; i < root->arity; ++i) {
        Term *t = deref(root->args[i]);
        Term *shared = templ && t->tag == FUNCTOR ? pl_shared_symbol(p, t->name, true) : NULL;
        tuple->args[i] = shared ? shared : copy_cell(pool, t, mode);
    }
    return tuple;
}

/* An update may cons a new prefix onto the previous value. Preserve
 * that exact tail while freshening the rest of the supplied graph. */
Term *pl_store_value(Pl *p, Term *value, Term *old) {
    if (old && old->arity && value->arity)
        return copy_graph(p, p->heap, value, FRESH, NULL, old, NULL);
    return pl_copy(p, p->heap, value, false);
}
static size_t place_globals(Globals *gs, Term *packet, size_t i) {
    if (gs) {
        for (Global *g = gs->names; g; g = g->next)
            if (g->value)
                packet->args[i++] = g->value;
        for (size_t j = 0; j < gs->assignments; ++j)
            if (gs->history[j].previous)
                packet->args[i++] = gs->history[j].previous;
    }
    return i;
}
static void restore_globals(Globals *gs, Term *packet, size_t i) {
    if (gs) {
        for (Global *g = gs->names; g; g = g->next)
            if (g->value)
                g->value = packet->args[i++];
        for (size_t j = 0; j < gs->assignments; ++j)
            if (gs->history[j].previous)
                gs->history[j].previous = packet->args[i++];
    }
}

/* An escaping write must remain valid if the second copy is
 * refused. Keep the first image owned independently of exception
 * packets until all roots have been installed in the query heap. */
static Arena *transfer_arena(Pl *p, Globals *gs) {
    if (!gs->transfer) {
        Arena *a = pl_raw(pl_local(p), sizeof(*a));
        if (!arena_try_init_detached(a))
            pl_exhausted();
        gs->transfer = a;
    }
    arena_reset(gs->transfer, (ArenaMark){0});
    return gs->transfer;
}

static void install_updates(Globals *gs, Term *roots, size_t first) {
    restore_globals(gs, roots, first);
    first += gs->count;
    for (size_t i = 0; i < gs->fields; ++i)
        *gs->updates[i].slot = roots->args[first++];
}

/* Evacuate the live roots as one graph. Two names linked to a box
 * stay linked. On refusal keep the old graph and its clause epoch. */
void pl_save_globals(Pl *p) {
    Globals *gs = p->globals;
    if (gs) {
        pl_finish_assignments(gs, 0, true);
        pl_forget_updates(gs);
    }
    if (!gs || !gs->count) {
        if (gs) {
            pl_unfreeze_values(gs);
            gs->rescued = false;
            if (gs->transfer)
                arena_reset(gs->transfer, (ArenaMark){0});
        }
        arena_reset(p->heap, (ArenaMark){0});
        p->borrowed_epoch = 0;
        return;
    }
    PlGuard guard;
    pl_enter(p, &guard);
    if (!setjmp(guard.jump)) {
        Term *packet = functor(p, "$globals", gs->count);
        place_globals(gs, packet, 0);
        /* A move preserves each mutable location. Freshening would
         * choose a new owner according to the order of the names. */
        const Mark empty = {0};
        Term *saved = copy_graph(p, p->saved, packet, COMPACT, &empty, NULL, NULL);
        restore_globals(gs, saved, 0);
        gs->rescued = false;
        if (gs->transfer)
            arena_reset(gs->transfer, (ArenaMark){0});
        Arena *old = p->heap;
        p->heap = p->saved;
        p->saved = old;
        p->borrowed_epoch = 0;
    }
    arena_reset(p->saved, (ArenaMark){0});
    pl_leave(&guard);
    pl_freeze_values(p);
}

/* The collection allowance is measured above a rollback mark. Comparing
 * it with the whole heap charges the surviving prefix on every call,
 * even when a collection has just evacuated the same live continuation. */
static bool collection_due_above(Pl *p, const Mark *base) {
    size_t pinned = base->heap.live_bytes;
    size_t movable = p->heap->live_bytes - pinned;
    return movable > p->collect_after && movable >= (1u << 19) + pinned / 2;
}

/* A choice or handler owns everything below its rollback mark.
 * The trail records reversible edges across that mark. The write
 * index records permanent updates. Preserve both sets of roots, as
 * well as the identity of every older object visible on retry. */
Goal *pl_compact_tail(Pl *p, Goal *current, bool requested) {
    typedef struct {
        Op op;
        bool conditional;
        size_t cut;
        Handler *handler;
        Collector *collector;
    } SavedGoal;
    Mark base = p->run.depth ? p->run.choices[p->run.depth - 1].mark : p->load_mark;
    if (p->run.snapshot && p->run.snapshot->boundary.heap.live_bytes > base.heap.live_bytes)
        base = p->run.snapshot->boundary;
    size_t count = 0;
    bool rebuild = pl_reclaim_due(p);
    /* A large collection just delivered its entire live list. Moving
     * those same cells before the consumer runs requires another copy
     * plus a forwarding map. Allow one ordinary allocation interval.
     * A rollback below the list or clause reclamation ends the delay. */
    if (p->run.answers_end) {
        if (!requested && !rebuild && p->heap->live_bytes - p->run.answers_end < (1u << 20))
            return current;
        p->run.answers_end = 0;
    }
    /* Avoid moving a small suffix above a large rollback mark. A short
     * choice can coincide with every threshold crossing. Retry when
     * its removal exposes a larger suffix. */
    if (!requested && !rebuild && !collection_due_above(p, &base))
        return current;
    for (Goal *g = current; g; g = g->next) {
        if (g->op == TRY_CLAUSE || g->op == RETRY_BUILTIN || g->op == NEXT_ROW || g->op == NEXT_SLICE ||
            g->op == FINISH_BAG || g->op == TRY_BAG || g->op == PROPAGATE ||
            g->op == WORK_STEP || g->op == TABLE_FINISH || g->op == TABLE_NEXT ||
            g->op == TABLE_ENTER || ((g->op == TABLE_SAVE || g->op == TABLE_JOIN) && !g->term) ||
            g->op == ENTER_ATOMS || g->op == MATCH_ATOMS || g->op == RESTORE_ATOMS ||
            g->op == INSPECT_ATOMS || g->op == BUILD_OUTPUT)
            return current;
        if (g->handler && g->handler->mark.heap.live_bytes > base.heap.live_bytes) {
            base = g->handler->mark;
            if (!requested && !rebuild && !collection_due_above(p, &base))
                return current;
        }
        if (g->op == SAVE_SOLUTION) {
            /* The collector is allocated before its FINISH_BAG choice. */
            if (!g->cut || g->cut > p->run.depth)
                return current;
            Goal *finish = p->run.choices[g->cut - 1].resume;
            if (finish && finish->op == RESTORE_ATOMS)
                finish = finish->next;
            if (!finish || finish->op != FINISH_BAG || finish->collector != g->collector)
                return current;
        }
        count++;
    }
    /* The latest rollback mark can predate a return from a nested
     * snapshot. A move preserves the active scope at the current PC. */
    Globals *gs = p->globals;
    if (gs && gs->rescued)
        return current;
    if (gs && base.heap.live_bytes)
        pl_filter_updates(gs, &base);
    base.snapshot = p->run.snapshot;
    base.wake = p->run.delays.mark;
    /* A heap move crosses no logical alternative. */
    base.assignments = gs ? gs->assignments : 0;
    size_t delayed = base.wake.count;
    bool protected = base.heap.live_bytes != 0;
    bool update = protected && gs && gs->frozen.heap.live_bytes > base.heap.live_bytes &&
                  (gs->count || gs->fields);
    size_t global_count = gs && (!protected || update) ? gs->count : 0;
    size_t extra = global_count + (update ? gs->fields : 0);
    size_t external = protected ? p->run.trailed - base.trail : p->run.vars.len + 1;
    if (count + external + extra + delayed > UINT32_MAX)
        return current;
    double started = pl_thread_cputime();
    if (!protected)
        arena_reset(p->saved, (ArenaMark){0});
    ArenaMark saved = arena_mark(p->saved);
    Arena *destination = update ? transfer_arena(p, gs) : p->saved;
    SavedGoal *goals = pl_raw(destination, count * sizeof(*goals));
    size_t kept = base.trail;
    MovedTrail moved = {0};
    Term **older = NULL;
    if (update && external) {
        moved.items = pl_raw(destination, external * sizeof(Term *));
        older = pl_raw(destination, external * sizeof(Term *));
    }
    if (protected) {
        for (size_t i = base.trail; i < p->run.trailed; i++) {
            Term *v = p->run.trail[i];
            if (v->id <= base.serial) {
                if (update)
                    older[kept - base.trail] = v;
                else
                    p->run.trail[kept] = v;
                ++kept;
            } else if (update)
                moved.items[moved.count++] = v;
        }
        external = kept - base.trail;
    }
    Term *roots = functor(p, "$roots", external + extra + delayed + count);
    if (protected) {
        for (size_t i = 0; i < external; ++i)
            roots->args[i] = (update ? older[i] : p->run.trail[base.trail + i])->ref;
    } else {
        roots->args[0] = p->run.projection ? p->run.projection : nil(p);
        for (size_t i = 0; i < p->run.vars.len; i++)
            roots->args[i + 1] = p->run.vars.items[i].var;
    }
    if (extra) {
        size_t at = place_globals(gs, roots, external);
        if (update)
            for (size_t i = 0; i < gs->fields; ++i)
                roots->args[at++] = *gs->updates[i].slot;
    }
    size_t wake_start = external + extra;
    if (delayed)
        pl_fill(roots, wake_start, p->run.delays.roots, delayed);
    extra += delayed;
    size_t pos = 0;
    for (Goal *g = current; g; g = g->next) {
        Term *t = g->term;
        if (!t && (pl_branch(g->op) || g->op == ARITHMETIC || pl_binary_term_op(g->op)))
            t = pl_instance(p, g->compiled.code->term, g->compiled.slots);
        roots->args[external + extra + pos] = t ? t : nil(p);
        goals[pos++] = (SavedGoal){g->op, g->conditional, g->cut, g->handler,
                                   g->op == SAVE_SOLUTION ? g->collector : NULL};
    }
    CopyMode mode = protected || rebuild || p->clauses->older || gs ? COMPACT : EVACUATE;
    /* No permanent write reaches above this mark. On failure each
     * handler and cleanup resumes at or below it. The undo trail is
     * sufficient to cut every edge from older variables into the suffix. */
    if (protected && pl_swi(p) && !update && !rebuild && !p->clauses->older)
        mode = MOVE_SUFFIX;
    uint64_t borrowed = p->borrowed_epoch;
    Term *copy = copy_graph(p, destination, roots, mode, &base, NULL, update ? &moved : NULL);
    if (gs && !protected) {
        pl_unfreeze_values(gs);
        pl_forget_updates(gs);
    } else if (gs && gs->frozen.heap.live_bytes > base.heap.live_bytes) {
        if (update) {
            install_updates(gs, copy, external);
            if (external)
                memcpy(p->run.trail + base.trail, older, external * sizeof(Term *));
            gs->moving = true;
        }
        pl_unfreeze_values(gs);
    }
    p->run.trailed = kept;
    pl_reset(p, base);
    if (protected) {
        /* During a permanent update the saved graph is also the recovery
         * root after an allocation failure, so it must stay readable. */
        roots = copy_graph(p, p->heap, copy, update ? COMPACT : RETURN_COMPACT,
                           &base, NULL, update ? &moved : NULL);
        if (update) {
            install_updates(gs, roots, external);
            if (moved.count)
                memcpy(p->run.trail + kept, moved.items, moved.count * sizeof(Term *));
            pl_freeze_values(p);
            gs->moving = false;
        }
        for (size_t i = 0; i < external; i++)
            p->run.trail[base.trail + i]->ref = roots->args[i];
        p->run.trailed = kept + moved.count;
    } else {
        /* No choice, handler or collection points into either space.
         * Continue in the destination and save future packets in the
         * emptied source. The arenas themselves retain their identities. */
        Arena *old = p->heap;
        p->heap = p->saved;
        p->saved = old;
        roots = copy;
        if (mode == EVACUATE)
            p->borrowed_epoch = borrowed;
        if (p->run.projection)
            p->run.projection = roots->args[0];
        for (size_t i = 0; i < p->run.vars.len; i++)
            p->run.vars.items[i].var = roots->args[i + 1];
        if (global_count) {
            restore_globals(gs, roots, p->run.vars.len + 1);
            pl_freeze_values(p);
        }
    }
    if (delayed) {
        memcpy(p->run.delays.roots, roots->args + wake_start, sizeof(Term *) * delayed);
        p->run.delays.seen = p->run.trailed;
    }
    Goal *rest = NULL;
    while (count) {
        SavedGoal old = goals[--count];
        rest =
            pl_goal(p, old.op, roots->args[external + extra + count], rest, old.handler, old.cut);
        rest->conditional = old.conditional;
        if (old.collector)
            rest->collector = old.collector;
    }
    if (update)
        arena_reset(destination, (ArenaMark){0});
    else if (protected)
        arena_reset(p->saved, saved);
    /* Count surviving movable bytes. Counting the pinned prefix here
     * would keep doubling the threshold as successive short-lived
     * alternatives pin different prefixes of a long input. */
    if (!rebuild || !protected)
        p->collect_after = (p->heap->live_bytes - base.heap.live_bytes) * 2 + (1u << 20);
    p->statistics.collecting += pl_thread_cputime() - started;
    if (rebuild)
        pl_collect_clauses(p, base.epoch);
    return rest;
}

bool pl_match_head(Pl *p, Clause *c, Term *call, Term ***slots) {
    if (c->distinct_variables) {
        if (!slots)
            return true;
        /* The caller owns the argument vector throughout the invocation.
         * With no body-only variables it already is the whole frame. */
        call = deref(call);
        if (c->slots == call->arity)
            *slots = call->args;
        else {
            *slots = pl_raw(p->heap, c->slots * sizeof(Term *));
            memcpy(*slots, call->args, call->arity * sizeof(Term *));
            for (unsigned i = call->arity; i < c->slots; i++)
                (*slots)[i] = variable(p);
        }
        return true;
    }
    if (!c->slots) {
        if (slots)
            *slots = NULL;
        /* The cursor already chose this predicate. Its constant head
         * needs neither a frame nor a traversal of the common root. */
        call = deref(call);
        size_t before = p->run.trailed;
        for (unsigned i = 0; i < call->arity; i++) {
            if (!unify(p, call->args[i], c->head->args[i])) {
                undo(p, before);
                return false;
            }
        }
        return true;
    }
    Activation frame = {pl_alloc(p->heap, c->slots * sizeof(Term *)), c->slots};
    size_t before = p->run.trailed;
    if (traverse(p, call, c->head, UNIFICATION, false, &frame)) {
        undo(p, before);
        return false;
    }
    if (slots) {
        complete(p, &frame);
        *slots = frame.slots;
    }
    return true;
}

/* Each activation has a fresh vector of variable cells. Constant subtrees
 * live with the clause and are safe to share across every activation. */
Term *pl_instance(Pl *p, Term *t, Term **slots) {
    if (t->tag == VARIABLE) {
        return slots[t->id];
    }
    if (!t->arity || (t->id == PL_TEMPLATE_GROUND && !pl_swi(p)))
        return t;
    PlMap shared = {0};
    typedef struct {
        Term *from;
        Term **to;
    } Field;
    Field local[16], *todo = local;
    size_t n = 1, cap = 16;
    Term *result = NULL;
    ArenaMark scratch;
    todo[0] = (Field){t, &result};
    while (n) {
        Field work = todo[--n];
        Term *node = work.from;
        if (todo == local && !shared.cap &&
            (node->id == PL_TEMPLATE_SHARED || n + node->arity > cap))
            scratch = arena_mark(&p->scratch);
        Entry *reuse = node->id == PL_TEMPLATE_SHARED ? entry(p, &shared, node, NULL) : NULL;
        if (reuse && reuse->value) {
            *work.to = reuse->value;
            continue;
        }
        Term *out = copy_shape(p->heap, node, true);
        out->id = p->heap->live_bytes;
        if (reuse)
            reuse->value = out;
        *work.to = out;
        if (n + node->arity > cap) {
            do {
                cap *= 2;
            } while (n + node->arity > cap);
            Field *more = pl_raw(&p->scratch, sizeof(Field) * cap);
            memcpy(more, todo, n * sizeof(*todo));
            todo = more;
        }
        for (unsigned i = node->arity; i; i--) {
            Term *child = node->args[i - 1];
            if (child->tag == VARIABLE)
                out->args[i - 1] = slots[child->id];
            else if (!child->arity || (child->id == PL_TEMPLATE_GROUND && !pl_swi(p)))
                out->args[i - 1] = child;
            else
                todo[n++] = (Field){child, &out->args[i - 1]};
        }
    }
    if (todo != local || shared.len)
        arena_reset(&p->scratch, scratch);
    return result;
}
Term *pl_list(Pl *p, Term *const *items, size_t n) {
    Term *list = nil(p);
    while (n)
        list = cons(p, items[--n], list);
    return list;
}
Term *pl_indicator(Pl *p, Name name, unsigned n) {
    return binary(p, "/", atom(p, name), integer(p, n));
}
static bool fault(Pl *p, Term *formal) {
    if (!p->error) {
        Term *context = pl_indicator(p, p->context ? p->context : "$query", p->context_arity);
        if (pl_swi(p) && p->context &&
            (pl_reserved(p, p->context, p->context_arity) || !strcmp(p->context, "sig_atomic")))
            context = binary(p, "context", binary(p, ":", atom(p, "system"), context), variable(p));
        p->error = binary(p, "error", formal, context);
    }
    return false;
}
bool pl_error(Pl *p, Name what, Name reason, Term *item) {
    Term *formal = item     ? binary(p, what, atom(p, reason), item)
                   : reason ? unary(p, what, atom(p, reason))
                            : atom(p, what);
    return fault(p, formal);
}
bool pl_permission_term(Pl *p, Term *operation, Name type, Term *t) {
    Term *e = functor(p, "permission_error", 3);
    e->args[0] = operation;
    e->args[1] = atom(p, type);
    e->args[2] = t;
    return fault(p, e);
}
bool pl_permission(Pl *p, Name operation, Name type, Term *t) {
    return pl_permission_term(p, atom(p, operation), type, t);
}
bool pl_flag_overflow(Pl *p, Term *value) {
    return fault(p, unary(p, "representation_error", unary(p, "int64_t", value)));
}
bool pl_uninstantiation(Pl *p, Term *x) {
    return fault(p, unary(p, "uninstantiation_error", x));
}
bool pl_instantiation(Pl *p) {
    return pl_error(p, "instantiation_error", NULL, NULL);
}
bool pl_type(Pl *p, Name expected, Term *x) {
    return x->tag == VARIABLE ? pl_instantiation(p) : pl_error(p, "type_error", expected, x);
}
bool pl_domain(Pl *p, Name expected, Term *x) {
    return pl_error(p, "domain_error", expected, x);
}
