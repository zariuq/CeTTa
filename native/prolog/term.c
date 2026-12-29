#include "internal.h"
#include "term_canon.h"
#include <assert.h>
#include <fenv.h>

/* A cursor can be entered from a source initializer. A guard owns only
 * transient C buffers acquired inside it. Session vectors (choices and
 * trail) remain usable for undo. Each thread has its own guard stack. */
typedef struct PlBuffer {
    struct PlBuffer **prev, *next;
} Buffer;
static _Thread_local PlGuard *active;
static _Thread_local Buffer *buffers;
static _Thread_local PlVarScope *temporary_maps;

void pl_guard_vars(PlVarScope *scope, CettaVarMap *map) {
    *scope = (PlVarScope){temporary_maps, map};
    temporary_maps = scope;
}

void pl_close_vars(PlVarScope *scope) {
    assert(temporary_maps == scope);
    temporary_maps = scope->outer;
    cetta_var_map_free(scope->map);
}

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
    g->variables = temporary_maps;
    g->rounding = fegetround();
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
    p->run.emissions = NULL;
    p->run.emitted = p->run.emission_capacity = 0;
    if (p->opening) {
        fclose(p->opening);
        p->opening = NULL;
    }
    pl_discard_build(p);
    cetta_u64_index_free(&p->reader_names);
    cetta_u64_index_free(&p->kinds);
    cetta_u64_index_free(&p->functions);
    if (p->caller)
        arena_reset(&p->scratch, pl_scratch_floor(p));
    else
        arena_reset_for_reuse(&p->scratch, 0, false);
    arena_release_spare(p->saved, 0);
    p->error = p->memory_error;
}
void pl_leave(PlGuard *g) {
    assert(temporary_maps == g->variables);
    unwind(g);
    active = g->outer;
    if (g->selected)
        cetta_native_memory_leave(&g->memory);
}
_Noreturn void pl_exhausted(void) {
    if (active) {
        while (temporary_maps != active->variables)
            pl_close_vars(temporary_maps);
        /* An allocation refusal can bypass a nested roundtoward/2. */
        if (active->rounding >= 0)
            fesetround(active->rounding);
        longjmp(active->jump, 1);
    }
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
    if (p->run.conditioned > m.conditions)
        pl_drop_conditions(p, m.conditions);
    if (p->globals && p->globals->assignments > m.assignments)
        pl_finish_assignments(p->globals, m.assignments, false);
    if (p->run.delays.service)
        pl_reset_delays(p, m.wake);
    if (m.epoch < p->run.linked)
        m.epoch = p->run.linked;
    if (p->heap->live_bytes != m.heap.live_bytes || p->heap->head != m.heap.head)
        arena_reset(p->heap, m.heap);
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
void **pl_entry(Pl *p, PlMap *m, const void *key, const void *context) {
    return &entry(p, m, key, context)->value;
}
void pl_remember(Pl *p, PlMap *m, const void *key, void *value) {
    *pl_entry(p, m, key, NULL) = value;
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
/* A walk of the graph from left to right finds the variables of a term, or
 * those that occur once, or counts its WORDS. */
static Term **variables(Pl *p, Term *root, size_t *len, size_t *words, size_t *repeated) {
    ArenaMark m = arena_mark(&p->scratch);
    PlMap seen = {0};
    Term **vars = NULL, **todo = NULL;
    size_t n = 0, cap = 0, used = 0, room = 0;
    PUSH_TEMP(todo, n, cap, root);
    while (n) {
        Term *x = deref(todo[--n]);
        if (x->tag != VARIABLE && !x->arity && !(words && x->tag == REAL))
            continue;
        Entry *e = entry(p, &seen, x, NULL);
        /* A repeated subtree repeats every variable below it. Propagate
         * that fact once, even in a graph with exponentially many paths. */
        if (e->value && (!repeated || e->value != x))
            continue;
        bool first = !e->value;
        e->value = first ? (void *)x : (void *)&seen;
        if (words && x->tag != VARIABLE)
            *words += x->arity ? 1u + x->arity : 3u;
        if (first && !words && x->tag == VARIABLE)
            PUSH_TEMP(vars, used, room, x);
        for (unsigned i = x->arity; i; i--)
            PUSH_TEMP(todo, n, cap, x->args[i - 1]);
    }
    pl_drop(todo);
    if (repeated) {
        size_t kept = 0;
        for (size_t i = 0; i < used; ++i)
            if (pl_lookup(&seen, vars[i]) == vars[i])
                vars[kept++] = vars[i];
        *repeated = used - kept;
        used = kept;
    }
    arena_reset(&p->scratch, m);
    *len = used;
    return vars;
}
Term **pl_vars(Pl *p, Term *root, size_t *len) {
    return variables(p, root, len, NULL, NULL);
}
Term **pl_singletons(Pl *p, Term *root, size_t *len, size_t *repeated) {
    return variables(p, root, len, NULL, repeated);
}
size_t pl_term_size(Pl *p, Term *root) {
    size_t words = 0, n;
    pl_drop(variables(p, root, &n, &words, NULL));
    return words;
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
} Pair;
static int rank_term(Term *x) {
    if (x->tag == VARIABLE)
        return 0;
    if (x->tag == REAL)
        return 1;
    if (x->tag == INTEGER)
        return 3;
    if (pl_exact_leaf(x->tag))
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
        if (pl_swi(p) && pl_number(a->tag) && pl_number(b->tag))
            return pl_number_order((Pl *)p, a, b);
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
    case PL_FRACTION: return pl_number_order((Pl *)p, a, b);
    case PL_OPAQUE: return pl_opaque_compare(a->text, b->text);
    case PL_TEXT_STRING: return atom_string_compare(a->text, b->text);
    case PL_NIL: return 0;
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
    case PL_BIGINT:
    case PL_FRACTION: return atom_eq(a->text, b->text);
    case PL_OPAQUE: return !pl_opaque_compare(a->text, b->text);
    case PL_TEXT_STRING: return atom_string_equal(a->text, b->text);
    default: abort();
    }
}

/* Of two variables the younger refers to the older. */
static inline bool bind_variable(Pl *p, Term *a, Term *b, bool occurs) {
    if (a->tag != VARIABLE || (b->tag == VARIABLE && a->id < b->id)) {
        Term *tmp = a;
        a = b;
        b = tmp;
    }
    if (occurs && b->arity && pl_contains(p, b, a))
        return false;
    PUSH(p->run.trail, p->run.trailed, p->run.trail_cap, a);
    a->ref = b;
    return true;
}

/* Both unification and standard order visit arguments left to right.
 * Memoize after a few node visits so that even shallow shared subtrees
 * cannot make a comparison expand exponentially. */
static int traverse(Pl *p, Term *a, Term *b, bool bind, bool occurs) {
    Pair local[24], *stack = local;
    size_t n = 0, cap = 24;
    PlMap seen = {0};
    ArenaMark saved;
    int result = 0;
    unsigned visits = 0;
    for (;;) {
        a = deref(a);
        b = deref(b);
        if (a != b) {
            if (bind && (a->tag == VARIABLE || b->tag == VARIABLE)) {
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
                    stack[n++] = (Pair){a, b, 0};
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
bool pl_unify(Pl *p, Term *x, Term *y, bool occurs) {
    x = deref(x);
    y = deref(y);
    if (x == y)
        return true;
    if (x->tag == VARIABLE || y->tag == VARIABLE)
        return bind_variable(p, x, y, occurs);
    if (!x->arity || !y->arity)
        return same_constructor(p, x, y);
    size_t before = p->run.trailed;
    if (!traverse(p, x, y, true, occurs))
        return true;
    undo(p, before);
    return false;
}
int pl_compare(Pl *p, Term *x, Term *y) {
    return traverse(p, x, y, false, false);
}

/* Copy graphs across lifetimes, preserving sharing and rational cycles.
 * A clause template numbers unbound cells by first occurrence. */
typedef struct {
    Term *from;
    Term **to;
} Copy;

/* Every caller fills the children. Copy the header once and leave
 * the unpublished argument vector uninitialized. */
static Term *copy_cell(Arena *pool, Term *t, bool templ) {
    Term *out = pl_raw(pool, pl_cell_bytes(t->arity));
    *out = *t;
    out->watched = false;
    out->slot_limit = 0;
    if (pl_held_leaf(t->tag)) {
        out->text = atom_deep_copy(pool, t->text);
        if (!out->text)
            pl_exhausted();
    }
    if (t->tag != VARIABLE)
        out->id = templ && !t->arity ? PL_TEMPLATE_GROUND : PL_TEMPLATE_NEW;
    if (t->tag == INTEGER) {
        Atom *held = pl_kept_atom(t);
        if (held && (held->structural_facts & ATOM_STRUCTURAL_HAS_NATIVE_HANDLE_ID)) {
            Atom *copy = atom_int_copy(pool, held);
            if (!copy) pl_exhausted();
            pl_keep_atom(out, copy);
        }
    }
    return out;
}

/* Clauses share the symbols and the empty list of the session. */
static Term *session_leaf(Pl *p, Term *t) {
    if (t->tag == FUNCTOR && !t->arity)
        return pl_shared_symbol(p, t->name);
    if (t->tag != PL_NIL)
        return NULL;
    if (!p->empty_list)
        p->empty_list = copy_cell(&p->db, t, true);
    return p->empty_list;
}

/* Two bytes select a page and a place within it. Buy each level
 * only after its plain integer copies have used at least that much
 * space. Even a sparse source has bounded overhead. A published slot
 * never changes owners, including when a predicate becomes dynamic. */
enum { INTEGER_RADIX = 256 };
struct PlIntegerPages {
    Term **page[INTEGER_RADIX];
    uint8_t uses[INTEGER_RADIX];
};

bool pl_session_integer(const Pl *p, const Term *t) {
    if (!p->integer_pages || t->tag != INTEGER || (uint64_t)t->i > UINT16_MAX)
        return false;
    Term **page = p->integer_pages->page[t->i / INTEGER_RADIX];
    return page && page[t->i % INTEGER_RADIX] == t;
}

static Term *template_integer(Pl *p, Arena *pool, Term *t) {
    if (t->tag != INTEGER || pool != &p->db || (uint64_t)t->i > UINT16_MAX)
        return NULL;
    const Atom *held = pl_kept_atom(t);
    if (held && !atom_is_plain_integer(held))
        return NULL;
    struct PlIntegerPages *pages = p->integer_pages;
    if (!pages) {
        if (p->integer_uses * sizeof(Term) < sizeof(*pages)) {
            ++p->integer_uses;
            return NULL;
        }
        pages = arena_try_alloc(pool, sizeof(*pages));
        if (!pages)
            return NULL;
        p->integer_pages = memset(pages, 0, sizeof(*pages));
    }
    unsigned high = (unsigned)t->i / INTEGER_RADIX;
    Term **page = pages->page[high];
    if (!page) {
        const size_t bytes = INTEGER_RADIX * sizeof(*page);
        if (pages->uses[high] * sizeof(Term) < bytes) {
            ++pages->uses[high];
            return NULL;
        }
        page = arena_try_alloc(pool, bytes);
        if (!page)
            return NULL;
        pages->page[high] = memset(page, 0, bytes);
    }
    Term **slot = &page[t->i % INTEGER_RADIX];
    if (!*slot)
        *slot = copy_cell(pool, t, true);
    return *slot;
}

/* An immutable path has at most one compound child at each step.
 * The other children are session constants. Equal paths in different
 * facts can therefore share syntax without identifying two positions
 * within a fact. Keep the root private for the occurrence's own atom.
 *
 * A cache slot is a suggestion, checked against both children and the
 * constructor. The cache and all its non-leaves live in the same store
 * and disappear together. No entry names a clause or a read position. */
Term *pl_copy_fact_path(Pl *p, ClauseStore *store, Term *root) {
    enum { DEPTH = 64, SLOTS = 1024 };
    Term *path[DEPTH];
    unsigned n = 0;
    for (Term *t = root; t;) {
        if (n == DEPTH || t->tag != FUNCTOR || t->arity != 2 || pl_assigning(t->name))
            return NULL;
        path[n++] = t;
        Term *next = NULL;
        for (unsigned i = 0; i < 2; ++i) {
            Term *child = deref(t->args[i]);
            if (child->arity) {
                if (next)
                    return NULL;
                next = child;
            } else if (child->tag != PL_NIL &&
                       (child->tag != FUNCTOR || pl_assigning(child->name)))
                return NULL;
        }
        t = next;
    }
    if (n < 4)
        return NULL;
    Arena *pool = &store->arena;
    if (!store->paths)
        store->paths = pl_alloc(pool, SLOTS * sizeof(*store->paths));
    Term *below = NULL;
    while (n) {
        Term *t = path[--n], *a = deref(t->args[0]), *b = deref(t->args[1]);
        a = a->arity ? below : session_leaf(p, a);
        b = b->arity ? below : session_leaf(p, b);
        if (!a || !b)
            return NULL;
        uint64_t key = ((uintptr_t)t->name >> 2) ^ ((uintptr_t)a >> 3) ^
                       ((uintptr_t)b * UINT64_C(0x9e3779b97f4a7c15));
        unsigned i = (unsigned)((key ^ (key >> 27)) * UINT64_C(0xbf58476d1ce4e5b9) >> 54);
        Term *old = store->paths[i];
        if (n && old && old->name == t->name && old->args[0] == a && old->args[1] == b) {
            below = old;
            continue;
        }
        below = copy_cell(pool, t, true);
        below->args[0] = a;
        below->args[1] = b;
        pl_finish_template(below, true, 0);
        if (n)
            store->paths[i] = below;
    }
    return below;
}

static Term *copy_graph(Pl *p, Arena *pool, Term *root, bool templ) {
    PlMap seen = {0};
    Term *result = NULL;
    ArenaMark saved = arena_mark(&p->scratch);
    Copy local[8], *todo = local;
    size_t n = 1, cap = sizeof(local) / sizeof(*local);
    uint64_t slots = 0;
    local[0] = (Copy){root, &result};
    while (n) {
        Copy work = todo[--n];
        Term *t = deref(work.from);
        if (templ && (*work.to = session_leaf(p, t)))
            continue;
        Entry *e = entry(p, &seen, t, NULL);
        if (e->value) {
            *work.to = e->value;
            continue;
        }
        /* Repeated edges of a shared graph pay for just one leaf. */
        Term *out = templ ? template_integer(p, pool, t) : NULL;
        if (!out)
            out = copy_cell(pool, t, templ);
        if (t->tag == VARIABLE)
            out->id = templ ? slots++ : ++p->serial;
        *work.to = e->value = out;
        for (unsigned i = t->arity; i > 0; i--) {
            if (n == cap)
                todo = pl_spill(todo, local, &cap, sizeof(*todo));
            todo[n++] = (Copy){t->args[i - 1], &out->args[i - 1]};
        }
    }
    if (todo != local)
        pl_drop(todo);
    arena_reset(&p->scratch, saved);
    return result;
}

Term *pl_copy(Pl *p, Arena *pool, Term *root, bool templ) {
    root = deref(root);
    if (!root->arity) {
        Term *leaf = copy_cell(pool, root, templ);
        if (root->tag == VARIABLE)
            leaf->id = templ ? 0 : ++p->serial;
        return leaf;
    }
    /* A tuple of scalars has no variable classes or compound sharing
     * to reconstruct. Preserve the usual ownership of each leaf. */
    for (unsigned i = 0; i < root->arity; ++i) {
        Term *t = deref(root->args[i]);
        if (t->tag == VARIABLE || t->arity)
            return copy_graph(p, pool, root, templ);
    }
    Term *tuple = copy_cell(pool, root, templ);
    for (unsigned i = 0; i < root->arity; ++i) {
        Term *t = deref(root->args[i]);
        Term *shared = !templ ? NULL : t->tag == INTEGER ? template_integer(p, pool, t)
                                                         : session_leaf(p, t);
        tuple->args[i] = shared ? shared : copy_cell(pool, t, templ);
    }
    return tuple;
}

/* The variables of a clause term number the slots of its frame. */
void pl_visit_slots(Pl *p, Term *term, void (*visit)(void *, uint32_t), void *context) {
    PlMap shared = {0};
    Term **todo = NULL;
    size_t n = 0, cap = 0;
    for (Term *t = term;; t = todo[--n]) {
        if (t->tag == VARIABLE)
            visit(context, (uint32_t)t->id);
        else if (t->arity && pl_template_use(t) != PL_TEMPLATE_GROUND &&
                 (pl_template_use(t) != PL_TEMPLATE_SHARED || pl_first_visit(p, &shared, t, NULL)))
            for (unsigned i = t->arity; i > 0; --i)
                PUSH_TEMP(todo, n, cap, t->args[i - 1]);
        if (!n)
            break;
    }
    pl_drop(todo);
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
/* Some errors identify the system operation underlying a public call. */
static bool names_system(Pl *p) {
    return pl_reserved(p, p->context, p->context_arity) || !strcmp(p->context, "sig_atomic") ||
           (!strcmp(p->context, "$tnot_implementation") && p->context_arity == 2) ||
           (!strcmp(p->context, "$inference_limit") && p->context_arity == 2) ||
           (!strcmp(p->context, "$depth_limit") && p->context_arity == 3) ||
           (!strcmp(p->context, "numbervars") && p->context_arity == 4);
}
bool pl_fault(Pl *p, Term *formal) {
    if (!p->error) {
        Term *context = pl_indicator(p, p->context ? p->context : "$query", p->context_arity);
        if (pl_swi(p) && p->context && names_system(p))
            /* SWI-Prolog names length/2 without its module. */
            context = binary(p, "context",
                             strcmp(p->context, "length")
                                 ? binary(p, ":", atom(p, "system"), context)
                                 : context,
                             variable(p));
        else if (pl_swi(p))
            context = p->context ? binary(p, "context", context, variable(p)) : variable(p);
        p->error = binary(p, "error", formal, context);
    }
    return false;
}
bool pl_error(Pl *p, Name what, Name reason, Term *item) {
    Term *formal = item     ? binary(p, what, atom(p, reason), item)
                   : reason ? unary(p, what, atom(p, reason))
                            : atom(p, what);
    return pl_fault(p, formal);
}
bool pl_permission_term(Pl *p, Term *operation, Name type, Term *t) {
    Term *e = functor(p, "permission_error", 3);
    e->args[0] = operation;
    e->args[1] = atom(p, type);
    e->args[2] = t;
    return pl_fault(p, e);
}
bool pl_permission(Pl *p, Name operation, Name type, Term *t) {
    return pl_permission_term(p, atom(p, operation), type, t);
}
bool pl_flag_overflow(Pl *p, Term *value) {
    return pl_fault(p, unary(p, "representation_error", unary(p, "int64_t", value)));
}
bool pl_uninstantiation(Pl *p, Term *x) {
    return pl_fault(p, unary(p, "uninstantiation_error", x));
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
