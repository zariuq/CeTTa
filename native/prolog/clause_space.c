#include <assert.h>
#include "internal.h"
#include "atoms.h"
#include "space.h"
#include "space_order.h"

/* A clause space is a plan over CeTTa's insertion-ordered log. Its order
 * tree maps the surviving birth serials to the log's logical positions.
 * Only live serials have slots. A reference never contains a position. */
typedef union {
    Clause *compiled;
    uint32_t next;
} Position;
struct PlSpace {
    Space log;
    CettaOrder births;
    Clause *latest;
    uint64_t published;
    Position *positions;
    uint32_t allocated, unused;
    SymbolId rule, placeholder;
    VarId *variables;
    size_t count, capacity;
};

static bool by_birth(void *context, uint32_t a, uint32_t b, int *order) {
    Position *rows = context;
    uint64_t x = rows[a].compiled->born, y = rows[b].compiled->born;
    *order = (x > y) - (x < y);
    return true;
}
typedef struct {
    PlSpace *space;
    uint64_t birth;
} Seek;
static bool compare_birth(void *context, uint32_t a, int *order) {
    Seek *key = context;
    uint64_t found = key->space->positions[a].compiled->born;
    *order = (found > key->birth) - (found < key->birth);
    return true;
}
static uint32_t locate(PlSpace *space, uint64_t birth) {
    Seek key = {space, birth};
    uint32_t slot;
    if (!cetta_order_lower_bound(&space->births, compare_birth, &key, &slot) ||
        slot == CETTA_ORDER_NONE || space->positions[slot].compiled->born != birth)
        return CETTA_ORDER_NONE;
    return slot;
}
Clause *pl_live(Pl *p, uint64_t birth) {
    Clause *latest = p->space->latest;
    if (latest && latest->born == birth)
        return latest;
    uint32_t index = locate(p->space, birth);
    return index == CETTA_ORDER_NONE ? NULL : p->space->positions[index].compiled;
}
void pl_relocate(Pl *p, Clause *fresh) {
    if (p->space->latest && p->space->latest->born == fresh->born) {
        p->space->latest = fresh;
        return;
    }
    uint32_t i = locate(p->space, fresh->born);
    assert(i != CETTA_ORDER_NONE);
    p->space->positions[i].compiled = fresh;
}
static void open_log(Space *s) {
    s->kind = SPACE_KIND_QUEUE;
    space_set_strict(s, true);
}
bool pl_space_new(Pl *p) {
    PlSpace *space = calloc(1, sizeof(*space));
    if (!space)
        return false;
    if (!space_try_init_with_universe(&space->log, cetta_term_domain_universe(p->domain))) {
        free(space);
        return false;
    }
    open_log(&space->log);
    cetta_order_init(&space->births);
    space->unused = CETTA_ORDER_NONE;
    p->space = space;
    space->rule = symbol_try_intern_cstr(p->symbols, ":-");
    space->placeholder = symbol_try_intern_cstr(p->symbols, "_");
    return space->rule && space->placeholder;
}
void pl_space_free(Pl *p) {
    PlSpace *s = p->space;
    if (!s)
        return;
    space_free(&s->log);
    cetta_order_free(&s->births);
    free(s->positions);
    free(s->variables);
    free(s);
}

static AtomId checked(AtomId id) {
    if (id == CETTA_ATOM_ID_NONE)
        pl_exhausted();
    return id;
}
static AtomId symbol(Pl *p, Name name) {
    return checked(tu_intern_symbol(cetta_term_domain_universe(p->domain),
                                    pl_spelling_id(p->symbols, &p->scratch, name)));
}
static VarId slot_id(Pl *p, size_t slot) {
    PlSpace *s = p->space;
    while (slot >= s->count)
        PUSH(s->variables, s->count, s->capacity, fresh_var_id());
    return s->variables[slot];
}
static AtomId leaf(Pl *p, Term *t) {
    TermUniverse *u = cetta_term_domain_universe(p->domain);
    switch (pl_tag(t)) {
    case INTEGER: return checked(tu_intern_int(u, pl_i64(t)));
    case REAL: return checked(tu_intern_float(u, pl_f64(t)));
    case PL_TEXT_STRING: {
        Atom *text = pl_string_value(t);
        return checked(tu_intern_string_n(u, text->ground.sval, atom_string_len(text)));
    }
    case VARIABLE: {
        /* Template variables are lexical slots. An activation supplies a
         * separate frame even when two occurrences share this syntax. */
        return checked(tu_intern_var(u, p->space->placeholder, slot_id(p, pl_variable_id(t))));
    }
    case FUNCTOR: return symbol(p, pl_name(t));
    default: abort();
    }
}
/* Store a shared open clause once, without temporary Atom trees. The
 * arena holds just the postorder traversal. No host stack depth limit
 * is imposed on list spines or shared subtrees. */
static AtomId store_term(Pl *p, Term *root, PlMap *seen) {
    TermUniverse *u = cetta_term_domain_universe(p->domain);
    if (!pl_arity(root))
        return leaf(p, root);
    typedef struct Work {
        struct Work *parent;
        Term *t;
        unsigned next;
        AtomId ids[];
    } Work;
    Work *top = NULL;
    Term *t = root;
    AtomId result = CETTA_ATOM_ID_NONE;
    for (;;) {
        if (!pl_arity(t))
            result = leaf(p, t);
        else {
            AtomId *known = pl_lookup(seen, t);
            if (known)
                result = *known;
            else {
                Work *item =
                    pl_raw(&p->scratch, sizeof(*item) + (pl_arity(t) + 1u) * sizeof(AtomId));
                item->t = t;
                item->next = 1;
                item->ids[0] = symbol(p, pl_name(t));
                item->parent = top;
                top = item;
                t = raw_arg(t, 0);
                continue;
            }
        }
        while (top) {
            top->ids[top->next++] = result;
            if (top->next <= pl_arity(top->t)) {
                t = raw_arg(top->t, top->next - 1);
                break;
            }
            result = checked(tu_expr_from_ids(u, top->ids, top->next));
            top->ids[0] = result;
            pl_remember(p, seen, top->t, top->ids);
            top = top->parent;
        }
        if (!top)
            return result;
    }
}
/* A pinned posting can outlive erasure. In that case the immutable
 * clause is still in the cursor's epoch, even after its position in
 * the public log has gone away. */
static AtomId head_id(Pl *p, Clause *c) {
    PlSpace *s = p->space;
    TermUniverse *u = cetta_term_domain_universe(p->domain);
    if (c->born <= s->published && c->died == UINT64_MAX) {
        uint32_t slot = locate(s, c->born);
        assert(slot != CETTA_ORDER_NONE);
        CETTA_SCOPED_SPACE_OBSERVE(read, &s->log);
        CettaIndex at = cetta_order_rank(&s->births, slot);
        return tu_child(u, space_get_atom_id_at64(&s->log, at), 1);
    }
    if (c->syntax)
        return checked(term_universe_store_atom_id(u, NULL, c->syntax));
    ArenaMark mark = arena_mark(&p->scratch);
    PlMap seen = {0};
    AtomId id = store_term(p, c->head, &seen);
    arena_reset(&p->scratch, mark);
    return id;
}
Atom *pl_clause_head(Pl *p, Clause *c, Arena *dst) {
    if (c->syntax)
        return c->syntax;
    if (!c->slots) {
        /* Cache a short closed expression with the occurrence that owns
         * it. Never install a reference from an old epoch into a new one. */
        bool active = !c->owner->dynamic || p->borrowed_epoch == p->clauses->epoch;
        Arena *pool = !active ? dst : c->owner->dynamic ? &p->clauses->arena : &p->db;
        ArenaMark begin = arena_mark(pool);
        Atom *direct = pl_ground_view(pool, c->head);
        if (direct) {
            if (active)
                c->syntax = direct;
            return direct;
        }
        arena_reset(pool, begin);
    }
    return term_universe_copy_atom(cetta_term_domain_universe(p->domain), dst, head_id(p, c));
}
static AtomId syntax(Pl *p, Clause *c) {
    ArenaMark mark = arena_mark(&p->scratch);
    TermUniverse *u = cetta_term_domain_universe(p->domain);
    PlMap seen = {0};
    AtomId rule[] = {checked(tu_intern_symbol(u, p->space->rule)),
                     c->syntax ? checked(term_universe_store_atom_id(u, NULL, c->syntax))
                               : store_term(p, c->head, &seen),
                     store_term(p, c->code->term, &seen)};
    AtomId id = checked(tu_expr_from_ids(u, rule, 3));
    arena_reset(&p->scratch, mark);
    return id;
}
static bool append(PlSpace *s, AtomId value) {
    CETTA_SCOPED_SPACE_WRITE(write, &s->log);
    return space_add_atom_ids_batch(&s->log, &value, 1);
}
static void index_latest(PlSpace *s);
/* The Space owns the id of each observed row. Since the pending suffix
 * is in insertion order, removing a pending row leaves every published
 * position intact. Advancing the frontier after each successful append
 * also makes retry after an allocation refusal idempotent. */
static void pl_space_sync(Pl *p) {
    PlSpace *s = p->space;
    index_latest(s);
    Seek key = {s, s->published + 1};
    uint32_t slot;
    if (!cetta_order_lower_bound(&s->births, compare_birth, &key, &slot))
        pl_exhausted();
    while (slot != CETTA_ORDER_NONE) {
        Clause *c = s->positions[slot].compiled;
        if (!append(s, syntax(p, c)))
            pl_exhausted();
        s->published = c->born;
        slot = cetta_order_next(&s->births, slot);
    }
}
/* The greatest live birth has a known rank. Keep it in the append
 * slot until a successor or a physical read needs its position. An
 * assert followed by an erase then leaves the order tree untouched. */
void pl_publish(Pl *p, Clause *c) {
    PlSpace *s = p->space;
    index_latest(s);
    s->latest = c;
}
static void index_latest(PlSpace *s) {
    Clause *c = s->latest;
    if (!c)
        return;
    uint32_t slot = s->unused;
    if (slot == CETTA_ORDER_NONE) {
        slot = s->births.count;
        if (slot == s->allocated) {
            if (!cetta_order_reserve(&s->births, (uint64_t)slot + 1))
                pl_exhausted();
            Position *grown = realloc(s->positions, sizeof(*grown) * s->births.cap);
            if (!grown)
                pl_exhausted();
            s->positions = grown;
            s->allocated = s->births.cap;
        }
    }
    if (s->unused != CETTA_ORDER_NONE)
        s->unused = s->positions[slot].next;
    s->positions[slot].compiled = c;
    /* The new occurrence joins the unobserved suffix. Exporting it to the
     * universe is demand-driven. A retracted, never inspected occurrence
     * needs no second copy of its immutable syntax. */
    bool inserted = cetta_order_insert(&s->births, slot, by_birth, s->positions);
    assert(inserted);
    (void)inserted;
    s->latest = NULL;
}
static bool erase_position(Space *log, CettaIndex at) {
    CETTA_SCOPED_SPACE_WRITE(write, log);
    if (space_remove_logical_positions(log, &at, 1))
        return true;
    CettaCount count = space_length64(log), removed = 0;
    if (at >= count)
        return false;
    uint8_t *mask = calloc(count, sizeof(*mask));
    if (!mask)
        return false;
    mask[at] = 1;
    bool ok = space_remove_occurrence_mask_stable(log, mask, count, &removed);
    free(mask);
    return ok && removed == 1;
}
void pl_unpublish(Pl *p, Clause *c) {
    PlSpace *s = p->space;
    if (s->latest == c) {
        s->latest = NULL;
        return;
    }
    uint32_t slot = locate(s, c->born);
    assert(slot != CETTA_ORDER_NONE && s->positions[slot].compiled == c);
    if (c->born <= s->published) {
        CettaTermDomainScope scope = {0};
        if (g_symbols != p->symbols && !cetta_term_domain_enter(p->domain, &scope))
            pl_exhausted();
        bool erased = erase_position(&s->log, cetta_order_rank(&s->births, slot));
        cetta_term_domain_leave(&scope);
        if (!erased)
            pl_exhausted();
    }
    cetta_order_remove(&s->births, slot);
    s->positions[slot].next = s->unused;
    s->unused = slot;
}

uint64_t pl_space_identity(Pl *p) {
    return space_instance_id(&p->space->log);
}
bool cetta_prolog_erase(Pl *p, PlClauseRef ref) {
    if (!p || p->halt || ref.space != pl_space_identity(p))
        return false;
    Clause *c = pl_live(p, ref.birth);
    if (!c || !c->owner->dynamic)
        return false;
    PlGuard guard;
    pl_enter(p, &guard);
    if (setjmp(guard.jump)) {
        pl_leave(&guard);
        return false;
    }
    pl_retire(p, c, ++p->generation);
    pl_leave(&guard);
    return true;
}

struct PlClauseView {
    CettaTermDomain *domain;
    Space rows;
    PlClauseRef refs[];
};

static bool synchronize(Pl *p) {
    PlGuard guard;
    pl_enter(p, &guard);
    ArenaMark mark = arena_mark(&p->scratch);
    if (setjmp(guard.jump)) {
        arena_reset(&p->scratch, mark);
        pl_leave(&guard);
        return false;
    }
    pl_space_sync(p);
    pl_leave(&guard);
    return true;
}
static bool visible(PlSpace *s, uint32_t slot, PlClauseAccess access) {
    return access == PL_PROGRAM_CLAUSES || s->positions[slot].compiled->owner->dynamic;
}

/* Order the pinned occurrences by the end requested at insertion. A
 * snapshot stores ids and references only. The domain owns the terms. */
static bool project(PlSpace *s, PlClauseAccess access, Space *rows, PlClauseRef *refs) {
    CETTA_SCOPED_SPACE_OBSERVE(read, &s->log);
    uint32_t n = s->births.count;
    if (!n)
        return true;
    CettaIndex *positions = malloc(sizeof(*positions) * n);
    if (!positions)
        return false;
    uint32_t count = 0, middle = 0, index = 0;
    for (uint32_t slot = cetta_order_least(&s->births); slot != CETTA_ORDER_NONE;
         slot = cetta_order_next(&s->births, slot), index++) {
        if (visible(s, slot, access)) {
            positions[count++] = index;
            if (s->positions[slot].compiled->order < 0)
                middle++;
        }
    }
    if (!count) {
        free(positions);
        return true;
    }
    SpaceOccurrenceCursor cursor;
    if (!space_occurrence_cursor_init_positions(&s->log, positions, count, &cursor))
        return false;
    AtomId *ids = malloc(sizeof(*ids) * count);
    bool ok = ids != NULL;
    uint32_t front = middle, back = middle;
    for (uint32_t slot = cetta_order_least(&s->births); ok && slot != CETTA_ORDER_NONE;
         slot = cetta_order_next(&s->births, slot)) {
        if (!visible(s, slot, access))
            continue;
        Clause *c = s->positions[slot].compiled;
        uint32_t at = c->order < 0 ? --front : back++;
        if (refs)
            refs[at] = (PlClauseRef){space_instance_id(&s->log), c->born};
        ok = space_occurrence_cursor_next_id(&cursor, NULL, &ids[at]) ==
             SPACE_OCCURRENCE_CURSOR_ITEM;
    }
    if (ok)
        ok = space_add_atom_ids_batch(rows, ids, count);
    free(ids);
    space_occurrence_cursor_release(&cursor);
    return ok;
}

/* Materialize only the predicate needed for residual discrimination.
 * Duplicate occurrences still have separate positions in this Space. */
bool pl_fact_rows(Pl *p, Pred *pred, Space *dst) {
    open_log(dst);
    PlGuard guard;
    pl_enter(p, &guard);
    ArenaMark mark = arena_mark(&p->scratch);
    if (setjmp(guard.jump)) {
        arena_reset(&p->scratch, mark);
        pl_leave(&guard);
        return false;
    }
    AtomId *ids = pl_raw(&p->scratch, sizeof(*ids) * pred->all.count);
    Cursor rows = {.exact = pred->all.first, .generation = p->generation};
    size_t count = 0;
    Clause *c;
    while ((c = pl_take(&rows)))
        ids[count++] = checked(head_id(p, c));
    bool ok = !count || space_add_atom_ids_batch(dst, ids, count);
    arena_reset(&p->scratch, mark);
    pl_leave(&guard);
    return ok;
}

bool pl_public_rows(Pl *p, Space *dst) {
    if (!dst || g_symbols != p->symbols ||
        dst->native.universe != cetta_term_domain_universe(p->domain) || space_length64(dst) ||
        !synchronize(p))
        return false;
    open_log(dst);
    return project(p->space, PL_PUBLIC_CLAUSES, dst, NULL);
}

PlClauseView *cetta_prolog_clauses(Pl *p, PlClauseAccess access) {
    if (!p || (access != PL_PROGRAM_CLAUSES && access != PL_PUBLIC_CLAUSES))
        return NULL;
    CettaTermDomainScope scope = {0};
    if (!cetta_term_domain_enter(p->domain, &scope))
        return NULL;
    PlClauseView *view = NULL;
    size_t count = (size_t)p->space->births.count + (p->space->latest != NULL);
    if (count <= (SIZE_MAX - sizeof(*view)) / sizeof(PlClauseRef) && synchronize(p)) {
        view = malloc(sizeof(*view) + count * sizeof(PlClauseRef));
        if (view &&
            !space_try_init_with_universe(&view->rows, cetta_term_domain_universe(p->domain))) {
            free(view);
            view = NULL;
        }
        if (view) {
            open_log(&view->rows);
            if (!project(p->space, access, &view->rows, view->refs) ||
                !cetta_term_domain_retain(p->domain)) {
                space_free(&view->rows);
                free(view);
                view = NULL;
            } else
                view->domain = p->domain;
        }
    }
    cetta_term_domain_leave(&scope);
    return view;
}
const Space *cetta_prolog_clause_space(const PlClauseView *view) {
    return view ? &view->rows : NULL;
}
bool cetta_prolog_clause_ref(const PlClauseView *view, CettaIndex index, PlClauseRef *ref) {
    if (!view || !ref || index >= space_length64(&view->rows))
        return false;
    *ref = view->refs[index];
    return true;
}
Atom *cetta_prolog_clause_instance(const PlClauseView *view, CettaIndex index, Arena *dst) {
    if (!view || !dst || g_symbols != cetta_term_domain_symbols(view->domain) ||
        index >= space_length64(&view->rows))
        return NULL;
    TermUniverse *u = cetta_term_domain_universe(view->domain);
    AtomId id = space_get_atom_id_at64(&view->rows, index);
    if (!tu_has_vars(u, id))
        return term_universe_copy_atom(u, dst, id);
    CettaFrameIdentity frame;
    if (!cetta_frame_identity_acquire(&frame))
        return NULL;
    Atom *term = arena_retain_frame_identity(dst, frame)
                     ? term_universe_copy_atom_epoch(u, dst, id, frame)
                     : NULL;
    cetta_frame_identity_release(frame);
    return term;
}
void cetta_prolog_clauses_free(PlClauseView *view) {
    if (view) {
        space_free(&view->rows);
        cetta_term_domain_release(view->domain);
        free(view);
    }
}
