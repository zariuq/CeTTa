#include <assert.h>
#include <stdatomic.h>
#include "activation.h"
#include "atoms.h"
#include "space.h"
#include "space_marks.h"

/* Birth order is append-only. A read of physical syntax asks for the
 * surviving rank in the same way as any other native Space. Predicate
 * order (including front insertions) belongs to its separate postings. */
typedef struct {
    uint64_t birth;
    Clause *compiled;
} Position;
typedef struct Reference Reference;
static void trim_references(PlSpace *, bool);
struct PlSpace {
    Space log;
    Clause *latest;
    uint64_t published;
    bool dirty;
    Position *positions;
    uint32_t length, live, capacity;
    uint64_t *marks;
    CettaIndex *tree, covered;
    SymbolId rule, placeholder;
    VarId *variables;
    size_t count, variable_capacity;
    Reference *references;
    size_t held, review;
    bool saved;
};

/* A birth can skip generations. The common dense prefix needs no search. */
static uint32_t lower_birth(const PlSpace *s, uint64_t birth) {
    uint32_t lo = 0, hi = s->length;
    if (birth && birth <= hi && s->positions[birth - 1].birth == birth)
        return (uint32_t)birth - 1;
    while (lo < hi) {
        uint32_t i = lo + (hi - lo) / 2;
        if (s->positions[i].birth < birth)
            lo = i + 1;
        else
            hi = i;
    }
    return lo;
}
static uint32_t locate(const PlSpace *s, uint64_t birth) {
    uint32_t i = lower_birth(s, birth);
    return i < s->length && s->positions[i].birth == birth && s->positions[i].compiled
               ? i : UINT32_MAX;
}
static CettaIndex position_rank(const PlSpace *s, uint32_t i) {
    return i < s->covered ? space_marks_live_before(s->marks, s->tree, i)
                          : i - (s->length - s->live);
}
Clause *pl_live(Pl *p, uint64_t birth) {
    Clause *latest = p->space->latest;
    if (latest && latest->born == birth)
        return latest;
    uint32_t index = locate(p->space, birth);
    return index == UINT32_MAX ? NULL : p->space->positions[index].compiled;
}
void pl_relocate(Pl *p, Clause *fresh) {
    if (p->space->latest && p->space->latest->born == fresh->born) {
        p->space->latest = fresh;
        return;
    }
    uint32_t i = locate(p->space, fresh->born);
    assert(i != UINT32_MAX);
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
    p->space = space;
    space->rule = symbol_try_intern_cstr(p->symbols, ":-");
    space->placeholder = symbol_try_intern_cstr(p->symbols, "_");
    return space->rule && space->placeholder;
}
void pl_space_free(Pl *p) {
    PlSpace *s = p->space;
    if (!s)
        return;
    trim_references(s, true);
    space_free(&s->log);
    free(s->marks);
    free(s->tree);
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
                                    pl_name_symbol(p, name)));
}
static VarId slot_id(Pl *p, size_t slot) {
    PlSpace *s = p->space;
    while (slot >= s->count)
        PUSH(s->variables, s->count, s->variable_capacity, fresh_var_id());
    return s->variables[slot];
}
static AtomId leaf(Pl *p, Term *t) {
    TermUniverse *u = cetta_term_domain_universe(p->domain);
    switch (pl_tag(t)) {
    case INTEGER: return checked(tu_intern_int(u, pl_i64(t)));
    case REAL: return checked(tu_intern_float(u, pl_f64(t)));
    case PL_NIL: {
        AtomId id = checked(tu_intern_symbol(u, p->lists.nil));
        return checked(tu_expr_from_ids(u, &id, 1));
    }
    case PL_NULLARY: {
        AtomId id = symbol(p, pl_name(t));
        return checked(tu_expr_from_ids(u, &id, 1));
    }
    case PL_BIGINT: return checked(tu_intern_bigint(u, pl_big_text(t)));
    case PL_FRACTION: return checked(tu_intern_rational(u, pl_big_text(t)));
    case PL_TEXT_STRING: {
        Atom *text = pl_leaf_atom(t);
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
static SymbolId neck_symbol(Pl *p, const Clause *c) {
    return c->neck == PL_UNIFIES ? p->space->rule
                                 : pl_name_symbol(p, intern(p, pl_neck_names[c->neck]));
}
/* Structural references have a lifetime, but no portable scalar
 * encoding. Store their whole containing expression through the
 * universe's owned-value path. Head and body still share one frame. */
static AtomId retained_syntax(Pl *p, Clause *c, bool full) {
    Arena *a = &p->scratch;
    ArenaMark saved = arena_mark(a);
    PlFrame *f = pl_alloc(a, sizeof(*f) + c->slots * sizeof(Atom *));
    f->count = c->slots;
    for (uint32_t i = 0; i < c->slots; i++)
        if (!(f->slots[i] = atom_var_with_id(a, "_", slot_id(p, i))))
            pl_exhausted();
    Atom *term = pl_frame_atom(p, a, c->head, f);
    if (full) {
        if (c->owner->module)
            term = atom_expr3(a, atom_symbol(a, ":"), atom_symbol(a, c->owner->module), term);
        Atom *body = pl_frame_atom(p, a, c->body, f);
        if (!term || !body)
            pl_exhausted();
        term = atom_expr3(a, atom_symbol_id(a, neck_symbol(p, c)), term, body);
    }
    AtomId id =
        checked(term_universe_store_atom_id(cetta_term_domain_universe(p->domain), NULL, term));
    arena_reset(a, saved);
    return id;
}
/* A pinned posting can outlive erasure. In that case the immutable
 * clause is still in the cursor's epoch, even after its position in
 * the public log has gone away. */
static AtomId head_id(Pl *p, Clause *c) {
    if (c->has_reference)
        return retained_syntax(p, c, false);
    PlSpace *s = p->space;
    TermUniverse *u = cetta_term_domain_universe(p->domain);
    if (c->born <= s->published && c->died == UINT64_MAX) {
        uint32_t slot = locate(s, c->born);
        assert(slot != UINT32_MAX);
        CETTA_SCOPED_SPACE_OBSERVE(read, &s->log);
        CettaIndex at = position_rank(s, slot);
        AtomId head = tu_child(u, space_get_atom_id_at64(&s->log, at), 1);
        return c->owner->module ? tu_child(u, head, 2) : head;
    }
    ArenaMark mark = arena_mark(&p->scratch);
    PlMap seen = {0};
    AtomId id = store_term(p, c->head, &seen);
    arena_reset(&p->scratch, mark);
    return id;
}
/* The head of a clause that has no variables in it. It stays with the
 * occurrence that owns it. Never install a reference from an old epoch into a
 * new one: there it goes to DST. */
Atom *pl_clause_head(Pl *p, Clause *c, Arena *dst) {
    Atom *head = pl_kept_atom(c->head);
    if (head)
        return head;
    if (c->owner->movable && p->borrowed_epoch != p->clauses->epoch)
        return pl_frame_atom(p, dst, c->head, &(PlFrame){0});
    Arena *home = c->owner->movable ? &p->clauses->arena : &p->db;
    size_t before = home->live_bytes;
    if (c->shared_path) {
        /* Two clauses with the same syntax still supply separate
         * compounds. Only the private root can cache their image. */
        head = pl_frame_atom(p, home, c->head, NULL);
        pl_keep_atom(c->head, head);
    } else
        head = pl_closed_atom(p, home, c->head);
    size_t grown = home->live_bytes - before;
    c->bytes += grown;
    if (c->died != UINT64_MAX)
        p->retired_bytes += grown;
    return head;
}
static AtomId syntax(Pl *p, Clause *c) {
    if (c->has_reference)
        return retained_syntax(p, c, true);
    ArenaMark mark = arena_mark(&p->scratch);
    TermUniverse *u = cetta_term_domain_universe(p->domain);
    PlMap seen = {0};
    AtomId rule[] = {checked(tu_intern_symbol(u, neck_symbol(p, c))),
                     store_term(p, c->head, &seen), store_term(p, c->body, &seen)};
    if (c->owner->module) {
        AtomId qualified[] = {symbol(p, intern(p, ":")), symbol(p, c->owner->module), rule[1]};
        rule[1] = checked(tu_expr_from_ids(u, qualified, 3));
    }
    AtomId id = checked(tu_expr_from_ids(u, rule, 3));
    arena_reset(&p->scratch, mark);
    return id;
}
static bool append(PlSpace *s, AtomId value) {
    CETTA_SCOPED_SPACE_WRITE(write, &s->log);
    return space_add_atom_ids_batch(&s->log, &value, 1);
}
/* A cursor pins a posting link and a reference retains a birth, never a
 * position in this vector. Packing preserves ranks and all borrowed data. */
static void pack(PlSpace *s) {
    if (s->live > s->length / 2 || s->live == s->length)
        return;
    uint32_t j = 0;
    for (uint32_t i = 0; i < s->length; ++i)
        if (s->positions[i].compiled)
            s->positions[j++] = s->positions[i];
    assert(j == s->live);
    s->length = j;
    memset(s->marks, 0, ((s->covered + 63u) >> 6) * sizeof(*s->marks));
    s->covered = 0;
}

static void index_latest(PlSpace *s) {
    Clause *c = s->latest;
    if (!c)
        return;
    if (s->length == s->capacity) {
        pack(s);
        if (s->length == s->capacity) {
            uint64_t n = s->length ? (uint64_t)s->length * 2 : 64;
            if (n > UINT32_MAX || n > SIZE_MAX / sizeof(Position))
                pl_exhausted();
            size_t words = n >> 6, old = s->capacity >> 6;
            uint64_t *bits = realloc(s->marks, words * sizeof(*bits));
            if (!bits)
                pl_exhausted();
            s->marks = bits;
            memset(bits + old, 0, (words - old) * sizeof(*bits));
            CettaIndex *tree = realloc(s->tree, (words + 1) * sizeof(*tree));
            if (!tree)
                pl_exhausted();
            s->tree = tree;
            Position *grown = realloc(s->positions, n * sizeof(*grown));
            if (!grown)
                pl_exhausted();
            s->positions = grown;
            s->capacity = n;
        }
    }
    s->positions[s->length++] = (Position){c->born, c};
    s->live++;
    s->latest = NULL;
}

/* The Space owns observed syntax. Publishing one birth at a time
 * preserves the prefix if an allocation fails midway through a read. */
static void pl_space_sync(Pl *p) {
    pl_flush_retired(p);
    PlSpace *s = p->space;
    index_latest(s);
    pack(s);
    for (uint32_t i = lower_birth(s, s->published + 1); i < s->length; ++i) {
        Clause *c = s->positions[i].compiled;
        if (!c)
            continue;
        if (!append(s, syntax(p, c)))
            pl_exhausted();
        s->published = c->born;
    }
}
void pl_publish(Pl *p, Clause *c) {
    PlSpace *s = p->space;
    index_latest(s);
    s->latest = c;
}
void pl_unpublish(Pl *p, Clause *c) {
    PlSpace *s = p->space;
    if (s->latest == c) {
        s->latest = NULL;
        return;
    }
    uint32_t slot = locate(s, c->born);
    assert(slot != UINT32_MAX && s->positions[slot].compiled == c);
    if (c->born <= s->published) {
        CettaTermDomainScope scope = {0};
        if (g_symbols != p->symbols && !cetta_term_domain_enter(p->domain, &scope))
            pl_exhausted();
        bool erased = space_erase_position(&s->log, position_rank(s, slot));
        cetta_term_domain_leave(&scope);
        if (!erased)
            pl_exhausted();
    }
    space_marks_erase(s->marks, s->tree, &s->covered, slot);
    s->positions[slot].compiled = NULL;
    --s->live;
}

/* Observed rows can require storage to remove. Settle visibility
 * immediately and defer that work until a physical read or relocation.
 * Deferred rows still own their positions until removal succeeds. */
void pl_publish_retirement(Pl *p, Clause *c) {
    if (!p->transactions && c->born > p->space->published)
        pl_unpublish(p, c);
    else
        p->space->dirty = true;
}
void pl_flush_retired(Pl *p) {
    PlSpace *s = p->space;
    if (!s->dirty || p->transactions)
        return;
    /* The pending insertion belongs to the log even before it acquires
     * a position. A transaction can retire it without another insertion
     * or read to index it before the clause store is rebuilt. */
    if (s->latest && s->latest->died != UINT64_MAX)
        pl_unpublish(p, s->latest);
    for (uint32_t slot = 0; slot < s->length; ++slot) {
        Clause *c = s->positions[slot].compiled;
        if (c && c->died != UINT64_MAX)
            pl_unpublish(p, c);
    }
    s->dirty = false;
}

uint64_t pl_space_identity(Pl *p) {
    return space_instance_id(&p->space->log);
}
/* A reference is the same (space, birth) pair used by the embedding
 * API. Its lexical form is opaque. It can be copied into an answer
 * or another clause without keeping a clause arena or session alive. */
struct Reference {
    PlOpaque is; /* its number is the birth of the clause */
    /* Only the originating session can inspect these fields. The
     * predicate and source site live in that session's dictionary,
     * independent of the lifetime of the executable clause. */
    const Pred *owner;
    const PlSourceSite *source;
    Name context;
    size_t bytes;
    bool fact, record;
    Reference *next;
    Clause *syntax;
};
void pl_opaque_retain(void *v) {
    atomic_fetch_add_explicit(&((PlOpaque *)v)->holds, 1, memory_order_relaxed);
}
bool pl_opaque_let_go(void *v) {
    return atomic_fetch_sub_explicit(&((PlOpaque *)v)->holds, 1, memory_order_acq_rel) == 1;
}
void pl_opaque_release(void *v) {
    if (pl_opaque_let_go(v))
        free(v);
}
int pl_opaque_order(const void *x, const void *y) {
    const PlOpaque *a = x, *b = y;
    if (a->space != b->space)
        return a->space < b->space ? -1 : 1;
    return (a->id > b->id) - (a->id < b->id);
}
bool pl_opaque_equal(const void *x, const void *y) {
    return pl_opaque_order(x, y) == 0;
}
uint64_t pl_opaque_hash(const void *x) {
    const PlOpaque *a = x;
    return a->space * UINT64_C(0x9e3779b97f4a7c15) + a->id;
}
Atom *pl_opaque_atom(Pl *p, Arena *arena, const CettaStructuralClass *type, size_t size,
                     uint64_t id) {
    PlOpaque *x = calloc(1, size);
    if (!x)
        pl_exhausted();
    x->type = type;
    x->space = pl_space_identity(p);
    x->id = id;
    atomic_init(&x->holds, 1);
    Atom *a = atom_structural(arena, x);
    pl_opaque_release(x);
    if (!a)
        pl_exhausted();
    return a;
}
/* A record is a clause of the library that keeps them. */
static size_t ref_display(const void *x, char *out, size_t cap) {
    const Reference *r = x;
    return (size_t)snprintf(out, cap, "<%s>(0x%" PRIx64 ")", r->record ? "record" : "clause",
                            r->is.id);
}
static Atom *ref_inspect(const void *x, Arena *arena) {
    (void)x;
    return atom_symbol(arena, "PrologClauseReference");
}
static size_t ref_bytes(const void *x) {
    (void)x;
    return sizeof(Reference);
}
/* Records come after clauses. */
static int ref_order(const void *x, const void *y) {
    int a = ((const Reference *)x)->record, b = ((const Reference *)y)->record;
    return a != b ? a - b : pl_opaque_order(x, y);
}
static const CettaStructuralClass reference_type = {"PrologClauseReference",
                                                    pl_opaque_retain,
                                                    pl_opaque_release,
                                                    pl_opaque_equal,
                                                    ref_order,
                                                    pl_opaque_hash,
                                                    ref_display,
                                                    ref_inspect,
                                                    ref_bytes};
bool pl_is_reference(const Atom *a) {
    return atom_is_structural(a) && cetta_structural_class(a->ground.ptr) == &reference_type;
}
/* One share per issued reference belongs to the Space. That keeps
 * the relocation list valid across releases by other clients. Drop
 * lone shares before copying. Between collections also trim on
 * geometric growth, so repeatedly inspecting one row stays bounded. */
static void trim_references(PlSpace *s, bool all) {
    for (Reference **at = &s->references; *at;) {
        Reference *r = *at;
        if (all || atomic_load_explicit(&r->is.holds, memory_order_acquire) == 1) {
            *at = r->next;
            --s->held;
            pl_opaque_release(r);
        } else
            at = &r->next;
    }
    s->review = s->held <= (SIZE_MAX - 256) / 2 ? s->held * 2 + 256 : SIZE_MAX;
}

/* Only the two terms are required for an erased clause. Their
 * variables share a single renaming. No instruction or posting from
 * the retired store belongs to the new one. */
static Clause *save_syntax(Pl *p, Arena *pool, const Clause *c) {
    PlLocalClause *saved = pl_alloc(pool, sizeof(*saved));
    ArenaMark mark = arena_mark(p->heap);
    Term *pair = pl_copy(p, pool, binary(p, ":-", c->head, c->body), true);
    arena_reset(p->heap, mark);
    saved->row.head = raw_arg(pair, 0);
    saved->row.body = raw_arg(pair, 1);
    saved->row.slots = c->slots;
    saved->row.owner = c->owner;
    saved->row.local = c->local;
    if (c->local)
        saved->scope = ((const PlLocalClause *)c)->scope;
    return &saved->row;
}

bool pl_saved_syntax(const Pl *p) {
    return p->space && p->space->saved;
}

/* The index still designates the old store. Several references to
 * the same retired row require only one copy. A refusal here leaves
 * every externally held reference pointing to its original syntax. */
void pl_copy_references(Pl *p, Arena *pool, PlMap *saved) {
    trim_references(p->space, false);
    for (Reference *r = p->space->references; r; r = r->next)
        if (!pl_live(p, r->is.id) && !pl_lookup(saved, r->syntax))
            pl_remember(p, saved, r->syntax, save_syntax(p, pool, r->syntax));
}

/* All allocations have succeeded and the new live positions are
 * installed. Only now may a reference start reading the new store. */
void pl_move_references(Pl *p, PlMap *saved) {
    p->space->saved = false;
    for (Reference *r = p->space->references; r; r = r->next) {
        Clause *live = pl_live(p, r->is.id);
        if (!live) {
            live = pl_lookup(saved, r->syntax);
            assert(live);
            p->space->saved = true;
        }
        r->syntax = live;
    }
}

static void describe(Pl *p, Reference *ref, const Clause *c, Clause *syntax) {
    ref->owner = c->owner;
    ref->record = c->owner->module && !strcmp(c->owner->module, "system_database") &&
                  !strcmp(c->owner->name, "record");
    ref->source = c->source;
    ref->context = c->context;
    ref->bytes = c->bytes;
    ref->fact = c->code == &p->fact;
    ref->syntax = syntax;
    PlSpace *s = p->space;
    if (s->held >= s->review)
        trim_references(s, false);
    pl_opaque_retain(ref);
    ref->next = s->references;
    s->references = ref;
    ++s->held;
}

Atom *pl_reference_atom(Pl *p, Arena *arena, const Clause *c) {
    Atom *a = pl_opaque_atom(p, arena, &reference_type, sizeof(Reference),
                             c ? c->born : p->generation + 1);
    if (c) {
        Clause *current = pl_live(p, c->born);
        if (!current) {
            /* A pinned reader can deliver a reference after erasure,
             * even from an older store that will close on retry. */
            current = save_syntax(p, &p->clauses->arena, c);
            p->space->saved = true;
        }
        describe(p, a->ground.ptr, c, current);
    }
    return a;
}
Term *pl_reference(Pl *p, const Clause *c) {
    return pl_owned_leaf(p, pl_reference_atom(p, p->heap, c));
}
void pl_reference_published(Pl *p, Atom *reference) {
    Reference *ref = reference->ground.ptr;
    Clause *c = p->space->latest;
    assert(c && c->born == ref->is.id);
    describe(p, ref, c, c);
}

/* Reading a saved clause never makes it callable or erasable again. */
Clause *pl_reference_syntax(Pl *p, Atom *reference) {
    const Reference *ref = reference->ground.ptr;
    if (ref->is.space != pl_space_identity(p) || !ref->syntax)
        return NULL;
    if (!pl_accessible(ref->syntax, p->owned.scope)) {
        pl_atom_permission(p, "access", "thread_local_clause", reference);
        return NULL;
    }
    p->borrowed_epoch = p->clauses->epoch;
    return ref->syntax;
}
Clause *pl_dereference(Pl *p, Term *x) {
    if (pl_tag(x) == PL_OPAQUE && pl_is_reference(pl_leaf_atom(x)))
        return pl_referenced(p, pl_leaf_atom(x));
    pl_type(p, "db_reference", x);
    return NULL;
}
Clause *pl_referenced(Pl *p, const Atom *reference) {
    const PlOpaque *ref = reference->ground.ptr;
    if (ref->space != pl_space_identity(p))
        return NULL;
    Clause *c = pl_live(p, ref->id);
    /* An explicit SWI reference designates that occurrence even when
     * an ordinary scan has a different revision. It never grants access
     * to a different execution's local clause. */
    if (c && (c->died != UINT64_MAX || (!pl_swi(p) && !pl_visible_at(p, c, p->generation))))
        return NULL;
    if (c && !pl_accessible(c, p->owned.scope)) {
        pl_atom_permission(p, "access", "thread_local_clause", (Atom *)reference);
        return NULL;
    }
    if (c && c->owner->movable)
        p->borrowed_epoch = p->clauses->epoch;
    return c;
}
/* '$clause_neck'(+Reference, -Neck) */
bool pl_clause_neck(Pl *p, const PlCall *call) {
    Atom *ref = pl_value(p, call->args[0]);
    if (!pl_is_reference(ref))
        return pl_atom_type(p, "db_reference", ref);
    const Clause *c = pl_referenced(p, ref);
    return c && meet(p, call->args[1], pl_symbol_atom(p, pl_neck_names[c->neck]));
}
/* clause_property(+Reference, ?Property) */
bool pl_clause_property(Pl *p, const PlCall *call) {
    enum { LINE_COUNT, SOURCE_FILE, UNIT, SIZE, FACT, ERASED, PREDICATE, MODULE, PROPERTIES };
    static const PlSignature names[PROPERTIES] = {{"line_count", 1}, {"file", 1}, {"source", 1},
                                                  {"size", 1}, {"fact", 0}, {"erased", 0},
                                                  {"predicate", 1}, {"module", 1}};
    Atom *ref = pl_value(p, call->args[0]), *wanted = pl_value(p, call->args[1]);
    unsigned first = 0, end = PROPERTIES;
    if (wanted->kind != ATOM_VAR) {
        while (first < end && !pl_has(wanted, names[first].name, names[first].arity))
            first++;
        if (first == end)
            return false;
        end = first + 1;
    }
    if (ref->kind == ATOM_VAR)
        return pl_instantiation(p);
    if (!pl_is_reference(ref))
        return pl_atom_type(p, "db_reference", ref);
    const Reference *r = ref->ground.ptr;
    if (r->is.space != pl_space_identity(p))
        return false;
    const Clause *live = pl_live(p, r->is.id);
    if (live && live->died == UINT64_MAX && !pl_accessible(live, p->owned.scope))
        return pl_atom_permission(p, "access", "thread_local_clause", ref);
    PlAnswers found = {0};
    for (unsigned i = first; i < end; i++) {
        Atom *value = NULL;
        switch (i) {
        case LINE_COUNT: value = r->source ? pl_integer_atom(p, r->source->line) : NULL; break;
        case SOURCE_FILE: value = r->source ? pl_symbol_atom(p, r->source->file) : NULL; break;
        case UNIT: value = r->source ? pl_symbol_atom(p, r->source->unit) : NULL; break;
        case SIZE: value = pl_integer_atom(p, (int64_t)r->bytes); break;
        case FACT: value = r->fact ? pl_symbol_atom(p, "fact") : NULL; break;
        case ERASED: {
            value = !live || !pl_committed(live) ? pl_symbol_atom(p, "erased") : NULL;
            break;
        }
        case PREDICATE:
            value = pl_term(p, ":", pl_module_atom(p, r->owner->module),
                            pl_indicator_atom(p, r->owner->name, r->owner->arity));
            break;
        case MODULE: value = pl_symbol_atom(p, r->context ? r->context : "user"); break;
        }
        if (value)
            pl_answer(p, call, &found, NULL,
                      names[i].arity ? pl_term(p, names[i].name, value) : value, NULL);
    }
    return pl_answers(p, call, &found);
}
bool cetta_prolog_erase(Pl *p, PlClauseRef ref) {
    if (!p || p->halt || ref.space != pl_space_identity(p))
        return false;
    Clause *c = pl_live(p, ref.birth);
    if (!c || !pl_committed(c) || c->local || !c->owner->dynamic)
        return false;
    PlGuard guard;
    pl_enter(p, &guard);
    if (setjmp(guard.jump)) {
        pl_leave(&guard);
        return false;
    }
    pl_host_retire(p, c);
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
    Clause *c = s->positions[slot].compiled;
    return !c->local && pl_committed(c) && !c->initial && (access == PL_PROGRAM_CLAUSES || c->owner->dynamic);
}

/* Order the pinned occurrences by the end requested at insertion. A
 * snapshot stores ids and references only. The domain owns the terms. */
static bool project(PlSpace *s, PlClauseAccess access, Space *rows, PlClauseRef *refs) {
    CETTA_SCOPED_SPACE_OBSERVE(read, &s->log);
    uint32_t n = s->live;
    if (!n)
        return true;
    CettaIndex *positions = malloc(sizeof(*positions) * n);
    if (!positions)
        return false;
    uint32_t count = 0, middle = 0, index = 0;
    for (uint32_t slot = 0; slot < s->length; slot++) {
        if (!s->positions[slot].compiled)
            continue;
        if (visible(s, slot, access)) {
            positions[count++] = index;
            if (s->positions[slot].compiled->front)
                middle++;
        }
        ++index;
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
    for (uint32_t slot = 0; ok && slot < s->length; slot++) {
        if (!s->positions[slot].compiled || !visible(s, slot, access))
            continue;
        Clause *c = s->positions[slot].compiled;
        uint32_t at = c->front ? --front : back++;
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
    Cursor rows = pl_open_rows(p, pred);
    size_t count = 0;
    Clause *c;
    while ((c = pl_take(p, &rows)))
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
    size_t count = (size_t)p->space->live + (p->space->latest != NULL);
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
