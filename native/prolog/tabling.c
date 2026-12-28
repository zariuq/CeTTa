#include "activation.h"
#include "producer_dependencies.h"
#include "producer_reads.h"
#include "answer_index.h"

/* Variant calls and their answer sets use the same insertion-ordered
 * relation. A hash is only a posting key. The term graph matcher decides
 * variants, including repeated variables and distinct numeric kinds. */
typedef struct PlTable Table;
/* The observation graph keeps the identity of a subgoal independently
 * of the answers that the evaluator may already have released. */
typedef struct {
    CettaProducerFootprint reads;
    Pred *predicate;
    Atom *goal;
} CallReads;
typedef struct Watch {
    uint64_t revision; /* stable address used by the shared producer footprint */
    Pred *predicate;
    Atom *goal;
    struct Watch *next; /* other variants in this posting */
} Watch;
typedef struct {
    Atom *tuple;
    union {
        Table *table;
        Watch *watch;
    };
    uint32_t next;
} Tuple;
typedef struct {
    CettaGsltU32IndexV1 index;
    Tuple *items;
    uint32_t count, capacity;
    bool general_keys;
} Relation;
/* Each store interns the variants it has read from a dynamic source.
 * The predicate sees all stores, including suspended workers. Ownership
 * runs in the other direction, so a dropped store can unlink its reads. */
typedef struct PlReadFamily {
    struct PlReadFamily *next, *sibling;
    struct PlTables *owner;
    Pred *predicate;
    Relation calls;
    CettaGsltU32IndexV1 postings;
    unsigned column;
    bool linear;
} ReadFamily;
struct PlTable {
    Pred *predicate;
    CettaProducerFootprint *reads;
    CettaProducerReads recorded; /* distinct direct reads during evaluation */
    uint32_t slot;
    Relation answers;
    CettaAnswerIndex *latest;
    CettaAnswerStorage *storage;
    struct PlTableJoin *join;
    Table *pending;
    bool queued, abandoned;
    /* A single pure self-read consumes an append-only prefix each round. */
    bool linear;
    uint32_t consumed;
    uint64_t interpretation;
};

typedef struct PlTables {
    CettaAnswerStorage *storage;
    Relation calls;
    ReadFamily *sources;
    CettaProducerDependencies dependencies;
    Table *pending;
    uint32_t first, abandoned;
    size_t frontier, dropped;
} Tables;

/* The finishing alternative pins this frame. Its parent resumes only
 * after the child has exhausted the clauses of its first round. */
typedef struct PlProducer {
    struct PlProducer *parent;
    Table *requested, *current;
    size_t depth;
} Producer;

size_t pl_tables_bytes(const Tables *s) {
    if (!s)
        return 0;
    size_t bytes = sizeof(*s) +
                   cetta_gslt_u32_index_bytes_v1(&s->calls.index) +
                   cetta_producer_dependencies_bytes(&s->dependencies);
    if (s->storage) {
        CettaAnswerStorageUsage usage;
        if (!cetta_answer_storage_account_usage(s->storage->account, &usage))
            return SIZE_MAX;
        bytes += usage.control_bytes + usage.arena_live_bytes;
    }
    for (const ReadFamily *r = s->sources; r; r = r->next)
        bytes += cetta_gslt_u32_index_bytes_v1(&r->calls.index) +
                 cetta_gslt_u32_index_bytes_v1(&r->postings);
    for (uint32_t i = 0; i < s->calls.count; ++i) {
        const Table *e = s->calls.items[i].table;
        bytes += cetta_gslt_u32_index_bytes_v1(&e->answers.index) +
                 cetta_producer_reads_bytes(&e->recorded);
    }
    return bytes;
}

static void release_tables(Tables *s) {
    if (!s)
        return;
    for (ReadFamily *r = s->sources; r; r = r->next) {
        ReadFamily **link = &r->predicate->readers;
        while (*link != r)
            link = &(*link)->sibling;
        *link = r->sibling;
        cetta_gslt_u32_index_free_v1(&r->calls.index);
        cetta_gslt_u32_index_free_v1(&r->postings);
    }
    for (uint32_t i = 0; i < s->calls.count; ++i) {
        Table *e = s->calls.items[i].table;
        cetta_gslt_u32_index_free_v1(&e->answers.index);
        cetta_producer_reads_free(&e->recorded);
    }
    cetta_gslt_u32_index_free_v1(&s->calls.index);
    cetta_producer_dependencies_free(&s->dependencies);
    if (s->storage)
        cetta_answer_storage_release(s->storage);
    free(s);
}

void pl_tables_free(Pl *p) {
    release_tables(p->tables);
    p->tables = NULL;
}

bool pl_tables_clear(Pl *p) {
    if (p->run.producer)
        return pl_permission(p, "abolish", "active_table",
                             atom(p, p->run.producer->current->predicate->name));
    pl_tables_free(p);
    return true;
}

static Tables *repack(Pl *, Tables *);

static Tables *tables(Pl *p) {
    Tables *old = p->tables;
    if (old && old->abandoned && !p->run.producer) {
        if (old->abandoned == old->calls.count)
            pl_tables_free(p);
        else if (old->abandoned >= old->calls.count - old->abandoned ||
                 old->dropped >= old->storage->arena.live_bytes / 2)
            p->tables = repack(p, old);
    }
    if (!p->tables) {
        p->tables = calloc(1, sizeof(*p->tables));
        if (!p->tables)
            pl_exhausted();
        cetta_producer_dependencies_init(&p->tables->dependencies);
    }
    Tables *s = p->tables;
    if (!s->storage) {
        CettaAnswerStorageAccount *owner = NULL;
        s->storage = cetta_answer_storage_new(&owner);
        cetta_answer_storage_account_release(owner);
        if (!s->storage)
            pl_exhausted();
        arena_set_block_growth(&s->storage->arena, 512);
    }
    return s;
}

static void abandon(Tables *s, Table *e) {
    if (!e->abandoned) {
        e->abandoned = true;
        s->abandoned++;
        cetta_gslt_u32_index_free_v1(&e->answers.index);
    }
}

/* Scheduling edges last for one round. Evidence for reusing an answer
 * lasts for the result, including reads before a retry or a failed goal.
 * Only direct reads belong to this producer. A caller that reads two
 * tables does not make either one depend on the other. */
static bool is_current(const Table *e) {
    return e->predicate->kept & PL_CURRENT;
}
static CettaProducerFootprint *footprint(Tables *s, Table *e) {
    if (!e->reads) {
        CallReads *node = pl_alloc(&s->storage->arena, sizeof(*node));
        node->predicate = e->predicate;
        node->goal = s->calls.items[e->slot].tuple;
        e->reads = &node->reads;
    }
    return e->reads;
}
static void record_read(Tables *s, Table *e, const void *key, CettaProducerObservation read) {
    Arena *pool = &s->storage->arena;
    /* Capture each identity once. The observation retains its first
     * revision, so any later change will prevent reuse. */
    size_t before = e->recorded.length;
    if (!before)
        cetta_producer_reads_begin(&e->recorded);
    cetta_producer_reads_observe(&e->recorded, (uintptr_t)key, 0);
    if (!e->recorded.coherent)
        pl_exhausted();
    if (e->recorded.length == before)
        return;
    CettaProducerFootprint *set = footprint(s, e);
    CettaProducerObservation *edge = pl_raw(pool, sizeof(*edge));
    read.next = set->first;
    *edge = read;
    set->first = edge;
}
static Watch *subscribe(Pl *, Tables *, Pred *, Atom *, uint64_t);

void pl_table_reads(Pl *p, Pred *pred, Atom *goal) {
    Table *e = p->run.producer->current;
    if (!is_current(e))
        return;
    Atom *image = pl_ordered_image(p, goal);
    Watch *watch = subscribe(p, p->tables, pred, image, pred->revision);
    record_read(p->tables, e, watch, (CettaProducerObservation){
        .revision = &watch->revision, .observed = watch->revision});
}
static void reads_table(Pl *p, Table *e) {
    Producer *reader = p->run.producer;
    if (reader && is_current(reader->current) && is_current(e))
        record_read(p->tables, reader->current, e, (CettaProducerObservation){
            .producer = footprint(p->tables, e)});
}

void pl_table_forget(Pl *p, Pred *pred) {
    p->table_declarations_changed |= pred->tabled;
    pred->tabled = false;
    pl_enclose(pred);
    pred->join = NULL;
    Tables *s = p->tables;
    if (s)
        for (uint32_t i = 0; i < s->calls.count; ++i) {
            Table *e = s->calls.items[i].table;
            if (e->predicate == pred)
                abandon(s, e);
        }
}

typedef struct PlTableJoin {
    unsigned column; /* one-based tuple coordinate */
    enum { MINIMUM, MAXIMUM, FIRST_VALUE, USER_JOIN } kind;
    Name module, predicate;
} Join;

/* Index positions form the answer key. A single output can carry any
 * product lattice by supplying an ordinary ternary join predicate. */
static bool output_mode(Pl *p, Atom *spec, Name module, Join *join) {
    for (unsigned i = 0; i + 1 < spec->expr.len; ++i) {
        Atom *t = pl_part(p, spec, i);
        if (t->kind == ATOM_VAR || pl_has(t, "index", 0) || pl_has(t, "+", 0))
            continue;
        if (join->column)
            return pl_atom_domain(p, "table_mode", spec);
        join->column = i + 1;
        if (pl_has(t, "min", 0))
            join->kind = MINIMUM;
        else if (pl_has(t, "max", 0))
            join->kind = MAXIMUM;
        else if (pl_has(t, "first", 0) || pl_has(t, "-", 0))
            join->kind = FIRST_VALUE;
        else if (pl_has(t, "lattice", 1)) {
            join->kind = USER_JOIN;
            join->module = module;
            Atom *fn = pl_unqualified(p, pl_part(p, t, 0), "atom", &join->module);
            if (!fn)
                return false;
            unsigned arity = 0;
            bool named = pl_has(fn, "/", 2);
            if (named) {
                Atom *n = pl_part(p, fn, 1);
                if (!pl_is_int64(n) || n->ground.ival != 3)
                    return pl_atom_domain(p, "table_mode", t);
                fn = pl_part(p, fn, 0);
            }
            join->predicate = pl_called(p, fn, &arity);
            if (!join->predicate || (arity && arity != 3))
                return pl_atom_domain(p, "table_mode", t);
        } else
            return pl_atom_domain(p, "table_mode", t);
    }
    return true;
}

static bool declare(Pl *p, const PlDeclared *open, bool enabled) {
    Join join = {0};
    unsigned arity = 0;
    Atom *spec = open->part;
    Name module = open->module;
    Name name = enabled ? pl_called(p, spec, &arity) : NULL;
    if (name && arity && !pl_has(spec, "/", 2) && !pl_has(spec, "//", 2)) {
        if (!output_mode(p, spec, module, &join))
            return false;
        spec = pl_indicator_atom(p, name, arity);
    }
    Pred *pred = pl_effective_pred(pl_indicated(p, module, spec, enabled));
    if (!pred)
        return !p->error && !enabled;
    if (p->run.producer)
        return pl_atom_permission(p, "modify", "active_table", pl_owner_atom(p, pred));
    Join *selected = join.column ? pl_raw(&p->db, sizeof(*selected)) : NULL;
    if (selected) *selected = join;
    if (pred->tabled)
        pl_table_forget(p, pred);
    if (open->also) {
        pl_define(p, pred);
        pl_dynamic(p, pred);
    }
    p->table_declarations_changed |= enabled;
    pred->tabled = enabled;
    pred->kept = open->kept;
    if (!(pred->kept & PL_UNFOLLOWED))
        pred->kept |= pred->source_modes;
    pl_enclose(pred);
    pred->join = selected;
    return true;
}
bool pl_table_declare(Pl *p, Atom *spec, Name module, bool enabled) {
    PlDeclared *open = pl_declared(p, spec, module);
    while (pl_next_declared(p, &open)) {
        if (pl_has(open->part, "as", 2)) {
            if (!pl_declared_options(p, open, true))
                return false;
            continue;
        }
        if (!declare(p, open, enabled))
            return false;
        open = open->next;
    }
    return !p->error;
}

/* table/1, untable/1 and abolish_all_tables/0 */
bool pl_table(Pl *p, const PlCall *call) {
    return call->signature->arity ? pl_table_declare(p, call->args[0], NULL, call->signature->variant)
                                  : pl_tables_clear(p);
}

static bool selected_predicate(Pl *p, const Pred *pred, const Atom *name, const Atom *arity) {
    return (name->kind != ATOM_SYMBOL || pl_symbol_spelling(p, atom_symbol_register_id(name)) == pred->name) &&
           (!pl_is_int64(arity) || arity->ground.ival == pred->arity);
}
/* '$tables'(?Name, ?Arity, -Tables) has Place-(Module:Goal) for each complete table of such a
 * predicate. '$abolish_table'(+Place) takes one away; who reads its answers goes on. */
bool pl_table_list(Pl *p, const PlCall *call) {
    const Tables *s = p->tables;
    const Atom *name = pl_value(p, call->args[0]), *arity = pl_value(p, call->args[1]);
    uint32_t end = !s ? 0 : p->run.producer ? s->first : s->calls.count;
    Atom **items = NULL;
    size_t n = 0, room = 0;
    unsigned kind = call->signature->variant;
    for (uint32_t i = 0; i < end; ++i) {
        const Table *e = s->calls.items[i].table;
        const Pred *pred = e->predicate;
        if (e->abandoned || !selected_predicate(p, pred, name, arity) ||
            (kind && !is_current(e)))
            continue;
        if (kind == 1 && cetta_producer_footprint_current(e->reads, p->generation))
            continue;
        Atom *goal = pl_term(p, ":", pl_module_atom(p, pred->module),
                             pl_own_image(p, s->calls.items[i].tuple));
        PUSH_TEMP(items, n, room, kind == 2 ? goal : pl_term(p, "-", pl_integer_atom(p, i), goal));
    }
    if (s && kind == 2)
        for (const ReadFamily *r = s->sources; r; r = r->next) {
            const Pred *pred = r->predicate;
            if (pred->tabled || !selected_predicate(p, pred, name, arity))
                continue;
            for (uint32_t i = 0; i < r->calls.count; ++i) {
                Atom *goal = pl_term(p, ":", pl_module_atom(p, pred->module),
                                     pl_own_image(p, r->calls.items[i].tuple));
                PUSH_TEMP(items, n, room, goal);
            }
        }
    Atom *list = pl_atom_list(p, items, n, NULL);
    pl_drop(items);
    return meet(p, call->args[2], list);
}
static Table *complete_table(Pl *p, Atom *arg) {
    Tables *s = p->tables;
    Atom *place = pl_value(p, arg);
    if (!s || !pl_is_int64(place) || place->ground.ival < 0 ||
        (uint64_t)place->ground.ival >= s->first)
        return NULL;
    Table *e = s->calls.items[place->ground.ival].table;
    return e->abandoned ? NULL : e;
}

/* A repeated explicit invalidation cannot change an already stale
 * result. Otherwise record the end of its generation. All dependent
 * results see it through the ordinary validation walk. */
bool pl_table_invalidate(Pl *p, const PlCall *call) {
    Table *e = complete_table(p, call->args[0]);
    if (!e || !is_current(e) || !cetta_producer_footprint_current(e->reads, p->generation))
        return true;
    CettaProducerFootprint *f = footprint(p->tables, e);
    CettaProducerObservation *expiry = pl_raw(&p->tables->storage->arena, sizeof(*expiry));
    *expiry = (CettaProducerObservation){
        .next = f->first, .revision = &p->generation, .observed = p->generation};
    f->first = expiry;
    ++p->generation;
    return true;
}

/* Materialize an observation only when asked. Follow each reached
 * result once. A cycle can reach the source itself, but an empty path
 * contributes no edge. Each exposed goal gets fresh variables. */
bool pl_table_inputs(Pl *p, const PlCall *call) {
    Table *e = complete_table(p, call->args[0]);
    if (!e || !is_current(e))
        return false;
    bool transitive = atom_is_symbol(pl_value(p, call->args[1]), "transitive");
    const CettaProducerFootprint *node = e->reads, **todo = NULL;
    Atom **items = NULL;
    size_t n = 0, room = 0, pending = 0, space = 0;
    PlMap visited = {0};
    while (node) {
        for (const CettaProducerObservation *r = node->first; r; r = r->next) {
            if (r->revision == &p->generation)
                continue;
            const Pred *pred;
            Atom *goal;
            if (r->revision) {
                const Watch *w = (const Watch *)r->revision;
                if (!pl_first_visit(p, &visited, w, NULL))
                    continue;
                pred = w->predicate;
                goal = w->goal;
            } else {
                const CallReads *child = (const CallReads *)r->producer;
                if (!pl_first_visit(p, &visited, child, NULL))
                    continue;
                pred = child->predicate;
                goal = child->goal;
                if (transitive && r->producer != e->reads)
                    PUSH_TEMP(todo, pending, space, r->producer);
            }
            Atom *input = pl_term(p, ":", pl_module_atom(p, pred->module), pl_own_image(p, goal));
            PUSH_TEMP(items, n, room, input);
        }
        node = pending ? todo[--pending] : NULL;
    }
    pl_drop(todo);
    Atom *list = pl_atom_list(p, items, n, NULL);
    pl_drop(items);
    return meet(p, call->args[2], list);
}
bool pl_table_abolish(Pl *p, const PlCall *call) {
    Table *e = complete_table(p, call->args[0]);
    if (e)
        abandon(p->tables, e);
    return true;
}

static Tuple *append(Arena *a, Relation *set, Atom *image, Pred *pred) {
    if (set->count == set->capacity) {
        size_t cap = set->capacity ? 2 * (size_t)set->capacity : 1;
        if (cap > UINT32_MAX || cap > SIZE_MAX / sizeof(Tuple))
            pl_exhausted();
        Tuple *items = pl_raw(a, cap * sizeof(*items));
        if (set->count)
            memcpy(items, set->items, set->count * sizeof(*items));
        set->items = items;
        set->capacity = cap;
    }
    uint32_t n = set->count;
    Table *e = NULL;
    if (pred) {
        e = pl_alloc(a, sizeof(*e));
        e->slot = n;
        e->predicate = pred;
        e->join = pred->join;
    }
    Tuple *item = &set->items[n];
    *item = (Tuple){image, {.table = e}, UINT32_MAX};
    set->count++;
    return item;
}

static Tuple *publish(Arena *a, Relation *set, Atom *image, Pred *pred,
                      uint32_t hash, uint32_t first) {
    uint32_t n = set->count;
    Tuple *item = append(a, set, image, pred);
    if (first != UINT32_MAX) {
        item->next = set->items[first].next;
        set->items[first].next = n;
    } else if (cetta_gslt_u32_index_insert_unique_v1(&set->index, hash, n) !=
               CETTA_GSLT_U32_INDEX_INSERTED_V1) {
        --set->count;
        pl_exhausted();
    }
    return item;
}

static Tuple *find_variant(Pl *, Relation *, Pred *, Atom *, uint32_t, uint32_t *);

static Watch *subscribe(Pl *p, Tables *s, Pred *pred, Atom *image, uint64_t revision) {
    Arena *pool = &s->storage->arena;
    ReadFamily *r = pred->readers;
    while (r && r->owner != s)
        r = r->sibling;
    if (!r) {
        r = pl_alloc(pool, sizeof(*r));
        r->owner = s;
        r->predicate = pred;
        r->sibling = pred->readers;
        r->next = s->sources;
        pred->readers = s->sources = r;
    }
    uint32_t hash = term_graph_variant_hash(image, p->lists, atom_hash), first;
    Tuple *known = find_variant(p, &r->calls, NULL, image, hash, &first);
    if (known)
        return known->watch;
    Atom *saved = atom_deep_copy(pool, image);
    if (!saved)
        pl_exhausted();
    Watch *watch = pl_alloc(pool, sizeof(*watch));
    watch->revision = revision;
    watch->predicate = pred;
    watch->goal = saved;
    uint32_t at = r->calls.count;
    publish(pool, &r->calls, saved, NULL, hash, first)->watch = watch;
    /* All earlier variants were unkeyed if the first usable column is
     * only discovered now. They already belong to the wildcard posting. */
    if (!r->linear) {
        if (!r->column)
            for (unsigned i = 1; i <= pred->arity; ++i)
                if (pl_read_key(p, saved, i)) {
                    r->column = i;
                    break;
                }
        uint32_t key = pl_read_key(p, saved, r->column), entry;
        if (cetta_gslt_u32_index_find_v1(&r->postings, key, &entry)) {
            Watch *head = r->calls.items[entry].watch;
            watch->next = head->next;
            head->next = watch;
        } else if (cetta_gslt_u32_index_insert_unique_v1(&r->postings, key, at) !=
                   CETTA_GSLT_U32_INDEX_INSERTED_V1) {
            /* The index is dispensable. Keep every observed variant. */
            cetta_gslt_u32_index_free_v1(&r->postings);
            r->linear = true;
        }
    }
    return watch;
}

static void revise_read(Pl *p, Watch *w, const Clause *c) {
    if (!c || (w->predicate->kept & PL_ABSTRACT) || !pl_disjoint_head(p, w->goal, c))
        ++w->revision;
}

/* Edits and transaction rollback cannot allocate. The index only rejects
 * impossible intersections. Other coordinates may still separate a pair. */
void pl_table_source_changed(Pl *p, Pred *pred, const Clause *c) {
    for (ReadFamily *r = pred->readers; r; r = r->sibling) {
        uint32_t key = pl_edit_key(c, r->column);
        if (!key || r->linear || (pred->kept & PL_ABSTRACT)) {
            for (uint32_t i = 0; i < r->calls.count; ++i)
                revise_read(p, r->calls.items[i].watch, c);
            continue;
        }
        for (;;) {
            uint32_t entry;
            if (cetta_gslt_u32_index_find_v1(&r->postings, key, &entry))
                for (Watch *w = r->calls.items[entry].watch; w; w = w->next)
                    revise_read(p, w, c);
            if (!key)
                break;
            key = 0;
        }
    }
}

/* An abolished child's answers can go away while a surviving result
 * still depends on what that child read. Copy reachable evidence once,
 * including cycles, without retaining its old answer storage. */
typedef struct ReadCopy {
    const CettaProducerFootprint *from;
    CettaProducerFootprint *to;
    struct ReadCopy *next;
} ReadCopy;

static CettaProducerFootprint *copy_reads(Pl *p, Arena *pool, PlMap *copies, ReadCopy **todo,
                                      const CettaProducerFootprint *from) {
    if (!from)
        return NULL;
    void **at = pl_entry(p, copies, from, NULL);
    if (!*at) {
        ReadCopy *item = pl_raw(&p->scratch, sizeof(*item));
        CallReads *node = pl_alloc(pool, sizeof(*node));
        node->predicate = ((const CallReads *)from)->predicate;
        *at = &node->reads;
        *item = (ReadCopy){from, *at, *todo};
        *todo = item;
    }
    return *at;
}

/* Rebuild only between evaluations. Older consumers retain the exact
 * prefix they leased, including across exceptions and untable/1. Completed
 * producers need their records for replay, but no membership index. */
static Tables *repack(Pl *p, Tables *old) {
    Tables *s = calloc(1, sizeof(*s));
    if (!s) pl_exhausted();
    AtomDeepCopySession *volatile transport = NULL;
    ArenaMark mark = arena_mark(&p->scratch);
    PlGuard guard;
    pl_enter(p, &guard);
    if (setjmp(guard.jump)) {
        pl_leave(&guard);
        arena_reset(&p->scratch, mark);
        atom_deep_copy_session_free(transport);
        release_tables(s);
        pl_exhausted();
    }
    cetta_producer_dependencies_init(&s->dependencies);
    s->storage = cetta_answer_storage_new(&old->storage->account);
    if (!s->storage) pl_exhausted();
    Arena *a = &s->storage->arena;
    arena_set_block_growth(a, 512);
    /* Calls, answers and read records can share large closed parts.
     * Transfer the family together while the old storage is pinned. */
    transport = atom_deep_copy_session_new(a);
    if (!transport)
        pl_exhausted();
    PlMap copies = {0};
    ReadCopy *todo = NULL;
    for (uint32_t i = 0; i < old->calls.count; ++i) {
        Tuple row = old->calls.items[i];
        if (row.table->abandoned) continue;
        Atom *call = atom_deep_copy_session_copy(transport, row.tuple);
        if (!call) pl_exhausted();
        uint32_t hash = term_graph_variant_hash(call, p->lists, atom_hash);
        uint32_t first;
        if (!cetta_gslt_u32_index_find_v1(&s->calls.index, hash, &first))
            first = UINT32_MAX;
        Table *fresh = publish(a, &s->calls, call, row.table->predicate, hash, first)->table;
        fresh->storage = s->storage;
        fresh->reads = copy_reads(p, a, &copies, &todo, row.table->reads);
        if (fresh->reads)
            ((CallReads *)fresh->reads)->goal = call;
        for (uint32_t j = 0; j < row.table->answers.count; ++j) {
            Atom *value = atom_deep_copy_session_copy(transport, row.table->answers.items[j].tuple);
            if (!value) pl_exhausted();
            append(a, &fresh->answers, value, NULL);
        }
    }
    while (todo) {
        ReadCopy *item = todo;
        todo = item->next;
        CallReads *node = (CallReads *)item->to;
        if (!node->goal &&
            !(node->goal = atom_deep_copy_session_copy(transport, ((const CallReads *)item->from)->goal)))
            pl_exhausted();
        for (const CettaProducerObservation *r = item->from->first; r; r = r->next) {
            CettaProducerObservation *edge = pl_raw(a, sizeof(*edge));
            *edge = *r;
            if (!r->revision)
                edge->producer = copy_reads(p, a, &copies, &todo, r->producer);
            else if (r->revision != &p->generation) {
                /* The revision is the first field of a source watch. */
                const Watch *w = (const Watch *)r->revision;
                edge->revision = &subscribe(p, s, w->predicate, w->goal, w->revision)->revision;
            }
            edge->next = item->to->first;
            item->to->first = edge;
        }
    }
    arena_reset(&p->scratch, mark);
    s->first = s->calls.count;
    s->frontier = a->live_bytes;
    pl_leave(&guard);
    atom_deep_copy_session_free(transport);
    release_tables(old);
    return s;
}

static Tuple *find_variant(Pl *p, Relation *set, Pred *pred, Atom *image,
                           uint32_t hash, uint32_t *first) {
    if (!cetta_gslt_u32_index_find_v1(&set->index, hash, first)) {
        *first = UINT32_MAX;
        return NULL;
    }
    for (uint32_t i = *first; i != UINT32_MAX; i = set->items[i].next) {
        Tuple *row = &set->items[i];
        if (pred && (row->table->predicate != pred || row->table->abandoned))
            continue;
        if (pl_variant(p, row->tuple, image))
            return row;
    }
    return NULL;
}

/* A qualified, nonvariable table query looks up the variant itself.
 * The variables of the query are never bound to a more specific call. */
bool pl_table_variant(Pl *p, const PlCall *call) {
    Tables *s = p->tables;
    Atom *module = pl_value(p, call->args[0]), *goal = pl_value(p, call->args[1]);
    unsigned arity;
    Name name = pl_called(p, goal, &arity);
    if (!s || !name || module->kind != ATOM_SYMBOL)
        return false;
    Pred *pred = pl_pred_in(p, pl_module_name(p, module), name, arity, false);
    if (!pred || !pred->tabled)
        return false;
    Atom *image = pl_ordered_image(p, goal);
    uint32_t hash = term_graph_variant_hash(image, p->lists, atom_hash), first;
    Tuple *row = find_variant(p, &s->calls, pred, image, hash, &first);
    return row && row->table->slot < s->first &&
           meet(p, call->args[2], pl_integer_atom(p, row->table->slot));
}

/* Among closed ordinary constructors, variants have the same complete
 * structural hash. A graph may also represent a finite term, and a
 * variable is compared up to renaming. On the first such image rebuild
 * once with the common unfolding key, before probing the mixed family.
 * The old order and the keys of every open reader stay unchanged. */
static void generalize_keys(Pl *p, Relation *set) {
    CettaGsltU32IndexV1 index = {0};
    ArenaMark mark = arena_mark(&p->scratch);
    uint32_t *next = set->count ? pl_raw(&p->scratch, set->count * sizeof(*next)) : NULL;
    for (uint32_t j = 0; j < set->count; ++j) {
        uint32_t hash = term_graph_variant_hash(set->items[j].tuple, p->lists, atom_hash), first;
        if (cetta_gslt_u32_index_find_v1(&index, hash, &first)) {
            next[j] = next[first];
            next[first] = j;
        } else {
            if (cetta_gslt_u32_index_insert_unique_v1(&index, hash, j) !=
                CETTA_GSLT_U32_INDEX_INSERTED_V1) {
                cetta_gslt_u32_index_free_v1(&index);
                pl_exhausted();
            }
            next[j] = UINT32_MAX;
        }
    }
    for (uint32_t j = 0; j < set->count; ++j)
        set->items[j].next = next[j];
    arena_reset(&p->scratch, mark);
    cetta_gslt_u32_index_free_v1(&set->index);
    set->index = index;
    set->general_keys = true;
}

/* A pure step may pass parts of an earlier answer straight back to
 * its owner. Reuse only subgraphs already closed in that very arena. */
static Atom *extend_storage(Arena *pool, Atom *image) {
    AtomDeepCopySession *copy = atom_deep_copy_session_new(pool);
    if (!copy)
        return NULL;
    bool ready = atom_deep_copy_session_loan_arenas(copy, &pool->identity, 1);
    Atom *out = ready ? atom_deep_copy_session_copy(copy, image) : NULL;
    atom_deep_copy_session_free(copy);
    return out;
}

static Tuple *insert(Pl *p, Tables *s, Relation *set, Pred *pred, Goal *g, bool *fresh) {
    Atom *image = pl_ordered_image(p, pred ? g->table.call : g->capture);
    if (!pred && !set->general_keys &&
        (atom_has_vars(image) || !(image->structural_facts & ATOM_STRUCTURAL_FACTS_VALID) ||
         atom_structural_has_rational(image)))
        generalize_keys(p, set);
    uint32_t first;
    uint32_t hash = pred || set->general_keys
                        ? term_graph_variant_hash(image, p->lists, atom_hash) : atom_hash(image);
    Tuple *found = find_variant(p, set, pred, image, hash, &first);
    if (found) {
        *fresh = false;
        return found;
    }
    Arena *a = &s->storage->arena;
    Atom *owned = !pred && p->run.producer->current->linear && !set->general_keys
                      ? extend_storage(a, image) : atom_deep_copy(a, image);
    if (!owned)
        pl_exhausted();
    Tuple *item = publish(a, set, owned, pred, hash, first);
    if (pred)
        item->table->storage = s->storage;
    *fresh = true;
    return item;
}

static bool schedule(void *ctx, size_t index) {
    Tables *s = ctx;
    Table *e = s->calls.items[s->first + index].table;
    if (!e->queued && !e->abandoned) {
        e->queued = true;
        e->pending = s->pending;
        s->pending = e;
    }
    return true;
}

static bool variant(void *ctx, Atom *left, Atom *right) {
    return pl_variant(ctx, left, right);
}
static uint32_t variant_hash(void *ctx, Atom *key) {
    Pl *p = ctx;
    uint32_t hash = term_graph_variant_hash(key, p->lists, atom_hash);
    return hash ? hash : 1;
}

/* Project the input coordinates together so variable sharing across
 * positions remains part of the key. */
static Atom *inputs(Arena *pool, Atom *tuple, unsigned column) {
    size_t n = tuple->expr.len - 1;
    if (n == 1) return tuple->expr.elems[0];
    Atom *key = atom_expr_builder_begin(pool, n);
    if (!key) pl_exhausted();
    memcpy(key->expr.elems, tuple->expr.elems, column * sizeof(Atom *));
    memcpy(key->expr.elems + column, tuple->expr.elems + column + 1,
           (n - column) * sizeof(Atom *));
    Atom *result = atom_expr_builder_finish(pool, key);
    if (!result) pl_exhausted();
    return result;
}

/* The join is an ordinary call with its own cut boundary. The continuation
 * retains the new key and the output variable. A failed join leaves the
 * previous answer intact, and a throw unwinds the producing component. */
static bool start_join(Pl *p, Goal *g, Join *join, Atom *old, Atom *image) {
    unsigned j = join->column - 1;
    Term *left = pl_observe_term(p, NULL, old);
    Term *right = pl_observe_term(p, NULL, image);
    for (unsigned i = 0; i < pl_arity(right); ++i)
        if (i != j && !unify(p, arg(left, i), arg(right, i)))
            return false;
    Term *result = variable(p);
    Term *call = pl_named(p, join->predicate, 3);
    pl_fill(call, 0, (Term *[]){arg(left, j), arg(right, j), result}, 3);
    if (join->module)
        call = binary(p, ":", atom(p, join->module), call);
    Term *row = pl_named(p, pl_name(right), pl_arity(right));
    pl_fill(row, 0, pl_children(right), pl_arity(right));
    *pl_arg_slot(row, j) = result;
    size_t cut = p->run.depth;
    Goal *save = pl_goal(p, TABLE_JOIN, NULL, g->handler, cut);
    Goal *commit = pl_goal(p, COMMIT, save, g->handler, cut);
    Atom *packet = pl_capture_term(p, binary(p, "-", call, row), &p->run.scan->terms);
    if (packet->kind != ATOM_EXPR)
        return pl_error(p, "representation_error", "cyclic_term", NULL);
    packet = pl_fresh_image(p, packet);
    save->capture = packet->expr.elems[2];
    p->run.todo = pl_syntax_goal(p, packet->expr.elems[1], commit, cut);
    return true;
}

static bool save_answer(Pl *p, Tables *s, Table *e, Goal *g) {
    Join *join = e->join;
    bool fresh;
    if (!join)
        insert(p, s, &e->answers, NULL, g, &fresh);
    else {
        Arena *pool = &s->storage->arena;
        if (!e->latest)
            e->latest = pl_alloc(pool, sizeof(*e->latest));
        Atom *image = pl_ordered_image(p, g->capture);
        if (image->kind != ATOM_EXPR)
            return pl_error(p, "representation_error", "cyclic_term", NULL);
        unsigned j = join->column;
        Atom *key = inputs(p->heap, image, j);
        uint32_t hash = variant_hash(p, key);
        CettaAnswerSlot *slot = cetta_answer_index_find(e->latest, key, hash, variant, p);
        if (slot) {
            Atom *prev = e->answers.items[slot->position].tuple;
            if (join->kind == FIRST_VALUE || pl_variant(p, image, prev))
                return false;
            if (join->kind == USER_JOIN) {
                if (g->op == TABLE_SAVE)
                    return start_join(p, g, join, prev, image);
            } else {
                int cmp = pl_compare_images(p, image->expr.elems[j], prev->expr.elems[j]);
                if (join->kind == MINIMUM ? cmp >= 0 : cmp <= 0)
                    return false;
            }
        }
        Atom *owned = atom_deep_copy(pool, image);
        if (!owned) pl_exhausted();
        uint32_t at = e->answers.count;
        append(pool, &e->answers, owned, NULL);
        if (slot)
            e->answers.items[slot->position].next = at;
        else {
            slot = cetta_answer_index_append(pool, e->latest, inputs(pool, owned, j),
                                             hash, variant_hash, p);
            if (!slot) pl_exhausted();
        }
        slot->position = at;
        fresh = true;
    }
    if (fresh && !cetta_producer_dependencies_readers(
                     &s->dependencies, e->slot - s->first, schedule, s))
        pl_exhausted();
    return false;
}

/* A supersession belongs to the revision that produced it. It cannot
 * hide the answer from a consumer already reading an earlier prefix. */
static uint32_t next_visible(Table *e, uint32_t i, uint32_t end) {
    if (e->latest)
        while (i < end && e->answers.items[i].next < end) ++i;
    return i;
}

static void settle(Table *e) {
    cetta_gslt_u32_index_free_v1(&e->answers.index);
    if (!e->latest) return;
    uint32_t n = 0;
    for (uint32_t i = 0; i < e->answers.count; ++i)
        if (e->answers.items[i].next == UINT32_MAX)
            e->answers.items[n++] = e->answers.items[i];
    e->answers.count = n;
    e->latest = NULL;
}

/* Only within this reader is the continuation known to have no write.
 * The outer call still receives fresh assignable values. */
static const CettaAnswerStorage *read_loan(const Pl *p, const Table *e) {
    return e->linear && p->run.producer && p->run.producer->current == e &&
           p->generation == e->interpretation && !p->run.delays.service ? e->storage : NULL;
}

/* A consumer reads one prefix, even if its continuation extends the
 * table. Each proof imports its own variables. A pending retry retains
 * the prefix even across abolish_all_tables/0. */
static bool replay(Pl *p, Goal *g, Table *e, uint32_t i, uint32_t end) {
    i = next_visible(e, i, end);
    if (i == end)
        return false;
    uint32_t more = next_visible(e, i + 1, end);
    if (g->op != TABLE_NEXT &&
        !cetta_answer_storage_retain_into(p->tables->storage, &p->run.scan->terms))
        pl_exhausted();
    if (more < end) {
        Goal *next = pl_goal(p, TABLE_NEXT, g->next, g->handler, g->cut);
        next->table.call = g->table.call;
        next->table.source = e;
        next->table.position = more;
        next->table.end = end;
        pl_choice(p, next);
    }
    Atom *row = e->answers.items[i].tuple;
    const CettaAnswerStorage *loan = read_loan(p, e);
    Atom *answer = loan ? pl_read_image(p, row, loan) : pl_table_instance(p, g->table.call, row);
    return answer && meet(p, g->table.call, answer);
}

void pl_retain_table(Table *e, Arena *pool) {
    if (!cetta_answer_storage_retain_into(e->storage, pool))
        pl_exhausted();
}

/* One occurrence, preceded and followed only by equations. Replaying a
 * previously consumed answer can then produce only answers already in
 * the table. Two occurrences need distinct cursors. A test of absence,
 * an effect, a cut or a join needs a different argument altogether.
 * See ProducerReadReuse.Ordered.rounds_exact. */
static bool single_read(const Pred *pred) {
    bool read = false;
    for (const Link *l = pred->all.first; l; l = l->next) {
        const Clause *c = l->clause;
        if (c->died != UINT64_MAX)
            continue;
        if (c->neck != PL_UNIFIES)
            return false;
        for (const Code *body = c->code; body;) {
            const Code *step = body->op == BOTH ? body->left : body;
            body = body->op == BOTH ? body->right : NULL;
            if (step->op == SUCCEED || step->op == UNIFY)
                continue;
            if (read || step->op != CALL || !pl_names_procedure(step) ||
                step->declaration != pred || step->supply.called)
                return false;
            read = true;
        }
    }
    return read;
}

static bool linear_producer(Pred *pred) {
    if (pred->dynamic || pred->join || pred->matches || pred->wrapping ||
        pred->meta_arguments || (pred->marks & PL_DET))
        return false;
    if (!pred->reads_classified) {
        pred->single_read = single_read(pred);
        pred->reads_classified = true;
    }
    return pred->single_read;
}

static uint32_t unread(Pl *p, Table *e) {
    if (!e->linear || e->interpretation != p->generation || p->run.delays.service) {
        e->linear = false;
        return 0;
    }
    uint32_t start = e->consumed;
    e->consumed = e->answers.count;
    return start;
}

static bool consume(Pl *p, Goal *g, Table *e) {
    Producer *reader = p->run.producer;
    Tables *s = p->tables;
    if (reader && e->slot >= s->first &&
        !cetta_producer_dependencies_link(&s->dependencies, reader->current->slot - s->first,
                                         e->slot - s->first))
        pl_exhausted();
    uint32_t start = reader && reader->current == e ? unread(p, e) : 0;
    return replay(p, g, e, start, e->answers.count);
}

/* A new variant runs on the ordinary ordered clause continuation.
 * Recursive reads of unfinished producers use their existing answers.
 * Only a new answer schedules another pass of a dependent producer. */
static bool generate(Pl *p, Goal *done, Table *e) {
    Tables *s = p->tables;
    cetta_producer_dependencies_clear_reads(&s->dependencies, e->slot - s->first);
    p->run.producer->current = e;
    /* A table over a dynamic predicate reads its own clauses directly,
     * even if none match. Entering those clauses bypasses normal dispatch. */
    pl_choice(p, done);
    Atom *key = s->calls.items[e->slot].tuple;
    /* A call with a cyclic argument is kept as one sealed graph. */
    Scan *scan = p->run.scan;
    const CettaAnswerStorage *loan = read_loan(p, e);
    if (loan)
        pl_retain_table(e, &scan->terms);
    Atom *call = term_graph_open_compound(&scan->terms, pl_read_image(p, key, loan),
                                         scan->constructors);
    if (!call)
        pl_exhausted();
    if (e->predicate->dynamic && e->predicate->source_modes)
        pl_table_reads(p, e->predicate, call);
    Goal *save = pl_goal(p, TABLE_SAVE, NULL, done->handler, p->run.depth);
    save->capture = call;
    p->run.todo = pl_invoke_clauses(p, e->predicate, call, save);
    return true;
}

bool pl_table_call(Pl *p, Goal *g, Pred *pred) {
    if (pred->join) {
        Atom *value = (Atom *)pl_scan_resolve(p, g->table.call->expr.elems[pred->join->column]);
        if (value->kind != ATOM_VAR)
            return pl_uninstantiation(p, pl_observe_term(p, NULL, pl_ordered_image(p, value)));
    }
    Tables *s = tables(p);
    /* Reserve the unwind record before making a new producer visible. */
    Producer *f = pl_raw(p->heap, sizeof(*f));
    bool fresh;
    Table *e = insert(p, s, &s->calls, pred, g, &fresh)->table;
    /* Recursive calls in the group being built see the current prefix.
     * Its footprint is not sealed until the fixed point is complete. */
    if (!fresh && e->slot < s->first && !cetta_producer_footprint_current(e->reads, p->generation)) {
        abandon(s, e);
        e = insert(p, s, &s->calls, pred, g, &fresh)->table;
    }
    reads_table(p, e);
    if (!fresh)
        return consume(p, g, e);
    e->linear = linear_producer(pred);
    e->interpretation = p->generation;
    *f = (Producer){p->run.producer, e, e, p->run.depth + 1};
    p->run.producer = f;
    Goal *done = pl_goal(p, TABLE_FINISH, g->next, g->handler, g->cut);
    done->table.call = g->table.call;
    return generate(p, done, e);
}

bool pl_table_step(Pl *p, Goal *g) {
    if (g->op == TABLE_NEXT)
        return replay(p, g, g->table.source, g->table.position, g->table.end);
    Tables *s = p->tables;
    Producer *f = p->run.producer;
    if (g->op == TABLE_SAVE || g->op == TABLE_JOIN)
        return save_answer(p, s, f->current, g);
    if (!f->parent) {
        while (s->pending) {
            Table *next = s->pending;
            s->pending = next->pending;
            next->queued = false;
            if (!next->abandoned)
                return generate(p, g, next);
        }
        /* The least fixed point for these positive variant calls has
         * been reached. Calls from later goals reuse it until abolished. */
        for (uint32_t i = s->first; i < s->calls.count; ++i) {
            Table *e = s->calls.items[i].table;
            settle(e);
            cetta_producer_reads_free(&e->recorded);
        }
        s->first = s->calls.count;
        s->frontier = s->storage->arena.live_bytes;
        cetta_producer_dependencies_free(&s->dependencies);
    }
    p->run.producer = f->parent;
    return consume(p, g, f->requested);
}

Producer *pl_move_producers(Pl *p, Arena *pool) {
    Producer *first = NULL, **end = &first;
    for (const Producer *f = p->run.producer; f; f = f->parent, end = &(*end)->parent) {
        *end = pl_raw(pool, sizeof(*f));
        **end = *f;
    }
    return first;
}

/* No partial answer set becomes a completed table on throw or close. */
void pl_tables_prune(Pl *p, size_t depth) {
    Tables *s = p->tables;
    uint32_t first = s->calls.count;
    while (p->run.producer && p->run.producer->depth > depth) {
        Producer *f = p->run.producer;
        first = f->requested->slot;
        p->run.producer = f->parent;
    }
    for (uint32_t i = first; i < s->calls.count; ++i) {
        abandon(s, s->calls.items[i].table);
        cetta_producer_reads_free(&s->calls.items[i].table->recorded);
        cetta_producer_dependencies_retire(&s->dependencies, i - s->first);
    }
    if (!p->run.producer) {
        s->dropped += s->storage->arena.live_bytes - s->frontier;
        s->pending = NULL;
        s->first = s->calls.count;
        s->frontier = s->storage->arena.live_bytes;
        cetta_producer_dependencies_free(&s->dependencies);
    }
}
