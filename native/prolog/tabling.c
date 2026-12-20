#include "activation.h"
#include "producer_dependencies.h"
#include "answer_index.h"

/* Variant calls and their answer sets use the same insertion-ordered
 * relation. A hash is only a posting key. The term graph matcher decides
 * variants, including repeated variables and distinct numeric kinds. */
typedef struct PlTable Table;
typedef struct {
    Atom *tuple;
    Table *table;
    uint32_t next;
} Tuple;
typedef struct {
    CettaGsltU32IndexV1 index;
    Tuple *items;
    uint32_t count, capacity;
} Relation;
struct PlTable {
    Pred *predicate;
    uint32_t slot;
    Relation answers;
    CettaAnswerIndex *latest;
    struct PlTableJoin *join;
    Table *pending;
    bool queued, abandoned;
};

typedef struct PlTables {
    CettaAnswerStorage *storage;
    Relation calls;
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
    size_t bytes = sizeof(*s) + cetta_gslt_u32_index_bytes_v1(&s->calls.index) +
                   cetta_producer_dependencies_bytes(&s->dependencies);
    if (s->storage) {
        CettaAnswerStorageUsage usage;
        if (!cetta_answer_storage_account_usage(s->storage->account, &usage))
            return SIZE_MAX;
        bytes += usage.control_bytes + usage.arena_live_bytes;
    }
    for (uint32_t i = 0; i < s->calls.count; ++i)
        bytes += cetta_gslt_u32_index_bytes_v1(&s->calls.items[i].table->answers.index);
    return bytes;
}

static void release_tables(Tables *s) {
    if (!s)
        return;
    for (uint32_t i = 0; i < s->calls.count; ++i)
        cetta_gslt_u32_index_free_v1(&s->calls.items[i].table->answers.index);
    cetta_gslt_u32_index_free_v1(&s->calls.index);
    cetta_producer_dependencies_free(&s->dependencies);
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

void pl_table_forget(Pl *p, Pred *pred) {
    pred->tabled = false;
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
static bool output_mode(Pl *p, Term *spec, Name module, Join *join) {
    for (unsigned i = 0; i < pl_arity(spec); ++i) {
        Term *t = arg(spec, i);
        if (pl_tag(t) == VARIABLE || has(t, "index", 0) || has(t, "+", 0))
            continue;
        if (join->column)
            return pl_domain(p, "table_mode", spec);
        join->column = i + 1;
        if (has(t, "min", 0))
            join->kind = MINIMUM;
        else if (has(t, "max", 0))
            join->kind = MAXIMUM;
        else if (has(t, "first", 0) || has(t, "-", 0))
            join->kind = FIRST_VALUE;
        else if (has(t, "lattice", 1)) {
            join->kind = USER_JOIN;
            join->module = module;
            Term *fn = pl_strip_module(p, arg(t, 0), &join->module);
            if (!fn) return false;
            if (has(fn, "/", 2)) {
                if (pl_tag(arg(fn, 1)) != INTEGER || pl_i64(arg(fn, 1)) != 3)
                    return pl_domain(p, "table_mode", t);
                fn = arg(fn, 0);
            }
            if (!is_atom(fn) && !(pl_tag(fn) == FUNCTOR && pl_arity(fn) == 3))
                return pl_domain(p, "table_mode", t);
            join->predicate = pl_name(fn);
        } else
            return pl_domain(p, "table_mode", t);
    }
    return true;
}

static bool declare(Pl *p, Term *spec, Name module, bool enabled, unsigned depth) {
    if (depth > 256)
        return pl_error(p, "resource_error", "goal_depth", NULL);
    if (has(spec, ":", 2)) {
        Term *name = arg(spec, 0);
        if (!is_atom(name))
            return pl_type(p, "atom", name);
        return declare(p, arg(spec, 1), pl_name(name), enabled, depth + 1);
    }
    if (has(spec, ",", 2))
        return declare(p, arg(spec, 0), module, enabled, depth + 1) &&
               declare(p, arg(spec, 1), module, enabled, depth + 1);
    if (has(spec, "as", 2) && has(arg(spec, 1), "variant", 0))
        return declare(p, arg(spec, 0), module, enabled, depth + 1);
    if (pl_is_cell(p, spec) || pl_is_nil(p, spec)) {
        Term **items;
        size_t n;
        if (!pl_items(p, spec, false, &items, &n))
            return false;
        for (size_t i = 0; i < n; ++i)
            if (!declare(p, items[i], module, enabled, depth + 1))
                return false;
        return true;
    }
    Join join = {0};
    if (enabled && pl_tag(spec) == FUNCTOR && pl_arity(spec) &&
        !has(spec, "/", 2) && !has(spec, "//", 2)) {
        if (!output_mode(p, spec, module, &join))
            return false;
        spec = pl_indicator(p, pl_name(spec), pl_arity(spec));
    }
    Term *pi = module ? binary(p, ":", atom(p, module), spec) : spec;
    Pred *pred = pl_by_indicator(p, pi, enabled);
    if (!pred)
        return !p->error && !enabled;
    if (p->run.producer)
        return pl_permission(p, "modify", "active_table", pi);
    Join *selected = join.column ? pl_raw(&p->db, sizeof(*selected)) : NULL;
    if (selected) *selected = join;
    if (pred->tabled)
        pl_table_forget(p, pred);
    pred->tabled = enabled;
    pred->join = selected;
    return true;
}
bool pl_table_declare(Pl *p, Term *spec, bool enabled) {
    return declare(p, spec, NULL, enabled, 0);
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
    *item = (Tuple){image, e, UINT32_MAX};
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

/* Rebuild only between evaluations. Older consumers retain the exact
 * prefix they leased, including across exceptions and untable/1. Completed
 * producers need their records for replay, but no membership index. */
static Tables *repack(Pl *p, Tables *old) {
    Tables *s = calloc(1, sizeof(*s));
    if (!s) pl_exhausted();
    PlGuard guard;
    pl_enter(p, &guard);
    if (setjmp(guard.jump)) {
        pl_leave(&guard);
        release_tables(s);
        pl_exhausted();
    }
    cetta_producer_dependencies_init(&s->dependencies);
    s->storage = cetta_answer_storage_new(&old->storage->account);
    if (!s->storage) pl_exhausted();
    Arena *a = &s->storage->arena;
    arena_set_block_growth(a, 512);
    for (uint32_t i = 0; i < old->calls.count; ++i) {
        Tuple row = old->calls.items[i];
        if (row.table->abandoned) continue;
        Atom *call = atom_deep_copy(a, row.tuple);
        if (!call) pl_exhausted();
        uint32_t hash = term_graph_variant_hash(call, p->lists, atom_hash);
        uint32_t first;
        if (!cetta_gslt_u32_index_find_v1(&s->calls.index, hash, &first))
            first = UINT32_MAX;
        Table *fresh = publish(a, &s->calls, call, row.table->predicate, hash, first)->table;
        for (uint32_t j = 0; j < row.table->answers.count; ++j) {
            Atom *value = atom_deep_copy(a, row.table->answers.items[j].tuple);
            if (!value) pl_exhausted();
            append(a, &fresh->answers, value, NULL);
        }
    }
    s->first = s->calls.count;
    s->frontier = a->live_bytes;
    pl_leave(&guard);
    release_tables(old);
    return s;
}

static Tuple *insert(Pl *p, Tables *s, Relation *set, Pred *pred, Goal *g, bool *fresh) {
    Arena *a = &s->storage->arena;
    ArenaMark mark = arena_mark(a);
    Atom *image = g->term ? pl_capture_term(p, g->term, a)
                          : atom_deep_copy(a, pl_ordered_image(p, pred ? g->table.call : g->capture));
    if (!image)
        pl_exhausted();
    uint32_t hash = term_graph_variant_hash(image, p->lists, atom_hash);
    uint32_t first = UINT32_MAX;
    if (cetta_gslt_u32_index_find_v1(&set->index, hash, &first)) {
        for (uint32_t i = first; i != UINT32_MAX; i = set->items[i].next) {
            Tuple *row = &set->items[i];
            if (pred && (row->table->predicate != pred || row->table->abandoned))
                continue;
            if (pl_variant(p, row->tuple, image)) {
                arena_reset(a, mark);
                *fresh = false;
                return row;
            }
        }
    } else
        first = UINT32_MAX;
    Tuple *item = publish(a, set, image, pred, hash, first);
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
    Goal *save = pl_goal(p, TABLE_JOIN, g->term ? row : NULL, NULL, g->handler, cut);
    Goal *commit = pl_goal(p, COMMIT, NULL, save, g->handler, cut);
    if (g->term)
        p->run.todo = pl_goal(p, CALL, call, commit, g->handler, cut);
    else {
        Atom *packet = pl_capture_term(p, binary(p, "-", call, row), &p->run.scan->terms);
        if (!packet || packet->kind != ATOM_EXPR)
            return pl_error(p, "representation_error", "cyclic_term", NULL);
        packet = pl_fresh_image(p->run.scan, packet);
        save->capture = packet->expr.elems[2];
        p->run.todo = pl_syntax_goal(p, packet->expr.elems[1], commit, cut);
    }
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
        Atom *image = g->term ? pl_capture_term(p, g->term, p->heap)
                              : pl_ordered_image(p, g->capture);
        if (!image) pl_exhausted();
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

/* A consumer reads one prefix, even if its continuation extends the
 * table. Each proof imports its own variables. A pending retry retains
 * the prefix even across abolish_all_tables/0. */
static bool replay(Pl *p, Goal *g, Table *e, uint32_t i, uint32_t end) {
    i = next_visible(e, i, end);
    if (i == end)
        return false;
    uint32_t more = next_visible(e, i + 1, end);
    if (g->op != TABLE_NEXT && (!g->term || more < end) &&
        !cetta_answer_storage_retain_into(p->tables->storage,
                                        g->term ? p->heap : &p->run.scan->terms))
        pl_exhausted();
    if (more < end) {
        Goal *next = pl_goal(p, TABLE_NEXT, g->term, g->next, g->handler, g->cut);
        if (!g->term)
            next->table.call = g->table.call;
        next->table.source = e;
        next->table.position = more;
        next->table.end = end;
        pl_choice(p, next);
    }
    Atom *answer = e->answers.items[i].tuple;
    if (g->term)
        return unify(p, g->term, pl_observe_term(p, NULL, answer));
    Scan *scan = p->run.scan;
    return meet(scan, g->table.call, pl_fresh_image(scan, answer), CETTA_CYCLE_CLOSE);
}

static bool consume(Pl *p, Goal *g, Table *e) {
    Producer *reader = p->run.producer;
    Tables *s = p->tables;
    if (reader && e->slot >= s->first &&
        !cetta_producer_dependencies_link(&s->dependencies, reader->current->slot - s->first,
                                         e->slot - s->first))
        pl_exhausted();
    return replay(p, g, e, 0, e->answers.count);
}

/* A new variant runs on the ordinary ordered clause continuation.
 * Recursive reads of unfinished producers use their existing answers.
 * Only a new answer schedules another pass of a dependent producer. */
static bool generate(Pl *p, Goal *done, Table *e) {
    Tables *s = p->tables;
    cetta_producer_dependencies_clear_reads(&s->dependencies, e->slot - s->first);
    p->run.producer->current = e;
    pl_choice(p, done);
    Atom *key = s->calls.items[e->slot].tuple;
    if (!done->term) {
        Atom *call = pl_fresh_image(p->run.scan, key);
        Goal *save = pl_goal(p, TABLE_SAVE, NULL, NULL, done->handler, p->run.depth);
        save->capture = call;
        p->run.todo = pl_invoke_clauses(p, e->predicate, call, save);
        return true;
    }
    Term *call = pl_observe_term(p, NULL, key);
    Goal *save = pl_goal(p, TABLE_SAVE, call, NULL, done->handler, p->run.depth);
    Goal body = {.op = CALL, .term = call, .next = save, .handler = done->handler};
    p->run.todo = save;
    return pl_dispatch(p, &body, pl_cursor(p, e->predicate, call), p->run.depth);
}

bool pl_table_call(Pl *p, Goal *g, Pred *pred) {
    if (pred->join) {
        unsigned j = pred->join->column;
        if (g->term) {
            Term *value = arg(g->term, j - 1);
            if (pl_tag(value) != VARIABLE)
                return pl_uninstantiation(p, value);
        } else {
            Atom *value = (Atom *)pl_scan_resolve(p, g->table.call->expr.elems[j]);
            if (value->kind != ATOM_VAR)
                return pl_uninstantiation(p, pl_observe_term(p, NULL, pl_ordered_image(p, value)));
        }
    }
    Tables *s = tables(p);
    /* Reserve the unwind record before making a new producer visible. */
    Producer *f = pl_raw(p->heap, sizeof(*f));
    bool fresh;
    Table *e = insert(p, s, &s->calls, pred, g, &fresh)->table;
    if (!fresh)
        return consume(p, g, e);
    *f = (Producer){p->run.producer, e, e, p->run.depth + 1};
    p->run.producer = f;
    Goal *done = pl_goal(p, TABLE_FINISH, g->term, g->next, g->handler, g->cut);
    if (!g->term)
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
        for (uint32_t i = s->first; i < s->calls.count; ++i)
            settle(s->calls.items[i].table);
        s->first = s->calls.count;
        s->frontier = s->storage->arena.live_bytes;
        cetta_producer_dependencies_free(&s->dependencies);
    }
    p->run.producer = f->parent;
    return consume(p, g, f->requested);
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
