#include "internal.h"
#include "match_decision.h"
#include "equation_choice.h"
#include "prepared_pure_native.h"
#include "ordered_partition.h"
#include "gc_budget.h"
#include "term_canon.h"
#include "term_blocks.h"
#include "activation.h"
#include "collection_pages.h"
#include "scalar_trie.h"
#include "eval.h"
#include <assert.h>

/* A compiled observation of one predicate. Each source reference is a
 * position in this immutable revision, including duplicate occurrences.
 * A session has one open query, so selection scratch has one owner. */
typedef struct PlHeadIndex {
    Space rows;
    Arena views;
    Pred *pred;
    uint64_t revision;
    CettaMatchDecisionSemanticIdentity meaning;
    CettaMatchDecision *decision;
    Atom *heads[];
} HeadIndex;

/* A nested call owns its position in the predicate and its cut boundary.
 * Only its retries advance the captured generation's cursor. */
typedef struct PlInvocation {
    Atom *const *inputs;
    Cursor cursor;
    /* The predicate, if its clauses are rules with =>: one has to fit. */
    Pred *rules;
    /* Which clauses a reader wants, one bit for each PlNeck. */
    unsigned necks;
} Invocation;
typedef struct {
    Goal restore;
    PlState state;
    size_t retained;
    uint64_t issued;
} Saved;

/* Values outside ordinary constructor syntax require the general graph
 * importer. Neither a partial admission nor a probe executes any goal. */
static bool indirect(const Atom *a, void *ctx) {
    switch (a->kind) {
    case ATOM_SYMBOL:
        return !cetta_scalar_trie_valid_utf8((const uint8_t *)symbol_bytes(g_symbols, atom_symbol_current_id(a)),
                                             symbol_len(g_symbols, atom_symbol_current_id(a)));
    case ATOM_VAR: return false;
    case ATOM_EXPR:
        if (ctx && pl_swi(ctx) && cetta_term_is_nil(a, ((Pl *)ctx)->lists))
            return false;
        return !a->expr.len || (a->expr.len == 1 && (!ctx || !pl_swi(ctx))) ||
               a->expr.len > PL_MAX_ARITY + 1 || !a->expr.elems[0] ||
               a->expr.elems[0]->kind != ATOM_SYMBOL;
    case ATOM_GROUNDED:
        if (pl_is_opaque(a) ||
            (ctx && pl_swi(ctx) &&
             (a->ground.gkind == GV_BIGINT || a->ground.gkind == GV_RATIONAL ||
              a->ground.gkind == GV_FOREIGN)))
            return false;
        if (a->ground.gkind == GV_STRING && ctx && pl_swi(ctx))
            return !cetta_scalar_trie_valid_utf8((const uint8_t *)a->ground.sval,
                                                 atom_string_len(a));
        return a->ground.gkind != GV_INT && (a->ground.gkind != GV_FLOAT ||
                                             ((!ctx || !pl_swi(ctx)) && !isfinite(a->ground.fval)));
    }
    return true;
}
static bool accepts(SymbolId head, uint32_t arity, const Atom *leaf) {
    if (leaf)
        return !indirect(leaf, NULL);
    if (!head || arity > PL_MAX_ARITY)
        return false;
    if (!arity && !symbol_eq_cstr(g_symbols, head, "[]"))
        return false;
    return cetta_scalar_trie_valid_utf8((const uint8_t *)symbol_bytes(g_symbols, head),
                                        symbol_len(g_symbols, head));
}
static bool ordinary(Pl *p, const Atom *root) {
    if (root && atom_structural_has_rational(root)) {
        CettaTermMatchStatus status = term_graph_check_compounds((Atom *)root, p->lists, accepts);
        if (status == CETTA_TERM_MATCH_NO_MEMORY)
            pl_exhausted();
        return status == CETTA_TERM_MATCH_OK;
    }
    bool complete = false;
    if (!root)
        return false;
    bool outside = atom_graph_any_checked(root, indirect, NULL, p, SIZE_MAX, &complete);
    if (!complete)
        pl_exhausted();
    return !outside;
}

/* A comparison observes the oldest member of each variable class,
 * independent of the direction in which the binding store linked it, and
 * a writer names the class after it. Only they need this index. A member
 * is listed at its first slot. */
typedef struct {
    VarId id;
    uint32_t parent, slot;
    PlFrame *frame;
    /* A plain variable that refers to it takes its place. */
    bool own;
} Age;
typedef struct AgeChange {
    struct AgeChange *previous;
    uint32_t slot, parent;
} AgeChange;
typedef struct PlAgePoint {
    AgeChange *last;
    PlFrame *through;
    size_t count;
    BindingsBuilderWriteMark writes;
} AgePoint;
/* RETRIED has the frames and the writes that the latest retry went back to, and
 * AGAIN counts what was read again after retries, less what was new. */
typedef struct PlVariableOrder {
    CettaVarIndex index;
    CettaFrameIdentity fields; /* these carry their age as their number */
    Age *slots;
    size_t capacity;
    Arena *arena;
    AgePoint retried, current;
    size_t again;
} VariableOrder;

static size_t order_bytes(const VariableOrder *order) {
    return order ? sizeof(*order) + order->capacity * sizeof(Age) +
                       order->index.cap * sizeof(*order->index.slots) : 0;
}
static void forget_order(Scan *s) {
    if (!s->order)
        return;
    cetta_var_index_free(&s->order->index);
    free(s->order->slots);
    free(s->order);
    s->order = NULL;
}
/* A mark can be older than the index. */
static void restore_order(VariableOrder *o, const Saved *mark) {
    static const AgePoint nothing;
    const AgePoint *point = mark->restore.ages ? mark->restore.ages : &nothing;
    /* The variable index validates proposals against the surviving
     * prefix. Undo just the parent edits made after this observation. */
    for (AgeChange *c = o->current.last; c != point->last; c = c->previous)
        o->slots[c->slot].parent = c->parent;
    o->current = *point;
    o->retried = (AgePoint){.through = mark->state.frames, .writes = mark->state.writes};
}

size_t pl_scan_bytes(const struct PlScan *s) {
    if (!s)
        return 0;
    CettaAnswerStorageUsage answers;
    if (!cetta_answer_storage_account_usage(s->answers, &answers))
        return SIZE_MAX;
    return sizeof(*s) + order_bytes(s->order) + arena_accounted_live_bytes(&s->terms) +
           (s->survivor ? sizeof(Arena) + arena_accounted_live_bytes(s->survivor) : 0) +
           (s->kept ? sizeof(Arena) + arena_accounted_live_bytes(s->kept) : 0) +
           s->seen.room * sizeof(PlKnown) + s->linked.room * sizeof(PlLinked) +
           bindings_builder_owned_vector_bytes(&s->search.bindings) + answers.control_bytes +
           answers.arena_live_bytes;
}
/* The arena retains published identities. A discarded slot closes
 * its allocation sequence before another branch can create a sibling. */
static void close_locals(Scan *s) {
    if (!cetta_frame_identity_is_none(s->locals)) {
        cetta_frame_identity_release(s->locals);
        s->locals = CETTA_FRAME_IDENTITY_NONE;
        s->opened = false;
    }
}
/* The numbers of FIRST and those after it, N in all. */
uint32_t pl_new_fields(Scan *s, uint32_t n) {
    if (cetta_frame_identity_is_none(s->fields) &&
        (!cetta_frame_identity_acquire(&s->fields) ||
         !bindings_builder_open_lasting_frame(search_context_builder(&s->search), s->fields)))
        pl_exhausted();
    if (n >= INT32_MAX - s->placed)
        pl_exhausted();
    uint32_t first = s->placed + 1;
    s->placed += n;
    return first;
}
Atom *pl_field(Scan *s, Arena *pool, uint32_t number) {
    Atom *a = atom_var_with_literal(pool, "_", var_epoch_id(var_id_from_base(number), s->fields));
    if (!a)
        pl_exhausted();
    return a;
}
PlTemporary pl_temporary(Scan *s) {
    return (PlTemporary){arena_mark(&s->terms),
                         bindings_builder_write_mark(search_context_builder(&s->search)),
                         s->order ? s->order->current.last : NULL};
}
/* The terms stay if some variable got a value meanwhile, as the arguments of
 * a term that can change do when it is built. They stay too if the variable
 * order was edited: the next retry reads what it was before. */
void pl_release_temporary(Scan *s, PlTemporary t) {
    BindingsBuilderWriteMark now = bindings_builder_write_mark(search_context_builder(&s->search));
    const void *joined = s->order ? s->order->current.last : NULL;
    if (now.entries == t.writes.entries && now.frame_writes == t.writes.frame_writes &&
        joined == t.joined)
        arena_reset(&s->terms, t.terms);
}
/* A retry takes back the numbers after PLACED, unless a value stored for
 * good can mention them. A number is empty when it is given out again. */
static void take_back(Scan *s, uint32_t placed) {
    if (placed < s->held)
        placed = s->held;
    for (; s->stored > placed; s->stored--)
        if (!bindings_builder_replace_for_good(search_context_builder(&s->search),
                                               pl_field(s, &s->terms, s->stored), NULL))
            pl_exhausted();
    if (s->placed > placed) {
        bindings_builder_retire_ranks(search_context_builder(&s->search),
                                      s->fields, placed, s->placed);
        s->placed = placed;
    }
}
/* VALUE becomes the content of PLACE, which is free and new. Of a free VALUE
 * and the place the younger refers to the older, and a variable that has not
 * been used is the place itself. */
void pl_into_place(Pl *p, Atom *place, Atom *value) {
    Scan *s = p->run.scan;
    BindingsBuilder *bb = search_context_builder(&s->search);
    if (!value)
        pl_exhausted();
    value = pl_scan_resolve(p, value);
    bool turn = value->kind == ATOM_VAR && !pl_waits_for(p, value) &&
                (!pl_is_field(s, value) || value->var_id.base > place->var_id.base);
    if (!(turn ? bindings_builder_add_var_fresh(bb, value, place)
               : bindings_builder_add_new_var(bb, place, value)))
        pl_exhausted();
}
Arena *pl_kept(Scan *s) {
    if (!s->kept) {
        Arena *a = calloc(1, sizeof(*a));
        if (!a || !arena_try_init_detached(a)) {
            free(a);
            pl_exhausted();
        }
        s->kept = a;
        if (s->survivor)
            arena_set_older_generation(a, s->survivor);
    }
    return s->kept;
}
/* From now on every state has VALUE, or nothing, as the content of PLACE. */
static void replace_content(Scan *s, Atom *place, Atom *value) {
    if (!bindings_builder_replace_for_good(search_context_builder(&s->search), place, value))
        pl_exhausted();
    if (place->var_id.base > s->stored)
        s->stored = place->var_id.base;
    s->start.touched |= place->var_id.base <= s->start.state.placed;
}
/* PLACE refers for good to V, which is never a place itself. */
static void refer_for_good(Scan *s, Atom *place, Atom *v) {
    AtomDeepCopySession *copy = atom_deep_copy_session_new(pl_kept(s));
    v = copy ? atom_deep_copy_session_copy(copy, v) : NULL;
    atom_deep_copy_session_free(copy);
    if (!v)
        pl_exhausted();
    replace_content(s, place, v);
    s->held = s->placed;
}
/* The new and free PLACE refers to the variable V, also to a younger one. */
void pl_refer(Pl *p, Atom *place, Atom *v, bool lasting) {
    Scan *s = p->run.scan;
    if (lasting)
        refer_for_good(s, place, v);
    else if (!bindings_builder_add_new_var(search_context_builder(&s->search), place, v))
        pl_exhausted();
}
/* The same for good, whatever PLACE holds. VALUE is a variable, or it is
 * among the terms that are kept, or it is linked. */
void pl_hold(Pl *p, Atom *place, Atom *value) {
    Scan *s = p->run.scan;
    if (value->kind == ATOM_VAR) {
        value = (Atom *)pl_scan_resolve(p, value);
        if (value->kind == ATOM_VAR && !pl_is_field(s, value))
            value = pl_first_use(p, value);
    }
    if (value->kind == ATOM_VAR && pl_waits_for(p, value)) {
        refer_for_good(s, place, value);
        return;
    }
    bool refers = value->kind == ATOM_VAR;
    if (refers) {
        uint32_t own = place->var_id.base, other = value->var_id.base;
        if (other >= own)
            replace_content(s, place, NULL);
        if (other == own)
            return;
        bool turn = other > own;
        if (turn)
            place = value;
        value = pl_field(s, pl_kept(s), turn ? own : other);
        /* The older variable can get back a content that mentions the
         * younger one. */
        if (s->replaced)
            value = pl_mark(p, pl_kept(s), value);
    }
    replace_content(s, place, value);
    if (refers)
        s->held = s->placed;
}
Atom *pl_mark(Pl *p, Arena *pool, Atom *value) {
    Atom *mark = cetta_cycle_mark(pool, value);
    if (!mark)
        pl_exhausted();
    p->run.scan->marked = true;
    return mark;
}
/* The same for a term with variables of its own past. A retry can give one an
 * earlier content, and through that the term can then contain PLACE. */
void pl_link(Pl *p, Atom *place, Atom *value) {
    pl_hold(p, place, atom_has_vars(value) ? pl_mark(p, pl_kept(p->run.scan), value) : value);
}
/* The free variable A has not been used. */
bool pl_is_new(Pl *p, const Atom *a) {
    return a->kind == ATOM_VAR && !pl_is_field(p->run.scan, a) && !pl_waits_for(p, a);
}
Atom *pl_first_use(Pl *p, Atom *a) {
    Scan *s = p->run.scan;
    Atom *value = pl_scan_resolve(p, a);
    if (!pl_is_new(p, value))
        return value;
    Atom *field = pl_field(s, &s->terms, pl_new_fields(s, 1));
    if (!bindings_builder_add_var_fresh(search_context_builder(&s->search), value, field))
        pl_exhausted();
    return field;
}
/* The argument that is the variable VALUE and has reserved OWN: of two free
 * variables the younger refers to the older. */
Atom *pl_claim(Pl *p, Atom *own, Atom *value) {
    value = pl_scan_resolve(p, value);
    if (value->kind != ATOM_VAR || pl_waits_for(p, value) ||
        (pl_is_field(p->run.scan, value) && value->var_id.base < own->var_id.base))
        return value;
    pl_into_place(p, own, value);
    return own;
}
static void free_scan(Scan *s) {
    if (!s)
        return;
    forget_order(s);
    term_graph_assumptions_free(&s->keys);
    close_locals(s);
    if (!cetta_frame_identity_is_none(s->fields))
        cetta_frame_identity_release(s->fields);
    free(s->seen.items);
    free(s->linked.items);
    if (s->kept) {
        arena_free(s->kept);
        free(s->kept);
    }
    search_context_free(&s->search);
    arena_free(&s->terms);
    if (s->survivor) {
        arena_free(s->survivor);
        free(s->survivor);
    }
    cetta_answer_storage_account_release(s->answers);
    free(s);
}
static PlState save_state(Scan *s) {
    return (PlState){.point = search_context_save(&s->search),
                     .writes = bindings_builder_write_mark(search_context_builder(&s->search)),
                     .frames = s->frames,
                     .placed = s->placed,
                     .replaced = s->replaced,
                     .linked = s->linked.count};
}
/* Something is stored for good, and a retry must bring it back as it is now.
 * An alternative that is open now wants back what it had seen, too. */
void pl_note_stored(Pl *p) {
    Scan *s = p->run.scan;
    if (!pl_assigns(p))
        return;
    size_t first = s->seen.count;
    const Handler *h = p->run.step_handler;
    for (size_t i = p->run.depth;;) {
        PlState *a = NULL;
        for (; h; h = h->outer)
            if (h->checkpoint) {
                a = &((Saved *)h->checkpoint)->state;
                if (a->seen)
                    break;
                PlKnown seen = {a->writes.frame_writes, a->placed};
                PL_PUSH(s->seen.items, s->seen.count, s->seen.room, seen, false);
                a->seen = true;
            }
        if (!i)
            break;
        Goal *resume = p->run.choices[--i].resume;
        h = NULL;
        if (!resume || resume->op != RESTORE_ATOMS)
            continue;
        a = &((Saved *)resume)->state;
        if (a->seen)
            break;
        PlKnown seen = {a->writes.frame_writes, a->placed};
        PL_PUSH(s->seen.items, s->seen.count, s->seen.room, seen, false);
        a->seen = true;
        h = resume->next ? resume->next->handler : NULL;
    }
    /* They came almost in order, the newest first. */
    PlKnown *items = s->seen.items;
    for (size_t i = first, j = s->seen.count; i < j && i < --j; ++i) {
        PlKnown x = items[i];
        items[i] = items[j];
        items[j] = x;
    }
    for (size_t i = first + 1; i < s->seen.count; ++i) {
        PlKnown x = items[i];
        size_t j = i;
        for (; j > first && (items[j - 1].writes > x.writes || (items[j - 1].writes == x.writes &&
                                                                 items[j - 1].number > x.number)); --j)
            items[j] = items[j - 1];
        items[j] = x;
    }
    PlKnown now = {bindings_builder_write_mark(search_context_builder(&s->search)).frame_writes,
                  s->placed};
    PlKnown *last = s->seen.count ? &s->seen.items[s->seen.count - 1] : NULL;
    if (last && last->writes == now.writes)
        last->number = now.number;
    else if (!last || last->number < now.number)
        PL_PUSH(s->seen.items, s->seen.count, s->seen.room, now, false);
}
/* The newest state that the query can return to. */
static const PlState *newest_state(const Pl *p) {
    size_t n = p->run.depth;
    const Goal *resume = n ? p->run.choices[n - 1].resume : NULL;
    const Handler *h = p->run.step_handler;
    if (h && h->depth >= n && h->checkpoint)
        resume = h->checkpoint;
    return resume && resume->op == RESTORE_ATOMS ? &((const Saved *)resume)->state
                                                 : &p->run.scan->base;
}
void pl_ready_to_link(Pl *p) {
    Scan *s = p->run.scan;
    if (s->linked.count == s->linked.room)
        s->linked.items = pl_grow(s->linked.items, &s->linked.room, sizeof(PlLinked), false);
}
void pl_note_linked(Pl *p, Global *of, const Atom *place, Atom *term) {
    Scan *s = p->run.scan;
    PlLinked now = {.of = of,
                    .term = term,
                    .place = place ? (uint32_t)place->var_id.base : 0,
                    .placed = s->placed,
                    .writes = bindings_builder_write_mark(search_context_builder(&s->search)),
                    .epoch = p->borrowed_epoch,
                    .top = arena_mark(&s->terms)};
    /* It takes the place of the one before, unless a retry comes between. */
    PlLinked *last = s->linked.count > newest_state(p)->linked
                         ? &s->linked.items[s->linked.count - 1] : NULL;
    if (!last || last->of != now.of || last->place != now.place) {
        assert(s->linked.count < s->linked.room);
        last = &s->linked.items[s->linked.count++];
    }
    *last = now;
}
typedef struct {
    const PlKnown *items;
    size_t next, count;
    CettaFrameIdentity fields;
    uint32_t number;
} Unseen;
static bool unseen(void *context, VarId v, uint32_t at) {
    Unseen *u = context;
    for (; u->next < u->count && u->items[u->next].writes <= at; ++u->next)
        if (u->items[u->next].number > u->number)
            u->number = u->items[u->next].number;
    return v.base > u->number && cetta_frame_identity_eq(v.epoch, u->fields);
}
/* The query returns to A. If a term that was linked since can still be read,
 * the records of what its variables hold are forgotten and the terms of its
 * branch stay. The newest such term speaks for the older ones. */
static void keep_linked(Pl *p, PlState *a) {
    Scan *s = p->run.scan;
    uint32_t last = a->placed > s->held ? a->placed : s->held;
    const PlLinked *live = NULL;
    for (size_t i = a->linked; i < s->linked.count; ++i) {
        const PlLinked *l = &s->linked.items[i];
        const Global *of = l->of;
        /* What was assigned with b_setval/2 since is about to go back. */
        if (of ? of->assignment || (of->value.kind == PL_HELD_LIVE && of->value.term == l->term)
               : l->place <= last) {
            live = l;
            if (l->placed > last)
                last = l->placed;
        }
    }
    if (!live) {
        s->linked.count = a->linked;
        return;
    }
    Unseen u = {s->seen.items, s->seen.count, s->seen.count, s->fields, a->placed};
    while (u.next && u.items[u.next - 1].writes >= a->writes.frame_writes)
        --u.next;
    BindingsBuilder *bb = search_context_builder(&s->search);
    if (!bindings_builder_forget_writes(bb, a->writes, live->writes, unseen, &u))
        pl_exhausted();
    s->held = last;
    if (p->run.linked < live->epoch)
        p->run.linked = live->epoch;
    a->point.scratch_mark = s->base.point.scratch_mark = live->top;
    PlLinked stays = *live;
    stays.of = NULL;
    stays.place = 0;
    stays.writes = a->writes;
    if (a->again) {
        const PlLinked *before = &s->linked.items[a->linked - 1];
        if (before->placed > stays.placed)
            stays.placed = before->placed;
        if (before->epoch > stays.epoch)
            stays.epoch = before->epoch;
    } else
        ++a->linked;
    a->again = true;
    s->linked.items[a->linked - 1] = stays;
    s->linked.count = a->linked;
}
static void return_to(Pl *p, PlState *a) {
    Scan *s = p->run.scan;
    if (s->linked.count > a->linked)
        keep_linked(p, a);
    PlState back = *a; /* the record itself can go with the branch */
    s->frames = back.frames;
    s->replaced = back.replaced;
    /* Taking a number back looks at its content once more. */
    bindings_builder_rollback(search_context_builder(&s->search), back.point.bindings_mark);
    take_back(s, back.placed);
    if (back.point.has_scratch_mark) {
        arena_reset(&s->terms, back.point.scratch_mark);
        if (s->continuation_bytes > s->terms.live_bytes)
            s->continuation_bytes = s->terms.live_bytes;
    }
    size_t n = s->seen.count;
    while (n && (s->seen.items[n - 1].writes > back.writes.frame_writes ||
                 s->seen.items[n - 1].number > s->placed))
        --n;
    if (n < s->seen.count) {
        s->seen.items[n] = (PlKnown){back.writes.frame_writes, s->placed};
        s->seen.count = n + 1;
    }
}
static Scan *new_scan(void) {
    Scan *s = calloc(1, sizeof(*s));
    if (!s || !arena_try_init_detached(&s->terms)) {
        free(s);
        return NULL;
    }
    arena_set_block_recycling(&s->terms, true);
    if (!search_context_init(&s->search, NULL, &s->terms)) {
        arena_free(&s->terms);
        free(s);
        return NULL;
    }
    return s;
}
/* Output has stream effects but never returns bindings. The writer
 * may inspect the argument graph without taking over its continuation. */
static bool output_operation(Pl *p, Name name, unsigned arity) {
    if (*name != 'w' && *name != 'p' && *name != 'f')
        return false;
    if ((arity == 2 || arity == 3) && !strcmp(name, "write_term"))
        return true;
    if (arity == 3 && !strcmp(name, "format"))
        return pl_swi(p);
    return (arity == 1 || arity == 2) &&
           (!strcmp(name, "write") || !strcmp(name, "writeq") || !strcmp(name, "write_canonical") ||
            (pl_swi(p) &&
             (!strcmp(name, "writeln") || !strcmp(name, "print") || !strcmp(name, "format"))));
}
/* Goals with an end: cleanups, captured output, mutexes, transactions,
 * database snapshots, concurrent conjunctions. */
static bool scope_operation(Pl *p, Name name, unsigned arity) {
    if (!pl_swi(p) || arity > 4)
        return false;
    switch (*name) {
    case '$':
        return (arity == 3 && !strcmp(name, "$concurrent_and")) ||
               (arity == 2 && !strcmp(name, "$interleave"));
    case 'c':
        return (arity == 2 && !strcmp(name, "call_cleanup")) ||
               (arity == 1 && !strcmp(name, "current_transaction"));
    case 's':
        return (arity == 3 && !strcmp(name, "setup_call_cleanup")) ||
               (arity == 4 && !strcmp(name, "setup_call_catcher_cleanup")) ||
               (arity == 1 && !strcmp(name, "snapshot"));
    case 'd':
        return (arity == 2 && (!strcmp(name, "db_snapshot_scope") ||
                               !strcmp(name, "db_snapshot_call"))) ||
               (arity == 3 && !strcmp(name, "db_snapshot_clause"));
    case 't': return arity >= 1 && arity <= 3 && !strcmp(name, "transaction");
    case 'w':
        return arity == 2 && (!strcmp(name, "with_output_to") || !strcmp(name, "with_mutex"));
    default: return false;
    }
}
static bool database_operation(Pl *p, Name name, unsigned arity) {
    return pl_clause_operation(p, name, arity) ||
           (*name == 'e' && arity == 1 && pl_swi(p) && !strcmp(name, "erase"));
}
/* once/1 calls its goal and commits to the first answer. In the SWI
 * profile not/1 is \+/1, forall(C,A) is \+ (call(C), \+ call(A)) and
 * ignore(G) is (call(G) -> true ; true). */
static bool first_success(Name name, unsigned arity) {
    return arity == 1 && !strcmp(name, "once");
}
static bool swi_control(Pl *p, Name name, unsigned arity) {
    return pl_swi(p) && ((arity == 1 && (!strcmp(name, "not") || !strcmp(name, "ignore"))) ||
                         (arity == 2 && !strcmp(name, "forall")));
}
/* These built-ins only call what their arguments hold. */
static bool calls_argument(Pl *p, Name name, unsigned arity) {
    return pl_applies(p, name, arity) || first_success(name, arity) ||
           swi_control(p, name, arity) || pl_phrase_call(p, name, arity);
}
/* The input to a meta-call can contain already bound variables.
 * A variable still open at entry remains an implicit call/1 with
 * its own delimiter, even if an earlier conjunct later binds it. */
static bool open_control(Pl *p, Name name, unsigned arity) {
    Op op = pl_control_opcode(p, name, arity);
    return pl_branch(op) || op == META || op == NEGATE || op == DETERMINE ||
           (pl_swi(p) && arity == 2 && !strcmp(name, ":")) || pl_collects(p, name, arity) ||
           pl_exception_op(name, arity) != CALL || output_operation(p, name, arity) ||
           calls_argument(p, name, arity) || database_operation(p, name, arity) ||
           pl_command(p, name, arity);
}
static Op syntax_opcode(Pl *p, const Atom *a) {
    if (a->kind == ATOM_VAR)
        return META;
    bool symbol = a->kind == ATOM_SYMBOL;
    SymbolId id = symbol ? atom_symbol_current_id(a) : atom_symbol_current_id(a->expr.elems[0]);
    Name name = symbol_bytes(g_symbols, id);
    if (strlen(name) != symbol_len(g_symbols, id))
        return CALL;
    return pl_control_opcode(p, name, symbol ? 0 : a->expr.len - 1);
}
/* A control expression inside a cyclic value. An acyclic one is copied
 * out of the graph. Any other stays an error for refuse(). */
static Atom *goal_atom(Pl *p, Atom *a) {
    Mark before = mark(p);
    PlImage image = pl_image(p, a);
    Term *goal = pl_goal_term(p, image.goal);
    Atom *value = goal ? pl_image_term(p, &image, goal) : NULL;
    p->error = NULL;
    pl_reset(p, before);
    return value;
}
/* A compound that contains itself, as an application. */
static Atom *application(Pl *p, Atom *a) {
    Scan *s = p->run.scan;
    if (!(a = term_graph_open_compound(&s->terms, a, s->constructors)))
        pl_exhausted();
    return a;
}
/* The goal that a term names: foo() calls foo/0. NULL if no call runs it, as for the empty list,
 * where that is no atom. */
static Atom *goal_form(Pl *p, Atom *a) {
    if (a->kind == ATOM_SYMBOL)
        return a;
    a = application(p, a);
    if (a->kind != ATOM_EXPR || !a->expr.len || a->expr.len > PL_MAX_ARITY + 1 ||
        a->expr.elems[0]->kind != ATOM_SYMBOL || pl_is_dict(p, a) ||
        (pl_swi(p) && cetta_term_is_nil(a, p->lists)))
        return NULL;
    return a->expr.len == 1 ? a->expr.elems[0] : a;
}
static bool named_pair(Atom *, Name);
static void complete_frame(Pl *, Goal *);
static Atom *module_goal(Pl *, Atom *module, Atom *);
/* Where a control expression that holds one goal has it, or 0. The goals of
 * these belong to the body around them in SWI-Prolog. */
static unsigned only_goal(Pl *p, Atom *a, Op op) {
    if (!pl_swi(p))
        return 0;
    if (op == NEGATE || op == DETERMINE)
        return 1;
    return named_pair(a, ":") ? 2 : 0;
}
/* Whether the goal A has a qualifier that is no name, as in 1:foo. That is an
 * error before any goal runs. In a body SWI-Prolog misses a module there,
 * before a goal that stands alone an atom. Only a body can have a variable
 * there, which the goals behind it need bound when they run. */
static bool wrong_qualifier(Pl *p, Atom *a, bool body) {
    if (!pl_swi(p) || !named_pair(a, ":"))
        return false;
    Atom *module = (Atom *)pl_scan_resolve(p, a->expr.elems[1]);
    if (module->kind == ATOM_SYMBOL || (body && module->kind == ATOM_VAR))
        return false;
    p->context = "call";
    p->context_arity = 1;
    return !pl_type(p, body ? "module" : "atom", pl_image(p, module).goal);
}
/* The goal positions of a control expression, fixed when it is entered.
 * NULL if one of them holds something that no call runs, or if the
 * expression contains itself. A wrong qualifier has raised its error then,
 * and uncallable() finds the others. It can nest to any depth, on either side.
 * GUARDS becomes true if $/0 is one of the goals. */
static Atom *control_tree(Pl *p, Atom *a, bool resolve, bool *guards) {
    typedef struct {
        Atom *node, *left;
        unsigned only;
    } Open;
    ArenaMark mark = arena_mark(&p->scratch);
    /* A small expression needs no table. A large one visits each part once,
     * and a part that is still being visited contains itself. */
    unsigned budget = 64;
    PlMap seen = {0};
    Atom open;
    Open local[16], *stack = local;
    size_t n = 0, cap = 16;
    /* The root is more than qualifiers before one goal. What a host asks is
     * looked at again when it runs, if it is not. */
    bool body = !resolve;
    for (;;) {
        if (resolve && a->kind == ATOM_VAR)
            a = (Atom *)pl_scan_resolve(p, a);
        if (a->kind == ATOM_VAR && !body) {
            a = NULL;
            break;
        }
        if (a->kind != ATOM_VAR) {
            bool cyclic = atom_is_rational_value(a);
            Atom *goal = goal_form(p, a);
            if (goal && goal->kind == ATOM_EXPR && !pl_procedure_arity(p, goal->expr.len - 1)) {
                a = NULL;
                break;
            }
            Op op = goal ? syntax_opcode(p, goal) : CALL;
            unsigned only = goal ? only_goal(p, goal, op) : 0;
            *guards |= op == DETERMINE_REST;
            if (!goal || (cyclic && (only || pl_branch(op))) || wrong_qualifier(p, goal, body)) {
                a = goal && cyclic ? goal_atom(p, a) : NULL;
                if (!a)
                    break;
            } else {
                a = goal;
                Atom *known = NULL;
                if ((only || pl_branch(op)) && (budget || !(known = pl_lookup(&seen, a)))) {
                    if (budget)
                        --budget;
                    else
                        pl_remember(p, &seen, a, &open);
                    if (n == cap) {
                        Open *more = stack == local ? NULL : stack;
                        more = pl_grow(more, &cap, sizeof(*more), false);
                        if (stack == local)
                            memcpy(more, local, sizeof(local));
                        stack = more;
                    }
                    stack[n++] = (Open){a, NULL, only};
                    body |= only != 2;
                    a = a->expr.elems[only ? only : 1];
                    continue;
                }
                if (known == &open) {
                    a = NULL;
                    break;
                }
                if (known)
                    a = known;
            }
        }
        /* Freeze only goal positions at entry. Substituting inside a
         * template would introduce a new prefix before a back edge. */
        while (n && (stack[n - 1].left || stack[n - 1].only)) {
            Open o = stack[--n];
            Atom *node = o.node, **parts = node->expr.elems;
            Atom *left = o.only ? parts[1] : o.left;
            if (left != parts[1] || a != parts[node->expr.len - 1]) {
                Arena *pool = &p->run.scan->terms;
                node = node->expr.len == 2 ? atom_expr2(pool, parts[0], a)
                                           : atom_expr3(pool, parts[0], left, a);
                if (!node)
                    pl_exhausted();
            }
            if (!budget)
                pl_remember(p, &seen, o.node, node);
            a = node;
        }
        if (!n)
            break;
        stack[n - 1].left = a;
        a = stack[n - 1].node->expr.elems[2];
    }
    if (stack != local)
        free(stack);
    arena_reset(&p->scratch, mark);
    return a;
}
Goal *pl_syntax_goal(Pl *p, Atom *value, Goal *rest, size_t cut) {
    Op op = syntax_opcode(p, value);
    if (op == CALL || op == META || op == NEGATE || op == DETERMINE)
        op = ENTER_ATOMS;
    Goal *g = pl_goal(p, op, rest, p->run.step_handler, cut);
    g->compiled.code = NULL;
    g->compiled.syntax = value;
    g->compiled.entered = p->choices_made;
    return g;
}
/* Both readers choose a predicate, a structural primitive or an
 * open control spine before any execution or change of authority. */
static bool direct_term(Pl *p, Name name, unsigned arity, Op op) {
    if (pl_swi(p)) {
        if (arity == 1 &&
            (!strcmp(name, "cyclic_term") || !strcmp(name, "string") ||
             !strcmp(name, "rational") || !strcmp(name, "is_list")))
            return true;
        if (arity == 2 &&
            (!strcmp(name, "=@=") || !strcmp(name, "\\=@=") || !strcmp(name, "variant_hash") ||
             !strcmp(name, "msort") || !strcmp(name, "duplicate_term")))
            return true;
        if (arity == 3 && !strcmp(name, "unifiable"))
            return true;
    }
    return pl_term_operation(name, arity, op);
}
static Op entry(Pl *p, Name name, unsigned arity, Pred **pred) {
    /* A user definition answers a call of its name, but never replaces a
     * construct that is compiled to its own instruction. */
    *pred = pl_name_opcode(p, name, arity) == CALL ? pl_pred(p, name, arity, false) : NULL;
    if (*pred && (*pred)->defined)
        return CALL;
    bool promised = *pred && (*pred)->promised;
    *pred = NULL;
    if (promised)
        return ENTER_ATOMS;
    Op op = arity == 2 ? pl_binary_opcode(name) : CALL;
    if (arity == 3 && pl_swi(p) && !strcmp(name, "arg"))
        return ENTER_ATOMS; /* it can have several answers */
    return !open_control(p, name, arity) && direct_term(p, name, arity, op) ? op : ENTER_ATOMS;
}

static Scan *own_store(Pl *p) {
    Scan *s = new_scan();
    if (!s)
        pl_exhausted();
    s->constructors = p->lists;
    s->equal = pl_swi(p) ? exact_leaf : same_leaf;
    return s;
}
/* What a load does between its goals has a store as well, and the next goal
 * takes it over. */
void pl_idle_scan(Pl *p) {
    if (!p->run.scan)
        p->run.scan = own_store(p);
}
/* A query goes on with the store that has the terms of global variables. */
static Scan *begin_activation(Pl *p, Pred *pred, Op op) {
    Globals *gs = p->globals;
    bool given = gs && gs->scan;
    assert(!p->run.scan || !p->run.scan->goal);
    if (given) {
        free_scan(p->run.scan);
        p->run.scan = gs->scan;
    }
    pl_idle_scan(p);
    Scan *s = p->run.scan;
    if (given) {
        p->run.delays = gs->delays;
        p->run.linked = gs->epoch;
        if (p->borrowed_epoch < gs->epoch)
            p->borrowed_epoch = gs->epoch;
        gs->scan = NULL;
        gs->delays = (Delays){0};
        gs->epoch = 0;
    } else
        s->assigned = pl_assigned_by_now(p);
    s->base = s->start.state = save_state(s);
    s->start.wake = p->run.delays.mark;
    s->start.kept = s->kept ? arena_mark(s->kept) : (ArenaMark){0};
    s->start.given = given;
    s->start.touched = false;
    s->woken = s->start.state.writes;
    s->pred = pred;
    s->primitive = op;
    return s;
}
/* Whether a search can read a host's terms as they are: ordinary terms of
 * this session, of which GOAL is an atom or a compound. */
bool pl_reads_directly(Pl *p, const Atom *goal, const Atom *projection) {
    return p->symbols == g_symbols && goal &&
           (goal->kind == ATOM_EXPR || goal->kind == ATOM_SYMBOL) && !indirect(goal, NULL) &&
           ordinary(p, goal) && ordinary(p, projection);
}
/* Open a search for GOAL that answers with PROJECTION. Both are terms of
 * this session. False if no call runs GOAL. The caller then closes. */
bool pl_open_scan(Pl *p, const Atom *goal, const Atom *projection) {
    bool atom = goal->kind == ATOM_SYMBOL;
    SymbolId id = atom ? atom_symbol_current_id(goal) : atom_symbol_current_id(goal->expr.elems[0]);
    unsigned arity = atom ? 0 : goal->expr.len - 1;
    Pred *pred;
    Op op = entry(p, pl_symbol_spelling(p, id), arity, &pred);
    if (pl_swi(p)) {
        Mark before = mark(p);
        Term *image = pl_observe_term(p, NULL, (Atom *)goal);
        if (pl_mentions_assignment(p, image))
            pl_note_assignments(p, image);
        pl_reset(p, before);
    }
    Scan *s = begin_activation(p, pred, op);
    Atom *roots[] = {(Atom *)goal, (Atom *)projection};
    if (!cetta_instantiate_frame_terms(&s->terms, roots, 2))
        pl_exhausted();
    bool guards = false; /* the end of a query needs no mark */
    if (op == ENTER_ATOMS && !(roots[0] = control_tree(p, roots[0], false, &guards))) {
        return false;
    }
    if (pl_assigns(p)) {
        /* The host's terms get their numbers and places. */
        Atom **items = pl_raw(&s->terms, ((size_t)arity + 2) * sizeof(*items));
        items[0] = atom ? roots[0] : roots[0]->expr.elems[0];
        for (unsigned i = 0; i < arity; ++i)
            items[i + 1] = roots[0]->expr.elems[i + 1];
        items[arity + 1] = roots[1];
        pl_build_images(p, items + 1, (size_t)arity + 1, 0);
        if (arity && !(roots[0] = atom_expr(&s->terms, items, arity + 1)))
            pl_exhausted();
        roots[1] = items[arity + 1];
    } else
        for (unsigned i = 0; i < 2; ++i)
            if (atom_has_vars(roots[i])) {
                PlFrame *f = pl_variable_frame(s, roots[i]);
                f->parent = s->frames;
                s->frames = f;
            }
    s->goal = roots[0];
    if (pred && pred->arity)
        s->inputs = s->goal->expr.elems + 1;
    s->projection = roots[1];
    s->base = save_state(s);
    pl_prepare(p);
    return true;
}

static void destroy_index(HeadIndex *index) {
    if (!index)
        return;
    cetta_match_decision_free(index->decision);
    arena_free(&index->views);
    space_free(&index->rows);
    free(index);
}
void pl_free_index(Pl *p) {
    destroy_index(p->heads);
    p->heads = NULL;
}

/* An integral float may alias an integer in the caller's index, and
 * the caller may distinguish the signs of zero. Both would make this
 * literal an unsafe rejection key. The matcher decides these positions.
 * All other structural coordinates remain available for discrimination. */
static CettaMatchDecisionPatternClass classify(void *ctx, uint32_t ref, const CettaExprIndex *path,
                                               uint32_t depth, Atom *term) {
    (void)ctx;
    (void)ref;
    (void)path;
    (void)depth;
    if (term->kind == ATOM_VAR)
        return CETTA_MATCH_DECISION_PATTERN_OPAQUE;
    if (term->kind == ATOM_GROUNDED && term->ground.gkind == GV_FLOAT &&
        trunc(term->ground.fval) == term->ground.fval)
        return CETTA_MATCH_DECISION_PATTERN_OPAQUE;
    return CETTA_MATCH_DECISION_PATTERN_STRUCTURAL;
}

static uint64_t presentation(void) {
    /* Keys use atom_lane_hash. A different host may hash the same
     * integer differently even though Prolog equality stays fixed. */
    return eval_current_language_id ? 1u + (uint64_t)eval_current_language_id() : 0u;
}

static HeadIndex *compile(Pl *p, Pred *pred) {
    if (pred->all.count > (SIZE_MAX - sizeof(HeadIndex)) / sizeof(Atom *))
        return NULL;
    HeadIndex *index = calloc(1, sizeof(*index) + pred->all.count * sizeof(Atom *));
    if (!index ||
        !space_try_init_with_universe(&index->rows, cetta_term_domain_universe(p->domain))) {
        free(index);
        return NULL;
    }
    if (!arena_try_init_detached(&index->views)) {
        space_free(&index->rows);
        free(index);
        return NULL;
    }
    if (!pl_fact_rows(p, pred, &index->rows))
        goto fail;
    index->pred = pred;
    index->revision = pred->revision;
    size_t count = space_length64(&index->rows);
    if (!count)
        return index;
    index->meaning = (CettaMatchDecisionSemanticIdentity){
        .language_id = CETTA_LANGUAGE_PROLOG,
        .profile_id = p->profile,
        .presentation_identity = presentation(),
        .compiler_identity = cetta_match_decision_compiler_identity(),
    };
    CettaMatchDecisionEquation *eq = calloc(count, sizeof(*eq));
    if (!eq)
        goto fail;
    for (size_t i = 0; i < count; ++i) {
        Atom *head = space_view_at64(&index->rows, i, &index->views);
        if (!head) {
            free(eq);
            goto fail;
        }
        index->heads[i] = head;
        eq[i] = (CettaMatchDecisionEquation){head, (uint32_t)i};
    }
    index->decision = cetta_match_decision_compile(
        space_read_token(&index->rows), index->meaning, eq, count, CETTA_MATCH_DECISION_DEEP, 0,
        (CettaMatchDecisionRealization){0}, classify, NULL);
    free(eq);
    if (index->decision)
        return index;
fail:
    destroy_index(index);
    return NULL;
}

/* The index selects the narrowest posting. Check other rigid arguments
 * before scheduling a retry. The budget limits work on a shared DAG.
 * Unseen coordinates and repeated variables go to the matcher. */
static bool compatible(Scan *scan, Atom *stored, Atom *query, unsigned *remaining) {
    if (stored->kind == ATOM_VAR || query->kind == ATOM_VAR || stored == query)
        return true;
    if (query->kind != ATOM_EXPR)
        return scan->equal(stored, query);
    if (stored->kind != ATOM_EXPR || stored->expr.len != query->expr.len)
        return false;
    for (CettaExprIndex i = 0; i < query->expr.len && *remaining; i++) {
        --*remaining;
        if (!compatible(scan, stored->expr.elems[i], query->expr.elems[i], remaining))
            return false;
    }
    return true;
}
static bool possible(void *ctx, uint32_t ref, Atom *head, Atom *query) {
    (void)ref;
    unsigned remaining = 32;
    return compatible(ctx, head, query, &remaining);
}

static Goal *call_goal(Pl *p, Invocation *call, Goal *rest, size_t cut) {
    Goal *g = pl_goal(p, MATCH_ATOMS, rest, p->run.step_handler, cut);
    g->invocation = call;
    return g;
}

static Goal *selected_inputs(Pl *p, Pred *pred, Atom *const *inputs, Cursor cursor, Goal *rest) {
    Invocation *call = pl_raw(p->heap, sizeof(*call));
    *call = (Invocation){inputs, cursor, .rules = pred->matches ? pred : NULL};
    return call_goal(p, call, rest, p->run.depth);
}
static int64_t guard_value(PpnOperand operand, Atom *const *inputs) {
    return operand.literal ? operand.value : inputs[operand.reg]->ground.ival;
}

/* Only an immutable input can eliminate a clause before it is tried.
 * The selected guard still executes. A second possible proof requires
 * the ordinary cursor, even when both bodies would yield the same value. */
static Goal *integer_call(Pl *p, Pred *pred, Atom *const *args, Goal *rest,
                          uint32_t delivery) {
    /* A depth observer inserts a return between a callee and its caller.
     * A direct result requires adjacent frames. Other counted calls also
     * observe the retries of clauses whose tests would fail. */
    if (p->run.counted || p->run.lender || p->budget >= 0 ||
        pred->all.count > PL_INPUT_LIMIT || pred->movable || pred->module || pred->enclosed ||
        pred->meta_arguments || !p->exclusive_writer || p->run.finishing ||
        p->run.delays.service || pl_alternatives_show(p, delivery == 1 ? rest : NULL))
        return NULL;
    uint32_t n = pred->arity;
    assert(n >= 2 && n <= PL_INPUT_LIMIT);
    Atom *inputs[PL_INPUT_LIMIT];
    for (uint32_t j = 0; j + 1 < n; ++j) {
        Atom *v = args[j];
        if (v->kind == ATOM_VAR)
            v = (Atom *)pl_scan_resolve(p, v);
        if (!atom_is_plain_integer(v))
            return NULL;
        inputs[j] = v;
    }
    inputs[n - 1] = args[n - 1];
    CettaEquationChoice choice = {0};
    for (Link *link = pred->all.first; link; link = link->next) {
        Clause *c = link->clause;
        const PpnGuard *test = pl_entry_guard(c);
        if (!test || !pl_present(p, c) || c->context) {
            cetta_equation_decline(&choice);
            break;
        }
        if (ppn_compare_integers(ppn_comparison(test->op, test->truth),
                                 guard_value(test->a, inputs), guard_value(test->b, inputs)) &&
            !cetta_equation_hit(&choice, c))
            break;
    }
    const Clause *chosen = cetta_equation_selected(&choice);
    if (ppn_debug_enabled())
        fprintf(stderr, "entry: %s/%u %s\n", pred->name, n, chosen ? "single" :
                choice.state == CETTA_EQUATION_MANY ? "multiple" :
                choice.state == CETTA_EQUATION_EMPTY ? "empty" : "declined");
    if (!chosen)
        return NULL;
    p->context = pred->name;
    p->context_arity = n;
    Scan *s = p->run.scan;
    PlFrame *f = pl_alloc(&s->terms, sizeof(*f) + chosen->slots * sizeof(Atom *));
    *f = (PlFrame){.parent = s->frames, .origin = chosen, .count = chosen->slots, .inherited = n,
                   .delivery = delivery};
    memcpy(f->slots, inputs, n * sizeof(*inputs));
    s->frames = f;
    Goal *body = pl_shared_code(p, chosen->code, f, rest, p->run.depth);
    return pl_goal(p, SUCCEED, body, p->run.step_handler, p->run.depth);
}

static inline int function_call(Pl *p, Pred *pred, Atom *const *inputs, Atom ***remaining,
                                const Goal *rest) {
    /* A last call can pass its determinism check to a further call
     * even on failure. A compiled failure cannot name that callee. */
    if (!pred->rules || p->run.finishing || p->reload || p->run.tracing ||
        (rest && rest->op == DETERMINED && rest->once.predicate))
        return -1;
    return pl_run_function(p, pred, inputs, remaining, rest);
}
static Goal *invoke_inputs(Pl *p, Pred *pred, Atom *const *inputs, Goal *rest) {
    Atom **remaining = NULL;
    int how = function_call(p, pred, inputs, &remaining, rest);
    if (how >= 0)
        return pl_goal(p, how ? SUCCEED : FAIL, rest, p->run.step_handler, p->run.depth);
    if (remaining)
        inputs = remaining;
    if (how != PL_TRY_LAST && pred->all.first && pl_entry_guard(pred->all.first->clause) &&
        !p->run.tracing) {
        Goal *selected = integer_call(p, pred, inputs, rest, 1);
        if (selected)
            return selected;
    }
    Cursor cursor;
    pl_atom_inputs(p, pred, inputs, &cursor);
    if (how == PL_TRY_LAST)
        cursor.exact = pred->all.last;
    return selected_inputs(p, pred, inputs, cursor, rest);
}
Goal *pl_invoke_clauses(Pl *p, Pred *pred, Atom *value, Goal *rest) {
    Atom *const *inputs = pred->arity ? value->expr.elems + 1 : NULL;
    if (inputs && pl_assigns(p)) {
        /* The clause reads the arguments now, not when it uses them. */
        Atom **now = pl_raw(&p->run.scan->terms, pred->arity * sizeof(*now));
        for (unsigned i = 0; i < pred->arity; ++i)
            now[i] = pl_settle(p, inputs[i]);
        inputs = now;
    }
    return invoke_inputs(p, pred, inputs, rest);
}

/* A positional matcher or decision tree needs the entire expression.
 * Ordinary indexed calls use just the argument vector, with no second
 * lookup of the predicate symbol. Build any expression before saving
 * the cursor base so retry retains the same syntax. */
static void require_goal(Pl *p, Scan *s) {
    if (s->goal)
        return;
    size_t n = s->pred->arity;
    Atom *goal = atom_expr_builder_begin(&s->terms, n + 1);
    if (!goal)
        pl_exhausted();
    goal->expr.elems[0] =
        atom_symbol_id(&s->terms, pl_name_symbol(p, s->pred->name));
    memcpy(goal->expr.elems + 1, s->inputs, n * sizeof(Atom *));
    s->goal = atom_expr_builder_finish(&s->terms, goal);
    if (!s->goal)
        pl_exhausted();
    s->base = save_state(s);
}

/* Capture the visible generation at CALL, after any zero-fuel pauses.
 * A rule added between opening and entry can change the instruction
 * required, and a predicate removed by then is looked up like any other
 * call. Beyond entry the same selection serves every retry. */
bool pl_scan_enter(Pl *p) {
    Scan *s = p->run.scan;
    Pred *pred = s->pred;
    if ((!pred && s->primitive == ENTER_ATOMS) ||
        (pred && (!pred->defined || pred->enclosed || pred->meta_arguments))) {
        require_goal(p, s);
        p->run.floor = mark(p);
        Atom *goal = s->goal;
        bool guards = false;
        if (pl_assigns(p) && pl_branch(syntax_opcode(p, goal)) &&
            !(goal = control_tree(p, goal, true, &guards)))
            pl_exhausted();
        p->run.todo = pl_syntax_goal(p, goal, NULL, 0);
        p->run.todo->fixed = pl_swi(p) && pl_branch(syntax_opcode(p, goal));
        return true;
    }
    if (!pred) {
        p->run.todo = call_goal(p, NULL, NULL, 0);
        return true;
    }
    if (pred->rules || pred->matches) {
        p->run.floor = mark(p);
        p->run.todo = invoke_inputs(p, pred, s->inputs, NULL);
        return true;
    }
    s->only_facts = true;
    /* A flat call made entirely of holes has no discrimination key.
     * Its arguments entered together in one fresh frame. The positional
     * matcher checks linearity and the ground subject before binding. */
    s->positional = true;
    bool compound = false;
    for (unsigned i = 0; i < pred->arity; i++) {
        if (s->inputs[i]->kind != ATOM_VAR)
            s->positional = false;
        if (s->inputs[i]->kind == ATOM_EXPR)
            compound = true;
        if (compound)
            break;
    }
    if (s->positional || compound)
        require_goal(p, s);
    if (pl_atom_inputs(p, pred, s->inputs, &s->cursor) || s->positional || pred->all.count <= 1 ||
        pl_assigns(p) || atom_structural_has_rational(s->goal)) {
        s->indexed = true;
        p->run.todo = call_goal(p, NULL, NULL, 0);
        return true;
    }
    require_goal(p, s);
    HeadIndex *index = p->heads;
    if (!index || index->pred != pred || index->revision != pred->revision ||
        (index->decision && index->meaning.presentation_identity != presentation())) {
        pl_free_index(p);
        p->heads = index = compile(p, pred);
        if (!index)
            return false;
    }
    if (index->decision &&
        cetta_match_decision_select(index->decision, &index->rows, index->meaning, s->goal,
                                    UINT64_MAX, possible, s, &s->positions,
                                    &s->count) != CETTA_MATCH_DECISION_SELECT_READY)
        return false;
    p->run.todo = call_goal(p, NULL, NULL, 0);
    return true;
}

/* Only variables on the probed path need resolving. Do not copy
 * an already bound list to index its outermost constructor. */
static inline const Atom *resolve_in(Bindings *b, const Atom *term) {
    while (term->kind == ATOM_VAR) {
        BindingValue image = bindings_lookup_value_id(b, term->var_id);
        if (!image.skeleton)
            return term;
        if (binding_value_is_contextual(image))
            return NULL;
        if (image.skeleton->kind == ATOM_VAR &&
            (!bindings_resolve_value_preview(b, image, &image) ||
             binding_value_is_contextual(image) || !image.skeleton))
            return NULL;
        const Atom *next = cetta_cycle_image(image.skeleton);
        if (!next)
            return image.skeleton;
        term = next;
    }
    return term;
}
/* Graph reads own temporary storage. Return a refusal to the walker
 * so it can release that storage before the enclosing goal unwinds. */
const Atom *pl_read_variable(void *context, const Atom *variable) {
    Pl *p = context;
    return resolve_in(&p->run.scan->search.bindings.current, variable);
}
/* The term or free variable that A refers to, where it lives. */
Atom *pl_scan_resolve(Pl *p, const Atom *term) {
    const Atom *a = pl_read_variable(p, term);
    if (!a)
        pl_exhausted();
    return (Atom *)a;
}
Atom *pl_scan_image(Pl *p, VarId id) {
    Scan *s = p->run.scan;
    Atom *value;
    if (!cetta_unify_edge(&s->search.bindings.current, id, &value))
        pl_exhausted();
    return value;
}
Goal *pl_scan_restore(Pl *p, Goal *resume) {
    if (resume->op != RESTORE_ATOMS)
        return resume;
    Saved *a = (Saved *)resume;
    Scan *s = p->run.scan;
    Goal *next = resume->empty_arm ? resume->next->next : resume->next;
    if (s->order)
        restore_order(s->order, a);
    s->retained = a->retained;
    /* A failed guard that issued no new slots leaves the active
     * namespace intact. A discarded slot must never be reused. */
    if (s->issued != a->issued)
        close_locals(s);
    return_to(p, &a->state);
    if (p->run.delays.service) {
        BindingsBuilderWriteMark now = bindings_builder_write_mark(search_context_builder(&s->search));
        if (s->woken.entries > now.entries)
            s->woken.entries = now.entries;
        if (s->woken.frame_writes > now.frame_writes)
            s->woken.frame_writes = now.frame_writes;
    }
    return next;
}
static Goal *debug_port(Pl *p, Code *code, PlFrame *frame, Goal *rest, size_t cut, bool returning) {
    Goal *port = pl_goal(p, DEBUG_PORT, rest, p->run.step_handler, cut);
    port->compiled.code = code;
    port->compiled.frame = frame;
    port->compiled.call_frame = 0;
    port->compiled.boundary = 0;
    port->port = returning ? PL_DEBUG_EXIT : PL_DEBUG_CALL;
    if (!returning)
        rest->port = PL_DEBUG_ENTERED;
    return port;
}

static inline bool observe_frame(Pl *p, const PlFrame *frame) {
    return p->debug && frame && frame->label_base != PL_OWN_LABELS && frame->origin &&
           (frame->origin->observed ||
            (p->run.tracing && !(frame->origin->owner->marks & PL_HIDDEN) &&
             !pl_library_module(p, frame->origin->owner->module)));
}
static Goal *observe_entry(Pl *p, PlFrame *frame, Goal *rest, size_t cut) {
    if (!p->run.root_frame)
        p->run.root_frame = ++p->serial;
    pl_frame_base(p, frame);
    return frame->origin->observed
        ? debug_port(p, frame->origin->code, frame, rest, cut, true) : rest;
}

Goal *pl_shared_code(Pl *p, Code *code, PlFrame *frame, Goal *rest, size_t cut) {
    Op op = code->op;
    bool observe = observe_frame(p, frame);
    if (observe && code == frame->origin->code)
        rest = observe_entry(p, frame, rest, cut);
    /* At a determinism boundary an explicit true keeps the preceding
     * call out of tail position. The false/0 predicate can itself be
     * reported as the last call, while fail is a control instruction. */
    bool checked = rest && (rest->op == DETERMINED || rest->op == REST_END);
    if (op == FAIL && (checked || p->run.counted) && has(code->term, "false", 0))
        op = ENTER_ATOMS;
    if (op == SUCCEED && !observe && !checked)
        return rest;
    if (!pl_branch(op) && op != CUT && op != FAIL && op != SUCCEED && op != ARITHMETIC && op != DETERMINE_REST &&
        op != REST_END)
        op = ENTER_ATOMS;
    Goal *g = pl_goal(p, op, rest, p->run.step_handler, cut);
    g->compiled.code = code;
    g->compiled.frame = frame;
    g->compiled.entered = p->choices_made;
    g->last_call = true;
    if (observe && op == CUT && p->run.tracing)
        return pl_trace_cut(p, g);
    return observe && !pl_branch(op) && !(code->op == NEGATE && code->left)
               ? debug_port(p, code, frame, g, cut, false)
               : g;
}

static void save_parent(void *context, uint32_t slot, uint32_t parent) {
    VariableOrder *o = context;
    AgeChange *c = pl_raw(o->arena, sizeof(*c));
    *c = (AgeChange){o->current.last, slot, parent};
    o->current.last = c;
}
static CettaOrderedPartition age_classes(VariableOrder *o) {
    return (CettaOrderedPartition){o->slots, sizeof(Age), offsetof(Age, parent), save_parent, o};
}
static size_t order_position(const VariableOrder *o, VarId id) {
    return cetta_var_index_find_records(&o->index, o->slots, sizeof(Age), o->current.count, id);
}
static bool numbered(const VariableOrder *o, VarId id) {
    return !cetta_frame_identity_is_none(o->fields) &&
           cetta_frame_identity_eq(id.epoch, o->fields);
}
static bool add_age(VariableOrder *o, VarId id) {
    if (o->current.count == o->capacity) {
        size_t n = o->capacity ? o->capacity * 2 : 16;
        Age *grown = n <= UINT32_MAX && n <= SIZE_MAX / sizeof(Age)
                         ? realloc(o->slots, n * sizeof(Age)) : NULL;
        if (!grown)
            return false;
        o->capacity = n;
        o->slots = grown;
    }
    size_t at = o->current.count++;
    o->slots[at] = (Age){.id = id, .parent = (uint32_t)at, .slot = (uint32_t)at};
    return cetta_var_index_note_records(&o->index, o->slots, sizeof(Age), o->current.count);
}
static bool note_age(const Atom *a, void *ctx) {
    VariableOrder *o = ctx;
    return a && a->kind == ATOM_VAR && !numbered(o, a->var_id) &&
           order_position(o, a->var_id) == SIZE_MAX && !add_age(o, a->var_id);
}

static bool note_alias(void *ctx, VarId id) {
    Scan *s = ctx;
    BindingValue v = bindings_lookup_value_id(&s->search.bindings.current, id);
    if (!v.skeleton || v.skeleton->kind != ATOM_VAR)
        return true;
    if (binding_value_is_contextual(v))
        return false;
    VariableOrder *o = s->order;
    if (numbered(o, id) || numbered(o, v.skeleton->var_id))
        return true;
    size_t a = order_position(o, id), b = order_position(o, v.skeleton->var_id);
    if (a == SIZE_MAX || b == SIZE_MAX) {
        /* What stays just to close a cycle has no place, and needs none. */
        const Atom *end = resolve_in(&s->search.bindings.current, v.skeleton);
        assert(end && end->kind != ATOM_VAR && "every open variable stands in a frame");
        (void)end;
    } else if (o->slots[a].own == o->slots[b].own)
        cetta_classes_join(age_classes(o), (uint32_t)a, (uint32_t)b);
    /* A plain variable takes the place that an attribute gave it. */
    return true;
}
static size_t writes_between(BindingsBuilderWriteMark since, BindingsBuilderWriteMark until) {
    return (until.entries > since.entries ? until.entries - since.entries : 0) +
           (until.frame_writes > since.frame_writes ? until.frame_writes - since.frame_writes : 0);
}
static VariableOrder *pl_variable_order(Pl *);
static bool has_number(const Scan *s, VarId id) {
    return !cetta_frame_identity_is_none(s->fields) && cetta_frame_identity_eq(s->fields, id.epoch);
}
static uint32_t number_age(VarId id) {
    return (uint32_t)id.base | UINT32_C(1) << 31;
}
static VariableOrder *age_index(Pl *p, VariableOrder **ages) {
    if (!*ages)
        *ages = pl_variable_order(p);
    return *ages;
}
/* A variable without a number was used before there were any. A number is
 * its variable's age. A resolved numbered variable never belongs to an
 * earlier alias class (NumberedVariables.isolated_root). */
static uint32_t variable_age(Pl *p, VariableOrder **ages, VarId id) {
    if (has_number(p->run.scan, id))
        return number_age(id);
    VariableOrder *o = age_index(p, ages);
    size_t i = order_position(o, id);
    if (i == SIZE_MAX)
        pl_exhausted();
    return cetta_class_first(age_classes(o), (uint32_t)i);
}
int pl_compare_variables(Pl *p, VariableOrder **ages, VarId a, VarId b) {
    uint32_t i = variable_age(p, ages, a);
    uint32_t j = variable_age(p, ages, b);
    return (i > j) - (i < j);
}
/* A wake compares the original positions, even when the cells now alias. */
bool pl_variable_precedes(Pl *p, VarId a, VarId b) {
    VariableOrder *o = NULL;
    if (has_number(p->run.scan, a) || has_number(p->run.scan, b))
        return pl_compare_variables(p, &o, a, b) < 0;
    o = pl_variable_order(p);
    return order_position(o, a) < order_position(o, b);
}
/* A class keeps the printed name of its first slot. A frame gives its
 * slots consecutive names when the first of them is printed. */
uint64_t pl_variable_label(Pl *p, VariableOrder **ages, VarId id, uint32_t *age) {
    if (has_number(p->run.scan, id)) {
        *age = number_age(id);
        return PL_NUMBERED | id.base;
    }
    VariableOrder *o = age_index(p, ages);
    size_t i = order_position(o, id);
    *age = UINT32_MAX;
    if (i == SIZE_MAX)
        return 0;
    *age = cetta_class_first(age_classes(o), (uint32_t)i);
    const Age *first = &o->slots[*age];
    PlFrame *f = first->frame;
    uint64_t label = pl_slot_label(f, first->slot);
    if (label)
        return label;
    if (f->label_base == PL_OWN_LABELS)
        return f->labels[first->slot] = ++p->serial;
    return pl_frame_base(p, f) + first->slot;
}
/* Only this first call can fill the fresh slots. All earlier choices
 * predate the frame, and retry undoes all uses of its outputs. Keep the
 * cursor at its original generation and the known inputs unchanged.
 * A MATCH_ATOMS goal carrying a template in term points to the
 * invocation at the start of this record. */
typedef struct {
    Invocation invocation;
    PlFrame *frame;
    uint32_t given;
    Atom *args[];
} FirstCall;

static const FirstCall *first_call(const Goal *g) {
    return g && g->op == MATCH_ATOMS && g->term ? (const FirstCall *)g->invocation : NULL;
}

static void note_slots(VariableOrder *o, PlFrame *f, uint32_t end) {
    for (uint32_t j = f->inherited; j < end; ++j) {
        size_t known = o->current.count;
        if (note_age(f->slots[j], o))
            pl_exhausted();
        if (o->current.count > known) {
            o->slots[known].frame = f;
            o->slots[known].slot = j;
        }
    }
}
/* Every new slot extends the order. Every variable-to-variable write
 * joins two classes. Consuming these edges once avoids following the
 * entire alias chain from every slot at every comparison. A mark whose own
 * slots and writes were not all listed makes a retry read them again. From
 * then on new marks list theirs first, and the charge brings a collection,
 * which lists them for the old ones.
 *
 * A retry of a first call issues its outputs again, as the youngest variables
 * of all. At its mark CALL the frame has only what the head made: list that,
 * because later no write names it again, and do not pass the frame. */
static VariableOrder *extend_order(Pl *p, Scan *s, const FirstCall *call) {
    VariableOrder *o = s->order;
    PlFrame *top = call ? call->frame->parent : s->frames;
    if (!o) {
        s->order = o = calloc(1, sizeof(*o));
        if (!o)
            pl_exhausted();
        o->arena = &s->terms;
    }
    o->fields = s->fields;
    size_t read = 0, again = 0;
    if (top != o->current.through) {
        size_t n = 0;
        for (PlFrame *f = top; f != o->current.through; f = f->parent) {
            size_t entries = 1 + f->count - f->inherited;
            ++n;
            read += entries;
            if (again || f == o->retried.through)
                again += entries;
        }
        ArenaMark before = arena_mark(&p->scratch);
        PlFrame *local[16];
        PlFrame **frames = n <= 16 ? local : pl_raw(&p->scratch, n * sizeof(*frames));
        size_t pos = n;
        for (PlFrame *f = top; f != o->current.through; f = f->parent)
            frames[--pos] = f;
        for (size_t i = 0; i < n; ++i) {
            PlFrame *f = frames[i];
            note_slots(o, f, f->count);
            if (f->delivery == PL_OWN_PLACE)
                o->slots[order_position(o, f->slots[0]->var_id)].own = true;
        }
        arena_reset(&p->scratch, before);
        o->current.through = top;
    }
    if (call)
        note_slots(o, call->frame, call->given);
    BindingsBuilder *bb = search_context_builder(&s->search);
    if (!bindings_builder_visit_bound_since(bb, o->current.writes, note_alias, s))
        pl_exhausted();
    BindingsBuilderWriteMark since = o->current.writes, until = o->retried.writes;
    o->current.writes = bindings_builder_write_mark(bb);
    again += writes_between(since, until);
    read += writes_between(since, o->current.writes);
    s->charge += again * sizeof(Age);
    o->again += again;
    o->again -= read - again < o->again ? read - again : o->again;
    return o;
}
static VariableOrder *pl_variable_order(Pl *p) {
    p->run.scan->ordered = true;
    return extend_order(p, p->run.scan, NULL);
}
/* The store knows the frame of new slots. False if memory was refused. */
static bool open_locals(Scan *s) {
    const VarId first = var_id_from_base(1);
    return s->opened || cetta_frame_identity_is_none(s->locals) ||
           (s->opened = bindings_builder_register_contextual_frame(
                search_context_builder(&s->search), &first, 1, s->locals));
}
/* An alternative belongs to the existing choice stack. Its saved view
 * holds no resources of its own. A cut can discard it by dropping the
 * stack entry, while retry restores values and frame identities together. */
static inline Goal *save_scan(Pl *p, Scan *s, Goal *resume, bool list) {
    if (!open_locals(s))
        pl_exhausted();
    if (list)
        extend_order(p, s, first_call(resume));
    PlState saved = save_state(s);
    Saved *a = pl_raw(&s->terms, sizeof(*a));
    a->restore = (Goal){.op = RESTORE_ATOMS, .next = resume};
    if (s->order) {
        a->restore.ages = pl_raw(&s->terms, sizeof(AgePoint));
        *a->restore.ages = s->order->current;
    }
    a->state = saved;
    a->retained = s->retained;
    a->issued = s->issued;
    return &a->restore;
}
/* RESUME for an alternative that also restores the present bindings. A query
 * that only reads facts goes back to its start by itself. */
Goal *pl_scan_save(Pl *p, Goal *resume) {
    Scan *s = p->run.scan;
    return s->only_facts ? resume : save_scan(p, s, resume, s->order && s->order->again);
}

static bool named_pair(Atom *a, Name name) {
    return a->kind == ATOM_EXPR && a->expr.len == 3 && atom_is_symbol(a->expr.elems[0], name);
}
/* Validate all qualifier positions, keeping the innermost context. The
 * application and its operands still belong to the caller's frame. */
static Atom *plain_call(Pl *p, Atom *value, Atom **module) {
    PlRound round = {0};
    while (named_pair(value, ":")) {
        Atom *m = (Atom *)pl_scan_resolve(p, value->expr.elems[1]);
        if (m->kind != ATOM_SYMBOL || pl_comes_back(&round, value))
            return NULL;
        *module = m;
        value = (Atom *)pl_scan_resolve(p, value->expr.elems[2]);
    }
    return value;
}
static Atom *control_atom(Pl *p, const char *name, Atom *first, Atom *second);
/* The goal T with MODULE before it, if one can matter. The goals that T holds
 * have it from there when T runs. */
static Atom *module_goal(Pl *p, Atom *module, Atom *t) {
    if (named_pair(t, ":"))
        return t;
    Atom *goal = t->kind == ATOM_VAR ? NULL : goal_form(p, t);
    if (!goal)
        return control_atom(p, ":", module, t);
    bool symbol = goal->kind == ATOM_SYMBOL;
    Name name = pl_symbol_spelling(p, symbol ? atom_symbol_current_id(goal) : atom_symbol_current_id(goal->expr.elems[0]));
    unsigned arity = symbol ? 0 : goal->expr.len - 1;
    bool own = !pl_in_place(pl_name_opcode(p, name, arity));
    if (own && module->kind == ATOM_SYMBOL && pl_protected(p, name, arity)) {
        Pred *pred = pl_pred_in(p, pl_symbol_spelling(p, atom_symbol_current_id(module)), name, arity, false);
        own = pred && pred->defined;
    }
    if (!own) {
        if (!pl_uses_module(pl_module_use(p, name, arity)))
            return goal;
    }
    return control_atom(p, ":", module, goal);
}
/* The calls and names inside T belong to MODULE. In (A->B ; C) the module goes
 * to A and B at once: nothing may come between the condition and C. */
static Atom *module_arguments(Pl *p, Atom *module, Atom *t, Name name) {
    unsigned arity = t->kind == ATOM_SYMBOL ? 0 : t->expr.len - 1;
    PlModuleUse use = pl_module_use(p, name, arity);
    if (!pl_uses_module(use))
        return t;
    Atom *result = atom_expr_builder_begin(&p->run.scan->terms, arity + 1);
    if (!result)
        pl_exhausted();
    memcpy(result->expr.elems, t->expr.elems, (arity + 1) * sizeof(Atom *));
    for (unsigned i = 0; i < arity; i++) {
        Atom **x = &result->expr.elems[i + 1];
        if (use.goals >> i & 1) {
            Op op = i || pl_control_opcode(p, name, arity) != EITHER ? CALL : syntax_opcode(p, *x);
            bool condition = op == IF || op == SOFT_IF;
            *x = condition ? module_arguments(p, module, *x, op == IF ? "->" : "*->")
                           : module_goal(p, module, *x);
        }
        else if ((use.named >> i & 1) && !named_pair((Atom *)pl_scan_resolve(p, *x), ":"))
            *x = control_atom(p, ":", module, *x);
    }
    if (!(result = atom_expr_builder_finish(&p->run.scan->terms, result)))
        pl_exhausted();
    return result;
}
/* No call runs GOAL with the N arguments EXTRA. Unless that has raised the
 * error already, the image does. There is none if an unknown procedure only fails. */
static void uncallable(Pl *p, Atom *goal, Atom *const *extra, unsigned n) {
    if (p->error)
        return;
    Name module = NULL;
    Term *t = pl_image(p, goal).goal;
    if (pl_swi(p))
        t = pl_strip_module(p, t, &module);
    if (t && pl_tag(t) == VARIABLE)
        pl_instantiation(p);
    else if (t && pl_swi(p) && pl_is_nil(p, t)) {
        pl_unknown(p, module, t, n);
        return;
    } else if (t && !pl_callable(t))
        pl_type(p, "callable", t);
    else if (t && pl_arity(t) + n > PL_MAX_ARITY)
        pl_error(p, "representation_error", "max_arity", NULL);
    else if (t && pl_arity(t) + n == 2 && !strcmp(pl_name(t), ":")) {
        pl_unknown(p, NULL, atom(p, ":"), 2);
        return;
    } else if (t) {
        Term **args = pl_raw(p->heap, (n + 1) * sizeof(*args));
        for (unsigned i = 0; i < n; i++)
            args[i] = pl_image(p, extra[i]).goal;
        t = pl_extend_arguments(p->heap, t, args, n);
        if (pl_goal_term(p, t))
            pl_type(p, "callable", t);
    }
    assert(p->error);
}
static Goal *refuse(Pl *p, Goal *g, Atom *goal, Atom *const *extra, unsigned n) {
    p->context = "call";
    p->context_arity = n + 1;
    uncallable(p, goal, extra, n);
    return pl_goal(p, FAIL, g->next, g->handler, g->cut);
}
/* Whether some call runs GOAL, which can name a module. Otherwise this
 * raises the error. */
bool pl_check_callable(Pl *p, Atom *goal) {
    Atom *module = NULL, *plain = plain_call(p, (Atom *)pl_scan_resolve(p, goal), &module);
    if (plain && goal_form(p, plain))
        return true;
    Name context = NULL;
    Term *t = pl_strip_module(p, pl_image(p, goal).goal, &context);
    return t && (pl_tag(t) == VARIABLE ? pl_instantiation(p) : pl_type(p, "callable", t));
}
/* A program can have a definition of a control construct. Only a call by
 * call/N, or of an atom alone, asks for it. */
static Pred *own_construct(Pl *p, Atom *module, Atom *call) {
    if (!pl_swi(p) || syntax_opcode(p, call) == CALL)
        return NULL;
    bool symbol = call->kind == ATOM_SYMBOL;
    Name name = pl_symbol_spelling(p, symbol ? atom_symbol_current_id(call) : atom_symbol_current_id(call->expr.elems[0]));
    Name in = !module || atom_is_symbol(module, "user") ? NULL
                                                        : pl_symbol_spelling(p, atom_symbol_current_id(module));
    Pred *pred = pl_lookup_procedure(p, in, name, symbol ? 0 : call->expr.len - 1);
    return pred && pred->defined ? pred : NULL;
}
/* Prepare the target once, in the binding state at call entry.
 * Its predicate cursor opens on the following transition. If it is a call of
 * the program's OWN definition of a construct, the value is that call. Goals
 * INSIDE a body end with it, and those of a call with a mark if they need one. */
static Atom *callable(Pl *p, Atom *value, Atom *const *extra, unsigned n, bool inside,
                      Pred **own) {
    Scan *s = p->run.scan;
    if (value->kind == ATOM_VAR)
        value = (Atom *)pl_scan_resolve(p, value);
    Atom *module = NULL;
    if (n && pl_swi(p) && !(value = plain_call(p, value, &module)))
        return NULL;
    if (!(value = goal_form(p, value)))
        return NULL;
    if (n) {
        bool symbol = value->kind == ATOM_SYMBOL;
        size_t used = symbol ? 1 : value->expr.len;
        if (!pl_procedure_arity(p, used - 1 + n))
            return NULL;
        Atom *call = atom_expr_builder_begin(&s->terms, used + n);
        if (!call)
            pl_exhausted();
        if (symbol)
            call->expr.elems[0] = value;
        else
            memcpy(call->expr.elems, value->expr.elems, used * sizeof(Atom *));
        memcpy(call->expr.elems + used, extra, n * sizeof(Atom *));
        value = atom_expr_builder_finish(&s->terms, call);
        if (!value)
            pl_exhausted();
        if (pl_swi(p) && named_pair(value, ":"))
            return NULL;
        if (own && (*own = own_construct(p, module, value)))
            return value;
        if (module)
            value = control_atom(p, ":", module, value);
    } else if (own && value->kind == ATOM_SYMBOL && (*own = own_construct(p, NULL, value)))
        return value;
    Op op = syntax_opcode(p, value);
    bool guards = op == DETERMINE_REST;
    if ((pl_branch(op) || only_goal(p, value, op)) &&
        !(value = control_tree(p, value, true, &guards)))
        return NULL;
    return guards && !inside
               ? control_atom(p, ",", value, control_atom(p, PL_REST_END, NULL, NULL)) : value;
}
static Atom *meta_head(Pl *, Atom *, uint64_t, Atom *);
static Goal *enclosed_goal(Pl *, Pred *, const Goal *, Atom *);
static Goal *checked_goal(Pl *, Pred *, const Goal *, Atom *);
static bool stop_at_call(const Pl *p, const Pred *pred, const Goal *source) {
    if (!p->debug || (source && source->port == PL_DEBUG_INSPECTED))
        return false;
    if (pred->spies && pl_spied(p, pred))
        return true;
    /* A meta-call or generator may have no source site before lookup.
     * A call already observed at its source must be entered only once. */
    return p->run.tracing && (!source || source->port != PL_DEBUG_ENTERED) &&
           !(pred->marks & PL_HIDDEN) && !pl_library_module(p, pred->module);
}
/* Whether a call of PRED is more than one of its clauses. */
static bool surrounded(Pl *p, Pred *pred, Atom *goal, const Goal *source) {
    if (p->debug && stop_at_call(p, pred, source))
        return true;
    if (!pred->enclosed)
        return false;
    if (p->run.producer && !pred->tabled && pred->dynamic && pred->source_modes) {
        if (!goal)
            goal = pl_frame_atom(p, &p->run.scan->terms, source->compiled.code->term,
                                 source->compiled.frame);
        pl_table_reads(p, pred, goal, source ? source->next : NULL);
    }
    return pred->wrapping || pred->tabled || (pred->marks & PL_DET);
}
/* The call VALUE of PRED. What follows it is added when it starts. */
static Goal *own_call(Pl *p, Pred *pred, Atom *value) {
    if (pred->meta_arguments && !(value = meta_head(p, value, pred->meta_arguments, NULL)))
        return pl_goal(p, FAIL, NULL, p->run.step_handler, 0);
    if (surrounded(p, pred, value, NULL))
        return enclosed_goal(p, pred, &(Goal){.handler = p->run.step_handler}, value);
    Atom **inputs = NULL;
    if (pred->arity) {
        inputs = pl_raw(&p->run.scan->terms, pred->arity * sizeof(*inputs));
        for (unsigned i = 0; i < pred->arity; ++i)
            inputs[i] = pl_settle(p, value->expr.elems[i + 1]);
    }
    Cursor cursor;
    pl_atom_inputs(p, pred, inputs, &cursor);
    return selected_inputs(p, pred, inputs, cursor, NULL);
}
/* The goals of VALUE are fixed. */
static Goal *ready_target(Pl *p, Op op, Atom *value, Goal *rest, size_t cut) {
    Goal *ready = pl_goal(p, op, rest, p->run.step_handler, cut);
    ready->target = pl_syntax_goal(p, value, NULL, 0);
    ready->target->fixed = pl_swi(p);
    ready->target->inside = op == NEGATE;
    return ready;
}
static Goal *meta_target(Pl *p, Op op, Atom *value, Atom *const *extra, unsigned n, Goal *rest,
                         size_t cut) {
    Pred *own = NULL;
    value = callable(p, value, extra, n, op == NEGATE, &own);
    if (!value)
        return NULL;
    if (!own)
        return ready_target(p, op, value, rest, cut);
    Goal *ready = pl_goal(p, op, rest, p->run.step_handler, cut);
    ready->target = own_call(p, own, value);
    return ready;
}
/* The term T of the heap as a goal. */
Goal *pl_call_term(Pl *p, Term *t, Goal *rest, Handler *h) {
    Scan *s = p->run.scan;
    Atom *goal = pl_capture_term(p, t, &s->terms);
    if (pl_assigns(p))
        goal = pl_fresh_image(p, goal);
    if (!pl_assigns(p) && atom_has_vars(goal)) {
        PlFrame *vars = pl_variable_frame(s, goal);
        vars->parent = s->frames;
        s->frames = vars;
    }
    Goal *next = pl_syntax_goal(p, goal, rest, p->run.depth);
    next->handler = h;
    return next;
}
/* A goal that runs VALUE with its own cuts. If no call runs it this raises
 * the error, in the present context, and gives NULL. */
Goal *pl_call_atom(Pl *p, Atom *value, Goal *rest, Handler *h, size_t cut) {
    if (!pl_check_callable(p, value))
        return NULL;
    Goal *ready = meta_target(p, META, value, NULL, 0, rest, cut);
    if (ready)
        ready->handler = ready->target->handler = h;
    else
        uncallable(p, value, NULL, 0);
    return ready;
}
static Atom *control_atom(Pl *p, const char *name, Atom *first, Atom *second) {
    Arena *pool = &p->run.scan->terms;
    SymbolId id = symbol_try_intern_cstr(p->symbols, name);
    Atom *head = id ? atom_symbol_canonical(id) : NULL;
    Atom *value = !head || !first ? head
                  : second        ? atom_expr3(pool, head, first, second)
                                  : atom_expr2(pool, head, first);
    if (!value)
        pl_exhausted();
    return value;
}
/* A named nonterminal is a closure with two extra arguments. SWI-Prolog
 * checks the list boundaries, leaving an open tail unexamined. */
static Goal *nonterminal(Pl *p, Goal *g, unsigned arity, Atom *const *args) {
    Atom *module = NULL;
    Atom *rule = plain_call(p, (Atom *)pl_scan_resolve(p, args[0]), &module);
    if (!rule || !(rule = goal_form(p, rule)))
        return NULL;
    bool atom = rule->kind == ATOM_SYMBOL;
    SymbolId id = atom_head_symbol_id(rule);
    if (id == SYMBOL_ID_NONE)
        return NULL;
    if (!pl_nonterminal(p, pl_symbol_spelling(p, id), atom ? 0 : rule->expr.len - 1))
        return NULL;
    Atom *bounds[] = {args[1], arity == 3 ? args[2] : cetta_term_nil(&p->run.scan->terms, p->lists)};
    if (!bounds[1])
        pl_exhausted();
    for (unsigned i = 0; pl_swi(p) && i < 2; ++i) {
        const Atom *a = pl_scan_resolve(p, bounds[i]);
        if (a->kind != ATOM_VAR && !cetta_term_is_nil(a, p->lists) &&
            !(a->kind == ATOM_EXPR && a->expr.len == 3 && atom_head_symbol_id(a) == p->lists.cell))
            return NULL;
    }
    return meta_target(p, META, args[0], bounds, 2, g->next, g->cut);
}
/* Any other grammar body becomes the goal that the expander gives it. */
static Goal *grammar_target(Pl *p, Goal *g, unsigned arity, Atom *const *args) {
    Goal *ready = nonterminal(p, g, arity, args);
    if (ready)
        return ready;
    Mark before = mark(p);
    Atom *call = atom_expr_builder_begin(&p->run.scan->terms, arity + 1);
    if (!call)
        pl_exhausted();
    call->expr.elems[0] = control_atom(p, "phrase", NULL, NULL);
    memcpy(call->expr.elems + 1, args, arity * sizeof(Atom *));
    if (!(call = atom_expr_builder_finish(&p->run.scan->terms, call)))
        pl_exhausted();
    PlImage image = pl_image(p, call);
    p->context = "phrase";
    p->context_arity = arity;
    Term *goal = pl_phrase_goal(p, image.goal);
    if (!goal)
        return pl_goal(p, FAIL, g->next, g->handler, g->cut);
    Atom *target = pl_image_term(p, &image, goal);
    pl_reset(p, before);
    return meta_target(p, META, target, NULL, 0, g->next, g->cut);
}
/* A meta-call fixes its target when it runs, unless that is FIXED with the
 * body around it, as the goal of \+/1 and $/1 can be. once/1 gives the call
 * its own cut barrier, then commits exactly the alternatives that the call
 * created, keeping older choices, so cleanups inside the call finish on
 * commit. */
static Goal *control_target(Pl *p, Goal *g, Name name, unsigned arity, Atom *const *args,
                            bool fixed) {
    if (first_success(name, arity)) {
        Goal *commit = pl_goal(p, COMMIT, g->next, p->run.step_handler, p->run.depth);
        Goal *ready = meta_target(p, META, args[0], NULL, 0, commit, g->cut);
        if (!ready)
            return refuse(p, g, args[0], NULL, 0);
        return ready;
    }
    if (pl_phrase_call(p, name, arity))
        return grammar_target(p, g, arity, args);
    if (swi_control(p, name, arity)) {
        if (!strcmp(name, "ignore")) {
            Atom *yes = control_atom(p, "true", NULL, NULL);
            Atom *test = control_atom(p, "->", control_atom(p, "call", args[0], NULL), yes);
            return meta_target(p, META, control_atom(p, ";", test, yes), NULL, 0, g->next,
                               g->cut);
        }
        Atom *goal = args[0];
        if (arity == 2)
            goal = control_atom(p, ",", control_atom(p, "call", args[0], NULL),
                                control_atom(p, "\\+", control_atom(p, "call", args[1], NULL),
                                             NULL));
        Goal *ready = meta_target(p, NEGATE, goal, NULL, 0, g->next, g->cut);
        return ready ? ready : refuse(p, g, goal, NULL, 0);
    }
    Op op = pl_control_opcode(p, name, arity);
    if (op == DETERMINE) {
        Atom *call = fixed ? args[0] : callable(p, args[0], NULL, 0, true, NULL);
        if (!call)
            return refuse(p, g, args[0], NULL, 0);
        Goal *ready = pl_goal(p, DETERMINE, g->next, p->run.step_handler, g->cut);
        ready->fixed = true;
        ready->once.predicate = NULL;
        ready->once.call = call;
        ready->once.declared = "goal";
        return ready;
    }
    if (op != NEGATE)
        op = META;
    else if (fixed)
        return ready_target(p, op, args[0], g->next, g->cut);
    Goal *ready = meta_target(p, op, args[0], args + 1, arity - 1, g->next, g->cut);
    if (ready && op == META && (g->compiled.code || g->inside) &&
        ready->target->op == ENTER_ATOMS)
        ready->target->compiled.entered = g->compiled.entered;
    return ready ? ready : refuse(p, g, args[0], args + 1, arity - 1);
}

/* The leftmost call in a straight-line prefix can supply its fresh
 * outputs directly. Until that call no goal or choice can observe
 * the local slots. A later use, repeated output or branch needs the
 * ordinary activation instead. */
static bool starts_locals(Code *code, uint32_t given, uint32_t count) {
    while (code->op == BOTH)
        code = code->left;
    if (code->op != CALL)
        return false;
    Term *call = pl_plain_goal(code);
    if (pl_arity(call) > PL_INPUT_LIMIT)
        return false;
    uint32_t next = given;
    for (unsigned i = 0; i < pl_arity(call); i++) {
        Term *arg = raw_arg(call, i);
        if (pl_tag(arg) != VARIABLE)
            return false;
        uint32_t v = pl_variable_id(arg);
        if (v >= given && v != next++)
            return false;
    }
    return next == count;
}
static void fresh_range(Scan *s, PlFrame *f, uint32_t start, uint32_t end) {
    if (start >= end)
        return;
    s->issued += end - start;
    if (cetta_frame_identity_is_none(s->locals) && !cetta_frame_identity_acquire(&s->locals))
        pl_exhausted();
    for (uint32_t i = start; i < end; ++i) {
        uint32_t slot;
        if (!cetta_frame_identity_new_slot(s->locals, 0, &slot))
            pl_exhausted();
        VarId id = var_epoch_id(var_id_from_base(slot), s->locals);
        f->slots[i] = atom_var_with_literal(&s->terms, "_", id);
        if (!f->slots[i])
            pl_exhausted();
    }
}
void pl_fresh_slots(Scan *s, PlFrame *f, uint32_t start) {
    fresh_range(s, f, start, f->count);
}
/* What the clause was to compute itself becomes a variable. */
void pl_complete_slots(Scan *s, PlFrame *f) {
    for (uint32_t i = 0; i < f->count; ++i)
        if (!f->slots[i])
            fresh_range(s, f, i, i + 1);
}
Atom *pl_new_variable(Pl *p, Arena *pool, PlMade *made) {
    Scan *s = p->run.scan;
    if (pl_assigns(p))
        return pl_field(s, pool, pl_new_fields(s, 1));
    PlFrame *f = made->frame;
    if (!f || f->count == made->room) {
        made->room = f ? 2 * made->room : 4;
        f = pl_raw(&s->terms, sizeof(*f) + (size_t)made->room * sizeof(*f->slots));
        *f = (PlFrame){.parent = s->frames};
        s->frames = made->frame = f;
    }
    uint32_t slot = f->count++;
    pl_fresh_slots(s, f, slot);
    return f->slots[slot];
}
/* The reader numbers its slots from one in a fresh frame. Present the
 * complete schema before saving the first choice, so a retry restores
 * values within the same frame and never rebuilds its presentation. */
static void register_slots(Pl *p, Scan *s, PlFrame *f) {
    if (bindings_frame_schema_len(p->reader_schema) != f->count) {
        ArenaMark mark = arena_mark(&p->scratch);
        VarId *ids = pl_raw(&p->scratch, (size_t)f->count * sizeof(*ids));
        for (uint32_t i = 0; i < f->count; i++)
            ids[i] = var_id_from_base((uint64_t)i + 1);
        BindingsFrameSchema *next = bindings_frame_schema_new_presented(ids, f->slots, f->count);
        arena_reset(&p->scratch, mark);
        if (!next)
            pl_exhausted();
        bindings_frame_schema_release(p->reader_schema);
        p->reader_schema = next;
    }
    if (!bindings_builder_register_complete_frame_schema(search_context_builder(&s->search),
                                                         p->reader_schema,
                                                         var_epoch_suffix(f->slots[0]->var_id)))
        pl_exhausted();
}
/* A goal without reader names, such as a directive or a copied
 * initializer, numbers its variables in first-occurrence order, the
 * order in which a reader lists them, under hidden names. The graph
 * walk keeps repeated, anonymous and aliased variables and cycles. */
static void hidden_inventory(Pl *p, Term *goal) {
    size_t n;
    Term **vars = pl_vars(p, goal, &n);
    Vars inventory = {0};
    for (size_t i = 0; i < n; i++)
        PUSH_TEMP(inventory.items, inventory.len, inventory.cap, ((Variable){"_", vars[i], 1}));
    pl_drop(vars);
    pl_keep(inventory.items);
    pl_drop(p->run.vars.items);
    p->run.vars = inventory;
}
/* The reader has already inventoried its variables in lexical order,
 * unless hidden asks for an inventory of the goal itself. Give them one
 * activation and build the call directly in its arena. A structured
 * client supplies its projection in the same variable context. With
 * first set, the machine commits when the goal first succeeds. */
/* The answer tells whether an input is a compound. */
static bool build_query(Pl *p, Scan *s, Term *query, PlFrame *frame) {
    if (!s->pred || !s->pred->arity) {
        s->goal = pl_reader_atom(p, &s->terms, query, frame);
        return false;
    }
    bool compound = false;
    unsigned arity = s->pred->arity;
    s->frames = frame;
    s->inputs = pl_raw(&s->terms, (size_t)arity * sizeof(*s->inputs));
    /* A variable of its own gets its number when the parts are built. */
    for (unsigned i = 0; i < 2 * arity; i++) {
        Term *a = raw_arg(query, i % arity);
        if ((i < arity) == (pl_tag(a) == VARIABLE))
            continue;
        Atom *input = pl_reader_atom(p, &s->terms, a, frame);
        s->inputs[i % arity] = input;
        compound |= input->kind == ATOM_EXPR;
    }
    return compound;
}
/* At the prompt the variables of a query are there before its terms, in the
 * order in which the terms have met them here. So an assignment to a term
 * leaves the variable that stands there alone. */
static PlFrame *variables_first(Pl *p, const PlFrame *met) {
    Scan *s = p->run.scan;
    uint32_t n = met->count, first = s->start.state.placed + 1, numbers = s->placed + 1 - first;
    uint32_t *slot = pl_alloc(&p->scratch, ((size_t)numbers + 1) * sizeof(*slot));
    for (uint32_t i = 0; i < n; ++i)
        if (met->slots[i])
            slot[met->slots[i]->var_id.base - first] = i + 1;
    return_to(p, &s->start.state);
    PlFrame *f = pl_alloc(&s->terms, sizeof(*f) + n * sizeof(Atom *));
    f->count = n;
    for (uint32_t i = 0; i < numbers; ++i)
        if (slot[i])
            f->slots[slot[i] - 1] = pl_field(s, &s->terms, pl_new_fields(s, 1));
    return f;
}
void pl_open_parsed(Pl *p, Term *query, Term *projection, bool first, bool hidden) {
    assert(p->symbols == g_symbols);
    if (pl_tag(query) != FUNCTOR ||
        pl_branch(pl_control_opcode(p, pl_name(query), pl_arity(query)))) {
        /* A variable is called when it runs. Validate the unchosen arms
         * too. Keep exceptions, which name the query itself, pending for
         * next() on the same boundary as any other query. */
        p->context = NULL;
        p->context_arity = 0;
        query = pl_goal_term(p, query);
        if (!query) {
            Term *error = p->error;
            pl_prepare(p);
            p->error = error;
            return;
        }
    }
    Pred *pred;
    Op op = entry(p, pl_name(query), pl_arity(query), &pred);
    if (pl_swi(p) && pl_mentions_assignment(p, query))
        pl_note_assignments(p, query);
    if (hidden)
        hidden_inventory(p, projection ? projection : query);
    Scan *s = begin_activation(p, pred, op);
    size_t n = p->run.vars.len;
    if (n > UINT32_MAX || n > (SIZE_MAX - sizeof(PlFrame)) / sizeof(Atom *))
        pl_exhausted();
    PlFrame *frame = pl_raw(&s->terms, sizeof(*frame) + n * sizeof(Atom *));
    *frame = (PlFrame){.count = n};
    bool numbered = n && pl_assigns(p);
    if (numbered)
        memset(frame->slots, 0, n * sizeof(*frame->slots));
    else if (n) {
        pl_fresh_slots(s, frame, 0);
        close_locals(s);
        frame->parent = s->frames;
        s->frames = frame;
    }
    bool compound = build_query(p, s, query, frame);
    if (numbered && !hidden) {
        frame = variables_first(p, frame);
        compound = build_query(p, s, query, frame);
    }
    bool direct = !p->run.vars.attributes && !projection && n == 1 && pred &&
                  !pred->rules && !pred->matches && !compound;
    /* A flat fact can return its only slot without a write. If a
     * later edit introduces a rule, the builder admits the frame on
     * demand as for any other fresh activation. */
    if (n && !direct && !numbered)
        register_slots(p, s, frame);
    if (projection)
        s->projection = pl_reader_atom(p, &s->terms, projection, frame);
    for (size_t i = 0; numbered && i < n; ++i)
        if (!frame->slots[i])
            frame->slots[i] = pl_field(s, &s->terms, pl_new_fields(s, 1));
    if (p->run.vars.attributes) {
        Atom *attrs = pl_reader_atom(p, &s->terms, p->run.vars.attributes, frame);
        pl_wait_again(p, attrs, false);
        p->run.vars.attributes = NULL;
    }
    if (p->run.vars.quotations) {
        /* The frame now owns the private results of the quotations.
         * Project the original lexical inventory only. */
        for (Term *qs = p->run.vars.quotations; pl_is_cell(p, qs); qs = raw_arg(qs, 1)) {
            assert(n && !strcmp(p->run.vars.items[n-1].name, "_"));
            --n;
        }
        p->run.vars.quotations = NULL;
        p->run.vars.len = n;
    }
    if (projection)
        p->run.vars.len = 0;
    else if (n == 1)
        s->projection = frame->slots[0];
    else {
        s->projection = pl_require_atom(cetta_term_nil(&s->terms, s->constructors));
        Atom *dot = n ? pl_require_atom(atom_symbol_canonical(s->constructors.cell)) : NULL;
        while (n)
            s->projection = pl_require_atom(atom_expr3(&s->terms, dot, frame->slots[--n],
                                                       s->projection));
    }
    if (!s->projection || (!s->goal && !s->inputs))
        pl_exhausted();
    s->base = save_state(s);
    pl_prepare(p);
    p->run.first = first;
    p->run.named = !hidden;
}

static bool supply_locals(Pl *p, Clause *c, Term *call, PlFrame *f, Atom *const *args) {
    Atom *head = pl_clause_head(p, c, &p->run.scan->terms);
    for (unsigned i = 0; i < pl_arity(call); i++) {
        Atom *image = head->expr.elems[i + 1];
        if (!args[i])
            f->slots[pl_variable_id(raw_arg(call, i))] = image;
        else if (!p->run.scan->equal(args[i], image))
            return false;
    }
    return true;
}
static bool another(Pl *p, Cursor *rows, Atom *const *inputs, bool called);
static int first_inputs(Pl *p, Pred *pred, Goal *g, Term *call, PlFrame *f, uint32_t given) {
    if (pl_assigns(p) || pred->matches)
        return -1;
    Atom *args[PL_INPUT_LIMIT];
    for (uint32_t i = 0; i < pred->arity; i++) {
        uint32_t v = pl_variable_id(raw_arg(call, i));
        Atom *a = v < given ? f->slots[v] : NULL;
        if (a && a->kind == ATOM_VAR)
            a = (Atom *)pl_scan_resolve(p, a);
        if (a && a->kind != ATOM_SYMBOL &&
            (a->kind != ATOM_GROUNDED ||
             (a->ground.gkind != GV_INT && a->ground.gkind != GV_FLOAT)))
            return -1;
        args[i] = a;
    }
    Cursor cur;
    pl_atom_inputs(p, pred, args, &cur);
    Clause *c = pl_take(p, &cur);
    if (!c)
        return 0;
    if (c->slots || c->code != &p->fact)
        return -1;
    if (another(p, &cur, args, true)) {
        size_t bytes = pred->arity * sizeof(Atom *);
        FirstCall *r = pl_raw(p->heap, sizeof(*r) + bytes);
        r->invocation = (Invocation){.inputs = r->args, .cursor = cur};
        r->frame = f;
        r->given = given;
        memcpy(r->args, args, bytes);
        Goal *retry = call_goal(p, &r->invocation, g->next, p->run.depth);
        retry->term = call;
        pl_choice(p, retry);
    }
    return supply_locals(p, c, call, f, args);
}

/* The other slots of a clause that goes on with CODE. What the first goals
 * compute goes straight into its slot, because no choice returns to them. One
 * does if a waiting goal, which the head or such a result has woken, has
 * another answer: then they need variables. */
static void body_slots(Pl *p, Scan *s, Clause *c, Code *code, PlFrame *frame) {
    frame->count = c->slots;
    size_t given = c->head_slots, n = c->slots;
    if (n > given) {
        if ((p->debug && (c->observed || p->run.tracing)) ||
            (p->run.producer && (c->owner->kept & PL_MONOTONIC)))
            pl_fresh_slots(s, frame, given);
        else if (c->computed_from < n && !pl_waits(p)) {
            fresh_range(s, frame, given, c->computed_from);
            memset(frame->slots + c->computed_from, 0,
                   (c->computed_to - c->computed_from) * sizeof(*frame->slots));
            if (c->computed_to < n)
                pl_fresh_slots(s, frame, c->computed_to);
            if (c->after_command)
                frame->pending = n - given;
        } else if (starts_locals(code, given, n))
            frame->pending = n - given;
        else
            pl_fresh_slots(s, frame, given);
    }
}
static Goal *open_body(Pl *p, Scan *s, Clause *c, Atom *const *inputs, Goal *rest, size_t cut) {
    if (c->code == &p->fact)
        return rest;
    size_t n = c->slots;
    PlFrame *frame = pl_raw(&s->terms, sizeof(*frame) + n * sizeof(Atom *));
    *frame = (PlFrame){.parent = s->frames, .origin = c, .inherited = c->head_slots};
    s->frames = frame;
    if (c->head_slots)
        memcpy(frame->slots, inputs, c->head_slots * sizeof(Atom *));
    body_slots(p, s, c, c->code, frame);
    return pl_shared_code(p, c->code, frame, rest, cut);
}
static bool enter_rule(Pl *, Scan *, Goal *, Clause *, Atom *const *);
/* A caller waits at most once on the current result. The first
 * unfinished register in each frame starts the ordinary fresh suffix.
 * Reconnect the child's result to its caller before a choice or a move. */
static void expose_locals(Pl *p, Goal *g) {
    Scan *s = p->run.scan;
    Atom **waiting = NULL;
    uint32_t needed = 0;
    for (;;) {
        PlFrame *f = g->compiled.frame;
        assert(f->delivery);
        uint32_t i = f->inherited;
        while (i < f->count && f->slots[i])
            ++i;
        pl_fresh_slots(s, f, i);
        if (waiting) {
            assert(i == needed && needed < f->count);
            *waiting = f->slots[needed];
        }
        uint32_t link = f->delivery;
        f->delivery = 0;
        if (link == 1)
            break;
        needed = link - 2;
        waiting = &f->slots[f->inherited - 1];
        g = g->next;
        /* A non-tail call still has a suffix in the same frame. */
        if (g->compiled.frame == f)
            g = g->next;
    }
}

/* CALL is arg(N, Term, A) for an unbound N. */
static Goal *each_argument(Pl *p, Goal *g, Atom *call, Goal *rest) {
    Scan *s = p->run.scan;
    s->open_position = false;
    const Atom *term = pl_scan_resolve(p, call->expr.elems[2]);
    Atom *system = control_atom(p, "system", NULL, NULL);
    Atom *range[] = {control_atom(p, "between", NULL, NULL), atom_int(&s->terms, 1),
                     atom_int(&s->terms, term->kind == ATOM_EXPR ? (int64_t)term->expr.len - 1 : 0),
                     call->expr.elems[1]};
    Atom *positions = atom_expr(&s->terms, range, 4);
    if (!range[1] || !range[2] || !positions)
        pl_exhausted();
    Atom *goal = control_atom(p, ",", control_atom(p, ":", system, positions),
                              control_atom(p, ":", system, call));
    return pl_goal(p, SUCCEED, pl_syntax_goal(p, goal, rest, p->run.depth), g->handler, g->cut);
}
/* The same for CODE in the frame of G. */
Goal *pl_each_argument(Pl *p, Goal *g, const Code *code, Goal *rest) {
    PlFrame *f = g->compiled.frame;
    if (f->delivery)
        expose_locals(p, g);
    pl_complete_slots(p->run.scan, f);
    return each_argument(p, g, pl_frame_atom(p, &p->run.scan->terms, code->term, f), rest);
}

/* A finished instruction has no retry of its own. Its status lives
 * through this step only. Its continuation can still be shared. */
static Goal *completed(Pl *p, Goal *outcome, Goal *g, bool ok) {
    *outcome = (Goal){.op = ok ? SUCCEED : FAIL, .next = g->next, .handler = g->handler};
    if (!ok && p->error) {
        outcome->compiled = g->compiled;
        outcome->raises = true;
    }
    return outcome;
}

/* An invocation borrows its inputs only while trying a unique row.
 * A retry keeps its argument vector under the cursor's checkpoint. */
static void frame_inputs(Pl *p, PlFrame *frame, Term *term, Atom **args) {
    for (unsigned i = 0; i < pl_arity(term); i++) {
        Term *a = raw_arg(term, i);
        args[i] = pl_tag(a) == VARIABLE ? pl_settle(p, frame->slots[pl_variable_id(a)])
                                        : pl_frame_atom(p, &p->run.scan->terms, a, frame);
    }
}
static Goal *frame_call(Pl *p, Pred *pred, Goal *g, Term *term, Goal *outcome) {
    Scan *s = p->run.scan;
    uint32_t n = pred->arity;
    /* A recursive call still counts when it has a direct result slot.
     * Reconnect the caller before a run can publish its answer. */
    if (g->compiled.frame->delivery && g->compiled.frame->delivery != PL_OWN_PLACE &&
        pl_result_call_due(p, pred))
        expose_locals(p, g);
    Atom *local[PL_INPUT_LIMIT];
    Atom **args = n <= PL_INPUT_LIMIT ? local : pl_raw(&s->terms, (size_t)n * sizeof(*args));
    frame_inputs(p, g->compiled.frame, term, args);
    Atom **remaining = NULL;
    int how = g->compiled.frame->delivery ? -1 : function_call(p, pred, args, &remaining, g->next);
    if (how >= 0)
        return completed(p, outcome, g, how);
    if (remaining)
        args = remaining;
    if (how != PL_TRY_LAST && pred->all.first && pl_entry_guard(pred->all.first->clause) &&
        !p->run.tracing) {
        PlFrame *f = g->compiled.frame;
        uint32_t link = 1;
        if (f->delivery) {
            uint32_t dest = pl_variable_id(raw_arg(term, n - 1));
            link = dest == n - 1 ? f->delivery : dest + 2;
        }
        Goal *selected = integer_call(p, pred, args, g->next, link);
        if (selected)
            return selected;
        if (f->delivery) {
            expose_locals(p, g);
            args[n - 1] = f->slots[pl_variable_id(raw_arg(term, n - 1))];
        }
    }
    Cursor cur;
    pl_atom_inputs(p, pred, args, &cur);
    if (how == PL_TRY_LAST)
        cur.exact = pred->all.last;
    Link *one = cur.exact ? cur.exact : cur.wild;
    if (!one && !pred->matches)
        return completed(p, outcome, g, false);
    /* A sole posting cannot yield a retry. A projected ground row
     * can retain the argument vector until capture, even on its last
     * answer. Keep that vector in the arena. */
    if (!p->run.tracing && !pred->matches && !one->next && !(cur.exact && cur.wild) && !one->clause->child &&
        !one->clause->tested_argument && (one->clause->slots || !g->next)) {
        Clause *c = pl_take(p, &cur);
        if (!c)
            return completed(p, outcome, g, false);
        /* Only the callee's continuation can escape. An earlier
         * alternative may still own the suspended caller g. */
        *outcome = (Goal){.next = g->next, .cut = p->run.depth, .handler = g->handler};
        p->run.todo = g->next;
        outcome->op = enter_rule(p, s, outcome, c, args) ? SUCCEED : FAIL;
        outcome->next = p->run.todo;
        return outcome;
    }
    if (args == local) {
        args = n ? pl_raw(&s->terms, (size_t)n * sizeof(*args)) : NULL;
        if (n)
            memcpy(args, local, (size_t)n * sizeof(*args));
    }
    return selected_inputs(p, pred, args, cur, g->next);
}

static bool code_fails(Pl *p, const Code *code) {
    while (code->op == BOTH)
        code = code->right;
    return code->op == FAIL || code->op == THROW_GOAL ||
           (code->op == CALL && has(code->term, "false", 0) && !pl_pred(p, "false", 0, false));
}
/* Whatever follows such a goal is never run and holds no storage. */
bool pl_never_returns(Pl *p, const Goal *g) {
    switch (g->op) {
    case FAIL:
    case REJECT:
    case SAVE_SOLUTION:
    case TABLE_SAVE:
    case TABLE_JOIN: return true;
    case ENTER_ATOMS:
    case BOTH: break;
    default: return false;
    }
    if (g->compiled.code)
        return code_fails(p, g->compiled.code);
    Atom *a = g->compiled.syntax;
    while (named_pair(a, ","))
        a = a->expr.elems[2];
    if (a->kind == ATOM_SYMBOL)
        return atom_is_symbol(a, "fail") ||
               (atom_is_symbol(a, "false") && !pl_pred(p, "false", 0, false));
    return a->kind == ATOM_EXPR && a->expr.len == 2 && atom_is_symbol(a->expr.elems[0], "throw");
}
/* Only leading existential qualifiers belong to the collector.
 * Resolve the control spine at entry, leaving data in its original
 * frame. */
static Goal *collection_goal(Pl *p, Goal *g, Name name, unsigned arity, Atom *const *args) {
    Atom *hidden = NULL, *value = args[1];
    if (!strcmp(name, "bagof") || !strcmp(name, "setof")) {
        hidden = args[0];
        Atom *dot = NULL, *slow = NULL;
        for (size_t depth = 0;; ++depth) {
            value = (Atom *)pl_scan_resolve(p, value);
            /* A qualifier outside an annotation belongs to its goal. */
            Atom *module = NULL, *note = value;
            for (size_t i = 0; named_pair(note, ":") && i < 1024; ++i) {
                module = note->expr.elems[1];
                note = (Atom *)pl_scan_resolve(p, note->expr.elems[2]);
            }
            /* The parts of a cyclic annotation repeat. */
            bool closed = atom_is_rational_value(note);
            if (note == slow || (closed && slow && atom_eq(note, slow))) {
                pl_error(p, "representation_error", "cyclic_term", NULL);
                return pl_goal(p, FAIL, g->next, g->handler, g->cut);
            }
            if (!(depth & (depth - 1)))
                slow = note;
            if (closed) {
                note = pl_open_term(p->run.scan, note);
                value = module ? value : note;
            }
            if (!named_pair(note, "^"))
                break;
            if (!dot)
                dot = atom_symbol_id(&p->run.scan->terms, p->lists.cell);
            if (!dot ||
                !(hidden = atom_expr3(&p->run.scan->terms, dot, note->expr.elems[1], hidden)))
                pl_exhausted();
            if (!module)
                value = note->expr.elems[2];
            else if (!(value = atom_expr3(&p->run.scan->terms, value->expr.elems[0], module,
                                          note->expr.elems[2])))
                pl_exhausted();
        }
    }
    Atom *generator = callable(p, value, NULL, 0, false, NULL);
    if (!generator)
        return refuse(p, g, value, NULL, 0);
    Goal *ready = pl_collect_shared(p, g, name, arity, args, generator, hidden);
    if (ready)
        return ready;
    pl_error(p, "representation_error", "max_arity", NULL);
    return pl_goal(p, FAIL, g->next, g->handler, g->cut);
}

/* A compiled call as a term. Its arguments are made from left to right. */
static Atom *call_atom(Pl *p, Term *t, PlFrame *f) {
    Arena *pool = &p->run.scan->terms;
    Atom *call = atom_expr_builder_begin(pool, pl_arity(t) + 1);
    if (!call || !(call->expr.elems[0] = atom_symbol_id(pool, pl_name_symbol(p, pl_name(t)))))
        pl_exhausted();
    for (unsigned i = 0; i < pl_arity(t); i++)
        call->expr.elems[i + 1] = pl_frame_atom(p, pool, raw_arg(t, i), f);
    if (!(call = atom_expr_builder_finish(pool, call)))
        pl_exhausted();
    return call;
}
static Goal *exception_goal(Pl *p, Goal *g, Op op, Atom *call) {
    Goal *ready = pl_goal(p, op, g->next, g->handler, g->cut);
    ready->compiled = g->compiled;
    if (call) {
        ready->compiled.code = NULL;
        ready->compiled.syntax = call;
    }
    return ready;
}

/* A built-in reads an image of its call, and what it binds returns to the
 * variables of the call. For its next answer it reads the call again, so no
 * choice keeps the image. */
static bool run_image(Pl *p, Goal *g, Goal *item, Atom *call, const PlImage *image, Mark before,
                      bool *found) {
    Scan *s = p->run.scan;
    p->read_text = false;
    bool ok = pl_builtin_call(p, item, found);
    if (item->op == NEXT_ROW)
        return ok;
    if (item->retry.data) {
        if (g->op != RETRY_BUILTIN) {
            if (!call)
                call = pl_capture_term(p, item->term, &s->terms);
            Goal *next = pl_raw(&s->terms, sizeof(*next));
            *next = (Goal){.op = RETRY_BUILTIN, .next = g->next, .handler = g->handler,
                           .cut = g->cut, .retry.data = call};
            g = next;
        }
        g->retry.pos = item->retry.pos;
        pl_choice(p, g);
        p->run.choices[p->run.depth - 1].mark = before;
    }
    ok = ok && pl_return_image(p, image);
    if (p->globals)
        before.assignments = p->globals->assignments;
    if (!p->error)
        pl_reset(p, before);
    return ok;
}
/* What a retry reads again of a call. If the program can assign to the term
 * that it called, the arguments are those that it had then. */
static void own_arguments(Pl *p, const PlCall *call, Atom **own) {
    for (unsigned i = 0; i < call->signature->arity; ++i)
        own[i] = pl_assigns(p) ? pl_settle(p, call->args[i]) : call->args[i];
}
static bool is_listed(const PlCall *call) {
    const Atom *atom = call->atom;
    return atom && atom->kind == ATOM_EXPR && atom->expr.len == call->signature->arity + 2u;
}
/* The answers of a call that found them all lie in one expression, tuple after
 * tuple. It is one more argument of the call that a retry reads. */
static bool next_tuple(Pl *p, const PlCall *call, Atom *all) {
    unsigned arity = call->signature->arity;
    size_t at = call->position * arity;
    Atom *const *tuple = all->expr.elems + at;
    if (at + arity < all->expr.len)
        pl_further(p, call, call->position + 1);
    for (unsigned i = 0; i < arity; ++i)
        if (tuple[i] != call->args[i] && !meet(p, call->args[i], tuple[i]))
            return false;
    return true;
}
void pl_answer_row(const PlCall *call, PlAnswers *found, Atom *const *values) {
    for (unsigned i = 0; i < call->signature->arity; ++i)
        PUSH_TEMP(found->values, found->count, found->room, values[i] ? values[i] : call->args[i]);
}
void pl_answer(Pl *p, const PlCall *call, PlAnswers *found, Atom *a, Atom *b, Atom *c) {
    Atom *values[] = {a, b, c};
    assert(call->signature->arity && call->signature->arity <= sizeof(values) / sizeof(*values));
    pl_answer_row(call, found, values);
}
bool pl_answers(Pl *p, const PlCall *call, PlAnswers *found) {
    if (!found->count)
        return false;
    Arena *pool = &p->run.scan->terms;
    unsigned arity = call->signature->arity;
    Atom *parts[PL_CALL_ARITY + 2] = {pl_symbol_atom(p, call->signature->name)};
    own_arguments(p, call, parts + 1);
    Atom *all = parts[arity + 1] = atom_expr(pool, found->values, found->count);
    pl_drop(found->values);
    PlCall listed = *call;
    listed.position = 0;
    if (!all || !(listed.atom = atom_expr(pool, parts, arity + 2)))
        pl_exhausted();
    return next_tuple(p, &listed, all);
}
/* The step of the call G is over, the goals that take its place come next. */
static Goal *replaced(Pl *p, const Goal *g, Goal *goals) {
    return pl_goal(p, SUCCEED, goals, p->run.step_handler, g->cut);
}
/* The call G was interrupted. */
static Goal *made_again(Pl *p, const Goal *g) {
    Goal *again = pl_raw(p->heap, sizeof(*again));
    *again = *g;
    p->run.interrupted = false;
    return replaced(p, g, pl_resume_read(p, g, again));
}
/* Lookup belongs to the defining module. A transparent clause can
 * separately inherit its caller's context. Store that name with the
 * return so retries, nested calls and suspended workers retain it. */
static Name calling_context(const Goal *g, Name module) {
    if (g && g->explicit_context)
        return g->compiled.context;
    if (!g || g->op != ENTER_ATOMS || !g->compiled.code || !g->compiled.frame)
        return module;
    const Clause *c = g->compiled.frame->origin;
    if (!c || !(c->owner->marks & PL_TRANSPARENT) || c->context != module)
        return module;
    for (const Goal *k = g->next; k; k = k->next)
        if (k->returns_context)
            return k->caller_module;
    return module;
}

/* What the built-in puts into the scratch space goes away again. */
bool pl_holds(Pl *p, const PlCall *call) {
    PlCall inherited;
    if (call->signature->caller) {
        inherited = *call;
        inherited.module = calling_context(call->goal, call->module);
        call = &inherited;
    }
    unsigned arity = call->signature->arity;
    p->context = call->signature->name;
    p->context_arity = arity;
    ArenaMark before = arena_mark(&p->scratch);
    bool ok = call->position && is_listed(call) ? next_tuple(p, call, call->atom->expr.elems[arity + 1])
                                                : call->signature->holds(p, call);
    arena_reset(&p->scratch, before);
    if (!ok && p->run.interrupted && call->goal)
        p->run.asked = made_again(p, call->goal);
    return ok;
}
/* What a call asked to do first. */
static Goal *asked_first(Pl *p) {
    Goal *g = p->run.asked;
    p->run.asked = NULL;
    return g;
}
void pl_further(Pl *p, const PlCall *call, uint64_t position) {
    Goal *g = call->goal;
    if (g->op != RETRY_BUILTIN) {
        Arena *pool = &p->run.scan->terms;
        unsigned arity = call->signature->arity;
        Atom *atom = call->atom;
        if (!atom || (arity && pl_assigns(p) && !is_listed(call))) {
            Atom *parts[PL_CALL_ARITY + 1];
            parts[0] = atom ? atom->expr.elems[0]
                            : atom_symbol_id(pool, pl_name_symbol(p, pl_name(pl_plain_goal(g->compiled.code))));
            own_arguments(p, call, parts + 1);
            atom = arity && parts[0] ? atom_expr(pool, parts, arity + 1) : parts[0];
        }
        if (!atom)
            pl_exhausted();
        g = pl_goal(p, RETRY_BUILTIN, g->next, g->handler, g->cut);
        g->retry.data = atom;
        g->retry.signature = call->signature;
    }
    g->retry.pos = position;
    pl_choice(p, g);
}
bool pl_next_answer(Pl *p, Goal *g) {
    const PlSignature *signature = g->retry.signature;
    if (signature) {
        Atom *atom = g->retry.data;
        return pl_holds(p, &(PlCall){.signature = signature, .position = g->retry.pos, .atom = atom,
                                     .args = signature->arity ? atom->expr.elems + 1 : NULL,
                                     .goal = g});
    }
    Mark before = mark(p);
    PlImage image = pl_image(p, g->retry.data);
    Goal item = {.op = RETRY_BUILTIN, .term = image.goal, .retry.pos = g->retry.pos};
    bool found, ok = run_image(p, g, &item, g->retry.data, &image, before, &found);
    assert(found || p->error);
    return ok;
}
static Goal *autoload_goal(Pl *p, Goal *g, Name module, Name name, unsigned arity);
/* GOAL, and then the call G again. */
static Goal *after(Pl *p, Atom *goal, const Goal *g, bool asked) {
    Goal *again = pl_raw(p->heap, sizeof(*again));
    *again = *g;
    again->asked = asked;
    again->loaded = false;
    return replaced(p, g, pl_syntax_goal(p, goal, again, g->cut));
}
/* With the flag unknown_option at warning or error the options that a built-in does
 * not know are reported before it runs. NULL if there are none. */
static Goal *reported(Pl *p, const Goal *g, Name name, unsigned arity, Atom *const *args) {
    if (g->told || !pl_takes_options(name, arity))
        return NULL;
    p->context = name;
    p->context_arity = arity;
    Atom *message = pl_unknown_options(p, name, arity, args);
    if (p->error)
        return pl_goal(p, FAIL, g->next, g->handler, g->cut);
    if (!message)
        return NULL;
    Goal *again = pl_raw(p->heap, sizeof(*again));
    *again = *g;
    again->told = true;
    return replaced(p, g, pl_syntax_goal(p, message, again, g->cut));
}
/* The hook exception/3 of a program in SWI-Prolog can supply what the call G does not
 * find, a global variable or a predicate. It is asked once. */
static bool asks_program(Pl *p, const Goal *g) {
    const Pred *hook = pl_swi(p) && !g->asked && !p->error
                           ? pl_pred_in(p, NULL, intern(p, "exception"), 3, false) : NULL;
    return hook && hook->all.count;
}
static Goal *missing(Pl *p, const Goal *g, Name kind, Atom *what) {
    return after(p, pl_term(p, "$missing", pl_symbol_atom(p, kind), what), g, true);
}

/* The goal that is left of a call to a built-in, or NULL when the call is
 * none, not even one of the embedding host. */
static Goal *command_goal(Pl *p, Goal *g, Atom *call) {
    Mark before = mark(p);
    /* A closed compiled command has no bindings to return and can
     * read its immutable operands in place. */
    PlImage image = {.goal = call ? NULL : g->compiled.code->term};
    bool compound = call && call->kind == ATOM_EXPR;
    unsigned arity = !call ? pl_arity(image.goal) : compound ? call->expr.len - 1 : 0;
    Name name = call ? pl_symbol_spelling(p, atom_symbol_current_id(compound ? call->expr.elems[0] : call))
                     : pl_name(image.goal);
    PlCommand kind = pl_command(p, name, arity);
    if (kind >= PL_ATTRIBUTES)
        return pl_suspension_goal(
            p, g, call ? call : pl_frame_atom(p, &p->run.scan->terms, image.goal, g->compiled.frame));
    if (kind == PL_ASSIGNS ||
        (*name != '$' && pl_swi(p) && pl_global_name(name, arity))) {
        Atom *local[3], *const *args = call ? call->expr.elems + 1 : local;
        for (unsigned i = 0; !call && i < arity; ++i)
            local[i] = pl_input(p, g->compiled.code->term, g->compiled.frame, i);
        PlValueUse use = kind == PL_ASSIGNS ? pl_assign(p, name, args)
                                            : pl_global_operation(p, name, arity, args);
        if (use == PL_VALUE_AGAIN)
            return pl_goal(p, SUCCEED, g, g->handler, g->cut);
        if (use == PL_VALUE_MISSING) {
            if (asks_program(p, g))
                return missing(p, g, "undefined_global_variable", args[0]);
            if (name[3] != 'c')
                pl_atom_existence(p, "variable", args[0]);
        }
        if (use == PL_VALUE_NAMES) {
            Arena *a = &p->run.scan->terms;
            Atom *listed = atom_expr2(a, atom_symbol(a, "$global"), args[0]);
            Atom *read = atom_expr3(a, atom_symbol(a, name), args[0], args[1]);
            Atom *both = control_atom(p, ",", listed, read);
            size_t cut = p->run.depth;
            return pl_goal(p, SUCCEED, pl_syntax_goal(p, both, g->next, cut), g->handler, g->cut);
        }
        return pl_goal(p, use == PL_VALUE_HOLDS ? SUCCEED : FAIL, g->next, g->handler, g->cut);
    }
    if (!image.goal || pl_template_use(image.goal) != PL_TEMPLATE_GROUND) {
        if (!call)
            call = pl_frame_atom(p, &p->run.scan->terms, image.goal, g->compiled.frame);
        image = arity == 3 && !strcmp(name, "write_length") ? pl_printed_image(p, call)
                                                            : pl_image(p, call);
    }
    Term *t = image.goal;
    Goal item = {.op = CALL, .term = t};
    bool found, ok = run_image(p, g, &item, call, &image, before, &found);
    if (!ok && p->run.interrupted)
        return made_again(p, g);
    if (!found && !p->error)
        return NULL;
    Goal *ready = pl_goal(p, ok ? SUCCEED : FAIL, g->next, g->handler, g->cut);
    if (ok && item.op == NEXT_ROW) {
        if (!call)
            call = pl_capture_term(p, t, &p->run.scan->terms);
        ready->op = NEXT_ROW;
        ready->row = item.row;
        ready->row_inputs = call->expr.elems + 1;
    }
    return ready;
}

/* A frame with a new variable in each slot. */
static PlFrame *fresh_frame(Pl *p, uint32_t slots) {
    Scan *s = p->run.scan;
    PlFrame *f = pl_raw(&s->terms, sizeof(*f) + (size_t)slots * sizeof(*f->slots));
    *f = (PlFrame){.parent = s->frames, .count = slots};
    if (pl_assigns(p))
        memset(f->slots, 0, f->count * sizeof(*f->slots));
    else {
        pl_fresh_slots(s, f, 0);
        s->frames = f;
    }
    return f;
}
/* The index knows a rule by what a call of it has to look like. So a search
 * for clauses finds a rule only where HEAD can still have the form that the
 * guard asks for first. */
static bool could_match(Pl *p, const Clause *c, Atom *head) {
    if (c->body_key && head->kind == ATOM_EXPR && head->expr.len > 1) {
        const Atom *input = pl_scan_resolve(p, head->expr.elems[1]);
        uint32_t known = pl_value_key(p, input);
        if (known && known != pl_first_key(c))
            return false;
    }
    if (pl_pattern(c) == c->head)
        return true;
    Scan *s = p->run.scan;
    PlFrame *parent = s->frames;
    uint32_t placed = s->placed;
    ChoicePoint before = search_context_save(&s->search);
    Atom *form = pl_frame_atom(p, &s->terms, pl_pattern(c), fresh_frame(p, c->head_slots));
    bool ok = pl_meet(p, head, form, CETTA_CYCLE_CLOSE);
    s->frames = parent;
    s->placed = placed;
    search_context_rollback(&s->search, before);
    return ok;
}
/* Head and body are two projections of one occurrence. Freshen them
 * together, including variables occurring only in the body. */
static Atom *occurrence_instance(Pl *p, Clause *c, Atom **body, PlFrame **frame) {
    Scan *s = p->run.scan;
    PlFrame *f = c->slots ? fresh_frame(p, c->slots) : NULL;
    Atom *value = f || frame || pl_assigns(p) ? pl_frame_atom(p, &s->terms, c->head, f)
                                     : pl_clause_head(p, c, &s->terms);
    if (!value)
        pl_exhausted();
    if (body)
        *body = pl_frame_atom(p, &s->terms, c->body, f);
    if (frame)
        *frame = f;
    return value;
}

/* A delivery of an asserted rule runs that body in its defining context.
 * The call delimits its control operations from the waiting reader. */
Atom *pl_added_instance(Pl *p, Clause *c, Atom **body) {
    *body = NULL;
    Atom *head = occurrence_instance(p, c, c->code == &p->fact ? NULL : body, NULL);
    if (*body)
        *body = pl_term(p, "call", pl_term(p, ":", pl_module_atom(p, c->context), *body));
    return head;
}

/* A reserved position receives a distinct fresh variable. A named
 * position shares the exact variable returned in the head or body. */
static Atom *clause_bindings(Pl *p, Clause *c, PlFrame *f) {
    ArenaMark mark = arena_mark(&p->scratch);
    uint32_t *slots;
    size_t count = pl_clause_slots(p, c, &slots);
    Atom **pairs = pl_raw(&p->scratch, (count + 1) * sizeof(*pairs));
    PlMade made = {0};
    for (size_t i = 0; i < count; ++i) {
        Atom *v = slots[i] == UINT32_MAX ? pl_new_variable(p, &p->run.scan->terms, &made)
                                         : f->slots[slots[i]];
        pairs[i] = pl_term(p, "=", pl_integer_atom(p, (int64_t)i), v);
    }
    Atom *list = pl_atom_list(p, pairs, count, NULL);
    arena_reset(&p->scratch, mark);
    return list;
}

static bool read_occurrence(Pl *p, Clause *c, Atom *head, Atom *body, bool qualify, Atom *bindings) {
    Scan *s = p->run.scan;
    Atom *code = NULL;
    PlFrame *frame;
    Atom *value = occurrence_instance(p, c, body ? &code : NULL, bindings ? &frame : NULL);
    if (qualify) {
        Name module = c->owner->module;
        Atom *m = module ? atom_symbol_id(&s->terms, pl_name_symbol(p, module))
                         : atom_symbol(&s->terms, "user");
        value = atom_expr3(&s->terms, atom_symbol(&s->terms, ":"), m, value);
    }
    return meet(p, head, value) && (!body || meet(p, body, code)) &&
           (!bindings || meet(p, bindings, clause_bindings(p, c, frame)));
}

static Goal *removal(Pl *, const Clause *, Goal *, size_t);
static bool immediate_notice(const Pl *p, const Pred *pred) {
    return pred->watched && (!p->journal.deferred || (pred->marks & PL_NOT_UNDONE));
}
bool pl_inspect_step(Pl *p, Goal *g) {
    Invocation *read = g->invocation;
    Clause *c;
    do {
        if (!(c = pl_take(p, &read->cursor)))
            return false;
    } while (!(read->necks >> c->neck & 1));
    Atom *pattern = read->inputs[0];
    Atom **v = pattern->expr.elems;
    if (another(p, &read->cursor, v[1]->kind == ATOM_EXPR ? v[1]->expr.elems + 1 : NULL, false))
        pl_choice(p, g);
    if (p->cycles == CETTA_CYCLE_REPORT) {
        p->context = pl_symbol_spelling(p, atom_symbol_current_id(v[0]));
        p->context_arity = atom_is_symbol(v[0], "retract") ? 1 : pattern->expr.len - 1;
    }
    Atom *bindings = pattern->expr.len == 5 ? v[4] : NULL;
    if (!could_match(p, c, v[1]) || !read_occurrence(p, c, v[1], v[2], false, bindings))
        return false;
    if (pattern->expr.len >= 4)
        return meet(p, v[3], pl_reference_atom(p, &p->run.scan->terms, c));
    if (atom_is_symbol(v[0], "retract") && pl_present(p, c)) {
        /* A collection can relocate the live row while this retry
         * still reads the old arena. Only the original birth may go. */
        c = pl_live(p, c->born);
        if (c && pl_present(p, c)) {
            if (immediate_notice(p, c->owner))
                p->run.todo = removal(p, c, p->run.todo, g->cut);
            else
                pl_retire(p, c, ++p->generation);
        }
    }
    return true;
}

static bool retract_matches(Pl *p, Cursor cursor, Atom *head) {
    Scan *s = p->run.scan;
    PlFrame *parent = s->frames;
    ChoicePoint saved = search_context_save(&s->search);
    Clause *c;
    while ((c = pl_take(p, &cursor))) {
        if (could_match(p, c, head) && read_occurrence(p, c, head, NULL, false, NULL))
            pl_retire(p, c, ++p->generation);
        s->frames = parent;
        search_context_rollback(&s->search, saved);
        if (p->error)
            return false;
    }
    return true;
}

/* Fix the visible row sequence once, at entry. Retries reuse precisely
 * the same selection and rollback marks as ordinary predicate calls. */
/* READY goes through the clauses HEAD :- BODY of a cursor, or those with one
 * of the other NECKS. */
enum { ANY_NECK = 1u << PL_UNIFIES | 1u << PL_MATCHES | 1u << PL_GUARDED };
static void inspect_rows(Pl *p, Goal *ready, Atom *operation, Atom *head, Atom *body, Atom *ref,
                         Atom *bindings, unsigned necks, Cursor cursor) {
    Arena *a = &p->run.scan->terms;
    Atom **request = pl_raw(a, sizeof(*request));
    Atom *parts[] = {operation, head, body, ref, bindings};
    *request = atom_expr(a, parts, bindings ? 5 : ref ? 4 : 3);
    if (!*request)
        pl_exhausted();
    ready->op = INSPECT_ATOMS;
    ready->invocation = pl_raw(p->heap, sizeof(*ready->invocation));
    *ready->invocation = (Invocation){.inputs = request, .cursor = cursor, .necks = necks};
}
/* The clause is read first, because the variable of its reference can occur in
 * it, and it is published last: once others see it, nothing is refused. */
static Goal *assert_with_reference(Pl *p, Goal *g, Atom *call, Name name) {
    Scan *s = p->run.scan;
    p->context = name;
    p->context_arity = 2;
    Goal *ready = pl_goal(p, FAIL, g->next, g->handler, g->cut);
    Mark before = mark(p);
    Atom *ref = call->expr.elems[2];
    if (pl_scan_resolve(p, ref)->kind != ATOM_VAR)
        pl_uninstantiation(p, pl_observe_term(p, NULL, pl_ordered_image(p, ref)));
    else {
        Term *clause = pl_image(p, call->expr.elems[1]).goal;
        Atom *reference = pl_reference_atom(p, &s->terms, NULL);
        if (meet(p, ref, reference) &&
            pl_add(p, clause, !strcmp(name, "asserta"), PL_ASSERT)) {
            pl_reference_published(p, reference);
            ready->op = SUCCEED;
        }
    }
    if (!p->error)
        pl_reset(p, before);
    return ready;
}
/* This is what a cleanup often does, also when memory is short. */
static Goal *erase_goal(Pl *p, Goal *g, Atom *call) {
    p->context = pl_symbol_spelling(p, atom_symbol_current_id(call->expr.elems[0]));
    p->context_arity = 1;
    Goal *ready = pl_goal(p, FAIL, g->next, g->handler, g->cut);
    Atom *ref = (Atom *)pl_scan_resolve(p, call->expr.elems[1]);
    Clause *c = pl_is_reference(ref)
                    ? pl_referenced(p, ref)
                    : pl_dereference(p, pl_observe_term(p, NULL, pl_ordered_image(p, ref)));
    if (c && immediate_notice(p, c->owner))
        return replaced(p, g, removal(p, c, g->next, g->cut));
    if (c && p->watches_records && !strcmp(c->owner->name, "record") && c->owner->module &&
        !strcmp(c->owner->module, "system_database"))
        return replaced(p, g, pl_syntax_goal(p, pl_term(p, "$erased",
                                                         pl_reference_atom(p, &p->run.scan->terms, c)),
                                             g->next, g->cut));
    if (c && c->owner->dynamic) {
        pl_retire(p, c, ++p->generation);
        ready->op = SUCCEED;
    } else if (c)
        pl_permission(p, "clause", "erase", pl_observe_term(p, NULL, ref));
    return ready;
}
/* A predicate as '$watch'/3 names it. */
static Atom *channel_of(Pl *p, const Pred *pred) {
    return pl_term(p, ":", pl_module_atom(p, pred->module),
                   pl_indicator_atom(p, pred->name, pred->arity));
}
/* Those who watch a predicate are told of the clause that was just added, after it is
 * there. Library(listen) takes it out again if one of them does not agree. */
static Atom *notice_of_addition(Pl *p, Name how) {
    const Clause *c = p->added;
    return c && immediate_notice(p, c->owner)
               ? pl_term(p, "$added", channel_of(p, c->owner), pl_symbol_atom(p, how),
                         pl_reference_atom(p, &p->run.scan->terms, c))
               : NULL;
}
Term *pl_notice_of_addition(Pl *p) {
    Atom *notice = notice_of_addition(p, "assertz");
    return notice ? pl_observe_term(p, NULL, pl_ordered_image(p, notice)) : NULL;
}
static Goal *told(Pl *p, Goal *ready, bool front) {
    Atom *notice = ready && ready->op == SUCCEED ? notice_of_addition(p, front ? "asserta" : "assertz")
                                                 : NULL;
    const Pred *source = p->added ? p->added->owner : NULL;
    if (source && source->readers && (source->source_modes & PL_MONOTONIC) &&
        ready && ready->op == SUCCEED && p->tables && !p->run.producer) {
        Atom *push = pl_term(p, "$push_tables", pl_reference_atom(p, &p->run.scan->terms, p->added));
        ready->next = pl_syntax_goal(p, push, ready->next, ready->cut);
    }
    if (notice)
        ready->next = pl_syntax_goal(p, notice, ready->next, ready->cut);
    return ready;
}
/* The clause C goes if those who watch its predicate agree. */
static Goal *removal(Pl *p, const Clause *c, Goal *next, size_t cut) {
    Atom *goal = pl_term(p, "$removed", channel_of(p, c->owner),
                         pl_reference_atom(p, &p->run.scan->terms, c));
    return pl_syntax_goal(p, goal, next, cut);
}
/* '$take_out'(+Reference): erase/1 without telling anybody. */
bool pl_take_out(Pl *p, const PlCall *call) {
    Clause *c = pl_referenced(p, pl_value(p, call->args[0]));
    if (c && c->owner->dynamic)
        pl_retire(p, c, ++p->generation);
    return !p->error;
}
static void wrong_type(Pl *p, Name expected, Atom *culprit) {
    pl_type(p, expected, pl_observe_term(p, NULL, pl_ordered_image(p, culprit)));
}
/* clause(Head, Body, Reference): a head that names a module has a clause which that
 * module sees. One that is open says where the clause is, if not where CALLER is. */
static bool referenced_clause(Pl *p, Name caller, Atom *head, Atom *body, Atom *ref, Atom *bindings) {
    Clause *c = bindings && pl_is_reference(ref) ? pl_reference_syntax(p, ref)
        : pl_dereference(p, pl_observe_term(p, NULL, pl_ordered_image(p, ref)));
    if (!c)
        return false;
    if (p->protect_static_code && !c->owner->dynamic && !c->owner->clausable)
        return pl_permission(p, "access", "private_procedure", pl_owner_indicator(p, c->owner));
    bool qualify = head->kind == ATOM_VAR && c->owner->module != caller;
    if (named_pair(head, ":")) {
        Atom *m = pl_scan_resolve(p, head->expr.elems[1]);
        if (m->kind == ATOM_SYMBOL) {
            Name module = pl_module_name(p, m);
            if (!pl_module_exists(p, module) || !pl_inherits(p, module, c->owner->module))
                return false;
            head = pl_scan_resolve(p, head->expr.elems[2]);
        } else
            qualify = true;
    }
    return read_occurrence(p, c, head, body, qualify, bindings);
}
/* The clauses that CALLER asks for. */
static Goal *database_goal(Pl *p, Goal *g, Name caller, Atom *call, Name name, unsigned arity) {
    if (arity == 2 && pl_assertion(p, name, arity))
        return told(p, assert_with_reference(p, g, call, name), !strcmp(name, "asserta"));
    if (*name == 'e')
        return erase_goal(p, g, call);
    if (*name == 'a')
        return told(p, command_goal(p, g, call), !strcmp(name, "asserta"));
    Scan *s = p->run.scan;
    p->context = name;
    p->context_arity = arity;
    Goal *ready = pl_goal(p, FAIL, g->next, g->handler, g->cut);
    Atom **args = call->expr.elems + 1;
    Atom *head = (Atom *)pl_scan_resolve(p, args[0]);
    Atom *body = arity >= 2 ? args[1] : NULL;
    bool retract = !strcmp(name, "retract");
    Atom *bindings = arity == 4 ? args[3] : NULL;
    if (arity >= 3) {
        Atom *ref = (Atom *)pl_scan_resolve(p, args[2]);
        if (ref->kind != ATOM_VAR) {
            if (referenced_clause(p, caller, head, body, ref, bindings))
                ready->op = SUCCEED;
            return ready;
        }
    }
    Name module = caller;
    PlRound round = {0};
    unsigned necks = retract ? 1u << PL_UNIFIES : ANY_NECK;
    for (;;) {
        head = application(p, head);
        if (retract && !body) {
            unsigned neck = PL_UNIFIES, end = pl_swi(p) ? PL_GUARDED + 1 : PL_UNIFIES + 1;
            while (neck < end && !named_pair(head, pl_neck_names[neck]))
                ++neck;
            if (neck < end) {
                necks = 1u << neck;
                body = head->expr.elems[2];
                head = (Atom *)pl_scan_resolve(p, head->expr.elems[1]);
                continue;
            }
        }
        if (!pl_swi(p) || !named_pair(head, ":"))
            break;
        if (pl_comes_back(&round, head)) {
            wrong_type(p, "acyclic_term", head);
            return ready;
        }
        Atom *m = pl_scan_resolve(p, head->expr.elems[1]);
        if (m->kind != ATOM_SYMBOL) {
            /* No module has clauses to read or to take away there. */
            if (retract)
                wrong_type(p, "module", m);
            else if (!body)
                ready->op = SUCCEED;
            return ready;
        }
        module = pl_symbol_spelling(p, atom_symbol_current_id(m));
        if (!strcmp(module, "user"))
            module = NULL;
        head = (Atom *)pl_scan_resolve(p, head->expr.elems[2]);
    }
    if (retract && !body)
        body = atom_symbol(&s->terms, "true");
    bool names = goal_form(p, head) != NULL;
    if (!names && pl_swi(p) && cetta_term_is_nil(head, p->lists)) {
        /* No clause has the empty list as its head. */
        if (!body)
            ready->op = SUCCEED;
        return ready;
    }
    Atom *b = body && !retract ? pl_scan_resolve(p, body) : NULL;
    bool no_goal = b && b->kind != ATOM_VAR && !goal_form(p, b);
    if (!names || (no_goal && !pl_swi(p))) {
        wrong_type(p, "callable", names ? b : head);
        return ready;
    }
    unsigned n = head->kind == ATOM_SYMBOL ? 0 : head->expr.len - 1;
    Atom *symbol = head->kind == ATOM_SYMBOL ? head : head->expr.elems[0];
    Name relation = pl_symbol_spelling(p, atom_symbol_current_id(symbol));
    Pred *pred = body ? pl_clause_access(p, module, relation, n, retract)
                      : pl_writable_predicate(p, module, relation, n);
    if (body && !retract && !p->error && !(pred && pred->defined) &&
        pl_auto_clauses(p, module, relation, n)) {
        Goal *next = autoload_goal(p, g, module, relation, n);
        if (next || p->error)
            return next ? next : ready;
    }
    if (!pred || no_goal || (retract && !n && head != symbol))
        return ready;
    if (!n)
        head = symbol;
    if (!body) {
        pl_define(p, pred);
        pl_dynamic(p, pred);
        if (pred->watched)
            return replaced(p, g, pl_syntax_goal(p, pl_term(p, "$emptied", channel_of(p, pred),
                                                             pl_term(p, ":", pl_module_atom(p, pred->module),
                                                                     head)),
                                                 g->next, g->cut));
    }
    Cursor cursor;
    pl_atom_inputs(p, pred, n ? head->expr.elems + 1 : NULL, &cursor);
    p->context = name;
    p->context_arity = arity;
    if (!body) {
        if (retract_matches(p, cursor, head))
            ready->op = SUCCEED;
        return ready;
    }
    inspect_rows(p, ready, call->expr.elems[0], head, body, arity >= 3 ? args[2] : NULL,
                 bindings, necks, cursor);
    return ready;
}

/* When the posting already decides there is at most one candidate,
 * the ordinary clause matcher can consume the input vector immediately.
 * No continuation needs to own an inspection pattern in that case. */
static Goal *frame_database(Pl *p, Goal *g, Term *t, PlFrame *f) {
    Term *row = raw_arg(t, 0);
    if (pl_arity(t) == 1 && pl_tag(row) == FUNCTOR && pl_split(p, row).head == row &&
        !has(row, ":", 2)) {
        p->context = pl_name(t);
        p->context_arity = 1;
        if (pl_assertion(p, pl_name(t), 1)) {
            Mark before = mark(p);
            Term *value = pl_observe_tuple(p, row, f);
            bool ok = value && pl_add(p, value, has(t, "asserta", 1), PL_ASSERT);
            if (!p->error)
                pl_reset(p, before);
            if (value)
                return told(p, pl_goal(p, ok ? SUCCEED : FAIL, g->next, g->handler, g->cut),
                            has(t, "asserta", 1));
        } else if (has(t, "retract", 1) && pl_arity(row) <= PL_INPUT_LIMIT) {
            Pred *pred = pl_clause_access(p, NULL, pl_name(row), pl_arity(row), true);
            if (!pred)
                return pl_goal(p, FAIL, g->next, g->handler, g->cut);
            if (pred->watched)
                goto open;
            Atom *args[PL_INPUT_LIMIT];
            frame_inputs(p, f, row, args);
            Cursor cursor;
            pl_atom_inputs(p, pred, args, &cursor);
            p->context = pl_name(t);
            p->context_arity = 1;
            Clause *c = pl_take(p, &cursor);
            if (!c)
                return pl_goal(p, FAIL, g->next, g->handler, g->cut);
            if (!another(p, &cursor, args, false)) {
                bool ok = c->code == &p->fact && enter_rule(p, p->run.scan, g, c, args);
                if (ok)
                    pl_retire(p, c, ++p->generation);
                return pl_goal(p, ok ? SUCCEED : FAIL, g->next, g->handler, g->cut);
            }
        }
    }
open:
    return database_goal(p, g, NULL, pl_frame_atom(p, &p->run.scan->terms, t, f), pl_name(t), pl_arity(t));
}

/* The writer reads an image of the terms, never the terms themselves. Only
 * the image is rolled back: the stream keeps the bytes already written, and
 * an error its culprit. */
static Goal *output_goal(Pl *p, Goal *g, Name name, unsigned arity, Atom *call, Name module) {
    Atom *written = NULL, *sink = NULL;
    PlImage image = {0};
    Scan *s = p->run.scan;
    Code *code = g->compiled.code;
    Goal *ready = pl_goal(p, FAIL, g->next, g->handler, g->cut);
    Mark before = mark(p);
    PlTemporary saved = pl_temporary(s);
    Term *t;
    if (!call && pl_template_use(code->term) == PL_TEMPLATE_GROUND)
        t = code->term;
    else {
        if (!call)
            call = pl_frame_atom(p, &s->terms, code->term, g->compiled.frame);
        written = call;
        if (arity == 3 && *name == 'f') {
            /* Only the first argument of format/3 can be bound. */
            sink = call->expr.elems[1];
            call = atom_expr3(&s->terms, call->expr.elems[0], call->expr.elems[2],
                              call->expr.elems[3]);
            if (!call)
                pl_exhausted();
            image = pl_image(p, sink);
        }
        if (atom_has_vars(call)) {
            s->printed = true;
            t = pl_output_term(p, s->projection, call, true);
        } else
            t = pl_observe_term(p, NULL, call);
        if (sink) {
            Term *text = t;
            t = functor(p, name, 3);
            *pl_arg_slot(t, 0) = image.goal;
            *pl_arg_slot(t, 1) = arg(text, 0);
            *pl_arg_slot(t, 2) = arg(text, 1);
        }
    }
    p->context = name;
    p->context_arity = arity;
    Goal temporary = {.op = CALL, .term = t};
    bool found = false;
    bool ok = pl_io(p, &temporary, &found);
    assert(found || p->error);
    if (p->handed_on) {
        /* The library runs the goals that are part of this output. */
        Atom *column = atom_int(&s->terms, (int64_t)p->handed_on - 1);
        p->handed_on = 0;
        if (!column)
            pl_exhausted();
        if (!written)
            written = pl_capture_term(p, t, &s->terms);
        /* A portray_goal in the options is a closure in the caller's
         * module. The writer's module option only selects syntax. */
        if (!strcmp(name, "write_term")) {
            Name caller = calling_context(g, module);
            if (caller)
                written = control_atom(p, ":", pl_module_atom(p, caller), written);
        }
        pl_reset(p, before);
        Goal *next =
            pl_syntax_goal(p, control_atom(p, "$run_output", written, column), g->next, g->cut);
        return pl_goal(p, SUCCEED, next, g->handler, g->cut);
    }
    if (sink)
        ok = ok && pl_return_image(p, &image);
    else
        pl_release_temporary(s, saved);
    if (!p->error)
        pl_reset(p, before);
    if (ok)
        ready->op = SUCCEED;
    return ready;
}
/* current_transaction/1 names the goals of the open transactions, the
 * innermost first. A goal of another module has that module's name. */
static Goal *transactions(Pl *p, Goal *g, Atom *context, Atom *subject) {
    size_t n = 0;
    for (Goal *m = p->run.cleanup; m; m = m->cleanup.outer)
        ++n;
    ArenaMark mark = arena_mark(&p->scratch);
    Atom **calls = pl_raw(&p->scratch, (n + 1) * sizeof(*calls)), *any = NULL;
    n = 0;
    for (Goal *m = p->run.cleanup; m; m = m->cleanup.outer)
        if (pl_protected_by(m, &calls[n]) == PL_TRANSACTION)
            ++n;
    while (n--) {
        Atom *module = NULL;
        Atom *goal = plain_call(p, (Atom *)pl_scan_resolve(p, calls[n]->expr.elems[1]), &module);
        if (!goal)
            continue;
        if (!module)
            module = control_atom(p, "user", NULL, NULL);
        if (!(context ? atom_eq(module, context) : atom_is_symbol(module, "user")))
            goal = control_atom(p, ":", module, goal);
        goal = control_atom(p, "=", subject, goal);
        any = any ? control_atom(p, ";", goal, any) : goal;
    }
    arena_reset(&p->scratch, mark);
    if (!any)
        return pl_goal(p, FAIL, g->next, g->handler, g->cut);
    Goal *next = pl_syntax_goal(p, any, g->next, g->cut);
    return pl_goal(p, SUCCEED, next, g->handler, g->cut);
}
static Goal *pending_call(Pl *p, Pred *pred, Atom *call, Goal *next) {
    PlPendingCall *pending = pl_raw(&p->run.scan->terms, sizeof(*pending));
    *pending = (PlPendingCall){pred, call};
    Goal *port = pl_goal(p, DEBUG_PORT, next, next->handler, next->cut);
    port->port = PL_DEBUG_CALL;
    port->compiled.code = NULL;
    port->compiled.pending = pending;
    port->compiled.call_frame = port->compiled.boundary = 0;
    return port;
}

static Snapshot *view_target(Pl *p, Atom *const *args, bool clauses, Atom **head, Pred **owner) {
    Atom *context = NULL, *goal = plain_call(p, (Atom *)pl_scan_resolve(p, args[1]), &context);
    if (!goal || !(goal = goal_form(p, goal))) {
        Name module = NULL;
        Term *t = pl_strip_module(p, pl_image(p, args[1]).goal, &module);
        if (t && pl_swi(p) && pl_is_nil(p, t)) /* that has no clauses, but the view can be wrong */
            pl_snapshot(p, args[0], NULL, p->list_nil, 0, clauses);
        else if (t)
            pl_type(p, "callable", t);
        return NULL;
    }
    bool symbol = goal->kind == ATOM_SYMBOL;
    unsigned n = symbol ? 0 : goal->expr.len - 1;
    Name relation = pl_symbol_spelling(p, atom_symbol_current_id(symbol ? goal : goal->expr.elems[0]));
    Name module = context && !atom_is_symbol(context, "user")
                      ? pl_symbol_spelling(p, atom_symbol_current_id(context)) : NULL;
    *head = goal;
    *owner = pl_pred_in(p, module, relation, n, false);
    return pl_snapshot(p, args[0], *owner, relation, n, clauses);
}

bool pl_prepare_view(Pl *p, const PlCall *call) {
    if (!call->goal || !call->goal->view_prepared)
        return pl_unscoped_view(p, call);
    Atom *head;
    Pred *pred;
    return view_target(p, call->args, false, &head, &pred) != NULL;
}

/* A snapshot request belongs to the continuation, including on retry.
 * A debugger can call other predicates between preparation and entry.
 * Revalidate the handle and current definition after each such call. */
static Goal *snapshot_goal(Pl *p, Goal *g, Name name, unsigned arity, Atom *call) {
    Scan *s = p->run.scan;
    Atom **args = call->expr.elems + 1;
    p->context = name;
    p->context_arity = arity;
    Goal *ready = pl_goal(p, FAIL, g->next, g->handler, g->cut);
    if (!strcmp(name, "db_snapshot_scope")) {
        if (pl_value(p, args[0])->kind != ATOM_VAR)
            return ready;
        Snapshot *now = pl_check_callable(p, args[1]) ? pl_take_snapshot(p) : NULL;
        if (!now || !meet(p, args[0], atom_int(&s->terms, now->id)))
            return ready;
        Goal *leave = pl_goal(p, LEAVE_SNAPSHOT, g->next, g->handler, g->cut);
        Goal *body = pl_call_atom(p, args[1], leave, g->handler, p->run.depth);
        if (body)
            pl_enter_snapshot(p, now);
        return body ? body : ready;
    }
    if (arity == 2 && p->run.tracing && !g->view_prepared) {
        Name prepare = intern(p, "$db_snapshot_goal");
        Pred *helper = pl_own_pred(p, p->system, prepare, 2);
        if (helper && !(helper->marks & PL_HIDDEN)) {
            Atom *probe = pl_term(p, prepare, args[0], args[1]);
            Goal *resume = pl_syntax_goal(p, call, g->next, g->cut);
            Goal *check = pl_syntax_goal(p, pl_term(p, ":", pl_module_atom(p, p->system), probe),
                                         resume, g->cut);
            resume->view_prepared = check->view_prepared = true;
            return pending_call(p, helper, probe, check);
        }
    }
    Atom *goal;
    Pred *pred;
    Snapshot *then = view_target(p, args, arity == 3, &goal, &pred);
    if (!then)
        return ready;
    if (arity == 2 && g->port != PL_DEBUG_INSPECTED && stop_at_call(p, pred, NULL)) {
        Goal *target = pl_syntax_goal(p, call, g->next, g->cut);
        target->view_prepared = true;
        target->port = PL_DEBUG_INSPECTED;
        return pending_call(p, pred, goal, target);
    }
    Atom *const *inputs = goal->kind == ATOM_SYMBOL ? NULL : goal->expr.elems + 1;
    Cursor cursor = pl_snapshot_cursor(p, then, pred, inputs);
    if (arity == 2) {
        Goal *seen = selected_inputs(p, pred, inputs, cursor, g->next);
        const Link *first = cursor.exact ? cursor.exact : cursor.wild;
        /* The predicate can have got clauses of the other kind since then. */
        if (first)
            seen->invocation->rules = first->clause->neck == PL_UNIFIES ? NULL : pred;
        return seen;
    }
    inspect_rows(p, ready, atom_symbol(&s->terms, "clause"), goal, args[2], NULL, NULL,
                 ANY_NECK, cursor);
    return ready;
}
static Goal *scope_goal(Pl *p, Goal *g, Atom *context, Name name, unsigned arity, Atom *call) {
    if (*name == 'd')
        return snapshot_goal(p, g, name, arity, call);
    if (*name == '$')
        return pl_work_goal(p, g, call);
    if (!strcmp(name, "current_transaction"))
        return transactions(p, g, context, call->expr.elems[1]);
    if (*name == 'c' || (*name == 's' && arity > 2)) {
        Goal *ready = pl_cleanup_goal(p, g, call);
        return ready ? ready : pl_goal(p, FAIL, g->next, g->handler, g->cut);
    }
    p->context = name;
    p->context_arity = arity;
    bool bulk = false;
    if (!strcmp(name, "with_mutex"))
        call = pl_mutex_call(p, call, 1);
    else if (!strcmp(name, "transaction")) {
        if (arity == 3)
            call = pl_mutex_call(p, call, 3);
        if (arity == 2 && !pl_check_transaction_options(p, call->expr.elems[2], &bulk))
            call = NULL;
    }
    Goal *ready = pl_goal(p, call ? SCOPE_BEGIN : FAIL, g->next, g->handler, g->cut);
    ready->cleanup.call = call;
    ready->bulk = bulk;
    return ready;
}
/* A load reads another unit while this goal runs. The unit's directives
 * and initializers then run on this activation's continuation as
 * first-answer calls, as at top level, ahead of REST. The load reads a
 * temporary image of the goal, which is then rolled back. */
static Goal *loaded_goals(Pl *p, Goal *g, Term **goals, size_t n, Goal *rest) {
    Arena *pool = &p->run.scan->terms;
    while (n--) {
        Atom *goal = pl_capture_term(p, goals[n], pool);
        rest = pl_syntax_goal(p, control_atom(p, "once", goal, NULL), rest, g->cut);
    }
    return rest;
}
static Goal *load_goal(Pl *p, Goal *g, Atom *call) {
    Scan *s = p->run.scan;
    Code *code = g->compiled.code;
    Mark before = mark(p);
    PlTemporary saved = pl_temporary(s);
    if (!call)
        call = pl_frame_atom(p, &s->terms, code->term, g->compiled.frame);
    Term *t;
    if (atom_has_vars(call)) {
        s->printed = true;
        t = pl_output_term(p, s->projection, call, true);
    } else
        t = pl_observe_term(p, NULL, call);
    Term **goals;
    size_t n;
    ArenaMark loaded;
    bool ok = pl_begin_load(p, t, &goals, &n, &loaded);
    pl_release_temporary(s, saved);
    /* Only the unit's clauses, in the database, and its goals, in the
     * saved arena, outlive the load. Nothing refers to the image of the
     * goal, so releasing it now changes no answer or effect. It only
     * returns its storage before the next rollback would. */
    if (!p->error)
        pl_reset(p, before);
    Goal *next = ok ? loaded_goals(p, g, goals, n, g->next) : NULL;
    pl_end_load(p, loaded);
    return pl_goal(p, ok ? SUCCEED : FAIL, ok ? next : g->next, p->run.step_handler, g->cut);
}
/* An unqualified call to a predicate that an autoload declaration
 * provides loads it in this activation. Names of built-ins are never
 * loaded. The loaded unit's goals run first, then the goal is tried
 * again. That is done once, as the library can lack the predicate. */
static bool lazy(Pl *p, Name name, unsigned arity) {
    return pl_autoloads(p) && !pl_reserved(p, name, arity);
}
/* An embedding host can answer names of its own. */
static bool hosted(Pl *p, Name name, unsigned arity) {
    return p->extension && p->extension != pl_swi_builtin && !pl_reserved(p, name, arity);
}
static Goal *autoload_goal(Pl *p, Goal *g, Name module, Name name, unsigned arity) {
    if (g->loaded)
        return NULL;
    Mark before = mark(p);
    Term **goals;
    size_t n;
    ArenaMark loaded;
    int status = pl_begin_autoload(p, module, name, arity, &goals, &n, &loaded);
    /* Without a declaration, or after a load that failed without an
     * error, the call is an unknown procedure. */
    if (!status || (status < 0 && !p->error)) {
        pl_end_load(p, loaded);
        return NULL;
    }
    if (!p->error)
        pl_reset(p, before);
    Goal *next = NULL;
    if (status > 0) {
        Goal *again = pl_raw(p->heap, sizeof(*again));
        *again = *g;
        again->loaded = true;
        next = loaded_goals(p, g, goals, n, again);
    }
    pl_end_load(p, loaded);
    return pl_goal(p, next ? SUCCEED : FAIL, next ? next : g->next, p->run.step_handler,
                   g->cut);
}
bool pl_load_first(Pl *p, const PlCall *call, Name module, Name name, unsigned arity) {
    return (p->run.asked = autoload_goal(p, call->goal, module, name, arity)) != NULL;
}
/* GOAL runs in place of the call. */
bool pl_replace_call(Pl *p, const PlCall *call, Atom *goal) {
    const Goal *g = call->goal;
    p->run.asked = replaced(p, g, pl_syntax_goal(p, goal, g->next, g->cut));
    return true;
}
/* The call goes to another predicate of the same module. */
static Goal *wrapped_goal(Pl *p, const Pred *by, const Goal *g, Atom *call) {
    bool open = call->kind == ATOM_EXPR;
    Atom *goal = by->arity ? pl_term_of(p, by->name, call->expr.elems + 1, call->expr.len - 1)
                 : open    ? pl_nullary_atom(&p->run.scan->terms, pl_symbol_atom(p, by->name))
                           : pl_symbol_atom(p, by->name);
    if (!goal)
        pl_exhausted();
    goal = pl_term(p, ":", pl_module_atom(p, by->module), goal);
    return replaced(p, g, pl_syntax_goal(p, goal, g->next, g->cut));
}
/* autoload/2 names a file for this built-in. It loads now, and then the call runs
 * again. Without such a predicate in the file the built-in stays. */
static Goal *promised_goal(Pl *p, Pred *pred, const Goal *g) {
    Goal *again = pl_raw(p->heap, sizeof(*again));
    *again = *g;
    Goal *loaded = autoload_goal(p, again, pred->module, pred->name, pred->arity);
    pred->promised = p->error != NULL;
    return loaded ? loaded : replaced(p, g, again);
}
/* Whether a call goes through more than the clauses of PRED, which nobody defines. */
static bool pledged(Pl *p, const Pred *pred) {
    return pred->wrapping || (pred->promised && pl_reserved(p, pred->name, pred->arity));
}
static Goal *enclosed_goal(Pl *p, Pred *pred, const Goal *g, Atom *call) {
    if (stop_at_call(p, pred, g)) {
        /* Lookup after the decision sees any changes made at the stop.
         * Only this call bypasses its own spy, including on explicit retry. */
        Atom *target = pred->module ? pl_term(p, ":", pl_module_atom(p, pred->module), call) : call;
        Goal *next = pl_syntax_goal(p, target, g->next, g->cut);
        next->handler = g->handler;
        next->port = PL_DEBUG_INSPECTED;
        next->explicit_context = g->explicit_context;
        if (g->explicit_context)
            next->compiled.context = g->compiled.context;
        return pending_call(p, pred, call, next);
    }
    return pred->wrapping                       ? wrapped_goal(p, pred->wrapping->by, g, call)
           : pred->promised && !pred->defined ? promised_goal(p, pred, g)
                                                : checked_goal(p, pred, g, call);
}
static Goal *checked_goal(Pl *p, Pred *pred, const Goal *g, Atom *call) {
    Goal *ready = pl_goal(p, pred->tabled ? TABLE_ENTER : DETERMINE, g->next, g->handler, g->cut);
    if (pred->tabled) {
        ready->table.predicate = pred;
        ready->table.call = call;
        ready->table.refresh = ready->table.checked_below = false;
    } else {
        ready->once.predicate = pred;
        ready->once.call = call;
        ready->once.declared = "property";
    }
    return ready;
}
/* A declaration selects closure arguments. The ordinary data arguments
 * retain their aliases and an explicitly qualified closure keeps its
 * own context, even when it came through a variable. Of several names of
 * modules before it, the last one counts. */
static Atom *meta_head(Pl *p, Atom *goal, uint64_t mask, Atom *module) {
    Atom *head = NULL;
    for (unsigned i = 1; mask; ++i, mask >>= 1) {
        Atom *x = goal->expr.elems[i];
        if (!(mask & 1))
            continue;
        Atom *value = (Atom *)pl_scan_resolve(p, x);
        bool qualified = false;
        if (named_pair(value, ":") || atom_is_rational_value(value)) {
            PlQualified q = pl_qualified(value);
            Atom *m;
            while ((m = pl_next_module(p, &q)) && m->kind == ATOM_SYMBOL) {}
            if (!m && pl_has(q.value, ":", 2)) {
                pl_atom_type(p, "acyclic_term", q.value);
                return NULL;
            }
            if (q.pair) {
                qualified = true;
                x = q.pair;
            }
            if (qualified && x == value)
                continue;
        }
        if (!head) {
            head = atom_expr_builder_begin(&p->run.scan->terms, goal->expr.len);
            if (!head)
                pl_exhausted();
            memcpy(head->expr.elems, goal->expr.elems, goal->expr.len * sizeof(Atom *));
        }
        if (!module)
            module = control_atom(p, "user", NULL, NULL);
        head->expr.elems[i] = qualified ? x : control_atom(p, ":", module, x);
    }
    if (!head)
        return goal;
    if (!(head = atom_expr_builder_finish(&p->run.scan->terms, head)))
        pl_exhausted();
    return head;
}
/* Nothing here runs this name: it is an unknown procedure. One that the module
 * imports is unknown where it should be defined. */
bool pl_run_before(Pl *p, const PlCall *call, Atom *goal) {
    p->run.asked = after(p, goal, call->goal, true);
    return true;
}
bool pl_run_first(Pl *p, const PlCall *call, Name goal) {
    return pl_run_before(p, call, pl_term(p, "ignore", pl_symbol_atom(p, goal)));
}
static Goal *unknown_goal(Pl *p, Goal *g, Name module, Name name, unsigned arity) {
    if (!p->error && pl_looks_for_indexes(p))
        return after(p, pl_term(p, "ignore", pl_symbol_atom(p, "reload_library_index")), g, g->asked);
    const Pred *wanted = pl_pred_in(p, module, name, arity, false);
    if (wanted) {
        module = wanted->module;
        name = wanted->name;
    }
    p->context = name;
    p->context_arity = arity;
    if (!p->error)
        pl_unknown(p, module, atom(p, name), arity);
    return pl_goal(p, FAIL, g->next, g->handler, g->cut);
}
/* The program itself has no clauses for the call G. It is asked for some, before a
 * library is looked for. */
static Goal *unanswered(Pl *p, Goal *g, Name module, Name name, unsigned arity) {
    if (asks_program(p, g) && !pl_library_builtin(p, name, arity) && !pl_is_system(p, module) &&
        strcmp(pl_unknown_flag(p, module), "fail")) {
        const Pred *pred = pl_lookup_procedure(p, module, name, arity);
        Name home = pred ? pred->module : module;
        Atom *culprit = pl_indicator_atom(p, pred ? pred->name : name, arity);
        if (home)
            culprit = pl_term(p, ":", pl_symbol_atom(p, home), culprit);
        return missing(p, g, "undefined_predicate", culprit);
    }
    Goal *loaded = lazy(p, name, arity) ? autoload_goal(p, g, module, name, arity) : NULL;
    return loaded ? loaded : unknown_goal(p, g, module, name, arity);
}
/* Calling the predicate itself and testing absence both resolve the
 * underlying definition. Negation requires a table for that definition. */
bool pl_own_clauses(Pl *p, const PlCall *call) {
    bool negative = call->signature->variant != 0;
    if (negative) {
        p->context = "$tnot_implementation";
        p->context_arity = 2;
    }
    Name module = NULL;
    Atom *goal = pl_unqualified(p, call->args[0], "module", &module);
    unsigned arity = 0;
    Name name = goal ? pl_called(p, goal, &arity) : NULL;
    if (!name) {
        if (goal && negative)
            goal = pl_term(p, ":", pl_module_atom(p, module), goal);
        return goal && pl_atom_type(p, "callable", goal);
    }
    Goal *g = call->goal;
    Pred *pred = pl_lookup_procedure(p, module, name, arity);
    if (negative && (!pred || !pred->defined) && lazy(p, name, arity) &&
        pl_load_first(p, call, module, name, arity))
        return true;
    if (negative && pred && pred->tabled && !pred->defined)
        return false;
    if (negative && (!pred || !pred->tabled)) {
        Atom *pi = pred ? pl_owner_atom(p, pred) : pl_indicator_atom(p, name, arity);
        if (!pred && module && !pl_is_system(p, module))
            pi = pl_term(p, ":", pl_module_atom(p, module), pi);
        return pl_atom_permission(p, "tnot", "non_tabled_procedure", pi);
    }
    if (!pred || !pred->defined) {
        p->run.asked = unanswered(p, g, module, name, arity);
        return true;
    }
    if (pred->meta_arguments &&
        !(goal = meta_head(p, goal, pred->meta_arguments, module ? pl_symbol_atom(p, module) : NULL)))
        return false;
    p->run.asked = pred->tabled || (pred->marks & PL_DET) ? checked_goal(p, pred, g, goal)
                                                          : pl_invoke_clauses(p, pred, goal, g->next);
    if (negative)
        p->run.asked->negative = true;
    return true;
}
static Goal *written_goal(Pl *p, Goal *g, Atom *goal) {
    Atom *context = NULL, *plain = goal;
    bool fixed = g->fixed;
    if (pl_swi(p) && named_pair(goal, ":")) {
        if (fixed) {
            while (named_pair(goal->expr.elems[2], ":"))
                goal = goal->expr.elems[2];
            context = (Atom *)pl_scan_resolve(p, goal->expr.elems[1]);
            plain = goal->expr.elems[2];
        } else
            plain = plain_call(p, goal, &context);
    }
    if (goal->kind == ATOM_VAR || (fixed && plain->kind == ATOM_VAR)) {
        Goal *target = meta_target(p, META, goal, NULL, 0, g->next, g->cut);
        if (target && target->target->op == ENTER_ATOMS)
            target->target->compiled.entered = g->compiled.entered;
        return target ? target : refuse(p, g, goal, NULL, 0);
    }
    if (!plain || !(plain = goal_form(p, plain)))
        return refuse(p, g, goal, NULL, 0);
    bool symbol = plain->kind == ATOM_SYMBOL;
    unsigned arity = symbol ? 0 : plain->expr.len - 1;
    if (!pl_procedure_arity(p, arity))
        return pl_goal(p, FAIL, g->next, g->handler, g->cut);
    Name name = pl_symbol_spelling(p, symbol ? atom_symbol_current_id(plain) : atom_symbol_current_id(plain->expr.elems[0]));
    bool named = !context || context->kind == ATOM_SYMBOL;
    if (!named && !pl_in_place(pl_name_opcode(p, name, arity)))
        return refuse(p, g, goal, NULL, 0);
    goal = plain;
    if (named && context && atom_is_symbol(context, "user"))
        context = NULL;
    Name module = named && context ? pl_symbol_spelling(p, atom_symbol_current_id(context)) : NULL;
    if (module)
        pl_module(p, module); /* a call in it makes the module */
    Op control = pl_control_opcode(p, name, arity);
    Pred *pred = control != CALL ? NULL
                 : g->inside     ? pl_bound_procedure(p, module, name, arity)
                                 : pl_lookup_procedure(p, module, name, arity);
    if (g->inside && pred && pred->local_name)
        return unanswered(p, g, module, name, arity);
    if (p->debug && p->spies && !(pred && pred->defined)) {
        Pred *spied = pl_spied_builtin(p, name, arity);
        if (spied && stop_at_call(p, spied, g))
            return enclosed_goal(p, spied, g, goal);
    }
    if (g->inside && control == CALL && pl_swi(p) && !pl_settles(pred) &&
        pl_reserved(p, name, arity) && !pl_fixed_name(p, name, arity))
        pl_pred_in(p, module, name, arity, true)->system_link = true;
    if (*p->unknown_option != 'i' && !symbol &&
        (!(pred && pred->defined) || pl_is_system(p, pred->module))) {
        Goal *report = reported(p, g, name, arity, goal->expr.elems + 1);
        if (report)
            return report;
    }
    if (pred && pred->defined) {
        if (pred->meta_arguments && !(goal = meta_head(p, goal, pred->meta_arguments, context)))
            return pl_goal(p, FAIL, g->next, g->handler, g->cut);
        if (surrounded(p, pred, goal, g))
            return enclosed_goal(p, pred, g, goal);
        Goal *rest = g->next;
        if (pred->marks & PL_TRANSPARENT) {
            Name caller = calling_context(g, module);
            if (!rest || !rest->returns_context || rest->caller_module != caller) {
                rest = pl_goal(p, SUCCEED, rest, g->handler, g->cut);
                rest->returns_context = true;
                rest->caller_module = caller;
            }
        }
        return pl_invoke_clauses(p, pred, goal, rest);
    }
    if (pred && pledged(p, pred))
        return enclosed_goal(p, pred, g, goal);
    bool guards = false; /* these goals belong to the body around them */
    if (!fixed && pl_branch(control)) {
        if (!(goal = control_tree(p, plain, true, &guards)))
            return refuse(p, g, plain, NULL, 0);
        fixed = pl_swi(p);
    }
    /* A built-in is the same in every module. The calls and clauses among
     * its arguments belong to the module of this call. */
    if (context)
        goal = module_arguments(p, context, goal, name);
    if (control != CALL && control != META && control != NEGATE && control != DETERMINE) {
        Goal *part = pl_syntax_goal(p, goal, g->next, g->cut);
        part->fixed = fixed;
        return part;
    }
    Atom **args = symbol ? NULL : goal->expr.elems + 1;
    Op op = arity == 2 ? pl_binary_opcode(name) : CALL;
    const PlSignature *signature = pl_signature(p, name, arity);
    if (signature && signature->holds) {
        bool ok = pl_holds(p, &(PlCall){signature, args, .atom = goal, .goal = g, .module = module});
        if (p->run.asked)
            return asked_first(p);
        return pl_goal(p, ok ? SUCCEED : FAIL, g->next, p->run.step_handler, g->cut);
    }
    if (p->run.delays.service && pl_tries_unification(name, arity))
        return pl_suspension_goal(p, g, goal);
    if (direct_term(p, name, arity, op)) {
        bool ok = pl_apply_term(p, name, arity, op, args);
        if (p->run.scan->open_position)
            return each_argument(p, g, goal, g->next);
        /* A closed, pure test immediately before capture is the same
         * on every retry of the producer. Remember success only after
         * running it. The instruction still costs its own step. */
        if (ok && g->next && g->next->op == SAVE_SOLUTION && !atom_has_vars(goal) &&
            pl_known(p, name, arity)) {
            g->op = SUCCEED;
            return g;
        }
        return pl_goal(p, ok ? SUCCEED : FAIL, g->next, p->run.step_handler, g->cut);
    }
    if (database_operation(p, name, arity))
        return database_goal(p, g, module, goal, name, arity);
    if ((signature && signature->kind) || hosted(p, name, arity)) {
        Goal *next = command_goal(p, g, goal);
        if (next)
            return next;
    }
    if (output_operation(p, name, arity))
        return output_goal(p, g, name, arity, goal, module);
    Op exception = pl_exception_op(name, arity);
    if (exception != CALL)
        return exception_goal(p, g, exception, goal);
    if (pl_collects(p, name, arity))
        return collection_goal(p, g, name, arity, args);
    if (scope_operation(p, name, arity))
        return scope_goal(p, g, context, name, arity, goal);
    if (control != CALL || calls_argument(p, name, arity))
        return control_target(p, g, name, arity, args, fixed);
    if (pl_swi(p) && pl_load_operation(name, arity))
        return load_goal(p, g, goal);
    return unanswered(p, g, module, name, arity);
}

/* Storage is reclaimed by copying what is still read. Everything suspended
 * is a reader of this search. A handler or an alternative reads the bindings
 * as they were at its mark, the running goal as they are now. Readers are
 * numbered by the age of their marks: the handlers made at one depth, the
 * outermost first, then the alternative there, and last the running goal.
 *
 * A bound variable needs its undo record exactly when one reader reaches it
 * unbound and another one reads its value (can_project_iff). Any other gives
 * way to its value, in the roots of all readers together. The records that
 * stay are written again between the new marks, so that a retry or a throw
 * restores its own view. The old search stays whole until the new one is
 * complete: a refused allocation leaves the computation where it was. */
enum { NOWHERE = UINT32_MAX };
#define NO_GOAL SIZE_MAX
typedef struct Reader {
    struct Reader *next, *after;
    const Saved *saved;
    Handler *source, *handler;
    bool base;      /* the start of the query, which has no goals */
    uint32_t caught; /* the last walk that has looked at the catcher */
    size_t goals;
    size_t assignments; /* so many of b_setval/2 stay after a retry */
    size_t conditions;  /* and this prefix of the conditional answer */
    WakeMark wake;
    Snapshot *snapshot;
    /* The survivors that were there at the mark, their newest frame, and so
     * many of them with a number. */
    size_t born;
    PlFrame *frames;
    uint32_t placed;
    Goal *checkpoint;
    uint64_t epoch;
} Reader;
/* A body from one of its goals on, and what that goal reads. All goals that
 * wait in one frame share the rest of its body. */
typedef struct Rest {
    struct Rest *next;
    size_t roots, end;
    uint32_t walk;
    bool fails;
} Rest;
/* A goal that some reader still runs, with its own roots and the body it goes
 * on with. The first entry is the answer, read at the end of every list that
 * can succeed. */
typedef struct {
    Goal *moved;
    Handler *handler;
    Rest *body;
    size_t next, roots, end;
    uint64_t epoch;
    uint32_t walk;
} Waiting;
typedef struct {
    uint32_t count, at[];
} Slots;
/* The atoms of an open collection live in its own record, which every
 * later answer still needs if this copy is refused. */
typedef struct Held {
    struct Held *next;
    Atom **home, *moved[3];
} Held;
/* What becomes of a variable. */
typedef enum {
    REPLACED, /* nobody reaches it, or everybody who does sees its value */
    OPEN,     /* it stays, and whoever sees it bound never reads it */
    RECORDED  /* it stays with its undo record */
} Fate;
/* A variable that survivors mention, or that lends one of them its age.
 * BOUND counts the marks at or before its write. MENTIONED: a term has it, or
 * another variable refers to it.
 * A NUMBERED one can have other contents later. It is a PLACE if it is an
 * argument that can be assigned. LOW and HIGH are the first and the last
 * reader that reach it, and CHANGE is where the walk is among its changes.
 * A variable to which something gave its OWN place in the order of ages takes
 * no age from a plain one, nor lends it any. APART: on the way to the one that
 * stands for it, one refers to the other. */
typedef struct {
    Atom *source, *image, *end, *moved;
    uint32_t bound, later, to, joined, next, after, low, high, change, waits;
    bool closes, dated, seen, hidden, met, read, settled, listed, lends, mentioned;
    bool numbered, place, own, apart;
    Fate becomes;
} Reached;
/* A write to a numbered variable: what it held BEFORE, and how many marks are
 * older. Of the writes between two marks only the first is here, which tells
 * what a retry to the older mark brings back. It stays even if the content is
 * the same again, and none is added: whether there is a record decides if what
 * a younger reader stores for good outlasts that retry. If a term is linked
 * later, that retry undoes only a write to a variable that was KNOWN by then
 * (see SEEN), so the first of these is here, too. If the variable is NOTED
 * there already, the write is undone in any case. */
typedef struct {
    Atom *before;
    uint32_t number, level, position, older, newer;
    bool closes, known, noted;
} Change;
/* A value that a global variable has, or that a retry gives back to it, or
 * what waits, and the first and the last reader that see it. LOWER and HIGHER
 * lead to others with the same first and the same last reader. */
typedef struct {
    size_t root, end;
    uint32_t low, high, lower, higher;
} Stored;
/* The number of a variable in the old store. AT is its place among those that
 * are reached, and RANK counts the variables up to it that stay. */
typedef struct {
    uint32_t oldest, newest, at, rank;
} Number;
typedef struct {
    uint32_t variable;
    uint64_t label;
} Position;
/* A term whose arguments can be assigned, but not when it was built. LEVEL is
 * the first reader that reaches it, and FIRST the number of its first argument
 * from now on. NEXT is another one with arguments of the same age. If it LASTS,
 * no retry takes these numbers back. */
typedef struct {
    Atom *term;
    uint32_t level, first, next;
    bool lasts;
} Grown;
/* One of the versions that wait for a variable, and where the next one is. */
typedef struct {
    uint32_t version, next;
} Waits;
/* LATEST is like DOWNWARD, and finds what waits on its way. */
typedef enum { INVENTORY = 1, LATEST, UPWARD, DOWNWARD } Direction;
typedef struct {
    uint32_t first, last;
} Writes;
/* A place that some goal reads. Once a walk has been there, the variable it
 * holds is known by its number. Several goals can read the same place, and
 * only the first of these roots moves it. */
typedef struct {
    Atom **at;
    uint32_t variable;
    bool again;
} Root;
typedef struct {
    Atom *from;
    CettaExprIndex next;
    const Grown *grown; /* or NULL */
} Copying;
/* A control structure, and the image of its left part once that is made. One
 * that holds a single goal has it at ONLY. */
typedef struct {
    Atom *from, *left;
    unsigned only;
} Guarding;
typedef struct {
    Pl *p;
    Scan *old, *fresh;
    bool stores, minor, late;
    uint64_t epoch;
    Rest *body;
    PlMap goals, handlers, frames, bodies, slots, calls, fixed, snapshots, borrowed;
    PlCollectionPages images;
    uint32_t *slot_links;
    size_t link_room;
    Guarding *guarding;
    size_t guarded, guard_room;
    Waiting *waiting;
    size_t count, room;
    Root *roots;
    size_t rooted, root_room;
    size_t before_body; /* the end of the roots that are a goal's own */
    struct {
        Reader *first, **end;
    } *levels;
    Reader *found, **found_end, **readers;
    size_t handled;
    uint32_t last;
    Held *held;
    size_t after_entry;
    struct PlProducer *producer;
    Atom **todo;
    size_t pending, todo_room;
    /* Variables of the old store have numbers. A content is INNER to one of
     * them, or to a binding. */
    bool numbered, inner;
    CettaVarMap own;
    PlCollectionPages other;
    Reached *state;
    size_t states, state_room, undated, unlisted;
    /* The numbers and the changes, the latest first. KNOWN and LINKED count
     * the notes about stores for good that lie ahead of the walk. */
    Number *fields;
    Change *changes;
    size_t changed, change_room, known, linked;
    bool links, *notes; /* of the notes about linked terms, these stay */
    /* By their first and by their last reader. */
    Stored *stored;
    size_t values, value_room;
    uint32_t *lows, *highs;
    Direction direction;
    uint32_t level, *opens;
    Writes *written;
    Position *order;
    size_t ordered, order_room;
    AtomDeepCopySession *copy;
    Copying *copying;
    size_t copied, copy_room;
    Atom **parts;
    size_t part, part_room;
    Arena *destination;
    ArenaMark before;
    size_t reads; /* so much is read again */
    /* More constructors have arguments to assign now than when the terms were
     * built. GROWN lists the terms with such a constructor, and GROWN_AT leads
     * to them. If the program assigned nothing before, it RENAMES: every
     * variable gets a number. Then STANDS leads from a variable that refers to
     * another one to that one, and is BOUND for one with a value. No retry
     * takes back the numbers up to LASTING. */
    bool grows, renames;
    Grown *grown;
    size_t grown_count, grown_room;
    PlMap grown_at;
    uint32_t lasting, *stands;
    Delays delays;
    /* The history of what waits. The first of its STATES is before all of it,
     * and the others are those of the readers. HEADS leads from a variable
     * that is WATCHED to what waits for it, and LATER from a reader to what
     * it is the last to see. Of the marks that call_residue_vars/2 still
     * reads, the oldest one met so far has the slot RESIDUE. SLOTS_KEPT counts
     * those before each of the old slots that stay. */
    PlWaited *versions;
    size_t version_count, residue;
    uint32_t *states_at, *heads, *later;
    const uint32_t *slots_kept;
    /* Of the first N records of b_setval/2 HISTORY[N] stay. */
    size_t *history;
    CettaVarMap watched;
    Waits *on;
    bool compares; /* the readers' views are compared */
    uint64_t *names; /* a bit for each name with a holder, if somebody asks */
    SymbolId names_end;
    PlMap named; /* the terms whose names are noted */
} Collection;

static void root_again(Collection *c, Atom **at, bool again) {
    if (*at)
        PUSH_TEMP(c->roots, c->rooted, c->root_room, ((Root){at, NOWHERE, again}));
}
static void root(Collection *c, Atom **at) {
    root_again(c, at, false);
}
/* Code and the occurrences ahead of a cursor stay in their clause store. */
static void borrow(Collection *c, const void *at) {
    if (!c->stores || !at)
        return;
    uintptr_t epoch = (uintptr_t)pl_lookup(&c->borrowed, at);
    if (!epoch) {
        epoch = (uintptr_t)pl_clause_epoch(c->p, at) + 1;
        pl_remember(c->p, &c->borrowed, at, (void *)epoch);
    }
    if (epoch - 1 > c->epoch)
        c->epoch = epoch - 1;
}
/* A goal reads just the distinct variables of its term. While
 * computing that support, a nonzero link marks a visited slot and
 * points to its predecessor. Draining the chain clears just the
 * entries visited, independently of the size of the enclosing frame. */
typedef struct {
    uint32_t *links;
    uint32_t top, found;
} Reads;
static void read_slot(void *context, uint32_t i) {
    Reads *r = context;
    if (!r->links[i]) {
        r->links[i] = r->top;
        r->top = i + 1;
        ++r->found;
    }
}
static const Slots *read_slots(Collection *c, Term *term, uint32_t count) {
    Pl *p = c->p;
    Slots *read = pl_lookup(&c->slots, term);
    if (read)
        return read;
    if (count > c->link_room) {
        size_t room = c->link_room * 2;
        c->link_room = count > room ? count : room;
        c->slot_links = pl_alloc(&p->scratch, c->link_room * sizeof(*c->slot_links));
    }
    Reads r = {c->slot_links, UINT32_MAX, 0};
    pl_visit_slots(p, term, read_slot, &r);
    read = pl_raw(&p->scratch, sizeof(*read) + r.found * sizeof(uint32_t));
    read->count = r.found;
    while (r.found) {
        uint32_t i = r.top - 1;
        read->at[--r.found] = i;
        r.top = r.links[i];
        r.links[i] = 0;
    }
    pl_remember(p, &c->slots, term, read);
    return read;
}
/* Goals of several readers can share a frame. It moves once, with the slots
 * that some goal reads. Its variables have their age from the new roots. */
static PlFrame *move_frame(Collection *c, PlFrame *f, Term *term) {
    PlFrame *m = pl_lookup(&c->frames, f);
    if (!m) {
        assert(!f->pending && !f->delivery);
        m = pl_alloc(&c->fresh->terms, sizeof(*m) + f->count * sizeof(Atom *));
        m->count = m->inherited = f->count;
        assert(f->label_base != PL_OWN_LABELS);
        m->origin = f->origin;
        m->label_base = f->label_base;
        pl_remember(c->p, &c->frames, f, m);
    }
    const Slots *read = term ? read_slots(c, term, f->count) : NULL;
    for (uint32_t i = 0; read && i < read->count; ++i) {
        uint32_t at = read->at[i];
        bool again = m->slots[at] != NULL;
        m->slots[at] = f->slots[at];
        root_again(c, &m->slots[at], again);
    }
    return m;
}
static Atom *const *move_inputs(Collection *c, Atom *const *inputs, unsigned count) {
    Atom **moved = count ? pl_raw(&c->fresh->terms, count * sizeof(*moved)) : NULL;
    for (unsigned i = 0; i < count; ++i) {
        moved[i] = inputs[i];
        root(c, &moved[i]);
    }
    return moved;
}
/* A record of the machine is no term of the program, which could assign to it. */
static void no_term(Collection *c, const Atom *record) {
    if (c->grows || c->numbered)
        pl_remember(c->p, &c->fixed, record, (void *)record);
}
/* A goal that is a variable when its clause or call is entered keeps a cut
 * it is bound to for itself. Name that call before the value takes the
 * place of the variable. And the control structure is fixed by then: if terms
 * get places, it parts from the program's own term, and stays without. If all
 * the goals are FIXED this goes for those that stand alone, too. */
static Atom *guard_calls(Collection *c, Atom *a, bool fixed) {
    Pl *p = c->p;
    const void *all = fixed ? c : NULL;
    for (;;) {
        Atom *done = a;
        if (a->kind == ATOM_VAR)
            done = control_atom(p, "call", a, NULL);
        else if (a->kind == ATOM_EXPR && (c->grows || atom_has_vars(a))) {
            Op op = syntax_opcode(p, a);
            unsigned only = fixed ? only_goal(p, a, op) : 0;
            if ((only || pl_branch(op)) && !(done = *pl_entry(p, &c->calls, a, all))) {
                PUSH_TEMP(c->guarding, c->guarded, c->guard_room, ((Guarding){a, NULL, only}));
                a = a->expr.elems[only ? only : 1];
                continue;
            }
        }
        for (;;) {
            if (!c->guarded)
                return done;
            Guarding *top = &c->guarding[c->guarded - 1];
            Atom *const *parts = top->from->expr.elems;
            CettaExprIndex last = top->from->expr.len - 1;
            if (!top->left && !top->only) {
                top->left = done;
                a = parts[2];
                break;
            }
            Atom *left = top->only ? parts[1] : top->left;
            if (c->grows || left != parts[1] || done != parts[last]) {
                done = last == 1 ? atom_expr2(&c->old->terms, parts[0], done)
                                 : atom_expr3(&c->old->terms, parts[0], left, done);
                if (!done)
                    pl_exhausted();
                pl_remember(p, &c->fixed, done, done);
            } else
                done = top->from;
            *pl_entry(p, &c->calls, top->from, all) = done;
            --c->guarded;
        }
    }
}
/* Observing an activation makes all its retained slots readable.
 * This is one read set shared by every pending suffix of the body.
 * The collector must still visit it at the marks that can see it. */
static PlFrame *move_observed(Collection *c, PlFrame *f) {
    PlFrame *m = move_frame(c, f, NULL);
    void **at = pl_entry(c->p, &c->bodies, f, NULL);
    if (!*at) {
        Rest *r = *at = pl_alloc(&c->p->scratch, sizeof(*r));
        r->roots = c->rooted;
        for (uint32_t i = 0; i < f->count; ++i) {
            bool again = m->slots[i] != NULL;
            m->slots[i] = f->slots[i];
            root_again(c, &m->slots[i], again);
        }
        r->end = c->rooted;
    }
    c->body = *at;
    return m;
}

static Rest *move_body(Collection *c, PlFrame *f, const Code *code) {
    Rest *first = NULL, **end = &first, *known = NULL;
    bool fails = false;
    for (bool more = true; more; code = code->right) {
        void **at = pl_entry(c->p, &c->bodies, code, f);
        if ((known = *at)) {
            fails = known->fails;
            break;
        }
        Rest *r = *at = *end = pl_raw(&c->p->scratch, sizeof(*r));
        end = &r->next;
        more = code->op == BOTH;
        r->roots = c->rooted;
        move_frame(c, f, more ? code->left->term : code->term);
        r->end = c->rooted;
        r->walk = 0;
        if (!more)
            fails = code_fails(c->p, code);
    }
    *end = known;
    for (Rest *r = first; r != known; r = r->next)
        r->fails = fails;
    return first;
}
/* CALL with only those of its arguments whose bits are in KEEP. The others
 * are not read again. */
static Atom *only_arguments(Collection *c, const Atom *call, unsigned keep) {
    Atom *const *from = call->expr.elems;
    Atom *to = atom_expr_builder_begin(&c->old->terms, call->expr.len);
    if (!to)
        pl_exhausted();
    for (CettaExprIndex i = 0; i < call->expr.len; ++i)
        to->expr.elems[i] = from[keep >> i & 1 ? i : 0];
    if (!(to = atom_expr_builder_finish(&c->old->terms, to)))
        pl_exhausted();
    return to;
}
/* The snapshots that some reader is in, the innermost first. Their entry links
 * stay in the clause stores. */
static Snapshot *move_snapshots(Collection *c, const Snapshot *s) {
    Snapshot *first = NULL, **end = &first;
    for (; s && !(*end = pl_lookup(&c->snapshots, s)); s = s->outer) {
        size_t bytes = sizeof(*s) + s->count * sizeof(*s->roots);
        Snapshot *m = *end = pl_raw(&c->fresh->terms, bytes);
        memcpy(m, s, bytes);
        m->outer = NULL;
        c->epoch = 0;
        for (size_t i = 0; i < s->count; ++i)
            borrow(c, s->roots[i].first);
        m->boundary = c->p->run.floor;
        m->boundary.epoch = c->stores ? c->epoch : s->boundary.epoch;
        m->boundary.assignments = s->boundary.assignments;
        m->boundary.wake = (WakeMark){NOWHERE, s->boundary.wake.count};
        pl_remember(c->p, &c->snapshots, s, m);
        end = &m->outer;
    }
    return first;
}
static unsigned inputs_len(const Goal *goal) {
    if (goal->op == INSPECT_ATOMS)
        return 1;
    const Invocation *call = goal->invocation;
    if (call->rules) /* an error can still show the call */
        return call->rules->arity;
    const Link *next = call->cursor.exact ? call->cursor.exact : call->cursor.wild;
    return next ? next->clause->owner->arity : 0;
}
/* An unobserved, unbound output below a linear constructor needs no
 * intermediate binding. Keep the matched operands until the recursive
 * value is available, then build ordinary CeTTa terms inside out.
 * Each recursive call still consumes one transition. A unique static
 * posting proves that equal constructors select the same clause. */
typedef struct Output {
    struct Output *parent;
    Atom *source;
} Output;
typedef struct PlBuild {
    Clause *rule;
    Output *pending;
    Atom *destination;
    Atom *args[];
} Build;
static void move_goal(Collection *c, const Goal *g, Goal *m, Handler *entered) {
    Pl *p = c->p;
    Arena *pool = &c->fresh->terms;
    switch (g->op) {
    case DEBUG_PORT:
    case DEBUG_RESUME:
        borrow(c, g->debug_clause);
        /* An exception and its variables belong to the port, and not to the frame. */
        if (g->op == DEBUG_RESUME || g->port == PL_DEBUG_REDO || g->port == PL_DEBUG_EXCEPTION ||
            g->port == PL_DEBUG_CUT_CALL || g->port == PL_DEBUG_CUT_EXIT)
            root(c, &m->compiled.syntax);
        c->before_body = c->rooted;
        if (g->compiled.code) {
            borrow(c, g->compiled.code);
            borrow(c, g->compiled.frame->origin);
            m->compiled.frame = move_observed(c, g->compiled.frame);
        } else {
            PlPendingCall *copy = pl_raw(pool, sizeof(*copy));
            *copy = *g->compiled.pending;
            root(c, &copy->goal);
            m->compiled.pending = copy;
        }
        return;
    case SUCCEED:
        if (!g->last_call)
            return;
        /* fall through */
    case ENTER_ATOMS:
    case ARITHMETIC:
    case BOTH:
    case EITHER:
    case IF:
    case SOFT_IF:
        if (g->compiled.code) {
            Code *code = g->compiled.code;
            borrow(c, code);
            PlFrame *f = g->compiled.frame;
            if (p->run.root_frame && f->origin && f->label_base) {
                borrow(c, f->origin);
                m->compiled.frame = move_observed(c, f);
            } else {
                if (code->op == BOTH)
                    c->body = move_body(c, f, code);
                m->compiled.frame = move_frame(c, f, c->body ? NULL : code->term);
            }
        } else {
            m->compiled.syntax = guard_calls(c, g->compiled.syntax, g->fixed);
            root(c, &m->compiled.syntax);
        }
        return;
    case CATCH_GOAL: {
        /* The protected goal runs already. A throw reads the rest, with the
         * argument that a direct result has replaced. A debugger handle
         * also keeps the protected goal available for inspection. */
        assert(entered);
        bool observed = entered->checkpoint->retry_frame != 0;
        Code *code = g->compiled.code;
        if (code) {
            borrow(c, code);
            if (observed)
                move_frame(c, g->compiled.frame, raw_arg(code->term, 0));
            move_frame(c, g->compiled.frame, raw_arg(code->term, 1));
            m->compiled.frame = move_frame(c, g->compiled.frame, raw_arg(code->term, 2));
        } else {
            if (!observed)
                m->compiled.syntax = only_arguments(c, g->compiled.syntax, 1u << 2 | 1u << 3);
            root(c, &m->compiled.syntax);
        }
        root(c, &entered->original);
        return;
    }
    case MATCH_ATOMS:
        if (g->term) {
            /* The retry supplies the outputs again, in the same frame. */
            const FirstCall *from = (const FirstCall *)g->invocation;
            unsigned n = inputs_len(g);
            FirstCall *to = pl_raw(pool, sizeof(*to) + n * sizeof(Atom *));
            *to = *from;
            to->invocation.inputs = to->args;
            /* A debugger can still read the direct outputs from the
             * successful branch, before the next row supplies them. */
            to->frame = move_frame(c, from->frame, p->run.root_frame ? g->term : NULL);
            if (to->frame->inherited > from->given)
                to->frame->inherited = from->given;
            for (unsigned i = 0; i < n; ++i) {
                to->args[i] = from->args[i];
                root(c, &to->args[i]);
            }
            m->invocation = &to->invocation;
            borrow(c, g->term);
            borrow(c, from->invocation.cursor.exact);
            borrow(c, from->invocation.cursor.wild);
            return;
        }
        /* fall through */
    case INSPECT_ATOMS: {
        const Invocation *from = g->invocation;
        Invocation *to = pl_raw(pool, sizeof(*to));
        *to = *from;
        to->inputs = move_inputs(c, from->inputs, inputs_len(g));
        m->invocation = to;
        borrow(c, from->cursor.exact);
        borrow(c, from->cursor.wild);
        return;
    }
    case NEXT_ROW: {
        unsigned used = 0;
        Row **end = &m->row;
        for (const Row *r = g->row; r; r = r->next) {
            Row *to = pl_alloc(pool, sizeof(*to));
            for (unsigned i = 0; i < 3 && r->values[i]; ++i) {
                to->values[i] = pl_copy(p, pool, r->values[i], false);
                if (used <= i)
                    used = i + 1;
            }
            *end = to;
            end = &to->next;
        }
        m->row_inputs = move_inputs(c, g->row_inputs, used);
        return;
    }
    case BUILD_OUTPUT: {
        /* Something runs before the output is complete, such as a hook. */
        const Build *from = g->build;
        unsigned n = from->rule->owner->arity;
        Build *to = pl_raw(pool, sizeof(*to) + n * sizeof(Atom *));
        *to = *from;
        borrow(c, from->rule);
        root(c, &to->destination);
        for (unsigned i = 0; i < n; ++i)
            if ((to->args[i] = from->args[i]))
                root(c, &to->args[i]);
        Output **end = &to->pending;
        for (const Output *o = from->pending; o; o = o->parent) {
            Output *copy = pl_raw(pool, sizeof(*copy));
            *copy = *o;
            root(c, &copy->source);
            *end = copy;
            end = &copy->parent;
        }
        m->build = to;
        return;
    }
    case FINISH_BAG:
    case TRY_BAG: {
        Held *held = pl_raw(&p->scratch, sizeof(*held));
        held->home = pl_collected_roots(g->op == TRY_BAG ? g->retry.data : g->collector);
        held->next = c->held;
        c->held = held;
        for (unsigned i = 0; i < 3; ++i) {
            held->moved[i] = held->home[i];
            root(c, &held->moved[i]);
        }
        return;
    }
    case SAVE_SOLUTION:
    case TABLE_SAVE:
    case TABLE_JOIN: root(c, &m->capture); return;
    case TABLE_ENTER:
    case TABLE_FINISH:
        if (m->table.worker)
            root(c, &m->table.worker);
        root(c, &m->table.call);
        return;
    case TABLE_NEXT: root(c, &m->table.call); /* fall through */
    case TABLE_RESUME: pl_retain_table(g->table.source, pool); return;
    case RETRY_BUILTIN: {
        /* It reads its call again, and there the list of its answers. */
        Atom *call = m->retry.data;
        const PlSignature *signature = m->retry.signature;
        no_term(c, call);
        if (signature && is_listed(&(PlCall){.signature = signature, .atom = call}))
            no_term(c, call->expr.elems[signature->arity + 1]);
        root(c, (Atom **)&m->retry.data);
        return;
    }
    case ARM_CLEANUP:
    case CLEANUP_FAIL: {
        /* A cleanup reads its goal, and what its catcher is told. Before it is
         * armed the setup runs, and the protected goal is still to come. */
        unsigned n = g->cleanup.call->expr.len - 1;
        m->cleanup.call = only_arguments(c, g->cleanup.call,
                                         1u << n | (n == 4 ? 1u << 3 : 0) |
                                             (g->op == ARM_CLEANUP ? 1u << (n > 2 ? 2 : 1) : 0));
        root(c, &m->cleanup.call);
        return;
    }
    case SCOPE_BEGIN: root(c, &m->cleanup.call); return;
    case SCOPE_FAIL: {
        bool whole;
        Atom **call = pl_move_scope(m, pool, &whole);
        if (!whole)
            *call = only_arguments(c, *call, 1u << 1);
        root(c, call);
        return;
    }
    case UNFREEZE: root(c, &m->compiled.syntax); return;
    case QUERY_NEXT:
        root(c, &m->query.name);
        if (m->query.message)
            root(c, &m->query.message);
        if (m->query.reply)
            root(c, &m->query.reply);
        return;
    case WAIT_MUTEX:
    case WAIT_PROVIDER:
    case WAIT_OUTPUT:
    case WAIT_INPUT:
    case WAIT_PROCESS:
    case WORK_STEP:
        if (m->work.result)
            root(c, &m->work.result);
        if (m->work.remaining)
            root(c, &m->work.remaining);
        return;
    case DETERMINE:
    case DETERMINED:
    case UNDETERMINED:
        borrow(c, g->term);
        if (g->once.call)
            root(c, &m->once.call);
        return;
    case REST_END: borrow(c, g->compiled.code); return;
    case UNDO_NEXT:
    case PROPAGATE:
        root(c, &m->propagation.ball);
        root(c, &m->propagation.notice);
        return;
    case LIMIT_RESULT:
    case DEPTH_ANSWER:
    case DEPTH_FAILED:
        root(c, &m->limit.result);
        return;
    case DEPTH_RETURN:
    case CLEANUP_EXIT:
    case CLEANUP_DONE:
    case SCOPE_SUCCEED:
    case WAIT_CLOCK:
    case LEAVE_SNAPSHOT:
    case LOOK_AGAIN:
    case LEAVE_POST:
    case LEAVE_ATOMIC:
    case BEATEN:
    case CUT:
    case DETERMINE_REST:
    case COMMIT:
    case PRUNE_ELSE:
    case REJECT:
    case RETIRED_RETRY:
    case FAIL: return;
    default: abort(); /* no other goal waits */
    }
}
/* Each handler moves once, before any goal that runs below it. */
static Handler *move_handlers(Collection *c, Handler *innermost) {
    if (!innermost)
        return NULL;
    Pl *p = c->p;
    Reader *found = NULL, *known = NULL;
    for (Handler *h = innermost; h && !(known = pl_lookup(&c->handlers, h)); h = h->outer) {
        assert(h->checkpoint && h->depth <= p->run.depth);
        Reader *r = pl_alloc(&p->scratch, sizeof(*r));
        r->source = h;
        r->snapshot = move_snapshots(c, h->mark.snapshot);
        r->assignments = h->mark.assignments;
        r->conditions = h->mark.conditions;
        r->wake = h->mark.wake;
        r->saved = (const Saved *)h->checkpoint;
        r->next = found;
        found = r;
        pl_remember(p, &c->handlers, h, r);
    }
    while (found) {
        Reader *r = found;
        found = r->next;
        r->next = NULL;
        Handler *h = r->handler = pl_raw(&c->fresh->terms, sizeof(*h));
        *h = *r->source;
        h->outer = known ? known->handler : NULL;
        h->limit = h->limit == r->source ? h : h->outer ? h->outer->limit : NULL;
        *c->levels[h->depth].end = r;
        c->levels[h->depth].end = &r->next;
        *c->found_end = r;
        c->found_end = &r->after;
        ++c->handled;
        known = r;
    }
    return known->handler;
}
/* After a cleanup comes what its handler has. */
static Goal *next_goal(const Goal *g) {
    return g->op == CLEANUP_DONE ? g->handler->rest : g->next;
}
/* Lists share their ends. A goal moves with the first list that has it. */
static size_t move_goals(Collection *c, Goal *g, Handler *entered) {
    Pl *p = c->p;
    size_t first = NO_GOAL, last = NO_GOAL, start = c->count;
    for (;; g = next_goal(g)) {
        size_t at = g ? (uintptr_t)pl_lookup(&c->goals, g) : 1;
        bool known = at != 0;
        if (known)
            --at;
        else {
            Goal *m = pl_raw(&c->fresh->terms, sizeof(*m));
            *m = *g;
            m->next = NULL;
            at = c->count;
            pl_remember(p, &c->goals, g, (void *)(uintptr_t)(at + 1));
            PUSH_TEMP(c->waiting, c->count, c->room,
                      ((Waiting){m, g->handler, NULL, NO_GOAL, c->rooted, 0, 0, 0}));
            m->handler = move_handlers(c, g->handler);
            c->epoch = 0;
            c->body = NULL;
            c->before_body = c->waiting[at].roots;
            move_goal(c, g, m, entered);
            Waiting *w = &c->waiting[at];
            w->end = c->body ? c->before_body : c->rooted;
            w->body = c->body;
            w->epoch = c->epoch;
        }
        if (last == NO_GOAL)
            first = at;
        else {
            c->waiting[last].next = at;
            if (c->waiting[last].moved->op != CLEANUP_DONE)
                c->waiting[last].moved->next = c->waiting[at].moved;
        }
        if (known)
            break;
        last = at;
        const Rest *body = c->waiting[at].body;
        if (!p->looks_ahead && !p->run.root_frame &&
            (body ? body->fails : pl_never_returns(p, g)))
            break;
    }
    for (size_t i = c->count; i-- > start;) {
        size_t next = c->waiting[i].next;
        if (next != NO_GOAL && c->waiting[next].epoch > c->waiting[i].epoch)
            c->waiting[i].epoch = c->waiting[next].epoch;
    }
    return first;
}
static void follow(Collection *c, Reader *reader, Goal *goals) {
    reader->goals = move_goals(c, goals, NULL);
    /* The goals after a handler can lie below further handlers. */
    for (Reader *r; (r = c->found);) {
        c->found = r->after;
        if (!c->found)
            c->found_end = &c->found;
        if (r->source->finalizer) {
            r->goals = move_goals(c, r->source->rest, NULL);
            r->handler->rest = c->waiting[r->goals].moved;
            continue;
        }
        r->goals = move_goals(c, r->source->scope, r->handler);
        r->handler->scope = c->waiting[r->goals].moved;
        r->handler->rest = r->handler->scope->next;
    }
}
/* The place of the goal G, which has moved. */
static size_t goal_at(Collection *c, const Goal *g) {
    return (uintptr_t)pl_lookup(&c->goals, g) - 1;
}
/* Each pending cleanup or scope is an alternative, too. */
static void chain_cleanups(Collection *c) {
    for (const Goal *g = c->p->run.cleanup; g; g = g->cleanup.outer) {
        const Goal *outer = g->cleanup.outer;
        c->waiting[goal_at(c, g)].moved->cleanup.outer =
            outer ? c->waiting[goal_at(c, outer)].moved : NULL;
    }
}
static Saved *alternative(Pl *p, size_t i) {
    return (Saved *)p->run.choices[i].resume;
}
/* The first reader that keeps the indicated prefix of this log. */
static uint32_t first_with(const Collection *c, size_t count, bool conditions) {
    uint32_t low = 0, high = c->last;
    while (low < high) {
        uint32_t mid = low + (high - low) / 2;
        const Reader *reader = c->readers[mid];
        if ((conditions ? reader->conditions : reader->assignments) < count)
            low = mid + 1;
        else
            high = mid;
    }
    return low;
}
static void root_value(Collection *c, PlValue *v, uint32_t low, uint32_t end) {
    if (v->kind == PL_HELD_BLOCKS && low < end) {
        v->moved_blocks = v->blocks;
        return;
    }
    if (v->kind != PL_HELD_LIVE || low >= end)
        return;
    v->moved = v->term;
    if (c->values >= NOWHERE)
        pl_exhausted();
    PUSH_TEMP(c->stored, c->values, c->value_room,
              ((Stored){c->rooted, c->rooted + 1, low, end - 1, 0, 0}));
    root(c, &v->moved);
}
static void forget_moved(PlValue *v, void *unused) {
    (void)unused;
    if (v->kind == PL_HELD_LIVE)
        v->moved = NULL;
    else if (v->kind == PL_HELD_BLOCKS)
        v->moved_blocks = NULL;
}
/* What each reader finds in the global variables. A record of b_setval/2 stays
 * if some reader has seen the value before it, but not the record. The start
 * of the query has seen the value before the first one. */
static void root_values(Collection *c) {
    Globals *gs = c->p->globals;
    pl_each_value(gs, forget_moved, NULL);
    size_t n = gs ? gs->assignments : 0;
    c->history = pl_alloc(&c->p->scratch, (n + 1) * sizeof(*c->history));
    for (Global *g = gs ? gs->names : NULL; g; g = g->next) {
        uint32_t low = first_with(c, g->assignment, false);
        root_value(c, &g->value, low, c->last + 1);
        for (size_t i = g->assignment, older; i; i = older) {
            uint32_t end = low;
            older = gs->history[i - 1].older;
            low = first_with(c, older, false);
            c->history[i] = !older || low < end;
            root_value(c, &gs->history[i - 1].previous, low, end);
        }
    }
    for (size_t i = 0; i < n; ++i)
        c->history[i + 1] += c->history[i];
}
/* A value that no reader sees is only a record that has served. */
static void install_moved(PlValue *v, void *unused) {
    (void)unused;
    if (v->kind == PL_HELD_BLOCKS) {
        if (v->moved_blocks)
            v->blocks = v->moved_blocks;
        else
            v->kind = PL_UNSET;
        return;
    }
    if (v->kind != PL_HELD_LIVE)
        return;
    if (v->moved)
        v->term = v->moved;
    else
        v->kind = PL_UNSET;
}
/* Between two queries, without a CURRENT goal, only the values are read. */
static void move_readers(Collection *c, Goal *current) {
    Pl *p = c->p;
    size_t depth = current ? p->run.depth : 0, n = 0;
    c->levels = pl_raw(&p->scratch, (depth + 1) * sizeof(*c->levels));
    for (size_t d = 0; d <= depth; ++d) {
        c->levels[d].first = NULL;
        c->levels[d].end = &c->levels[d].first;
    }
    c->found_end = &c->found;
    root(c, &c->fresh->projection);
    PUSH_TEMP(c->waiting, c->count, c->room,
              ((Waiting){NULL, NULL, NULL, NO_GOAL, 0, c->rooted, 0, 0}));
    /* The list of the query's variables is no term of the program. */
    const Atom *names = c->fresh->projection;
    for (size_t i = names && p->run.vars.len > 1 ? p->run.vars.len : 0; i--;) {
        no_term(c, names);
        names = names->expr.elems[2];
    }
    Reader *alternatives = pl_alloc(&p->scratch, (depth + 1) * sizeof(*alternatives));
    for (size_t d = 0; d < depth; ++d) {
        assert(alternative(p, d) && alternative(p, d)->restore.op == RESTORE_ATOMS);
        alternatives[d].saved = alternative(p, d);
        alternatives[d].snapshot = move_snapshots(c, p->run.choices[d].mark.snapshot);
        alternatives[d].assignments = p->run.choices[d].mark.assignments;
        alternatives[d].conditions = p->run.choices[d].mark.conditions;
        alternatives[d].wake = p->run.choices[d].mark.wake;
        follow(c, &alternatives[d], alternative(p, d)->restore.next);
    }
    alternatives[depth].wake = p->run.delays.mark;
    alternatives[depth].conditions = p->run.conditioned;
    if (current) {
        alternatives[depth].snapshot = move_snapshots(c, p->run.snapshot);
        follow(c, &alternatives[depth], current);
        if (p->run.after_entry) {
            Reader ready = {0};
            follow(c, &ready, p->run.after_entry);
            c->after_entry = ready.goals;
        }
        chain_cleanups(c);
        c->producer = pl_move_producers(p, &c->fresh->terms);
    }
    if (c->handled >= NOWHERE - 2 - depth)
        pl_exhausted();
    c->last = (uint32_t)(c->handled + depth);
    /* What is stored for good is still there when the query has failed, and so
     * is what waited before. */
    Reader *base = NULL;
    if (current && (c->links || pl_live_values(p->globals) || p->load_mark.wake.count)) {
        Saved *start = pl_alloc(&p->scratch, sizeof(*start));
        start->state = c->old->base;
        base = pl_alloc(&p->scratch, sizeof(*base));
        *base = (Reader){
            .saved = start, .base = true, .goals = NO_GOAL, .wake = p->load_mark.wake};
        ++c->last;
    }
    c->readers = pl_raw(&p->scratch, ((size_t)c->last + 1) * sizeof(*c->readers));
    if (base)
        c->readers[n++] = base;
    for (size_t d = 0; d <= depth; ++d) {
        for (Reader *r = c->levels[d].first; r; r = r->next)
            c->readers[n++] = r;
        c->readers[n++] = &alternatives[d];
    }
    /* A retry releases the stores newer than its mark allows. */
    uint64_t epoch = 0;
    for (size_t i = 0; i <= c->last; ++i) {
        Reader *r = c->readers[i];
        if (!r->base && c->waiting[r->goals].epoch > epoch)
            epoch = c->waiting[r->goals].epoch;
        if (i == c->last && c->after_entry && c->waiting[c->after_entry].epoch > epoch)
            epoch = c->waiting[c->after_entry].epoch;
        for (const Snapshot *s = r->snapshot; s; s = s->outer)
            if (s->boundary.epoch > epoch)
                epoch = s->boundary.epoch;
        r->epoch = epoch;
    }
    root_values(c);
    for (size_t i = 0; i < p->run.conditioned; ++i) {
        PlCondition *literal = &p->run.conditions[i];
        if (!literal->instance)
            continue;
        literal->moved = literal->instance;
        size_t from = c->rooted;
        root(c, &literal->moved);
        if (c->values >= NOWHERE)
            pl_exhausted();
        PUSH_TEMP(c->stored, c->values, c->value_room,
                  ((Stored){from, c->rooted, first_with(c, i + 1, true), c->last, 0, 0}));
    }
    if (!p->run.delays.service)
        return;
    c->states_at = pl_raw(&p->scratch, ((size_t)c->last + 2) * sizeof(*c->states_at));
    c->states_at[0] = 0;
    for (size_t i = 0; i <= c->last; ++i)
        c->states_at[i + 1] = c->readers[i]->wake.events;
    c->version_count = pl_waited(p, c->states_at, c->last + 2, &c->versions);
}

/* The variable that closed a cycle holds a mark, which leads to the live
 * term. Writing that term again closes the same cycle. */
static Atom *content(const Collection *c, BindingValue value, bool *closes) {
    if (binding_value_is_contextual(value))
        pl_exhausted();
    Atom *image = value.skeleton;
    Atom *open = image && c->old->marked ? cetta_cycle_image(image) : NULL;
    *closes = open != NULL;
    return open ? open : image;
}
static Atom *written(const Collection *c, const Atom *a, bool *closes) {
    return content(c, bindings_lookup_value_id(&c->old->search.bindings.current, a->var_id),
                   closes);
}
/* Numbered variables already have an index for their change history.
 * The frame identity decides which coordinates belong to it. Only
 * variables outside that frame need a separate lookup. */
static size_t variable_position(Collection *c, VarId id) {
    if (c->fields && cetta_frame_identity_eq(id.epoch, c->old->fields)) {
        uint32_t at = id.base <= c->old->placed ? c->fields[id.base].at : NOWHERE;
        return at == NOWHERE ? SIZE_MAX : (size_t)at;
    }
    uintptr_t at = pl_page_read(c->p, &c->other, id);
    return at ? at - 1 : SIZE_MAX;
}
static uint32_t reached(Collection *c, Atom *a) {
    size_t at = variable_position(c, a->var_id);
    if (at != SIZE_MAX)
        return (uint32_t)at;
    if (c->states >= NOWHERE)
        pl_exhausted();
    Reached v = {.source = a, .to = NOWHERE, .joined = NOWHERE, .next = NOWHERE, .after = NOWHERE,
                 .change = NOWHERE, .waits = NOWHERE, .high = c->last};
    v.image = written(c, a, &v.closes);
    v.numbered = pl_is_field(c->old, a);
    if (c->watched.len && (at = cetta_var_map_position(&c->watched, a->var_id)) != SIZE_MAX)
        v.waits = c->heads[at];
    v.own = v.numbered ? c->renames && v.waits != NOWHERE
                       : c->own.len && cetta_var_map_position(&c->own, a->var_id) != SIZE_MAX;
    c->undated += v.image && !v.numbered;
    uint32_t index = (uint32_t)c->states;
    if (v.numbered) {
        if (!c->fields || a->var_id.base > c->old->placed)
            pl_exhausted();
        c->fields[a->var_id.base].at = index;
    } else
        *pl_page_slot(c->p, &c->other, a->var_id, true) = index + 1u;
    PUSH_TEMP(c->state, c->states, c->state_room, v);
    return index;
}
/* A variable waits for the level at which a walk looks at it again. */
static void look_again(Collection *c, uint32_t at, uint32_t level) {
    c->state[at].next = c->opens[level];
    c->opens[level] = at;
}
/* What the variable AT, which has a number, holds at this level. Its content
 * there is the one before its first change above. A walk looks at it again at
 * the next level where it has another one. */
static Atom *held_here(Collection *c, uint32_t at) {
    Reached *v = &c->state[at];
    const Number *n = &c->fields[c->state[at].source->var_id.base];
    const Change *all = c->changes;
    uint32_t i = v->change;
    if (c->direction == UPWARD) {
        while (i != NOWHERE && all[i].level <= c->level)
            i = all[i].newer;
        if (i != NOWHERE)
            look_again(c, at, all[i].level);
    } else {
        uint32_t below = i == NOWHERE ? n->newest : all[i].older;
        for (; below != NOWHERE && all[below].level > c->level; below = all[i].older)
            i = below;
        if (below != NOWHERE)
            look_again(c, at, all[below].level - 1);
    }
    v->change = i;
    return i == NOWHERE ? v->image : all[i].before;
}
/* A goal can link what it reads. Then an older reader sees it, too, and after
 * each return to an older mark what it held there. So the highest reader of
 * the variable AT reads all that it has held up to then. */
static Atom *held_so_far(Collection *c, uint32_t at) {
    Atom *here = c->state[at].image;
    uint32_t i = c->fields[c->state[at].source->var_id.base].newest;
    for (; i != NOWHERE && c->changes[i].level > c->level; i = c->changes[i].older)
        here = c->changes[i].before;
    for (; i != NOWHERE; i = c->changes[i].older)
        if (c->changes[i].before)
            PUSH_TEMP(c->todo, c->pending, c->todo_room, c->changes[i].before);
    return here;
}
/* A reader who did not know the variable AT when it was marked sees it in a
 * term that was linked since. A return to that mark leaves the variable what
 * it holds then, unless a change is NOTED. The last reader with a content
 * that can stay is the result. If WALKS, the reader sees them all now. */
static uint32_t shown_until(Collection *c, uint32_t at, uint32_t level, bool walks) {
    const Reached *v = &c->state[at];
    uint32_t i = c->fields[c->state[at].source->var_id.base].oldest;
    for (; i != NOWHERE; i = c->changes[i].newer) {
        const Change *w = &c->changes[i];
        if (w->level <= level)
            continue;
        if (walks && w->before)
            PUSH_TEMP(c->todo, c->pending, c->todo_room, w->before);
        if (w->noted)
            return w->level - 1;
    }
    if (walks && v->image)
        PUSH_TEMP(c->todo, c->pending, c->todo_room, v->image);
    return c->last;
}
static bool knew(const Collection *c, uint32_t level, uint32_t at) {
    return level == c->last ||
           c->state[at].source->var_id.base <= c->readers[level]->saved->state.placed;
}
static void read_later(Collection *c, Atom *a) {
    PUSH_TEMP(c->todo, c->pending, c->todo_room, a);
}
/* The reader who sees this state of what waits. */
static uint32_t level_of(uint32_t state) {
    return state ? state - 1 : 0;
}
static void read_version(Collection *, const PlWaited *);
/* Somebody reaches a variable for which W waits, but nobody after this level
 * does. A reader who was marked before W began to wait does not see it. */
static void meet_version(Collection *c, PlWaited *w) {
    uint32_t level = c->direction == INVENTORY ? c->last : c->level, last = level_of(w->last);
    if (w->stays || level_of(w->first) > level)
        return;
    w->stays = true;
    w->level = last < level ? last : level;
    if (c->direction == INVENTORY || w->level == level)
        read_version(c, w);
    else {
        w->next = c->later[last];
        c->later[last] = (uint32_t)(w - c->versions);
    }
}
/* W is read with all variables it waits for. As long as somebody reads a mark
 * of call_residue_vars/2, he can come to see whatever began to wait later. */
static void read_version(Collection *c, const PlWaited *w) {
    read_later(c, w->value);
    for (uint32_t i = 0; i < w->count; ++i)
        read_later(c, w->vars[i]);
    if (!pl_marks_residue(w) || w->slot >= c->residue)
        return;
    c->residue = w->slot;
    for (size_t i = 0; i < c->version_count; ++i)
        if (c->versions[i].slot > w->slot)
            meet_version(c, &c->versions[i]);
}
/* What a walk learns at a variable, and the value it goes on with. Upward
 * from the first reader, a variable met before its write is hidden there
 * and waits for the level that sees it. Downward from the last reader, each
 * variable is met first in the latest view that reaches it. */
static Atom *visit(Collection *c, uint32_t at) {
    Reached *v = &c->state[at];
    switch (c->direction) {
    case INVENTORY:
        if (v->met)
            return NULL;
        v->met = true;
        v->read = v->image != NULL;
        for (uint32_t i = v->waits; i != NOWHERE; i = c->on[i].next)
            meet_version(c, &c->versions[c->on[i].version]);
        if (v->numbered && c->changed)
            for (uint32_t i = c->fields[c->state[at].source->var_id.base].newest; i != NOWHERE;
                 i = c->changes[i].older)
                if (c->changes[i].before)
                    PUSH_TEMP(c->todo, c->pending, c->todo_room, c->changes[i].before);
        return v->image;
    case UPWARD:
        if (v->seen)
            return NULL;
        v->seen = true;
        if (v->numbered) {
            v->low = c->level;
            if (c->links && !knew(c, c->level, at)) {
                shown_until(c, at, c->level, true);
                return NULL;
            }
            v->change = c->fields[c->state[at].source->var_id.base].oldest;
            return held_here(c, at);
        }
        if (v->bound <= c->level)
            return v->image;
        v->hidden = true;
        look_again(c, at, v->bound);
        return NULL;
    case LATEST:
    case DOWNWARD:
        if (v->met)
            return NULL;
        v->met = true;
        for (uint32_t i = c->direction == LATEST ? v->waits : NOWHERE; i != NOWHERE;
             i = c->on[i].next)
            meet_version(c, &c->versions[c->on[i].version]);
        if (v->numbered) {
            v->high = c->level;
            v->change = NOWHERE;
            return c->links ? held_so_far(c, at) : held_here(c, at);
        }
        v->read = v->image && v->bound <= c->level;
        return v->read ? v->image : NULL;
    }
    return NULL;
}
/* Use every significant address bit, even for an atom embedded in
 * another object. Dropping the alignment cannot merge two addresses.
 * The table holds the last walk that met a term, then its copy. */
static inline VarId image_key(const Atom *a) {
    return var_id_from_base((uintptr_t)a / _Alignof(Atom));
}
static inline uintptr_t *image_slot(Collection *c, const Atom *a) {
    return pl_page_slot(c->p, &c->images, image_key(a), true);
}
static bool first_visit(Collection *c, const Atom *a) {
    uintptr_t *known = image_slot(c, a);
    if (*known == c->direction)
        return false;
    *known = c->direction;
    return true;
}
/* Among the first KNOWN constructors that a program assigns is that of A. */
static bool places_in(Collection *c, const Atom *a, size_t known) {
    return a->expr.len > 1 && a->expr.elems[0]->kind == ATOM_SYMBOL && !atom_is_rational_value(a) &&
           pl_assigned_before(c->p, known, pl_symbol_spelling(c->p, atom_symbol_current_id(a->expr.elems[0])),
                              a->expr.len - 1, atom_has_vars(a)) &&
           !pl_lookup(&c->fixed, a);
}
/* A closed term, too, can have arguments to assign from now on. */
static bool has_parts(const Collection *c, const Atom *a) {
    return a->kind == ATOM_EXPR &&
           (atom_has_vars(a) || (c->grows && a->expr.len > 1 && !atom_is_rational_value(a)));
}
/* The inventory finds the terms that get places, and the walk upward their
 * first readers. */
static void meet_grown(Collection *c, Atom *a) {
    if ((c->direction != INVENTORY && c->direction != UPWARD) ||
        places_in(c, a, c->old->assigned) || !places_in(c, a, pl_assigned_by_now(c->p)))
        return;
    void **at = pl_entry(c->p, &c->grown_at, a, NULL);
    if (*at)
        c->grown[(uintptr_t)*at - 1].level = c->level;
    else {
        *at = (void *)(uintptr_t)(c->grown_count + 1);
        PUSH_TEMP(c->grown, c->grown_count, c->grown_room, ((Grown){.term = a, .level = c->last}));
    }
}
static void walk_atom(Collection *c, Atom *a) {
    for (;;) {
        if (!a)
            ;
        else if (a->kind == ATOM_VAR) {
            if ((a = visit(c, reached(c, a))))
                continue;
        } else if (has_parts(c, a) && first_visit(c, a)) {
            if (c->grows)
                meet_grown(c, a);
            bool places = c->numbered && places_in(c, a, c->old->assigned);
            for (CettaExprIndex i = a->expr.len; i > 0; --i) {
                Atom *part = a->expr.elems[i - 1];
                if (part->kind != ATOM_VAR && !has_parts(c, part))
                    continue;
                if (places && part->kind == ATOM_VAR) {
                    uint32_t at = reached(c, part);
                    c->state[at].place = true;
                }
                PUSH_TEMP(c->todo, c->pending, c->todo_room, part);
            }
        }
        if (!c->pending)
            return;
        a = c->todo[--c->pending];
    }
}
/* An exported proof has the same additional readers as a request for
 * residual variables made at query entry. A retry can still see an
 * earlier version after the current branch has woken the variable. */
static void walk_proof_waits(Collection *c) {
    if (!c->fresh->observe_residue)
        return;
    for (size_t i = 0; i < c->version_count; ++i) {
        PlWaited *w = &c->versions[i];
        if (w->slot >= c->old->start.wake.count && !pl_marks_residue(w))
            meet_version(c, w);
    }
    walk_atom(c, NULL);
}
static void walk_roots(Collection *c, size_t i, size_t end) {
    for (; i < end; ++i) {
        Root *r = &c->roots[i];
        Atom *a = *r->at;
        if (a->kind == ATOM_VAR) {
            if (r->variable == NOWHERE)
                r->variable = reached(c, a);
            a = visit(c, r->variable);
        }
        if (a || c->pending)
            walk_atom(c, a);
    }
}
/* Before unwinding, the SWI profile tests a catcher with the bindings of the
 * moment the ball is raised. */
static void walk_catcher(Collection *c, const Goal *scope) {
    if (!scope->compiled.code) {
        walk_atom(c, scope->compiled.syntax->expr.elems[2]);
        return;
    }
    const PlFrame *f = scope->compiled.frame;
    const Slots *read = read_slots(c, raw_arg(scope->compiled.code->term, 1), f->count);
    for (uint32_t i = 0; i < read->count; ++i)
        if (f->slots[read->at[i]])
            walk_atom(c, f->slots[read->at[i]]);
}
static void walk_goals(Collection *c, size_t at) {
    bool catchers = (c->direction == LATEST || c->direction == DOWNWARD) && pl_swi(c->p);
    for (; at != NO_GOAL && c->waiting[at].walk != c->direction; at = c->waiting[at].next) {
        Waiting *g = &c->waiting[at];
        g->walk = c->direction;
        walk_roots(c, g->roots, g->end);
        for (Rest *r = g->body; r && r->walk != c->direction; r = r->next) {
            r->walk = c->direction;
            walk_roots(c, r->roots, r->end);
        }
        for (Handler *h = catchers ? g->handler : NULL; h; h = h->outer) {
            Reader *r = pl_lookup(&c->handlers, h);
            if (r->caught == c->direction)
                break;
            r->caught = c->direction;
            if (!h->finalizer)
                walk_catcher(c, h->scope);
        }
    }
}
/* A cleanup, or the end of a scope, can run with the latest bindings. */
static void walk_cleanups(Collection *c) {
    for (const Goal *g = c->p->run.cleanup; g; g = g->cleanup.outer)
        walk_goals(c, goal_at(c, g));
}
/* A variable that was bound and freed again before anybody saw it has no date:
 * of two that wait the older one stays free, whichever the store has bound. */
static bool date_write(void *context, VarId id) {
    Collection *c = context;
    size_t at = variable_position(c, id);
    if (at == SIZE_MAX || !c->state[at].image || c->state[at].dated || c->state[at].numbered)
        return true;
    Reached *v = &c->state[at];
    Writes *w = &c->written[c->level];
    v->dated = true;
    v->bound = c->level;
    if (w->first == NOWHERE)
        w->first = (uint32_t)at;
    else
        c->state[w->last].after = (uint32_t)at;
    w->last = (uint32_t)at;
    c->late = true;
    --c->undated;
    return true;
}
/* No reader sees a variable unbound that was written before the first mark. */
static void date_writes(Collection *c) {
    Pl *p = c->p;
    if (!c->written) {
        c->written = pl_raw(&p->scratch, ((size_t)c->last + 1) * sizeof(*c->written));
        for (size_t i = 0; i <= c->last; ++i)
            c->written[i] = (Writes){NOWHERE, NOWHERE};
    }
    const BindingsBuilder *bb = search_context_builder(&c->old->search);
    BindingsBuilderWriteMark until = bindings_builder_write_mark(bb), since;
    for (size_t i = (size_t)c->last + 1; i-- > 1 && c->undated; until = since) {
        since = c->readers[i - 1]->saved->state.writes;
        assert(since.entries <= until.entries && since.frame_writes <= until.frame_writes);
        c->level = (uint32_t)i;
        if (!bindings_builder_visit_bound_between(bb, since, until, date_write, c))
            pl_exhausted();
    }
    c->undated = 0;
}
/* Between two marks a retry needs the first record of a variable, and if a
 * term can be linked also the first of those since when it is known. */
static bool note_change(void *context, VarId v, uint32_t position, BindingValue before) {
    Collection *c = context;
    const Scan *old = c->old;
    if (!cetta_frame_identity_eq(v.epoch, old->fields))
        return true;
    uint32_t number = (uint32_t)v.base;
    bool known = true, noted = true;
    if (c->links) {
        while (c->known && old->seen.items[c->known - 1].writes > position)
            --c->known;
        noted = c->known && number <= old->seen.items[c->known - 1].number;
        known = noted || number <= c->readers[c->level - 1]->saved->state.placed;
    }
    Number *n = &c->fields[number];
    if (n->oldest == NOWHERE || c->changes[n->oldest].level != c->level ||
        c->changes[n->oldest].known != known) {
        if (c->changed == NOWHERE)
            pl_exhausted();
        uint32_t at = (uint32_t)c->changed;
        PUSH_TEMP(c->changes, c->changed, c->change_room,
                  ((Change){.number = number, .level = c->level, .older = NOWHERE,
                            .newer = n->oldest, .known = known}));
        *(n->oldest == NOWHERE ? &n->newest : &c->changes[n->oldest].older) = at;
        n->oldest = at;
    }
    Change *w = &c->changes[n->oldest];
    w->noted = noted;
    w->position = position;
    w->before = content(c, before, &w->closes);
    return true;
}
static void read_changes(Collection *c) {
    const Scan *old = c->old;
    c->fields = pl_raw(&c->p->scratch, ((size_t)old->placed + 1) * sizeof(*c->fields));
    for (size_t i = 0; i <= old->placed; ++i)
        c->fields[i] = (Number){NOWHERE, NOWHERE, NOWHERE, 0};
    const BindingsBuilder *bb = search_context_builder(&c->old->search);
    BindingsBuilderWriteMark until = bindings_builder_write_mark(bb), since;
    c->known = old->seen.count;
    for (size_t i = (size_t)c->last + 1; i-- > 1; until = since) {
        since = c->readers[i - 1]->saved->state.writes;
        c->level = (uint32_t)i;
        if (!bindings_builder_visit_records(bb, since, until, note_change, c))
            pl_exhausted();
    }
}
/* A numbered variable keeps its records between the first and the last reader
 * that reach it. CHANGE is the first of them, and IMAGE what the last reader
 * sees. An argument that can be assigned stays what it is. Any other variable
 * gives way to its content if all its readers see the same one.
 * If the program links terms, every reader can come to see the variable, and
 * no record goes for want of one that does (NeededRecords.runs_alike_iff). */
static void judge_numbered(Collection *c) {
    const PlLinked *linked = c->old->linked.items;
    for (size_t i = 0; c->fields && i < c->old->linked.count; ++i)
        if (linked[i].place && c->fields[linked[i].place].at != NOWHERE)
            c->state[c->fields[linked[i].place].at].place = true;
    for (size_t i = 0; i < c->states; ++i) {
        Reached *v = &c->state[i];
        if (c->links)
            v->low = 0;
        if (!v->numbered || !v->met || v->low > v->high)
            continue;
        uint32_t at = c->changed ? c->fields[c->state[i].source->var_id.base].newest : NOWHERE;
        for (; at != NOWHERE && c->changes[at].level > v->high; at = c->changes[at].older) {
            v->image = c->changes[at].before;
            v->closes = c->changes[at].closes;
        }
        v->change = NOWHERE;
        for (; at != NOWHERE && c->changes[at].level > v->low; at = c->changes[at].older)
            v->change = at;
        if (v->change != NOWHERE || (v->image && (v->place || v->closes)))
            v->becomes = RECORDED;
        else
            v->becomes = v->image ? REPLACED : OPEN;
    }
}
/* What becomes of a variable is decided here alone. */
static Fate fate(const Reached *v) {
    if (v->numbered)
        return v->becomes;
    if (v->lends || (v->read && (v->hidden || v->closes)))
        return RECORDED;
    return v->met && !v->read ? OPEN : REPLACED;
}
/* Some reader can compare it as a variable whose age is that of its slot. A
 * variable that has got a number since the program began to assign can stand
 * for an older one that has none. */
static bool seen_open(const Collection *c, const Reached *v) {
    return v->numbered ? c->renames && v->becomes == OPEN : v->met && (!v->read || v->hidden);
}
/* What the walk looks at again at this level. */
static void walk_again(Collection *c) {
    for (uint32_t i = c->opens[c->level], next; i != NOWHERE; i = next) {
        next = c->state[i].next;
        walk_atom(c, !c->state[i].numbered ? c->state[i].image
                     : c->links && c->direction == DOWNWARD ? visit(c, i) : held_here(c, i));
    }
}
static void look_at_nothing(Collection *c) {
    for (size_t i = 0; i <= c->last; ++i)
        c->opens[i] = NOWHERE;
}
/* The global variables, whose first or last reader has this level. */
static void walk_values(Collection *c) {
    if (!c->values)
        return;
    bool up = c->direction == UPWARD;
    for (uint32_t i = (up ? c->lows : c->highs)[c->level]; i != NOWHERE;) {
        const Stored *v = &c->stored[i];
        i = up ? v->lower : v->higher;
        walk_roots(c, v->root, v->end);
    }
}
static void sort_values(Collection *c) {
    if (!c->values)
        return;
    size_t bytes = ((size_t)c->last + 1) * sizeof(*c->lows);
    c->lows = pl_raw(&c->p->scratch, bytes);
    c->highs = pl_raw(&c->p->scratch, bytes);
    for (size_t i = 0; i <= c->last; ++i)
        c->lows[i] = c->highs[i] = NOWHERE;
    for (size_t i = 0; i < c->values; ++i) {
        Stored *v = &c->stored[i];
        v->lower = c->lows[v->low];
        c->lows[v->low] = (uint32_t)i;
        v->higher = c->highs[v->high];
        c->highs[v->high] = (uint32_t)i;
    }
}
/* Which variables have a place of their own in the order of ages? */
static void read_places(Collection *c) {
    const Scan *old = c->old;
    for (const PlFrame *f = old->own_places ? old->frames : NULL; f; f = f->parent) {
        if (f->delivery != PL_OWN_PLACE)
            continue;
        Atom *own = f->slots[0];
        if (cetta_var_map_position(&c->own, own->var_id) == SIZE_MAX &&
            !cetta_var_map_add(&c->own, own->var_id, own))
            pl_exhausted();
    }
}
static void index_versions(Collection *c) {
    Pl *p = c->p;
    size_t total = 0, used = 0;
    for (size_t i = 0; i < c->version_count; ++i)
        total += c->versions[i].count;
    if (total >= NOWHERE || c->version_count >= NOWHERE)
        pl_exhausted();
    c->on = pl_raw(&p->scratch, total * sizeof(*c->on));
    c->heads = pl_raw(&p->scratch, total * sizeof(*c->heads));
    for (size_t i = c->version_count; i-- > 0;)
        for (uint32_t j = 0; j < c->versions[i].count; ++j) {
            Atom *v = c->versions[i].vars[j];
            size_t at = cetta_var_map_position(&c->watched, v->var_id);
            if (at == SIZE_MAX) {
                at = c->watched.len;
                c->heads[at] = NOWHERE;
                if (!cetta_var_map_add(&c->watched, v->var_id, v))
                    pl_exhausted();
            }
            c->on[used] = (Waits){(uint32_t)i, c->heads[at]};
            c->heads[at] = (uint32_t)used++;
        }
}
/* From the last reader to the first. */
static void walk_down(Collection *c, Direction how) {
    c->direction = how;
    c->level = c->last;
    if (how == LATEST)
        walk_proof_waits(c);
    /* A goal which cannot succeed can still print a term or report a
     * culprit using the query names. Include the projection in the
     * current view even when no continuation reaches an answer. */
    walk_goals(c, 0);
    if (c->after_entry)
        walk_goals(c, c->after_entry);
    walk_cleanups(c);
    /* A named retry reads its call with the current bindings as well
     * as the bindings at the mark. The caller's continuation still
     * has only its ordinary readers. */
    if (c->p->run.root_frame)
        for (size_t i = 0; i < c->last; ++i) {
            const Reader *r = c->readers[i];
            if (r->base || !r->saved->restore.retry_frame || r->goals == NO_GOAL)
                continue;
            const Waiting *w = &c->waiting[r->goals];
            walk_roots(c, w->roots, w->end);
            if (w->body)
                walk_roots(c, w->body->roots, w->body->end);
        }
    for (size_t i = (size_t)c->last + 1; i-- > 0;) {
        c->level = (uint32_t)i;
        walk_again(c);
        walk_values(c);
        for (uint32_t j = how == LATEST ? c->later[i] : NOWHERE; j != NOWHERE;
             j = c->versions[j].next) {
            read_version(c, &c->versions[j]);
            walk_atom(c, NULL);
        }
        walk_goals(c, c->readers[i]->goals);
    }
}
static void meet_nothing(Collection *c) {
    for (size_t i = 0; i < c->states; ++i)
        c->state[i].met = c->state[i].read = false;
}
/* A goal stays if somebody sees it who reaches a variable for which it waits.
 * Nothing can wake the others. The inventory has asked whether anybody at all
 * does. The answer is exact if all readers see the same, and if terms can be
 * linked anybody can come to see the variable. */
static void choose_waiting(Collection *c) {
    Pl *p = c->p;
    bool asks = false;
    for (size_t i = 0; i < c->version_count && !asks; ++i)
        asks = c->versions[i].stays && (c->opens || level_of(c->versions[i].first));
    if (asks && c->last && !c->links) {
        size_t bytes = ((size_t)c->last + 1) * sizeof(*c->later);
        if (!c->opens)
            c->opens = pl_raw(&p->scratch, bytes);
        look_at_nothing(c);
        meet_nothing(c);
        c->later = pl_raw(&p->scratch, bytes);
        for (size_t i = 0; i <= c->last; ++i)
            c->later[i] = NOWHERE;
        for (size_t i = 0; i < c->version_count; ++i)
            c->versions[i].stays = false;
        c->residue = SIZE_MAX;
        sort_values(c);
        walk_down(c, LATEST);
    }
    for (size_t i = 0; i < c->version_count; ++i) {
        PlWaited *w = &c->versions[i];
        size_t from = c->rooted;
        if (!w->stays)
            continue;
        root(c, &w->value);
        for (uint32_t j = 0; j < w->count; ++j)
            root(c, &w->vars[j]);
        if (c->values >= NOWHERE)
            pl_exhausted();
        PUSH_TEMP(c->stored, c->values, c->value_room,
                  ((Stored){from, c->rooted, level_of(w->first), w->level, 0, 0}));
    }
}
/* Which reached variables does some reader see unbound, and which bound? */
static void compare_views(Collection *c) {
    Pl *p = c->p;
    if (c->numbered)
        read_changes(c);
    read_places(c);
    index_versions(c);
    c->direction = INVENTORY;
    c->residue = SIZE_MAX;
    walk_proof_waits(c);
    walk_roots(c, 0, c->rooted);
    if (c->undated)
        date_writes(c);
    bool alike = !c->late && !c->changed && !c->grows;
    if (!alike)
        c->opens = pl_raw(&p->scratch, ((size_t)c->last + 1) * sizeof(*c->opens));
    choose_waiting(c);
    if (alike) {
        judge_numbered(c);
        return;
    }
    look_at_nothing(c);
    sort_values(c);
    for (size_t i = 0; c->numbered && i < c->states; ++i)
        c->state[i].low = c->last;
    c->direction = UPWARD;
    for (c->level = 0; c->level < c->last; ++c->level) {
        walk_again(c);
        walk_values(c);
        walk_goals(c, c->readers[c->level]->goals);
    }
    meet_nothing(c);
    look_at_nothing(c);
    for (uint32_t i = 0; c->links && i < c->states; ++i)
        if (c->state[i].numbered && !knew(c, c->state[i].low, i))
            look_again(c, i, shown_until(c, i, c->state[i].low, false));
    walk_down(c, DOWNWARD);
    judge_numbered(c);
}

/* Follow the names that disappear to the first variable that stays, or to
 * a value. The way is complete once its last write is visible. */
static void settle(Collection *c, uint32_t at) {
    uint32_t path = NOWHERE;
    while (!c->state[at].settled) {
        Reached *v = &c->state[at];
        v->settled = true;
        v->apart = false;
        v->to = NOWHERE;
        v->later = v->bound;
        v->end = v->image;
        if (!v->image || v->image->kind != ATOM_VAR)
            break;
        uint32_t next = reached(c, v->image);
        v = &c->state[at];
        v->end = NULL;
        v->apart = v->own != c->state[next].own;
        if (fate(&c->state[next]) != REPLACED) {
            v->to = next;
            break;
        }
        v->next = path;
        path = at;
        at = next;
    }
    while (path != NOWHERE) {
        Reached *v = &c->state[path];
        const Reached *n = &c->state[at];
        v->to = n->to;
        v->end = n->end;
        v->apart |= n->apart;
        if (n->later > v->later)
            v->later = n->later;
        at = path;
        path = v->next;
    }
}
/* The standard order compares the oldest names of two variables. In that
 * order, list the survivors at their own places and before them every
 * disappearing name of a survivor whose own place is still to come. */
static void list_variable(Collection *c, uint32_t at, uint64_t label) {
    if (fate(&c->state[at]) == REPLACED) {
        settle(c, at);
        uint32_t to = c->state[at].to;
        if (to == NOWHERE || c->state[at].apart || !seen_open(c, &c->state[to]) ||
            c->state[to].listed)
            return;
        if (!c->last)
            at = to;
    } else if (!seen_open(c, &c->state[at]))
        return;
    Reached *v = &c->state[at];
    if (v->listed)
        return;
    v->listed = true;
    if (seen_open(c, v))
        --c->unlisted;
    PUSH_TEMP(c->order, c->ordered, c->order_room, ((Position){at, label}));
}
static void list_name(Collection *c, const Atom *a, uint64_t label) {
    if (!a || a->kind != ATOM_VAR)
        return;
    size_t at = variable_position(c, a->var_id);
    if (at == SIZE_MAX) {
        BindingValue v = bindings_lookup_value_id(&c->old->search.bindings.current, a->var_id);
        if (!v.skeleton || v.skeleton->kind != ATOM_VAR)
            return;
        /* Only a path ending at a surviving variable can lend a name.
         * Neither this slot nor its target is in a reader's inventory.
         * If the target ends the path, both records would be discarded.
         * In particular, do not infer this from its current value alone:
         * an older reader may still see a reached target free. */
        if (variable_position(c, v.skeleton->var_id) == SIZE_MAX) {
            bool closes;
            Atom *next = written(c, v.skeleton, &closes);
            if (!next || next->kind != ATOM_VAR)
                return;
        }
        at = reached(c, (Atom *)a);
    }
    list_variable(c, (uint32_t)at, label);
}
/* The numbers up to which the reader LEVEL knows the variables. */
static uint32_t placed_at(const Collection *c, uint32_t level) {
    return !c->numbered ? 0 : level < c->last ? c->readers[level]->saved->state.placed
                                              : c->old->placed;
}
/* All that the reader LEVEL knows is listed, but for the variables with a
 * number. The latest one that has been looked at is NUMBER. */
static void pass_mark(Collection *c, uint32_t level, uint32_t *number) {
    while (c->renames && *number < placed_at(c, level)) {
        uint32_t at = c->fields[++*number].at;
        if (at != NOWHERE)
            list_variable(c, at, 0);
    }
    c->readers[level]->born = c->ordered;
}
/* A survivor stands at the first place where every reader knows it by some
 * name. An older name that only later readers see for it stands for itself
 * and keeps the record that lends its age. Every other name disappears. */
static void place_names(Collection *c) {
    size_t standing = 0;
    uint32_t mark = 0;
    for (size_t i = 0;; ++i) {
        while (mark <= c->last && c->readers[mark]->born <= i)
            c->readers[mark++]->born = standing;
        if (i == c->ordered)
            break;
        Position name = c->order[i];
        uint32_t at = name.variable, since = 0;
        settle(c, at);
        if (fate(&c->state[at]) == REPLACED) {
            since = c->state[at].later;
            at = c->state[at].to;
        }
        bool stands = false;
        while (at != NOWHERE && c->state[at].joined > since) {
            settle(c, at);
            Reached *v = &c->state[at];
            if (!stands && (!since || !v->image || since < v->later)) {
                if (since) {
                    c->state[name.variable].lends = true;
                    c->state[name.variable].joined = 0;
                } else
                    name.variable = at;
                c->order[standing++] = name;
                stands = true;
            }
            v->joined = since;
            if (v->to == NOWHERE || v->apart)
                break;
            if (since < v->later)
                since = v->later;
            if (c->state[v->to].joined > since)
                v->lends = true;
            at = v->to;
        }
    }
    c->ordered = standing;
}
/* A mark has all frames up to its newest one, and the slots of that one. Only
 * a first call issues its outputs again on a retry, after those it was given.
 * A collection moves these to the frame below, and then no other goal has the
 * frame of the call. */
static bool marked_at(const Reader *r, const PlFrame *f, uint32_t slot) {
    const PlFrame *newest = r->saved->state.frames;
    const FirstCall *call = first_call(r->saved->restore.next);
    if (call && call->given > newest->inherited)
        return newest == f && slot >= call->given;
    if (call)
        newest = newest->parent;
    return newest == f && (!f || slot >= f->count);
}
/* A protected line gives its first result directly, so its value stands in the
 * slot of the variable that a throw brings back. Such a line calls no
 * predicate, so there is one at a time. */
static const Handler *direct_result(const Collection *c) {
    for (uint32_t i = c->last; i-- > 0;)
        if (c->readers[i]->source && c->readers[i]->source->original)
            return c->readers[i]->source;
    return NULL;
}
static void order_names(Collection *c) {
    Scan *old = c->old;
    size_t only = 0;
    uint32_t mark = 0, number = 0;
    for (size_t i = 0; i < c->states; ++i)
        if (seen_open(c, &c->state[i])) {
            ++c->unlisted;
            only = i;
        }
    if (c->unlisted == 1 && !old->printed && !c->last) {
        PUSH_TEMP(c->order, c->ordered, c->order_room, ((Position){(uint32_t)only, 0}));
        c->unlisted = 0;
    } else if (c->unlisted) {
        /* Every mark has the oldest part of the running goal's frames, and
         * lists only the survivors in it. One made later can come back with
         * the next group of a bagof/3, but then it is a new variable. */
        size_t depth = 0, at;
        for (PlFrame *f = old->frames; f; f = f->parent)
            ++depth;
        PlFrame **frames = pl_raw(&c->p->scratch, depth * sizeof(*frames));
        at = depth;
        for (PlFrame *f = old->frames; f; f = f->parent)
            frames[--at] = f;
        const Handler *direct = direct_result(c);
        const Goal *line = direct ? direct->scope : NULL;
        for (; mark < c->last && marked_at(c->readers[mark], NULL, 0); ++mark)
            pass_mark(c, mark, &number);
        for (; at < depth && c->unlisted; ++at) {
            const PlFrame *f = frames[at];
            for (uint32_t j = f->inherited;; ++j) {
                for (; mark < c->last && marked_at(c->readers[mark], f, j); ++mark)
                    pass_mark(c, mark, &number);
                if (j >= f->count || !c->unlisted)
                    break;
                bool moved = line && f == line->compiled.frame &&
                             j + 1 == line->compiled.code->output;
                list_name(c, moved ? direct->original : f->slots[j], pl_slot_label(f, j));
            }
        }
    }
    if (c->last && c->undated) {
        /* The names listed on the way have not been dated yet. */
        date_writes(c);
        for (size_t i = 0; i < c->states; ++i)
            c->state[i].settled = false;
    }
    for (; mark <= c->last; ++mark)
        pass_mark(c, mark, &number);
    assert(!c->unlisted && "every open variable stands in a frame or has a number");
    place_names(c);
}

static Atom *copied(Collection *c, Atom *a) {
    Atom *copy = atom_deep_copy_session_copy(c->copy, a);
    if (!copy)
        pl_exhausted();
    return copy;
}
static bool number_stays(const Collection *c, uint32_t number) {
    uint32_t at = c->fields[number].at;
    return at != NOWHERE && fate(&c->state[at]) != REPLACED;
}
/* The first reader from LEVEL on that knows the variable NUMBER. */
static uint32_t first_to_know(const Collection *c, uint32_t level, uint64_t number) {
    uint32_t high = c->last;
    while (level < high) {
        uint32_t mid = level + (high - level) / 2;
        if (placed_at(c, mid) < number)
            level = mid + 1;
        else
            high = mid;
    }
    return level;
}
/* The arguments of a term are as old as its first reader, but no older than a
 * variable that stands there: that they refer to. It is younger only if the
 * term was stored for good, and then the arguments must last, too. For each
 * reader, the result leads to the terms with new arguments of that age. */
static uint32_t *date_grown(Collection *c) {
    uint32_t *first = pl_raw(&c->p->scratch, ((size_t)c->last + 1) * sizeof(*first));
    for (size_t i = 0; i <= c->last; ++i)
        first[i] = NOWHERE;
    if (c->grown_count >= NOWHERE)
        pl_exhausted();
    for (size_t i = c->grown_count; i-- > 0;) {
        Grown *t = &c->grown[i];
        uint32_t level = t->level;
        for (CettaExprIndex j = 1; j < t->term->expr.len; ++j) {
            if (t->term->expr.elems[j]->kind != ATOM_VAR)
                continue;
            uint32_t at = reached(c, t->term->expr.elems[j]);
            if (fate(&c->state[at]) == REPLACED) {
                settle(c, at);
                at = c->state[at].to;
            }
            if (at != NOWHERE && c->state[at].numbered)
                level = first_to_know(c, level, c->state[at].source->var_id.base);
        }
        t->lasts = level > t->level;
        t->next = first[level];
        first[level] = (uint32_t)i;
    }
    return first;
}
/* The variables that stay with a number get the numbers from 1 on, in the
 * order of age. For each mark those that it knows come first. */
static void number_again(Collection *c) {
    const uint32_t placed = c->numbered ? c->old->placed : 0;
    const uint32_t *grown = date_grown(c);
    uint32_t n = 0, number = 0;
    size_t named = 0;
    for (size_t i = 0; i < c->states; ++i) {
        c->state[i].next = NOWHERE;
        c->state[i].listed = false;
    }
    for (size_t i = 0; c->renames && i < c->ordered; ++i)
        c->state[c->order[i].variable].listed = true;
    /* Nobody asks for the age of these. */
    for (size_t i = 0; c->renames && i < c->states; ++i)
        if (!c->state[i].numbered && !c->state[i].listed && fate(&c->state[i]) != REPLACED)
            c->state[i].next = ++n;
    for (uint32_t level = 0; level <= c->last; ++level) {
        for (; c->renames && named < c->readers[level]->born; ++named)
            c->state[c->order[named].variable].next = ++n;
        while (number < placed && number < placed_at(c, level)) {
            ++number;
            if (number_stays(c, number) && !c->state[c->fields[number].at].listed)
                c->state[c->fields[number].at].next = ++n;
            c->fields[number].rank = n;
        }
        for (uint32_t i = grown[level]; i != NOWHERE; i = c->grown[i].next) {
            Grown *t = &c->grown[i];
            t->first = n + 1;
            n += (uint32_t)t->term->expr.len - 1;
            if (t->lasts)
                c->lasting = n;
        }
        c->readers[level]->placed = n;
    }
    if (n)
        pl_new_fields(c->fresh, n);
    for (size_t i = 0; i < c->states; ++i)
        if (c->state[i].next != NOWHERE)
            c->state[i].moved = pl_field(c->fresh, c->destination, c->state[i].next);
}
/* The variable or the term that stands for a variable in the new search. A
 * reader without company sees every binding, and needs no other walk. */
static Atom *successor(Collection *c, Atom *a, uint32_t at) {
    for (; a->kind == ATOM_VAR; at = NOWHERE) {
        if (c->compares) {
            if (at == NOWHERE)
                at = reached(c, a);
        } else {
            bool closes;
            Atom *image = written(c, a, &closes);
            if (image && !closes) {
                a = image;
                continue;
            }
            at = reached(c, a);
            c->state[at].met = true;
            c->state[at].read = closes;
        }
        if (fate(&c->state[at]) == REPLACED) {
            a = c->state[at].image;
            assert(a);
            continue;
        }
        if (!c->state[at].moved)
            c->state[at].moved = copied(c, c->state[at].source);
        c->state[at].mentioned |= c->copied || c->inner;
        return c->state[at].moved;
    }
    return a;
}
/* Since the term T was built, its arguments can be assigned. Each gets a place
 * of its own, and leaves a variable that stands there alone. */
static void give_places(Collection *c, const Grown *t, Atom **parts) {
    for (CettaExprIndex i = 1; i < t->term->expr.len; ++i) {
        Atom *place = pl_field(c->fresh, c->destination, t->first + (uint32_t)i - 1);
        replace_content(c->fresh, place, parts[i]);
        parts[i] = place;
    }
}
/* What the argument A of T holds from now on. A term of a program that
 * assigned nothing does not tell whether a variable had its value before. The
 * value that all readers of T see belongs to T. */
static Atom *argument(Collection *c, const Grown *t, Atom *a) {
    while (c->renames && a->kind == ATOM_VAR) {
        const Reached *v = &c->state[reached(c, a)];
        if (v->numbered || !v->image || v->closes || v->bound > t->level)
            break;
        a = v->image;
    }
    return a;
}
/* Copy a term with the value of every variable that disappears in its place.
 * Shared parts are copied once. A part that an earlier collection has settled
 * and that does not change stays where it is. */
static Atom *moved(Collection *c, Atom *a, uint32_t at) {
    for (;; at = NOWHERE) {
        Atom *open = a->kind == ATOM_VAR ? successor(c, a, at) : a, *done;
        if (open->kind == ATOM_VAR)
            done = open;
        else if (!has_parts(c, open))
            done = copied(c, open);
        else if ((uintptr_t)(done = (Atom *)*image_slot(c, open)) <= DOWNWARD) {
            uintptr_t grown = c->grown_count ? (uintptr_t)pl_lookup(&c->grown_at, open) : 0;
            PUSH_TEMP(c->copying, c->copied, c->copy_room,
                      ((Copying){open, 0, grown ? &c->grown[grown - 1] : NULL}));
            a = open->expr.elems[0];
            continue;
        }
        for (;;) {
            if (!c->copied)
                return done;
            Copying *top = &c->copying[c->copied - 1];
            CettaExprLen len = top->from->expr.len;
            PUSH_TEMP(c->parts, c->part, c->part_room, done);
            if (++top->next < len) {
                a = top->from->expr.elems[top->next];
                if (top->grown)
                    a = argument(c, top->grown, a);
                break;
            }
            c->part -= len;
            if (top->grown)
                give_places(c, top->grown, c->parts + c->part);
            size_t bytes = (size_t)len * sizeof(Atom *);
            if (!memcmp(c->parts + c->part, top->from->expr.elems, bytes) &&
                atom_deep_copy_session_settled(c->copy, top->from))
                done = top->from;
            else {
                done = atom_expr_builder_begin(c->destination, len);
                if (!done)
                    pl_exhausted();
                memcpy(done->expr.elems, c->parts + c->part, bytes);
                if (!(done = atom_expr_builder_finish(c->destination, done)))
                    pl_exhausted();
            }
            *image_slot(c, top->from) = (uintptr_t)done;
            --c->copied;
        }
    }
}
/* garbage_collect_atoms/0 and current_atom/1 ask which names are in use. */
static void look_for_names(Collection *c) {
    Pl *p = c->p;
    if (!p->names.wanted && !p->names.swept)
        return;
    c->names_end = !p->owns_domain ? atomic_load_explicit(&p->symbols->entry_len, memory_order_acquire)
                   : p->names.swept ? p->names.swept : p->names.since;
    c->names = pl_alloc(&p->scratch, (c->names_end / 64 + 1) * sizeof(*c->names));
    if (p->owns_domain && !p->names.swept && p->names.held)
        memcpy(c->names, p->names.held, (c->names_end / 64 + 1) * sizeof(*c->names));
    p->names.functor_count = 0;
    cetta_u64_index_free(&p->names.functors_seen);
}
static void hold_name(Collection *c, SymbolId id) {
    if (id < c->names_end)
        c->names[id / 64] |= UINT64_C(1) << id % 64;
}
static void hold_functor(Collection *c, SymbolId name, uint32_t arity) {
    hold_name(c, name);
    if (c->p->names.wanted)
        pl_functor_in_use(c->p, name, arity);
}
/* A survivor holds the names in it. */
static void hold_names(Collection *c, Atom *a) {
    for (;;) {
        bool graph = atom_is_rational_value(a);
        if (a->kind == ATOM_SYMBOL)
            hold_name(c, atom_symbol_current_id(a));
        else if ((graph || a->kind == ATOM_EXPR) && pl_first_visit(c->p, &c->named, a, NULL)) {
            Atom *const *parts = graph ? NULL : a->expr.elems;
            CettaExprLen n = graph ? 0 : a->expr.len;
            const CettaTermGraphRef *ref;
            uint32_t actuals = 0;
            if (graph && term_graph_value_node(a, &ref, &parts, &actuals)) {
                n = actuals;
                bool first = pl_first_visit(c->p, &c->named, ref->graph, NULL);
                for (uint32_t i = first ? term_graph_node_count(ref->graph) : 0; i-- > 0;) {
                    CettaTermGraphKind kind = term_graph_kind(ref->graph, i);
                    if (kind == CETTA_TERM_GRAPH_COMPOUND)
                        hold_functor(c, term_graph_name(ref->graph, i), term_graph_arity(ref->graph, i));
                    else if (kind == CETTA_TERM_GRAPH_LEAF)
                        PUSH_TEMP(c->todo, c->pending, c->todo_room, term_graph_leaf(ref->graph, i));
                }
            }
            if (!graph && n > 1 && parts[0]->kind == ATOM_SYMBOL)
                hold_functor(c, atom_symbol_current_id(parts[0]), n - 1);
            while (n)
                PUSH_TEMP(c->todo, c->pending, c->todo_room, parts[--n]);
        }
        if (!c->pending)
            return;
        a = c->todo[--c->pending];
    }
}
static void packet_names(void *context, Atom *term) {
    if (term)
        hold_names(context, term);
}

/* What waits holds its names, too. */
static void publish_names(Collection *c) {
    Pl *p = c->p;
    if (!c->names)
        return;
    /* Packets own their terms outside the search. Read them for an
     * enumeration when their queue contents are known, not at each
     * automatic sweep requested by another worker. */
    if (p->names.wanted)
        pl_visit_packets(p, packet_names, c);
    for (size_t i = 0; i < c->delays.mark.count; ++i)
        hold_names(c, c->delays.atoms[i]);
    if (p->run.undo_log)
        for (const PlUndo *u = p->run.undo_log->top; u; u = u->previous)
            hold_names(c, u->goal);
    size_t bytes = (c->names_end / 64 + 1) * sizeof(*c->names), before = pl_names_in_view(p);
    uint64_t *held = realloc(p->names.held, bytes);
    if (!held)
        pl_exhausted();
    memcpy(held, c->names, bytes);
    p->names.held = held;
    p->names.since = c->names_end;
    if (p->names.swept) {
        ++p->names.sweeps;
        if (p->runtime_topics & PL_LOG_ATOMS)
            fprintf(p->err, "%% msg_agc: atom sweep %" PRIu64 "\n", (uint64_t)p->names.sweeps);
        p->names.candidates = 0;
        size_t now = pl_names_in_view(p);
        p->statistics.names_freed += before > now ? before - now : 0;
    }
    p->names.swept = 0;
    p->names.wanted = false;
}
/* A content in the new store. */
static Atom *moved_content(Collection *c, Atom *a, bool closes) {
    if (!a)
        return NULL;
    c->inner = true;
    a = moved(c, a, NOWHERE);
    c->inner = false;
    if (c->names)
        hold_names(c, a);
    if (closes && !(a = cetta_cycle_mark(c->destination, a)))
        pl_exhausted();
    c->fresh->marked |= closes;
    return a;
}
/* A closed sequence has no binding edges. Move its payload once and
 * visit just its names when a name inventory was requested. */
static void move_blocks(PlValue *v, void *data) {
    Collection *c = data;
    if (v->kind != PL_HELD_BLOCKS || !v->moved_blocks)
        return;
    /* Renew a detached owner's hold only for this collection. The
     * survivor generation can stay while an unmarked list retires. */
    Arena *pool = v->blocks->pinned ? pl_kept(c->fresh) : c->destination;
    v->moved_blocks = cetta_term_blocks_copy(pool, v->blocks);
    if (!v->moved_blocks)
        pl_exhausted();
    if (c->names) {
        hold_functor(c, c->p->lists.cell, 2);
        hold_name(c, c->p->lists.nil);
        CettaMamPlace at = v->moved_blocks->first;
        uint64_t word;
        while (cetta_mam_block_next(&at, &word))
            if (ppn_word_is_symbol(word))
                hold_name(c, ppn_word_symbol(word));
    }
}
static void move_values(Collection *c) {
    Scan *old = c->old, *s = c->fresh;
    c->minor = old->survivor && !c->p->names.wanted && !c->p->names.swept &&
               cetta_gc_keep_survivors(old->survivor->live_bytes, old->last_full);
    if (c->minor)
        c->destination = old->survivor;
    else {
        c->destination = calloc(1, sizeof(*c->destination));
        if (!c->destination || !arena_try_init_detached(c->destination)) {
            free(c->destination);
            c->destination = NULL;
            pl_exhausted();
        }
        arena_set_runtime_kind(c->destination, CETTA_ARENA_RUNTIME_KIND_SURVIVOR);
        s->survivor = c->destination;
    }
    c->before = arena_mark(c->destination);
    if (!(c->copy = atom_deep_copy_session_new(c->destination)))
        pl_exhausted();
    number_again(c);
    look_for_names(c);
    pl_each_value(c->p->globals, move_blocks, c);
    s->slot_bytes = c->minor ? old->slot_bytes : 0;
    for (size_t i = 0; i < c->rooted; ++i)
        if (!c->roots[i].again) {
            size_t before = c->destination->live_bytes;
            Atom *a = *c->roots[i].at = moved(c, *c->roots[i].at, c->roots[i].variable);
            /* Shared cells are charged on their first copy. A scalar
             * reached within a term has already been paid for there. */
            if (a->kind == ATOM_VAR || a->kind == ATOM_SYMBOL || pl_is_int64(a) || pl_is_float(a))
                s->slot_bytes += c->destination->live_bytes - before;
            if (c->names)
                hold_names(c, a);
        }
    /* A value can hold the first mention of another variable. */
    for (size_t i = 0; i < c->states; ++i) {
        Fate what = fate(&c->state[i]);
        if (what == REPLACED)
            continue;
        if (!c->state[i].moved)
            c->state[i].moved = copied(c, c->state[i].source);
        if (what != RECORDED)
            continue;
        if (c->state[i].numbered) {
            Atom *end = moved_content(c, c->state[i].image, c->state[i].closes);
            c->state[i].end = end;
            for (uint32_t at = c->state[i].change;
                 at != NOWHERE && c->changes[at].level <= c->state[i].high;
                 at = c->changes[at].newer) {
                Atom *before = moved_content(c, c->changes[at].before, c->changes[at].closes);
                c->changes[at].before = before;
            }
            continue;
        }
        settle(c, (uint32_t)i);
        if (c->state[i].to == NOWHERE) {
            Atom *end = moved_content(c, c->state[i].end, c->state[i].closes);
            c->state[i].end = end;
        } else
            c->state[c->state[i].to].mentioned = true;
    }
    s->retained = c->destination->live_bytes;
    s->last_full = c->minor ? old->last_full : s->retained;
    arena_set_older_generation(&s->terms, c->destination);
}
/* The survivors are the oldest frames of the new search, in their order: one
 * frame for each mark that has more of them than the mark before. */
static void keep_ages(Collection *c) {
    Arena *pool = &c->fresh->terms;
    PlFrame *newest = NULL;
    size_t at = 0;
    for (size_t i = 0; !c->renames && i <= c->last; ++i) {
        size_t count = c->readers[i]->born - at;
        if (count) {
            PlFrame *f = pl_raw(pool, sizeof(*f) + count * sizeof(Atom *));
            *f = (PlFrame){.parent = newest, .count = (uint32_t)count};
            if (c->old->printed) {
                f->label_base = PL_OWN_LABELS;
                f->labels = pl_raw(pool, count * sizeof(*f->labels));
            }
            for (size_t j = 0; j < count; ++j, ++at) {
                f->slots[j] = c->state[c->order[at].variable].moved;
                if (c->old->printed)
                    f->labels[j] = c->order[at].label;
            }
            newest = f;
            for (size_t j = at - count; j < at; ++j) {
                const Reached *v = &c->state[c->order[j].variable];
                if (v->own)
                    newest = pl_own_place(c->fresh, newest, v->moved);
            }
        }
        c->readers[i]->frames = newest;
    }
}
static uint32_t stands_for(Collection *c, uint32_t at) {
    uint32_t *to = c->stands;
    while (to[at] < c->states && to[at] != at) {
        if (to[to[at]] < c->states)
            to[at] = to[to[at]];
        at = to[at];
    }
    return at;
}
/* A write to the variable AT, which a retry takes back. With numbers of two
 * free variables the younger refers to the older, so those that stand for the
 * two by now are asked. One that waits stands for any that does not. */
static void write_name(Collection *c, uint32_t at) {
    enum { BOUND = NOWHERE };
    uint32_t to = c->state[at].to;
    Atom *value = c->state[at].end;
    if (c->renames) {
        at = stands_for(c, at);
        if (to != NOWHERE) {
            to = stands_for(c, to);
            const Reached *v = &c->state[at], *other = &c->state[to];
            bool younger = v->moved->var_id.base < other->moved->var_id.base;
            if (c->stands[to] == to && (!other->numbered || other->becomes == OPEN) &&
                (v->own == other->own ? younger : v->own)) {
                uint32_t turned = at;
                at = to;
                to = turned;
            }
        }
        c->stands[at] = to == NOWHERE ? BOUND : to;
    }
    if (to != NOWHERE)
        value = c->state[to].moved;
    if (!bindings_builder_write_unread(search_context_builder(&c->fresh->search),
                                       c->state[at].moved, value))
        pl_exhausted();
}
static int by_frame(const void *a, const void *b) {
    return var_id_cmp(*(const VarId *)a, *(const VarId *)b);
}
/* Open the frames of all survivors below the first mark, with no slot that
 * has become garbage. A frame opened by a later write would go with every
 * retry, and return with room for each slot it ever issued. */
static void open_frames(Collection *c) {
    VarId *ids = pl_raw(&c->p->scratch, c->states * sizeof(*ids));
    size_t n = 0;
    bool sorted = true;
    /* A frame numbers its slots by age, so the order of ages is most often
     * the one that the store wants. It has every survivor except those that
     * nobody sees open: they stay to close a cycle. */
    size_t others = c->old->marked ? c->states : 0;
    for (size_t i = 0; i < others; ++i)
        c->state[i].listed = false;
    for (size_t i = 0; others && i < c->ordered; ++i)
        c->state[c->order[i].variable].listed = true;
    for (size_t i = 0; i < c->ordered + others; ++i) {
        size_t at = i < c->ordered ? c->order[i].variable : i - c->ordered;
        const Reached *v = &c->state[at];
        VarId id = c->state[at].source->var_id;
        if (fate(v) == REPLACED || v->numbered || (i >= c->ordered && v->listed) ||
            cetta_frame_identity_is_none(var_epoch_suffix(id)))
            continue;
        sorted = sorted && (!n || var_id_lt(ids[n - 1], id));
        ids[n++] = id;
    }
    if (!sorted)
        qsort(ids, n, sizeof(*ids), by_frame);
    for (size_t first = 0, end = 0; first < n; first = end) {
        CettaFrameIdentity frame = var_epoch_suffix(ids[first]);
        while (end < n && cetta_frame_identity_eq(var_epoch_suffix(ids[end]), frame)) {
            ids[end] = var_source_id(ids[end]);
            ++end;
        }
        if (!bindings_builder_register_contextual_frame(search_context_builder(&c->fresh->search),
                                                        ids + first, (uint32_t)(end - first),
                                                        frame))
            pl_exhausted();
    }
    /* The records are written unread. */
    CettaFrameIdentity known = CETTA_FRAME_IDENTITY_NONE;
    for (size_t i = 0; i < c->states; ++i) {
        const Reached *v = &c->state[i];
        CettaFrameIdentity frame = var_epoch_suffix(c->state[i].source->var_id);
        if (!v->mentioned || v->numbered || cetta_frame_identity_eq(frame, known))
            continue;
        known = frame;
        if (!bindings_builder_mention_frame(search_context_builder(&c->fresh->search), frame))
            pl_exhausted();
    }
}
static Atom *image_of(void *context, const Atom *a) {
    Collection *c = context;
    uintptr_t image = pl_page_read(c->p, &c->images, image_key(a));
    return image <= DOWNWARD ? NULL : (Atom *)image;
}
/* What the numbered variables hold before their first records. */
static void write_contents(Collection *c) {
    for (size_t i = 0; c->numbered && i < c->states; ++i) {
        const Reached *v = &c->state[i];
        if (!v->numbered || v->becomes != RECORDED)
            continue;
        Atom *first = v->change == NOWHERE ? v->end : c->changes[v->change].before;
        if (first)
            replace_content(c->fresh, v->moved, first);
    }
}
/* From where on a retry gives which variables back what they held: the notes
 * up to POSITION in the old log come before the next record. */
static void move_notes(Collection *c, uint32_t position) {
    const Scan *old = c->old;
    Scan *s = c->fresh;
    PlKnown note = {
        .writes = bindings_builder_write_mark(search_context_builder(&s->search)).frame_writes};
    for (; c->known < old->seen.count && old->seen.items[c->known].writes <= position; ++c->known)
        note.number = c->fields[old->seen.items[c->known].number].rank;
    PlKnown *last = s->seen.count ? &s->seen.items[s->seen.count - 1] : NULL;
    if (!note.number || (last && last->number >= note.number))
        return;
    if (last && last->writes == note.writes)
        *last = note;
    else
        PL_PUSH(s->seen.items, s->seen.count, s->seen.room, note, false);
}
/* The term that stands for the linked term A, or NULL if nobody has it. */
static Atom *link_moved(Collection *c, Atom *a) {
    if (!atom_has_vars(a))
        return copied(c, a);
    return image_of(c, a);
}
/* Which notes about linked terms still tell something? Between two marks the
 * newest one for each global variable and each argument does, as long as that
 * has the term, and the newest of those that have neither. */
static void choose_links(Collection *c) {
    Pl *p = c->p;
    const Scan *old = c->old;
    if (!old->linked.count)
        return;
    c->notes = pl_alloc(&p->scratch, old->linked.count * sizeof(*c->notes));
    PlMap known = {0};
    size_t mark = c->last;
    static const char neither;
    for (size_t i = old->linked.count; i-- > 0;) {
        while (mark && c->readers[mark - 1]->saved->state.linked > i)
            --mark;
        const PlLinked *l = &old->linked.items[i];
        const void *key = l->of ? (const void *)l->of
                          : l->place ? (const void *)&c->fields[l->place] : &neither;
        uint32_t at = l->place ? c->fields[l->place].at : NOWHERE;
        if (l->of ? !l->of->assignment &&
                        (l->of->value.kind != PL_HELD_LIVE || l->of->value.term != l->term)
                  : l->place && (at == NOWHERE || fate(&c->state[at]) == REPLACED))
            continue;
        c->notes[i] = pl_first_visit(p, &known, key, (void *)(uintptr_t)(mark + 1));
    }
}
/* The notes about linked terms, up to END and up to POSITION in the old log. */
static void move_links(Collection *c, size_t end, uint32_t position) {
    Scan *s = c->fresh;
    for (; c->linked < end; ++c->linked) {
        const PlLinked *l = &c->old->linked.items[c->linked];
        if (l->writes.frame_writes > position)
            return;
        if (!c->notes[c->linked])
            continue;
        Atom *term = l->of ? link_moved(c, l->term) : NULL;
        if (l->of && !term)
            continue; /* no retry brings it back */
        PlLinked note = {.of = l->of,
                         .term = term,
                         .place = l->place ? c->fields[l->place].rank : 0,
                         .placed = c->fields[l->placed].rank,
                         .writes = bindings_builder_write_mark(search_context_builder(&s->search)),
                         .top = arena_mark(&s->terms)};
        PL_PUSH(s->linked.items, s->linked.count, s->linked.room, note, false);
    }
}
static void write_changes(Collection *c, uint32_t level) {
    Scan *s = c->fresh;
    for (; c->changed && c->changes[c->changed - 1].level == level; --c->changed) {
        const Change *w = &c->changes[c->changed - 1];
        uint32_t at = c->fields[w->number].at;
        const Reached *v = at == NOWHERE ? NULL : &c->state[at];
        if (!v || v->becomes != RECORDED || level <= v->low || level > v->high)
            continue;
        move_notes(c, w->position);
        move_links(c, c->old->linked.count, w->position);
        const Change *next = w->newer == NOWHERE ? NULL : &c->changes[w->newer];
        if (!bindings_builder_write_unread(search_context_builder(&s->search), v->moved,
                                           next && next->level <= v->high ? next->before : v->end))
            pl_exhausted();
        s->replaced += w->before != NULL;
    }
}
/* Write the records again, oldest first, and mark each reader's view. */
static void save_views(Collection *c) {
    Pl *p = c->p;
    Scan *s = c->fresh;
    if (c->renames) {
        c->stands = pl_raw(&p->scratch, c->states * sizeof(*c->stands));
        for (size_t i = 0; i < c->states; ++i)
            c->stands[i] = (uint32_t)i;
    } else
        open_frames(c);
    write_contents(c);
    c->reads = bindings_builder_read_again(search_context_builder(&s->search),
                                           search_context_builder(&c->old->search), image_of, c);
    Writes *views = pl_raw(&p->scratch, ((size_t)c->last + 1) * sizeof(*views));
    for (size_t i = 0; i <= c->last; ++i)
        views[i] = (Writes){NOWHERE, NOWHERE};
    /* The writes in their order, then those that needed no date. */
    for (size_t i = 0; i <= (size_t)c->last + 1; ++i) {
        bool rest = i > c->last;
        uint32_t at = rest ? 0 : c->written ? c->written[i].first : NOWHERE;
        while (rest ? at < c->states : at != NOWHERE) {
            Reached *v = &c->state[at];
            if (fate(v) == RECORDED && !v->numbered && v->dated != rest) {
                Writes *w = &views[v->later];
                v->next = NOWHERE;
                if (w->first == NOWHERE)
                    w->first = at;
                else
                    c->state[w->last].next = at;
                w->last = at;
            }
            at = rest ? at + 1 : v->after;
        }
    }
    c->known = 0;
    choose_links(c);
    if (!c->readers[0]->base)
        s->base = s->start.state = save_state(s);
    for (size_t i = 0; i <= c->last; ++i) {
        for (uint32_t at = views[i].first; at != NOWHERE; at = c->state[at].next)
            write_name(c, at);
        write_changes(c, (uint32_t)i);
        Reader *r = c->readers[i];
        s->frames = r->frames;
        if (i == c->last)
            break;
        const PlState *then = &r->saved->state;
        if (c->numbered) {
            move_notes(c, then->writes.frame_writes);
            move_links(c, then->linked, UINT32_MAX);
        }
        s->placed = r->placed;
        if (r->base) {
            s->base = s->start.state = save_state(s);
            continue;
        }
        Goal *resume = r->handler ? NULL : c->waiting[r->goals].moved;
        const FirstCall *call = first_call(resume);
        if (call) {
            call->frame->parent = s->frames;
            s->frames = call->frame;
        }
        r->checkpoint = save_scan(p, s, resume, c->old->ordered);
        r->checkpoint->incomplete = r->saved->restore.incomplete;
        r->checkpoint->fold_path = r->saved->restore.fold_path;
        r->checkpoint->retry_frame = r->saved->restore.retry_frame;
        r->checkpoint->empty_arm = r->saved->restore.empty_arm;
        ((Saved *)r->checkpoint)->state.seen = then->seen;
    }
    if (c->numbered) {
        move_notes(c, UINT32_MAX);
        move_links(c, c->old->linked.count, UINT32_MAX);
        s->held = c->fields[c->old->held].rank;
    }
    s->placed = c->readers[c->last]->placed;
    if (s->held < c->lasting)
        s->held = c->lasting;
    s->woken = bindings_builder_write_mark(search_context_builder(&s->search));
}
/* What waits, for the same readers. */
static void move_waiting(Collection *c) {
    if (c->states_at)
        c->slots_kept = pl_move_waits(c->p, &c->delays, c->states_at, c->last + 2, c->versions,
                                      c->version_count, c->destination);
}
/* The state of what waits that the reader I sees, who has seen COUNT slots. */
static WakeMark waited(const Collection *c, size_t i, uint32_t count) {
    return (WakeMark){(uint32_t)i + 1, c->slots_kept[count]};
}
/* From here on the query has what waits in this collection. */
static void install_waiting(Collection *c) {
    Pl *p = c->p;
    Delays old = p->run.delays;
    p->run.delays = c->delays;
    c->delays = old;
    p->load_mark.wake = c->readers[0]->base ? waited(c, 0, p->load_mark.wake.count)
                                            : (WakeMark){0, 0};
    c->fresh->start.wake = p->load_mark.wake;
}
/* The records of b_setval/2 that stay, and what each snapshot has seen. */
static void install_history(Collection *c) {
    if (c->p->globals)
        pl_keep_assignments(c->p->globals, c->history);
    for (size_t i = 0; i <= c->last; ++i)
        for (Snapshot *s = c->readers[i]->snapshot; s && s->boundary.wake.events; s = s->outer) {
            size_t slots = s->boundary.wake.count;
            s->boundary.wake = (WakeMark){0, c->states_at ? c->slots_kept[slots] : 0};
            s->boundary.assignments = c->history[s->boundary.assignments];
        }
}
/* Nothing here allocates. The new marks lie at the start of the search:
 * everything that survives is in its own arenas. Between two queries there is
 * no goal, and nothing to return to. */
static Goal *install(Collection *c) {
    Pl *p = c->p;
    Scan *old = c->old, *s = c->fresh;
    Goal *current = c->waiting[c->readers[c->last]->goals].moved;
    Mark start = p->run.floor;
    if (c->states_at)
        install_waiting(c);
    install_history(c);
    start.wake = p->run.delays.mark;
    start.conditions = p->run.conditioned;
    start.snapshot = c->readers[c->last]->snapshot;
    start.epoch = c->stores ? c->readers[c->last]->epoch : p->borrowed_epoch;
    if (p->globals)
        start.assignments = p->globals->assignments;
    for (size_t i = 0, depth = 0; i < c->last; ++i) {
        const Reader *r = c->readers[i];
        if (r->base)
            continue;
        Mark *m = r->handler ? &r->handler->mark : &p->run.choices[depth].mark;
        uint64_t epoch = c->stores ? r->epoch : m->epoch;
        size_t assignments = c->history[m->assignments];
        struct PlUndo *undos = m->undos;
        PlNesting nesting = m->nesting;
        *m = start;
        if (c->states_at)
            m->wake = waited(c, i, r->wake.count);
        m->snapshot = r->snapshot;
        m->epoch = epoch;
        m->assignments = assignments;
        m->undos = undos;
        m->conditions = r->conditions;
        m->nesting = nesting;
        if (r->handler)
            r->handler->checkpoint = r->checkpoint;
        else
            p->run.choices[depth++].resume = r->checkpoint;
    }
    for (const Held *held = c->held; held; held = held->next)
        memcpy(held->home, held->moved, sizeof(held->moved));
    if (p->run.cleanup)
        p->run.cleanup = c->waiting[goal_at(c, p->run.cleanup)].moved;
    pl_each_value(p->globals, install_moved, NULL);
    for (size_t i = 0; i < p->run.conditioned; ++i) {
        PlCondition *literal = &p->run.conditions[i];
        if (literal->node)
            literal->instance = literal->moved;
    }
    p->run.linked = 0; /* a linked term has moved out of the clause store */
    p->run.producer = c->producer;
    p->run.after_entry = c->after_entry ? c->waiting[c->after_entry].moved : NULL;
    p->run.step_handler = current ? current->handler : NULL;
    p->run.todo = current;
    p->run.scan = s;
    s->continuation_bytes = s->terms.live_bytes;
    s->answers = old->answers;
    old->answers = NULL;
    if (c->minor) {
        s->survivor = c->destination;
        old->survivor = NULL;
    }
    if (current)
        pl_reset(p, start);
    free_scan(old);
    return current;
}
static void release(Collection *c) {
    pl_release_pages(&c->other);
    pl_release_pages(&c->images);
    cetta_var_map_free(&c->own);
    cetta_var_map_free(&c->watched);
    atom_deep_copy_session_free(c->copy);
}
/* What the terms of a search take, with what is stored for good, what waits,
 * and, once there are any, the variables with a number and the records. */
static size_t scan_held(const Pl *p, const Scan *s) {
    size_t held = cetta_gc_budget_add(s->terms.live_bytes + s->retained,
                                      arena_accounted_live_bytes(s->kept));
    if (p->run.delays.capacity)
        held += pl_delay_bytes(&p->run.delays);
    if (p->run.undo_log)
        held += pl_undo_bytes(&p->run);
    held += p->run.conditioned * sizeof(PlCondition);
    if (p->globals)
        held += p->globals->assignments * sizeof(*p->globals->history);
    if (!cetta_frame_identity_is_none(s->fields))
        held += s->placed * (sizeof(BindingValue) + sizeof(uint64_t)) +
                bindings_builder_records_bytes(&s->search.bindings);
    return held;
}
size_t pl_terms_held(const Pl *p) {
    return p->run.scan ? scan_held(p, p->run.scan) : 0;
}

/* A reader may produce a second list while consuming the first.
 * Allow both at once, relative to the preceding collection. Repeated
 * deliveries share the largest allowance (CollectionDelivery). */
void pl_list_delivered(Pl *p, size_t before, size_t retained) {
    Scan *s = p->run.scan;
    size_t bytes = cetta_gc_budget_add(retained, s->terms.live_bytes - before);
    if (!bytes || !p->collect_after)
        return;
    if (!s->budget)
        s->budget = p->collect_after;
    size_t later = cetta_gc_budget_add(s->budget, cetta_gc_budget_product(bytes, 2));
    if (later > p->stack_limit)
        later = p->stack_limit;
    if (p->collect_after < later)
        p->collect_after = later;
}

/* The active search owns its terms, answer stores, goals, rollback records
 * and choices. Charge shared answer arenas once through the scan's account.
 * The database, spare choice slots and temporary collection space do not
 * belong to this live stack. This inventory is not on the per-goal path. */
size_t pl_stack_bytes(const Pl *p) {
    size_t bytes = cetta_gc_budget_add(p->parked, pl_scan_bytes(p->run.scan));
    bytes = cetta_gc_budget_add(bytes, arena_accounted_live_bytes(p->heap));
    bytes = cetta_gc_budget_add(bytes, cetta_gc_budget_product(p->run.depth, sizeof(Choice)));
    bytes = cetta_gc_budget_add(bytes, cetta_gc_budget_product(p->run.trailed, sizeof(Term *)));
    if (p->run.collecting)
        bytes = cetta_gc_budget_add(bytes, pl_collected_bytes(p->run.collecting));
    if (p->run.undo_log)
        bytes = cetta_gc_budget_add(bytes, pl_undo_bytes(&p->run));
    bytes = cetta_gc_budget_add(bytes, cetta_gc_budget_product(
        p->run.conditioned, sizeof(PlCondition)));
    if (p->run.delays.capacity)
        bytes = cetta_gc_budget_add(bytes, pl_delay_bytes(&p->run.delays));
    if (p->globals)
        bytes = cetta_gc_budget_add(bytes, cetta_gc_budget_product(
            p->globals->assignments, sizeof(*p->globals->history)));
    return bytes;
}
bool pl_stack_exhausted(Pl *p) {
    /* A handler may discard the entire overflowing branch. Revisit
     * retained generations when the next goal has a consistent store. */
    if (p->run.scan)
        pl_ask_collection(p);
    p->error = binary(p, "error", unary(p, "resource_error", atom(p, "stack")), variable(p));
    return false;
}
typedef struct {
    Collection *collection;
    Goal *goal;
} PlRelocation;

/* Temporary graph walks and all their error paths run on a single
 * thread. Only the installed continuation crosses the return. */
static void relocate(Pl *p, void *state) {
    PlRelocation *r = state;
    Collection *c = r->collection;
    Scan *old = c->old;
    PlGuard guard;
    pl_enter(p, &guard);
    if (setjmp(guard.jump)) {
        release(c);
        pl_release_delays(&c->delays);
        if (c->minor && c->destination)
            arena_reset(c->destination, c->before);
        free_scan(c->fresh);
        pl_leave(&guard);
        pl_exhausted();
    }
    Scan *s = c->fresh = new_scan();
    if (!s)
        pl_exhausted();
    assert(!p->run.delays.service ||
           !writes_between(old->woken, bindings_builder_write_mark(
                                           search_context_builder(&old->search))));
    s->projection = old->projection;
    s->observe_residue = r->goal && old->observe_residue;
    s->constructors = old->constructors;
    s->equal = old->equal;
    s->primitive = old->primitive;
    s->printed = old->printed;
    s->assigned = pl_assigned_by_now(p);
    s->start.given = old->start.given;
    s->start.touched = true; /* every value has moved */
    c->grows = s->assigned != old->assigned;
    c->renames = c->grows && !old->assigned;
    c->numbered = !cetta_frame_identity_is_none(old->fields);
    c->links = c->numbered && p->assigned.links;
    move_readers(c, r->goal);
    c->compares = c->last || c->numbered || c->version_count || c->grows;
    if (c->compares) {
        compare_views(c);
        order_names(c);
        move_values(c);
    } else {
        move_values(c);
        order_names(c);
    }
    keep_ages(c);
    save_views(c);
    move_waiting(c);
    publish_names(c);
    r->goal = install(c);
    release(c);
    pl_release_delays(&c->delays);
    pl_leave(&guard);
}

/* Every goal is entered here with no transition under way. Without a goal G
 * the query has ended, and only the values of global variables stay. */
static Goal *reclaim(Pl *p, Goal *g) {
    double started = pl_thread_cputime();
    ArenaMark before = arena_mark(&p->scratch);
    Collection *c = pl_alloc(&p->scratch, sizeof(*c));
    Scan *old = c->old = p->run.scan;
    size_t used = p->heap->live_bytes + scan_held(p, old);
    pl_note_growth(p);
    c->p = p;
    c->stores = p->clauses->older != NULL;
    PlRelocation pass = {c,g};
    bool sweeps = p->names.swept;
    if (sweeps)
        pl_collection_turn(p, relocate, &pass);
    else
        relocate(p, &pass);
    g = pass.goal;
    Scan *s = p->run.scan;
    bool stores = c->stores;
    bool waiting = c->last || (g && g->next);
    size_t reads = c->reads;
    size_t prior = c->minor ? c->before.live_bytes : 0;
    /* The next collection asks for arrays a little longer than these. */
    arena_reset(&p->scratch, before);
    arena_release_spare(&p->scratch, 0);
    double elapsed = pl_thread_cputime() - started;
    if (sweeps)
        p->statistics.sweeping += elapsed;
    if (p->run.self)
        p->run.self->collecting += elapsed;
    else
        p->statistics.collecting += elapsed;
    if (p->mailboxes || p->tasks || p->mutexes || p->handles)
        pl_collect_resources(p, false);
    if (p->views)
        pl_sweep_views(p, false);
    if (stores)
        pl_release_unread(p);
    /* A minor pass leaves the old part of the survivor arena in place. */
    size_t held = p->heap->live_bytes + scan_held(p, s);
    pl_note_growth(p);
    if (p->run.self) {
        PlTask *task = p->run.self;
        task->collections++;
        task->freed += used > held ? used - held : 0;
        task->left = cetta_gc_budget_add(task->left, held);
    } else {
        p->statistics.collections++;
        p->statistics.freed += used > held ? used - held : 0;
        p->statistics.left = cetta_gc_budget_add(p->statistics.left, held);
    }
    /* Once the survivor arena has doubled, budget the next full copy.
     * Repeated reads of the store have a separate allowance. */
    bool keep = cetta_gc_keep_survivors(s->retained, s->last_full);
    size_t extra = cetta_gc_budget_product(reads, 8), most = cetta_gc_budget_product(held, 64);
    p->collect_after = cetta_gc_budget_add(
        cetta_gc_promotion_budget(held, prior, keep, waiting),
        cetta_gc_budget_add(extra < most ? extra : most, 1u << 20));
    /* A query that goes beyond the limit does not do so for long. */
    if (p->collect_after > p->stack_limit) {
        size_t soon = cetta_gc_budget_add(held, held / 4);
        p->collect_after = p->stack_limit > soon ? p->stack_limit : soon;
    }
    if (p->stacks.active)
        pl_note_stack_use(p);
    s->budget = 0;
    return g;
}
/* A collection before G. If a full one leaves more than the flag stack_limit allows,
 * that is an error. */
static bool collected(Pl *p, Goal **g) {
    *g = reclaim(p, *g);
    if (p->stack_limit == SIZE_MAX || pl_stack_bytes(p) <= p->stack_limit)
        return true;
    if (p->run.scan->last_full != p->run.scan->retained) {
        p->run.scan->last_full = 0;
        *g = reclaim(p, *g);
        if (pl_stack_bytes(p) <= p->stack_limit)
            return true;
    }
    return pl_stack_exhausted(p);
}

/* Whether V is none of the variables with a number up to the LAST one. */
typedef struct {
    CettaFrameIdentity fields;
    uint32_t last;
} Known;
static bool is_unknown(void *context, VarId v) {
    const Known *known = context;
    return v.base > known->last || !cetta_frame_identity_eq(v.epoch, known->fields);
}
/* Whether some global variable leads to what the query that ends has bound or
 * suspended: b_setval/2 has stored a term of it, or it has bound a variable of
 * a term that was stored before, or copied. */
static bool values_see(Pl *p) {
    Scan *s = p->run.scan;
    const Globals *gs = p->globals;
    for (const Global *g = gs->names; g; g = g->next)
        if (g->assignment && pl_value_in_store(g->value))
            return true;
    bool stored = gs->written || s->start.touched;
    Known known = {s->fields, stored ? s->held : s->start.state.placed};
    return s->start.state.frames || s->start.wake.events != p->run.delays.mark.events ||
           !bindings_builder_visit_bound_since(search_context_builder(&s->search),
                                               s->start.state.writes, is_unknown, &known);
}
/* The values see only what the query has stored for good, if that. */
static void return_to_start(Pl *p) {
    Scan *s = p->run.scan;
    bool same = s->start.given && !s->start.touched && !p->globals->written &&
                s->start.wake.count == p->run.delays.mark.count;
    forget_order(s);
    if (same) {
        if (s->stored < s->held)
            s->stored = s->held;
        s->held = s->start.state.placed;
        s->linked.count = 0;
    }
    return_to(p, &s->start.state);
    if (same && s->kept)
        arena_reset(s->kept, s->start.kept);
}
/* If memory is refused, everything is as it was. */
static bool collect_values(Pl *p) {
    ArenaMark before = arena_mark(&p->scratch);
    PlGuard guard;
    pl_enter(p, &guard);
    bool ok = !setjmp(guard.jump);
    if (ok)
        reclaim(p, NULL);
    pl_leave(&guard);
    if (!ok)
        arena_reset(&p->scratch, before);
    return ok;
}
/* The store waits for the next query, which starts where this one ends. All
 * that is not listed here belongs to the query. Without numbers, the frames
 * tell the ages of the variables. */
static void hand_over(Pl *p, uint64_t epoch) {
    enum { SPARE = 1 << 16 };
    Globals *gs = p->globals;
    Scan *s = p->run.scan;
    PlFrame *frames = s->assigned ? NULL : s->frames;
    if (frames)
        (void)open_locals(s); /* otherwise a later write does this */
    else
        forget_order(s);
    close_locals(s);
    term_graph_assumptions_free(&s->keys);
    cetta_answer_storage_account_release(s->answers);
    *s = (Scan){.terms = s->terms,
                .search = s->search,
                .constructors = s->constructors,
                .equal = s->equal,
                .frames = frames,
                .order = s->order,
                .own_places = s->own_places,
                .fields = s->fields,
                .placed = s->placed,
                .held = s->placed,
                .stored = s->placed,
                .assigned = s->assigned,
                .kept = s->kept,
                .survivor = s->survivor,
                .retained = s->retained,
                .continuation_bytes = s->continuation_bytes,
                .slot_bytes = s->slot_bytes,
                .last_full = s->last_full,
                .charge = s->charge,
                .seen = {s->seen.items, 0, s->seen.room},
                .linked = {s->linked.items, 0, s->linked.room},
                .woken = bindings_builder_write_mark(search_context_builder(&s->search)),
                .marked = s->marked};
    arena_release_spare(&s->terms, SPARE);
    size_t held = pl_scan_bytes(s) + pl_delay_bytes(&p->run.delays);
    if (held + s->charge > cetta_gc_budget_add(cetta_gc_budget_product(gs->held, 2), SPARE)) {
        if (collect_values(p)) {
            s = p->run.scan;
            epoch = 0;
            held = pl_scan_bytes(s) + pl_delay_bytes(&p->run.delays);
        }
        gs->held = held;
    }
    gs->scan = s;
    gs->epoch = epoch;
    gs->delays = p->run.delays;
    gs->delays.observed = 0;
    gs->delays.lasts = false;
    p->run.delays = (Delays){0};
    p->run.scan = NULL;
}
/* The bindings of a query that ends. What it stored for good stays. */
void pl_rewind_scan(Pl *p) {
    if (p->run.scan) {
        forget_order(p->run.scan);
        return_to(p, &p->run.scan->base);
    }
}
void pl_close_scan(Pl *p) {
    Scan *s = p->run.scan;
    Globals *gs = p->globals;
    if (s && gs && (s->start.given || gs->written)) {
        bool seen = values_see(p);
        uint64_t epoch = p->run.linked;
        pl_finish_assignments(gs, 0, true);
        if (pl_live_values(gs)) {
            if (!seen)
                return_to_start(p);
            else if (epoch < p->borrowed_epoch)
                epoch = p->borrowed_epoch;
            hand_over(p, epoch);
        }
        gs->written = false;
    }
    free_scan(p->run.scan);
    p->run.scan = NULL;
    p->run.linked = 0;
}
void pl_release_values(Globals *gs) {
    free_scan(gs->scan);
    gs->scan = NULL;
    pl_release_delays(&gs->delays);
}

/* What the search or the values refer to keeps the old clause store until a
 * collection finds that nobody reads it. */
void pl_renew_clauses(Pl *p) {
    const Globals *gs = p->globals;
    Scan *s = p->run.scan ? p->run.scan : gs && gs->epoch ? gs->scan : NULL;
    if (s)
        s->charge += p->clauses->arena.live_bytes;
    pl_collect_clauses(p, p->borrowed_epoch);
}
/* Wait a little for a tail boundary, which has no roots of a caller, and
 * longer for a failure, which frees what is newer than its alternative at no
 * cost. Neither can defer a collection forever. */
static inline bool scan_pressure(Pl *p, Scan *s, Goal *rest) {
    if (pl_reclaim_due(p))
        pl_renew_clauses(p);
    if (s->due || (p->stacks.active && pl_stack_pressure(p)))
        return true;
    size_t live = p->heap->live_bytes + scan_held(p, s) + s->charge;
    if (live <= p->collect_after)
        return false;
    size_t over = live - p->collect_after;
    return p->run.depth ? over >= (1u << 20) : !rest || over >= (1u << 18);
}

/* The next goal collects everything, also what earlier collections have kept. */
bool pl_ask_collection(Pl *p) {
    p->run.scan->due = true;
    p->run.scan->last_full = 0;
    return true;
}

/* The same for names that nothing holds. */
bool pl_ask_sweep(Pl *p) {
    p->names.swept = atomic_load_explicit(&p->symbols->entry_len, memory_order_acquire);
    return pl_ask_collection(p);
}

/* The variables that G and the goals after it still have to introduce. */
static void complete_frame(Pl *p, Goal *g) {
    PlFrame *f = g->compiled.frame;
    if (f->pending) {
        uint32_t given = f->count - f->pending;
        f->pending = 0;
        pl_fresh_slots(p->run.scan, f, given);
    }
    if (f->delivery)
        expose_locals(p, g);
}
/* A producer can also reach this same collection point at a turn
 * boundary. Keep the pending call rather than executing it. */
void pl_compact_turn(Pl *p) {
    Goal *g = p->run.todo;
    assert(g && g->op == ENTER_ATOMS);
    p->run.step_handler = g->handler;
    if (g->compiled.code)
        complete_frame(p, g);
    p->run.scan->last_full = 0;
    p->run.todo = reclaim(p, g);
    /* A parked branch has no imminent use for the old goal blocks. */
    arena_release_spare(p->heap, 0);
}

static Goal *enter_syntax(Pl *p, Goal *g, Atom *goal) {
    Goal *ready = written_goal(p, g, goal);
    if (p->error && ready->op == FAIL) {
        ready->compiled.code = NULL;
        ready->compiled.syntax = goal;
        ready->raises = true;
    }
    return ready;
}
/* Resolve a call on entry, never when preparing its left neighbour. An
 * earlier choice still owns its unmodified goals and saved binding
 * checkpoint. */
Goal *pl_scan_prepare(Pl *p, Goal *g, Goal *outcome) {
    Scan *s = p->run.scan;
    if (s->assigned != pl_assigned_by_now(p)) {
        /* A text that has come meanwhile assigns arguments of more terms. When
         * that goes on, those of all terms get places at once. */
        enum { SEVERAL = 8 };
        if (++p->assigned.additions == SEVERAL)
            p->assigned.all = true;
        if (g->compiled.code)
            complete_frame(p, g);
        g = reclaim(p, g);
        s = p->run.scan;
    }
    Code *code = g->compiled.code;
    if (!code) {
        if (scan_pressure(p, s, g->next) && !collected(p, &g))
            return completed(p, outcome, g, false);
        return enter_syntax(p, g, g->compiled.syntax);
    }
    Term *t = code->term;
    PlFrame *f = g->compiled.frame;
    if (code->op == FAIL)
        return completed(p, outcome, g, false);
    if (p->debug && p->spies && code->op != CATCH_GOAL && pl_tag(t) != VARIABLE) {
        Pred *spied = pl_spied_builtin(p, pl_name(t), pl_arity(t));
        if (spied && stop_at_call(p, spied, g)) {
            complete_frame(p, g);
            return enclosed_goal(p, spied, g, pl_frame_atom(p, &s->terms, t, g->compiled.frame));
        }
    }
    /* A certified final equation supplies an unobserved result.
     * The outermost result still unifies with the caller's argument. */
    if (f->delivery > 1 && code->op == UNIFY) {
        Term *lhs = raw_arg(t, 0);
        bool output = pl_tag(lhs) == VARIABLE && pl_variable_id(lhs) == f->inherited - 1;
        *pl_result_slot(f, g->next) = pl_frame_atom(p, &s->terms, raw_arg(t, output), f);
        return completed(p, outcome, g, true);
    }
    if (!f->pending && pl_static_term(code) &&
        !(p->run.delays.service && pl_tries_unification(pl_name(t), pl_arity(t)))) {
        bool ok = pl_run_primitive(p, code, f);
        if (s->open_position)
            return pl_each_argument(p, g, code, g->next);
        if (!ok && p->run.interrupted)
            return made_again(p, g);
        return completed(p, outcome, g, ok);
    }
    Pred *pred = NULL;
    const Pred *entry = NULL;
    if (code->op == CALL) {
        if (pl_names_procedure(code)) {
            entry = code->declaration;
            pred = pl_effective_pred(code->declaration);
            if (!pl_settles(pred))
                pred = pl_sought_procedure(p, code->declaration, !code->supply.called);
            /* A reached direct call installs the link even on failure.
             * An argument of call/1 or catch/3 does not. An inline type
             * test on an incoming slot also leaves the link alone. */
            if (pred == entry && entry->builtin && !entry->protected && !entry->local_name &&
                !entry->system_link && !code->supply.called && !pl_settles(pred) && pl_swi(p)) {
                if (!code->inline_test)
                    pred->system_link = true;
            }
        }
        if (code->supply.kind == PL_SUPPLY_QUALIFIED) {
            if (pl_settles(pred) ? pred->defined && !pred->meta_arguments && !pred->enclosed
                                 : entry->plain && !pred->wrapping)
                t = raw_arg(t, 1);
            else
                pred = NULL;
        }
    }
    if (f->pending) {
        uint32_t given = f->count - f->pending;
        f->pending = 0;
        bool closed = pl_template_use(t) == PL_TEMPLATE_GROUND;
        if (!closed && pred && pred->defined && !pred->meta_arguments && !pred->enclosed) {
            int result = first_inputs(p, pred, g, t, f, given);
            if (result >= 0)
                return completed(p, outcome, g, result != 0);
        }
        if (!closed || (pred && pred->defined))
            pl_fresh_slots(s, f, given);
    }
    if (scan_pressure(p, s, g->next)) {
        complete_frame(p, g);
        if (!collected(p, &g))
            return completed(p, outcome, g, false);
        s = p->run.scan;
        f = g->compiled.frame;
    }
    Goal *rest = g->next;
    if (entry && entry->local_name && !code->supply.called)
        return unanswered(p, g, entry->module, entry->name, entry->arity);
    if (pl_swi(p) && code->op == CALL &&
        (has(t, ":", 2) ||
         (*p->unknown_option != 'i' && pl_takes_options(pl_name(t), pl_arity(t))) ||
         (pred && pred->defined && (pred->meta_arguments || (pred->marks & PL_TRANSPARENT)))))
        return enter_syntax(p, g, pl_frame_atom(p, &s->terms, t, f));
    if (pred && pred->defined) {
        if (surrounded(p, pred, NULL, g))
            return enclosed_goal(p, pred, g, pl_frame_atom(p, &s->terms, t, f));
        return frame_call(p, pred, g, t, outcome);
    } else if (pred && pledged(p, pred))
        return enclosed_goal(p, pred, g, pl_frame_atom(p, &s->terms, t, f));
    else if (code->op == CALL || pl_binary_term_op(code->op)) {
        const PlSignature *signature = entry ? entry->builtin
                                       : code->supply.kind == PL_SUPPLY_STANDARD ? code->signature
                                                                                 : NULL;
        if (signature && signature->holds) {
            Atom *args[PL_CALL_ARITY];
            for (unsigned i = 0; i < pl_arity(t); i++)
                args[i] = pl_input(p, t, f, i);
            bool ok = pl_holds(p, &(PlCall){.signature = signature, .args = args, .goal = g,
                                            .module = entry ? entry->module : NULL});
            return p->run.asked ? asked_first(p) : completed(p, outcome, g, ok);
        }
        if (code->op == CALL && ((signature && signature->kind) ||
                                 hosted(p, pl_name(t), pl_arity(t)))) {
            Goal *next = command_goal(p, g, NULL);
            if (next)
                return next;
        }
        if (p->run.delays.service && pl_tries_unification(pl_name(t), pl_arity(t)))
            return pl_suspension_goal(p, g, pl_frame_atom(p, &s->terms, t, f));
        if (direct_term(p, pl_name(t), pl_arity(t), code->op)) {
            Atom *args[3];
            for (unsigned i = 0; i < pl_arity(t); i++)
                args[i] = pl_input(p, t, f, i);
            bool ok = pl_apply_term(p, pl_name(t), pl_arity(t), code->op, args);
            if (s->open_position)
                return pl_each_argument(p, g, code, rest);
            return completed(p, outcome, g, ok);
        }
        if (code->op == CALL && database_operation(p, pl_name(t), pl_arity(t)))
            return frame_database(p, g, t, f);
        if (code->op == CALL && output_operation(p, pl_name(t), pl_arity(t)))
            return output_goal(p, g, pl_name(t), pl_arity(t), NULL, NULL);
        if (code->op == CALL && pl_swi(p) && pl_load_operation(pl_name(t), pl_arity(t)))
            return load_goal(p, g, NULL);
        if (code->op == CALL && scope_operation(p, pl_name(t), pl_arity(t)))
            return scope_goal(p, g, NULL, pl_name(t), pl_arity(t), pl_frame_atom(p, &s->terms, t, f));
    }
    if (code->op == CATCH_GOAL || code->op == THROW_GOAL)
        /* A term can change in place: the goal that runs is then the very
         * argument of the call, with all its variables in use. */
        return exception_goal(p, g, code->op, pl_assigns(p) ? call_atom(p, t, f) : NULL);
    if ((code->op == NEGATE || (code->op == META && !pl_assigns(p))) && code->left) {
        /* A closed control spine can still contain open data. Keep
         * its frame and install the meta-call's own cut boundary. */
        Goal *ready = pl_goal(p, code->op, rest, g->handler, g->cut);
        ready->target = pl_shared_code(p, code->left, f, NULL, 0);
        if (!ready->target)
            ready->target = pl_goal(p, SUCCEED, NULL, g->handler, 0);
        else {
            if (ready->target->op == ENTER_ATOMS)
                ready->target->compiled.entered = g->compiled.entered;
            ready->target->last_call = false;
        }
        return ready;
    }
    if (code->op == COLLECT || (code->op == CALL && pl_collects(p, pl_name(t), pl_arity(t)))) {
        Atom *args[4];
        for (unsigned i = 0; i < pl_arity(t); i++)
            args[i] = pl_frame_atom(p, &s->terms, raw_arg(t, i), f);
        return collection_goal(p, g, pl_name(t), pl_arity(t), args);
    }
    if (code->op == META || code->op == NEGATE || code->op == DETERMINE ||
        (code->op == CALL && calls_argument(p, pl_name(t), pl_arity(t)))) {
        Atom *few[8], **args = few;
        if (pl_arity(t) > 8)
            args = pl_raw(&s->terms, pl_arity(t) * sizeof(*args));
        for (unsigned i = 0; i < pl_arity(t); i++)
            args[i] = pl_frame_atom(p, &s->terms, raw_arg(t, i), f);
        /* The goals of a body are fixed with its clause. If terms can change,
         * its instance has them behind variables that are bound in place. */
        return control_target(p, g, pl_name(t), pl_arity(t), args, pl_swi(p) && !pl_assigns(p));
    }
    assert(code->op == CALL);
    return unanswered(p, g, NULL, pl_name(t), pl_arity(t));
}

/* Other goals have run since the call of PRED, and with the flag occurs_check
 * at error the next head can raise one. */
static inline void retry_head(Pl *p, const Pred *pred) {
    if (p->cycles != CETTA_CYCLE_REPORT)
        return;
    p->context = pred->name;
    p->context_arity = pred->arity;
}
/* The predicate and arity have already been selected. The argument
 * vector belongs to this invocation's choice and can be reused on retry.
 * Any failed prefix is undone by the invocation's search checkpoint. */
static bool meet_head(Pl *p, Atom *const *args, Atom *head, Atom *output) {
    /* Only the flat call of a closed fact can supply OUTPUT. No
     * other input contains it. A repeated occurrence must still
     * unify with the value supplied by the first. */
    Atom *answer = NULL;
    for (CettaExprIndex i = 1; i < head->expr.len; i++) {
        Atom *arg = args[i - 1], *value = head->expr.elems[i];
        if (output && arg == output) {
            if (!answer) {
                answer = value;
                continue;
            }
            arg = answer;
        }
        if (!meet(p, arg, value))
            return false;
    }
    if (answer)
        p->run.scan->answer = answer;
    return true;
}

/* A caller supplies the first occurrence of each template variable.
 * Only constructing a missing subterm exposes fresh slots. All repeated
 * occurrences and cyclic arguments use the ordinary graph unifier.
 * Bound direct descent, then construct the remaining pattern once.
 * Neither a list spine nor a shared template needs unbounded recursion. */
typedef struct {
    Pl *p;
    Scan *scan;
    PlFrame *frame;
    uint32_t filled, remaining;
    /* Slots are filled in any order. An empty one has no variable yet. */
    bool unordered;
} HeadMatch;
/* Building an output such as f(A) in p(f(A),B,C) must allocate A.
 * The caller can still supply B and C directly at their first use. */
static void head_slots(HeadMatch *m, uint32_t end) {
    if (m->filled >= end || m->unordered)
        return;
    assert(end <= m->frame->count);
    if (m->frame->inherited > m->filled)
        m->frame->inherited = m->filled;
    fresh_range(m->scan, m->frame, m->filled, end);
    m->filled = end;
}
/* The symbol of a name or constructor in a clause. */
static inline SymbolId name_symbol(Pl *p, Term *t) {
    enum { USES = 2 };
    if (!(t->id & PL_TEMPLATE_KEEPS) && t->id >> USES)
        return (SymbolId)(t->id >> USES);
    const Atom *kept = pl_kept_atom(t);
    if (kept)
        return kept->kind == ATOM_SYMBOL ? atom_symbol_current_id(kept)
                                         : atom_symbol_current_id(kept->expr.elems[0]);
    SymbolId id = pl_name_symbol(p, pl_name(t));
    if (t->id == PL_TEMPLATE_OPEN || t->id == PL_TEMPLATE_SHARED)
        t->id |= (uint64_t)id << USES;
    return id;
}
static inline int scalar_head(Pl *p, Term *field, const Atom *a) {
    if (a->kind == ATOM_VAR || atom_is_rational_value(a))
        return -1;
    if (pl_tag(field) == INTEGER)
        return a->kind == ATOM_GROUNDED && a->ground.gkind == GV_INT &&
               a->ground.ival == pl_i64(field);
    if (pl_is_nil(p, field))
        return cetta_term_is_nil(a, p->run.scan->constructors);
    if (is_atom(field))
        return a->kind == ATOM_SYMBOL && atom_symbol_current_id(a) == name_symbol(p, field);
    return -1;
}
static bool head_argument(HeadMatch *m, Term *pattern, Atom *arg) {
    if (pl_tag(pattern) == VARIABLE) {
        uint32_t slot = pl_variable_id(pattern);
        Atom **known = &m->frame->slots[slot];
        if (m->unordered ? !*known : slot == m->filled) {
            *known = pl_settle(m->p, arg);
            m->filled += !m->unordered;
            return true;
        }
        if (!m->unordered && slot > m->filled)
            pl_exhausted();
        return meet(m->p, arg, *known);
    }
    Pl *p = m->p;
    unsigned arity = pl_arity(pattern);
    Atom *value = arg->kind == ATOM_VAR ? (Atom *)pl_scan_resolve(p, arg) : arg;
    if (!arity) {
        int direct = scalar_head(p, pattern, value);
        if (direct >= 0)
            return direct;
    } else {
        if (m->remaining && value->kind != ATOM_VAR && !atom_is_rational_value(value)) {
            if (value->kind != ATOM_EXPR || value->expr.len != arity + 1u)
                return false;
            SymbolId name = atom_symbol_current_id(value->expr.elems[0]);
            if (name == p->lists.cell ? pl_name(pattern) != p->list_cons
                                      : name != name_symbol(p, pattern))
                return false;
            --m->remaining;
            for (unsigned i = 0; i < arity; ++i)
                if (!head_argument(m, raw_arg(pattern, i), value->expr.elems[i + 1]))
                    return false;
            return true;
        }
        head_slots(m, pl_template_slot_limit(pattern, m->frame->count));
    }
    Atom *term = pl_frame_atom(p, &m->scan->terms, pattern, m->frame);
    return meet(m->p, arg, term);
}

/* Whether the forms of PATTERN, a part of a head, and of VALUE, that part of the
 * call, exclude already that they unify. *WORK bounds how much is looked at. The
 * arguments of a constructor that the program assigns do not count: they can have
 * changed for good when the clause's turn comes. */
static bool refuted(Pl *p, Term *pattern, const Atom *value, unsigned *work) {
    if (!*work || !value || pl_tag(pattern) == VARIABLE)
        return false;
    --*work;
    if (value->kind == ATOM_VAR)
        value = pl_scan_resolve(p, value);
    if (value->kind == ATOM_VAR || atom_is_rational_value(value))
        return false;
    unsigned arity = pl_arity(pattern);
    if (pl_tag(pattern) == REAL) {
        bool real = value->kind == ATOM_GROUNDED && value->ground.gkind == GV_FLOAT;
        double x = pl_f64(pattern);
        return !real || x < value->ground.fval || x > value->ground.fval;
    }
    if (!arity)
        return pl_held_leaf(pl_tag(pattern))
                   ? !p->run.scan->equal(pl_leaf_atom(pattern), (Atom *)value)
                   : !scalar_head(p, pattern, value);
    if (value->kind != ATOM_EXPR || value->expr.len != arity + 1u)
        return true;
    SymbolId name = atom_symbol_current_id(value->expr.elems[0]);
    if (name == p->lists.cell ? pl_name(pattern) != p->list_cons
                              : name != name_symbol(p, pattern))
        return true;
    if (!pl_assigns(p) || !pl_assigned(p, pl_name(pattern), arity))
        for (unsigned i = 0; i < arity; ++i)
            if (refuted(p, raw_arg(pattern, i), value->expr.elems[i + 1], work))
                return true;
    return false;
}
/* Whether a call with these arguments could wake a goal, as far as a look at them tells. */
bool pl_can_wake(Pl *p, Atom *const *inputs, unsigned arity) {
    unsigned left = PL_GROUND_LOOK;
    if (pl_waits(p))
        for (unsigned i = 0; i < arity; ++i) {
            Atom *a = inputs[i] ? pl_scan_resolve(p, inputs[i]) : NULL;
            if (a && (a->kind == ATOM_VAR ? pl_is_awaited(p, a) : !pl_known_ground(p, a, &left)))
                return true;
        }
    return false;
}
/* A rejected body test can replace entry only if matching the head
 * cannot report a cycle or run an attribute hook first. */
static bool test_refuses(Pl *p, const Clause *c, Atom *const *inputs) {
    if (!c->tested_argument || p->cycles == CETTA_CYCLE_REPORT)
        return false;
    const Atom *v = inputs[c->tested_argument - 1];
    v = v ? pl_scan_resolve(p, v) : v;
    return v && v->kind != ATOM_VAR && !atom_is_rational_value(v) &&
           !(c->accepted & (1u << pl_constructor_category(p->run.scan, (Atom *)v))) &&
           !pl_can_wake(p, inputs, c->owner->arity);
}
/* The arguments in which the index left something to see of C. */
static inline uint32_t to_see(const Cursor *rows, const Clause *c) {
    return ((c->forms & ~rows->agreed) | c->parts) & ~rows->open;
}
static bool look_ahead(Pl *p, Cursor *rows, Atom *const *inputs, bool called) {
    for (unsigned work = 64; rows->exact || rows->wild; --work) {
        Link **link = pl_next_link(rows);
        const Clause *c = (*link)->clause;
        if (!work)
            return true;
        if (pl_in_view(p, rows, c)) {
            uint32_t looks = to_see(rows, c);
            unsigned nodes = 32;
            /* SWI exposes the retry before executing a rival's body.
             * Its type test can reject the call on actual entry. */
            bool out = called && !pl_swi(p) && test_refuses(p, c, inputs);
            for (unsigned i = 0; looks && !out && i < c->owner->arity; ++i) {
                if (!(looks & pl_column(i)))
                    continue;
                /* The call can refute a deeper rigid mismatch. A
                 * clause inspection returns the equation as data. */
                Term *field = !i && called && c->body_key ? pl_first_shape(c)
                                                         : raw_arg(pl_pattern(c), i);
                out = refuted(p, field, inputs[i], &nodes);
                if (out)
                    pl_refuted_column(c->owner, rows, i);
            }
            if (!out)
                return true;
        }
        *link = (*link)->next;
    }
    return false;
}
/* Is there a clause left, as far as a short look can tell? The look
 * is bounded, as a cut can make it useless (BorrowedKeptFrontier.enumerate_exact). */
static inline bool another(Pl *p, Cursor *rows, Atom *const *inputs, bool called) {
    if (!rows->exact && !rows->wild)
        return false;
    const Clause *c = (*pl_next_link(rows))->clause;
    return (pl_in_view(p, rows, c) && !to_see(rows, c) &&
            !(called && c->tested_argument && !pl_swi(p))) ||
           look_ahead(p, rows, inputs, called);
}

/* As at a clause head, only the first occurrence of a new variable
 * receives the caller's value. A non-ground or deep ball can require
 * building a missing pattern with its existing variable identities. */
static Atom *catcher(Pl *p, const Goal *scope) {
    const Code *code = scope->compiled.code;
    return code ? pl_frame_atom(p, &p->run.scan->terms, raw_arg(code->term, 1),
                                scope->compiled.frame)
                : scope->compiled.syntax->expr.elems[2];
}
/* A pure trial leaves the search as it was. A pattern with attributes
 * can wake arbitrary goals, so let the ordinary search run that test. */
bool pl_try_catcher(Pl *p, const Goal *scope, Atom *ball, Atom **condition) {
    Scan *s = p->run.scan;
    if (pl_waits(p)) {
        Atom *pattern = catcher(p, scope);
        if (pl_can_wake(p, &pattern, 1)) {
            *condition = pl_term(p, "=", pattern, ball);
            return false;
        }
    }
    Goal *before = save_scan(p, s, NULL, false);
    bool matches = meet(p, catcher(p, scope), ball);
    pl_scan_restore(p, before);
    return matches;
}
/* ---- continuations ----
 *
 * What is left to do after a goal is a list of goals. shift/1 makes a term of those up to
 * the end of a reset/3 whose ball fits, and goes on behind that end. The alternatives that
 * were left on the way stay where they are.
 *
 * Whoever calls the term later has other alternatives. So a cut and the end of a condition
 * concern what was called since then: they enclose all that comes before them in the term.
 * The end of a condition decides about its older alternatives, too.
 * What was to be done under a handler is called under one like it. */

static Atom *body_atom(Pl *p, const Code *, PlFrame *, unsigned nested);
/* The goal of catch/3, or its recovery, of which PART is the code if it has been compiled. */
static Atom *caught_part(Pl *p, const Code *code, const Code *part, unsigned i, PlFrame *f,
                         unsigned nested) {
    return part ? body_atom(p, part, f, nested)
                : pl_frame_atom(p, &p->run.scan->terms, raw_arg(code->term, i), f);
}
/* CODE as a goal that means the same in any module. */
static Atom *body_atom(Pl *p, const Code *code, PlFrame *f, unsigned nested) {
    if (!nested) {
        pl_error(p, "resource_error", "goal_depth", NULL);
        return NULL;
    }
    Atom **before = NULL, *t = NULL;
    size_t n = 0, room = 0;
    bool ok = true;
    for (; ok && code->op == BOTH; code = code->right) {
        PUSH_TEMP(before, n, room, body_atom(p, code->left, f, nested - 1));
        ok = before[n - 1] != NULL;
    }
    if (ok && code->op == CATCH_GOAL) {
        Atom *goal = caught_part(p, code, code->left, 0, f, nested - 1);
        Atom *recovery = goal ? caught_part(p, code, code->right, 2, f, nested - 1) : NULL;
        Atom *ball = pl_frame_atom(p, &p->run.scan->terms, raw_arg(code->term, 1), f);
        t = recovery ? pl_term(p, "catch", goal, ball, recovery) : NULL;
    } else if (ok && pl_branch(code->op)) {
        Atom *left = body_atom(p, code->left, f, nested - 1);
        Atom *right = left ? body_atom(p, code->right, f, nested - 1) : NULL;
        if (right)
            t = control_atom(p, code->op == EITHER ? ";" : code->op == IF ? "->" : "*->", left, right);
    } else if (ok && (code->op == NEGATE || code->op == META) && code->left) {
        Atom *inner = body_atom(p, code->left, f, nested - 1);
        t = inner ? control_atom(p, code->op == NEGATE ? "\\+" : "call", inner, NULL) : NULL;
    } else if (ok) {
        t = pl_frame_atom(p, &p->run.scan->terms, code->term, f);
        if (pl_names_procedure(code) && code->supply.kind != PL_SUPPLY_QUALIFIED &&
            code->declaration->module)
            t = module_goal(p, pl_symbol_atom(p, code->declaration->module), t);
    }
    while (t && n)
        t = control_atom(p, ",", before[--n], t);
    pl_drop(before);
    return t;
}
/* A goal of the program that has not started, as a term. NULL if G is another one. */
static Atom *goal_left(Pl *p, Goal *g) {
    enum { NESTED = 10000 };
    if (!pl_branch(g->op) && g->op != ARITHMETIC && g->op != ENTER_ATOMS)
        return NULL;
    if (!g->compiled.code)
        return g->compiled.syntax;
    complete_frame(p, g);
    return body_atom(p, g->compiled.code, g->compiled.frame, NESTED);
}
/* A catcher around a part of the rest of a clause, or a limit of depth or inferences. If it ends
 * that part, what is outside of it finds everything as it was at its entry. So a variable that
 * has got a value since goes by another name there, and so does one for which something waits.
 * What waited at the entry waits for these names. The goal inside begins with the way from that
 * state to the next one, which is that at the entry of a scope inside, or the present one: the
 * names get their values, and arguments that have been assigned are assigned again. */
typedef struct {
    Atom *now, *then;
    size_t part; /* the number of the compound that THEN is, or NOWHERE */
} Argument;
typedef struct {
    Atom *term, *open; /* a compound, and its arguments, */
    size_t first;      /* the first of which is this one */
    Atom *image, *hole;
    bool goal, places, changed;
} Part;
typedef struct {
    Atom *place, *of; /* an argument of this compound outside, which was BUILT for that */
    uint32_t at;
    size_t part;
    bool built;
} Assigned;
typedef struct {
    size_t age;
    Atom *goal;
} Waited;
typedef struct {
    Name name;            /* the predicate that is called, with the goal and */
    Atom *first, *second; /* its other arguments */
    Atom *after;          /* what comes behind it */
    const Saved *entry;
    WakeMark wake;
    uint32_t placed; /* a place with a greater number belongs to a goal that was built for the rest */
    bool differs;
    VarId *bound; /* the variables that have got a content since, */
    size_t count, room;
    CettaVarIndex index;
    Atom **before; /* and the one before it */
    PlPast past;
    Atom **met; /* the variables that have another name outside, */
    size_t names, met_room, looked;
    CettaVarIndex named;
    Atom **outside; /* which is this one */
    size_t outside_count, outside_room;
    Atom **becomes; /* what each of them is in the next state */
    size_t become_count, become_room;
    Waited *waits; /* what waited for the names, */
    size_t wait_count, wait_room;
    Atom **holds; /* and for which */
    size_t hold_count, hold_room;
    Atom **contents; /* of the assigned arguments */
    size_t content_count, content_room;
    PlMap known;
    Part *parts;
    size_t part_count, part_room;
    Argument *arguments;
    size_t argument_count, argument_room;
} Caught;
typedef struct {
    Caught *all;
    size_t count, room;
    Assigned *assigned; /* the arguments that have been assigned since some entry */
    size_t assigns, assign_room;
    PlMap known;
    uint32_t placed;
    const PlFrame *open; /* the variables of the call that is read */
    PlMap *replaced; /* the compounds with places that were built again, and the new ones */
} Scopes;
static bool note_caught(void *context, VarId id) {
    Caught *c = context;
    PUSH_TEMP(c->bound, c->count, c->room, id);
    return true;
}
static bool note_before(void *context, VarId id, uint32_t position, BindingValue before) {
    (void)position;
    Caught *c = context;
    uint32_t at = cetta_var_index_propose(&c->index, id);
    Atom *open = before.skeleton ? cetta_cycle_image(before.skeleton) : NULL;
    if (at != UINT32_MAX)
        c->before[at] = open ? open : before.skeleton;
    return true;
}
/* What is different from the entry of C when an answer has come: an answer gives values to the
 * variables of the call. */
static void read_entry(Pl *p, Caught *c, const Scopes *all) {
    Scan *s = p->run.scan;
    c->placed = all->placed;
    BindingsBuilder *bb = search_context_builder(&s->search);
    BindingsBuilderWriteMark since = c->entry->state.writes, now = bindings_builder_write_mark(bb);
    (void)bindings_builder_visit_bound_since(bb, since, note_caught, c);
    for (uint32_t i = 0; i < all->open->count; ++i)
        (void)note_caught(c, all->open->slots[i]->var_id);
    c->differs = c->count || memcmp(&c->wake, &p->run.delays.mark, sizeof(WakeMark));
    if (!c->differs)
        return;
    if (c->count >= UINT32_MAX || !cetta_var_index_reset(&c->index, c->count))
        pl_exhausted();
    for (size_t i = 0; i < c->count; ++i)
        cetta_var_index_record(&c->index, c->bound[i], (uint32_t)i);
    c->before = pl_alloc(&p->scratch, (c->count + 1) * sizeof(*c->before));
    (void)bindings_builder_visit_records(bb, since, now, note_before, c);
    pl_look_back(p, &c->past, c->wake);
}
static Atom *name_outside(Pl *p, Caught *c, Atom *x) {
    uint32_t at = cetta_var_index_find_atom(&c->named, c->met, (uint32_t)c->names, x->var_id);
    if (at != UINT32_MAX)
        return c->outside[at];
    PUSH_TEMP(c->met, c->names, c->met_room, x);
    if (c->names >= UINT32_MAX ||
        !cetta_var_index_note_atom(&c->named, c->met, (uint32_t)c->names))
        pl_exhausted();
    Atom *name = pl_new_variable(p, &p->run.scan->terms, &(PlMade){0});
    PUSH_TEMP(c->outside, c->outside_count, c->outside_room, name);
    return name;
}
/* The value that X had at the entry, or the name outside of what was a variable then. */
static Atom *value_then(Pl *p, Caught *c, Atom *x) {
    while (x->kind == ATOM_VAR) {
        bool new = pl_is_field(p->run.scan, x) && x->var_id.base > c->placed;
        uint32_t at = new ? UINT32_MAX : cetta_var_index_propose(&c->index, x->var_id);
        Atom *value;
        if (at != UINT32_MAX) {
            if (!(value = c->before[at]))
                return name_outside(p, c, x);
        } else if (!cetta_unify_edge(&p->run.scan->search.bindings.current, x->var_id, &value))
            pl_exhausted();
        if (!value)
            return pl_ever_awaited(p, &c->past, x) ? name_outside(p, c, x) : x;
        x = value;
    }
    return x;
}
/* Whether the arguments of the goal A are goals of the same body. */
static bool holds_goals(const Atom *a) {
    static const char *const names[] = {",", ";", "|", "->", "*->", "\\+", ":"};
    for (size_t i = 0; i < sizeof(names) / sizeof(*names) && a->expr.len <= 3; ++i)
        if (atom_is_symbol(a->expr.elems[0], names[i]))
            return true;
    return false;
}
/* Whether each argument of A is a place of its own, as it is if one can be assigned. */
static bool has_places(Pl *p, const Atom *a) {
    bool all = pl_assigns(p) &&
               pl_assigned_before(p, pl_assigned_by_now(p),
                                  pl_symbol_spelling(p, atom_symbol_current_id(a->expr.elems[0])),
                                  a->expr.len - 1, true);
    for (uint32_t i = 1; i < a->expr.len && all; ++i)
        all = pl_is_field(p->run.scan, a->expr.elems[i]);
    return all;
}
/* The compound A in this view. It is NEW if it was not met before. If it is not a GOAL of the
 * rest, others can have the same one, and can see an assignment to an argument. One that was
 * REPLACED for a scope around this one keeps its name till the end. */
static size_t part_number(Pl *p, Caught *c, PlMap *replaced, Atom *a, bool goal, bool *new) {
    void **known = pl_entry(p, &c->known, (const char *)a + goal, NULL);
    *new = !*known;
    if (*new) {
        Atom *open = a->kind == ATOM_EXPR ? a : pl_open_term(p->run.scan, a);
        *new = goal || !pl_lookup(replaced, a);
        *known = (void *)(uintptr_t)(c->part_count + 1);
        bool places = !goal && open == a && has_places(p, a);
        PUSH_TEMP(c->parts, c->part_count, c->part_room,
                  ((Part){a, open, c->argument_count, a, NULL, goal, places, false}));
        for (uint32_t i = 0; i < open->expr.len; ++i)
            PUSH_TEMP(c->arguments, c->argument_count, c->argument_room, ((Argument){0}));
    }
    return (size_t)(uintptr_t)*known - 1;
}
/* X as it was at the entry of the scope. X can be a GOAL of the rest. A compound whose arguments
 * can be assigned stays the same one if it can. An argument with another content then is noted.
 * But a free argument is a variable itself, so another name for that needs another compound,
 * which takes the place of this one everywhere in the end. */
static Atom *at_entry(Pl *p, Scopes *all, Caught *c, Atom *x, bool goal) {
    typedef struct {
        size_t part;
        uint32_t next;
    } Visit;
    if (!x || !c->differs)
        return x;
    x = value_then(p, c, x);
    if (x->kind == ATOM_VAR || !atom_has_vars(x))
        return x;
    Scan *s = p->run.scan;
    Visit *todo = NULL;
    size_t *order = NULL, n = 0, cap = 0, ordered = 0, room = 0, assigned = all->assigns;
    bool new, again;
    size_t top = part_number(p, c, all->replaced, x, goal, &new);
    if (new)
        PUSH_TEMP(todo, n, cap, ((Visit){top, 0}));
    while (n) {
        size_t at = todo[n - 1].part;
        Atom *open = c->parts[at].open;
        if (todo[n - 1].next == open->expr.len) {
            PUSH_TEMP(order, ordered, room, at);
            --n;
            continue;
        }
        uint32_t i = todo[n - 1].next++;
        Atom *x = open->expr.elems[i];
        goal = c->parts[at].goal && holds_goals(open);
        Argument a = {pl_scan_resolve(p, x), value_then(p, c, x), NOWHERE};
        new = false;
        if (a.then->kind != ATOM_VAR && atom_has_vars(a.then))
            a.part = part_number(p, c, all->replaced, a.then, goal, &new);
        c->arguments[c->parts[at].first + i] = a;
        if (new)
            PUSH_TEMP(todo, n, cap, ((Visit){a.part, 0}));
    }
    /* A compound comes after its arguments, unless it is one of its own. */
    do {
        again = false;
        for (size_t k = 0; k < ordered; ++k) {
            Part *t = &c->parts[order[k]];
            for (uint32_t i = 0; i < t->open->expr.len && (t->places || !t->changed); ++i) {
                const Argument *a = &c->arguments[t->first + i];
                if (a->then == a->now && (a->part == NOWHERE || !c->parts[a->part].changed))
                    continue;
                if (!t->places || a->now->kind == ATOM_VAR) {
                    again |= !t->changed;
                    t->changed = true;
                } else if (pl_first_visit(p, &all->known, &t->open->expr.elems[i], NULL))
                    PUSH_TEMP(all->assigned, all->assigns, all->assign_room,
                              ((Assigned){t->open->expr.elems[i], t->open, i, order[k], false}));
            }
        }
    } while (again);
    for (size_t k = 0; k < ordered; ++k) {
        Part *t = &c->parts[order[k]];
        if (!t->changed)
            continue;
        t->image = NULL;
        uint32_t len = t->open->expr.len;
        Atom **parts = pl_raw(&p->scratch, len * sizeof(*parts));
        for (uint32_t i = 0; i < len; ++i) {
            const Argument *a = &c->arguments[t->first + i];
            Part *in = a->part == NOWHERE ? NULL : &c->parts[a->part];
            if (in && !in->image && !in->hole)
                in->hole = pl_new_variable(p, &s->terms, &(PlMade){0});
            parts[i] = !in ? a->then : in->image ? in->image : in->hole;
        }
        if (!(t->image = atom_expr(&s->terms, parts, len)))
            pl_exhausted();
        if (t->hole && !pl_meet(p, t->hole, t->image, CETTA_CYCLE_CLOSE))
            pl_exhausted();
        if (t->places)
            pl_remember(p, all->replaced, t->term, t->image);
    }
    for (; assigned < all->assigns; ++assigned) {
        Assigned *a = &all->assigned[assigned];
        a->built = c->parts[a->part].changed;
        a->of = c->parts[a->part].image;
    }
    pl_drop(todo);
    pl_drop(order);
    return c->parts[top].image;
}
static int by_age(const void *left, const void *right) {
    size_t a = ((const Waited *)left)->age, b = ((const Waited *)right)->age;
    return (a > b) - (a < b);
}
/* What waited for the names that this view has, and the arguments that were assigned. Either can
 * bring more names. */
static void complete_view(Pl *p, Scopes *all, Caught *c) {
    while (c->looked < c->names || c->content_count < all->assigns) {
        if (c->looked == c->names) {
            Atom *place = all->assigned[c->content_count].place;
            Atom *content = at_entry(p, all, c, place, false);
            PUSH_TEMP(c->contents, c->content_count, c->content_room, content);
            continue;
        }
        Atom *v = c->met[c->looked], *name = c->outside[c->looked];
        ++c->looked;
        PlPastWait w;
        for (bool first = true; pl_next_past_wait(p, &c->past, v, &w); first = false) {
            if (first)
                PUSH_TEMP(c->holds, c->hold_count, c->hold_room, name);
            Atom **parts = pl_raw(&p->scratch, w.value->expr.len * sizeof(*parts));
            parts[0] = w.value->expr.elems[0];
            for (uint32_t i = 1; i < w.value->expr.len; ++i)
                parts[i] = at_entry(p, all, c, w.value->expr.elems[i], false);
            Atom *t = atom_expr(&p->run.scan->terms, parts, w.value->expr.len);
            if (!t)
                pl_exhausted();
            if (!pl_is_attribution(w.value)) {
                Atom **on = pl_raw(&p->scratch, w.count * sizeof(*on));
                for (uint32_t i = 0; i < w.count; ++i) {
                    Atom *own = atom_var_with_literal(&p->run.scan->terms, "_", w.vars[i]);
                    if (!own)
                        pl_exhausted();
                    on[i] = at_entry(p, all, c, own, false);
                }
                t = pl_term(p, "$waits", t, pl_atom_list(p, on, w.count, NULL));
            }
            PUSH_TEMP(c->waits, c->wait_count, c->wait_room, ((Waited){w.goal, t}));
        }
    }
    if (c->wait_count)
        qsort(c->waits, c->wait_count, sizeof(*c->waits), by_age);
}
static Atom *before_goal(Pl *p, Atom *goal, Atom *rest) {
    return rest ? control_atom(p, ",", goal, rest) : goal;
}
/* REST after the arguments have the contents that C has seen at its entry, or the present ones
 * if C is NULL, as far as somebody outside can know them. At the FIRST such state a compound that
 * was built for it is so already. */
static Atom *in_state(Pl *p, const Scopes *all, const Caught *c, bool first, Atom *rest) {
    for (size_t i = c ? c->content_count : all->assigns; i--;) {
        const Assigned *a = &all->assigned[i];
        if (!first || !a->built)
            rest = before_goal(p, pl_term(p, ":", pl_symbol_atom(p, "system"),
                                          pl_term(p, "setarg", pl_size_atom(p, a->at), a->of,
                                                  c ? c->contents[i] : a->place)),
                               rest);
    }
    return rest;
}
static Atom *waits_then(Pl *p, const Caught *c, Atom *more) {
    Atom **goals = pl_raw(&p->scratch, c->wait_count * sizeof(*goals));
    for (size_t i = 0; i < c->wait_count; ++i)
        goals[i] = c->waits[i].goal;
    return pl_atom_list(p, goals, c->wait_count, more);
}
static Atom *with_waits(Pl *p, const Caught *c, Atom *rest) {
    return c && c->wait_count
               ? before_goal(p, control_atom(p, "$wait_again", waits_then(p, c, NULL), NULL), rest)
               : rest;
}
/* The rest INNER of the goal inside the scopes, with what comes behind each of them. */
static Atom *within_scopes(Pl *p, Scopes *all, Atom *call, Atom *inner, PlRest *rest) {
    all->open = pl_variable_frame(p->run.scan, pl_ordered_image(p, call));
    all->replaced = &rest->replaced;
    for (size_t i = all->count; i--;) {
        Caught *c = &all->all[i], *outer = i + 1 < all->count ? c + 1 : NULL;
        read_entry(p, c, all);
        if (!outer)
            rest->output = at_entry(p, all, c, rest->output, true);
        c->after = at_entry(p, all, c, c->after, true);
        c->first = at_entry(p, all, c, c->first, true);
        c->second = at_entry(p, all, c, c->second, true);
        for (size_t j = 0; outer && j < outer->names; ++j) {
            Atom *next = at_entry(p, all, c, outer->met[j], false);
            PUSH_TEMP(outer->becomes, outer->become_count, outer->become_room, next);
        }
        complete_view(p, all, c);
        if (c->wait_count)
            rest->waits = waits_then(p, c, rest->waits);
    }
    Atom *tail = inner;
    for (size_t i = 0; i < all->count; ++i) {
        Caught *c = &all->all[i], *next = i ? c - 1 : NULL;
        tail = in_state(p, all, next, false, tail);
        for (size_t j = c->names; j--;)
            tail = before_goal(p, control_atom(p, "=", c->outside[j], next ? c->becomes[j] : c->met[j]),
                               tail);
        tail = with_waits(p, next, tail);
        if (c->hold_count)
            tail = before_goal(p, control_atom(p, "$wait_no_more",
                                               pl_atom_list(p, c->holds, c->hold_count, NULL), NULL),
                               tail);
        tail = pl_term(p, c->name, tail ? tail : pl_symbol_atom(p, "true"), c->first, c->second);
        if (c->after)
            tail = control_atom(p, ",", tail, c->after);
    }
    const Caught *outermost = &all->all[all->count - 1];
    return with_waits(p, outermost, in_state(p, all, outermost, true, tail));
}
/* TERM with the compounds that REST has built again in place of the old ones. */
Atom *pl_replace_parts(Pl *p, const PlRest *rest, Atom *term) {
    if (!rest->replaced.len)
        return term;
    typedef struct {
        Atom *a, *hole, *image;
        size_t first;
        uint32_t next;
        bool changed;
    } Node;
    Scan *s = p->run.scan;
    PlMap seen = {0};
    Node *nodes = NULL;
    size_t *todo = NULL, *order = NULL, *parts = NULL;
    size_t count = 0, room = 0, n = 0, cap = 0, ordered = 0, order_room = 0, used = 0, most = 0;
    PlMap replaced = rest->replaced;
    /* The arguments of each node, as numbers of nodes, or NOWHERE for one that stays as it is. */
    PUSH_TEMP(nodes, count, room, ((Node){.a = term}));
    PUSH_TEMP(todo, n, cap, 0);
    pl_remember(p, &seen, term, (void *)(uintptr_t)1);
    while (n) {
        size_t at = todo[n - 1];
        Node *t = &nodes[at];
        if (!t->next) {
            t->first = used;
            t->next = 1;
            for (uint32_t i = 0; i < t->a->expr.len; ++i)
                PUSH_TEMP(parts, used, most, NOWHERE);
        }
        if (t->next == t->a->expr.len) {
            PUSH_TEMP(order, ordered, order_room, at);
            --n;
            continue;
        }
        uint32_t i = t->next++;
        Atom *x = pl_scan_resolve(p, t->a->expr.elems[i]);
        Atom *instead = x->kind == ATOM_EXPR ? pl_lookup(&replaced, x) : NULL;
        if (instead)
            x = instead;
        if (x->kind != ATOM_EXPR || !atom_has_vars(x))
            continue;
        void **known = pl_entry(p, &seen, x, NULL);
        if (!*known) {
            *known = (void *)(uintptr_t)(count + 1);
            PUSH_TEMP(todo, n, cap, count);
            PUSH_TEMP(nodes, count, room, ((Node){.a = x}));
        }
        parts[nodes[at].first + i] = (size_t)(uintptr_t)*known - 1;
    }
    bool again;
    do {
        again = false;
        for (size_t k = 0; k < ordered; ++k) {
            Node *t = &nodes[order[k]];
            for (uint32_t i = 1; i < t->a->expr.len && !t->changed; ++i) {
                size_t in = parts[t->first + i];
                if (in != NOWHERE && (nodes[in].changed || pl_lookup(&replaced, pl_scan_resolve(p, t->a->expr.elems[i]))))
                    again = t->changed = true;
            }
        }
    } while (again);
    for (size_t k = 0; k < ordered; ++k) {
        Node *t = &nodes[order[k]];
        t->image = t->a;
        if (!t->changed)
            continue;
        Atom **with = pl_raw(&p->scratch, t->a->expr.len * sizeof(*with));
        for (uint32_t i = 0; i < t->a->expr.len; ++i) {
            size_t at = parts[t->first + i];
            Node *in = at == NOWHERE ? NULL : &nodes[at];
            if (in && !in->image && !in->hole)
                in->hole = pl_new_variable(p, &s->terms, &(PlMade){0});
            with[i] = !in ? t->a->expr.elems[i] : in->image ? in->image : in->hole;
        }
        if (!(t->image = atom_expr(&s->terms, with, t->a->expr.len)))
            pl_exhausted();
        if (t->hole && !pl_meet(p, t->hole, t->image, CETTA_CYCLE_CLOSE))
            pl_exhausted();
    }
    term = nodes[0].image;
    pl_drop(nodes);
    pl_drop(todo);
    pl_drop(order);
    pl_drop(parts);
    return term;
}
static void release_scopes(Scopes *all) {
    for (size_t i = 0; i < all->count; ++i) {
        Caught *c = &all->all[i];
        cetta_var_index_free(&c->index);
        cetta_var_index_free(&c->named);
        void *owned[] = {c->bound, c->met, c->outside, c->becomes, c->waits, c->holds, c->contents,
                         c->parts, c->arguments, c->past.changed};
        for (size_t j = 0; j < sizeof(owned) / sizeof(*owned); ++j)
            pl_drop(owned[j]);
    }
    pl_drop(all->assigned);
    pl_drop(all->all);
}
/* The goal A behind a read of a table that still grows. A cut in it, unless it belongs to the
 * condition of a conditional, would choose among answers that are not all there. */
static Atom *without_cuts(Pl *p, Atom *a) {
    Atom **before = NULL;
    size_t n = 0, room = 0;
    while (pl_has(a, ",", 2)) {
        PUSH_TEMP(before, n, room, without_cuts(p, a->expr.elems[1]));
        a = a->expr.elems[2];
    }
    if (a->kind == ATOM_SYMBOL && atom_is_symbol(a, "!"))
        a = control_atom(p, "$cut_unfinished", NULL, NULL);
    else if (pl_has(a, ";", 2) || pl_has(a, "|", 2)) {
        Atom *left = without_cuts(p, a->expr.elems[1]), *right = without_cuts(p, a->expr.elems[2]);
        if (left != a->expr.elems[1] || right != a->expr.elems[2])
            a = control_atom(p, ";", left, right);
    } else if (pl_has(a, "->", 2) || pl_has(a, "*->", 2)) {
        Atom *then = without_cuts(p, a->expr.elems[2]);
        if (then != a->expr.elems[2])
            a = control_atom(p, pl_has(a, "->", 2) ? "->" : "*->", a->expr.elems[1], then);
    }
    while (n)
        a = control_atom(p, ",", before[--n], a);
    pl_drop(before);
    return a;
}
/* What comes behind G. A collection has dropped what follows a goal that never succeeds. If that
 * one throws, the rest behind its catcher is next, if the producer has entered that. */
static Goal *goal_behind(const Pl *p, const Goal *g) {
    const Handler *h = g->handler;
    bool caught = h && h->finalizer == CATCH_EXCEPTION && h->depth >= pl_producer_depth(p);
    return g->next || !caught ? g->next : h->rest;
}
/* What is left of the clause that the producer runs, up to its answer, as an independent goal
 * that begins when CALL has an answer.
 * A cut or a pending alternative of a conditional cannot be a part of that after their search
 * has ended. A catcher around the read is there again, and so is a limit, whose allowance is
 * one up to the next answer. A cleanup belongs to the first run of its goal, which goes on with
 * the answers known so far. */
bool pl_table_continuation(Pl *p, Atom *call, Goal *after, PlRest *rest) {
    *rest = (PlRest){0};
    Atom *tail = NULL;
    Scopes scopes = {.placed = p->run.scan->placed};
    Handler *h = after->handler;
    for (Goal *g = after;; g = goal_behind(p, g)) {
        for (; g && h != g->handler; h = h->outer) {
            if (!h || h->finalizer != CATCH_EXCEPTION || h->scope->op != CATCH_GOAL)
                goto done;
            Caught c = {.name = "catch", .entry = (const Saved *)h->checkpoint, .wake = h->mark.wake};
            p->names_stay = true;
            if (h->limit == h) {
                c.name = "call_with_inference_limit";
                c.first = h->rest->limit.allowance > INT64_MAX
                              ? pl_symbol_atom(p, "infinite")
                              : pl_integer_atom(p, (int64_t)h->rest->limit.allowance);
                c.second = h->rest->limit.result;
            } else {
                const Code *code = h->scope->compiled.code;
                if (code)
                    complete_frame(p, h->scope);
                c.first = catcher(p, h->scope);
                c.second = code ? caught_part(p, code, code->right, 2, h->scope->compiled.frame, 1000)
                                : h->scope->compiled.syntax->expr.elems[3];
                if (!c.second)
                    goto done;
            }
            PUSH_TEMP(scopes.all, scopes.count, scopes.room, c);
        }
        if (!g || g->op == TABLE_SAVE) {
            rest->output = g ? g->capture : pl_symbol_atom(p, "true");
            rest->scoped = scopes.count != 0;
            rest->goal = scopes.count ? within_scopes(p, &scopes, call, tail, rest)
                                      : tail ? tail : pl_symbol_atom(p, "true");
            break;
        }
        /* The goals of the rest mean the same in any module. */
        if (g->op == SUCCEED || g->op == CLEANUP_EXIT || g->op == DEPTH_RETURN ||
            (g->op == LIMIT_RESULT && scopes.count))
            continue;
        if (g->op == DEPTH_ANSWER && g->cut <= p->run.depth) {
            const Choice *entry = &p->run.choices[g->cut - 1];
            if (!entry->resume || entry->resume->op != RESTORE_ATOMS ||
                entry->resume->next->op != DEPTH_FAILED)
                break;
            uint64_t most = entry->resume->next->limit.allowance;
            p->names_stay = true;
            PUSH_TEMP(scopes.all, scopes.count, scopes.room,
                      ((Caught){.name = "call_with_depth_limit", .entry = (const Saved *)entry->resume,
                                .wake = entry->mark.wake, .second = g->limit.result,
                                .first = pl_size_atom(p, most)}));
            continue;
        }
        /* An entire unentered branch belongs to the suffix. A pending
         * commit in an enclosing branch still stops capture. */
        Atom *part = g->op == FAIL ? pl_symbol_atom(p, "fail") : goal_left(p, g);
        if (!part)
            break;
        Atom **end = scopes.count ? &scopes.all[scopes.count - 1].after : &tail;
        part = without_cuts(p, part);
        *end = *end ? control_atom(p, ",", *end, part) : part;
    }
done:
    p->names_stay = false;
    release_scopes(&scopes);
    return rest->goal != NULL;
}
/* '$commit'(From, To): what the end of a condition does later. Its alternatives have the
 * numbers FROM to TO now, and later ones greater numbers. For *-> TO is -1, and only the
 * "else" goes. */
static Atom *commit_atom(Pl *p, size_t place, bool one) {
    uint64_t made = p->choices_made, from = place < p->run.depth ? p->run.choices[place].number : made + 1;
    return control_atom(p, "$commit", pl_integer_atom(p, (int64_t)from),
                        pl_integer_atom(p, one ? -1 : (int64_t)made));
}
/* The place of the alternative that a goal waiting for the end of a condition decides about. */
static size_t undecided(const Goal *g) {
    return g->op == PRUNE_ELSE                       ? g->cut - 1
           : g->op == COMMIT || g->op == REJECT ? (g->otherwise ? g->cut : SIZE_MAX) : SIZE_MAX;
}
/* What is tried when a construct ends that is still running. */
static bool ends_construct(const Goal *g) {
    return g->op == FINISH_BAG || g->op == TABLE_FINISH || g->op == SCOPE_FAIL ||
           g->op == CLEANUP_FAIL || g->op == CLEANUP_DONE || g->op == UNDETERMINED ||
           g->op == WORK_STEP;
}
/* The condition's own alternatives go, and those that a handler has left for it since then,
 * up to the innermost construct that runs around this call, but for the "else" of a condition
 * that is not decided yet. They fail in their places, on which others count. */
Goal *pl_later_commit(Pl *p, Goal *g, Atom *call) {
    const Atom *a = pl_value(p, call->expr.elems[1]), *b = pl_value(p, call->expr.elems[2]);
    bool known = pl_is_int64(a) && pl_is_int64(b), within = false;
    bool one = known && b->ground.ival < 0;
    uint64_t from = known ? (uint64_t)a->ground.ival : UINT64_MAX, to = known && !one ? (uint64_t)b->ground.ival : 0;
    const Goal *x = g->next;
    for (size_t i = p->run.depth; i-- && p->run.choices[i].number >= from;) {
        Choice *c = &p->run.choices[i];
        bool saved = c->resume->op == RESTORE_ATOMS, own = c->number <= to || (one && c->number == from);
        const Goal *next = saved ? c->resume->next : c->resume;
        while (x && !(undecided(x) <= i))
            x = x->next;
        bool runs = ends_construct(next);
        within |= runs;
        if (runs || (!own && (one || within || (x && undecided(x) == i))))
            continue;
        /* The alternative can be older than all that is made now, and outlive it. */
        p->dead_end = (Goal){.op = RETIRED_RETRY};
        if (saved)
            c->resume->next = &p->dead_end;
        else
            c->resume = &p->dead_end;
    }
    return pl_goal(p, SUCCEED, g->next, g->handler, g->cut);
}
static bool may_unify(Pl *p, Atom *a, Atom *b) {
    Goal *before = save_scan(p, p->run.scan, NULL, false);
    bool matches = meet(p, a, b);
    pl_scan_restore(p, before);
    return matches;
}
/* '$looks_ahead': from now on a shift/1 can come, and looks for its reset/3 also behind a
 * goal that never returns. */
bool pl_look_ahead(Pl *p, const PlCall *call) {
    (void)call;
    return p->looks_ahead = true;
}
Goal *pl_shift_goal(Pl *p, Goal *g, Atom *ball) {
    Atom *yes = control_atom(p, "true", NULL, NULL), *done = NULL;
    Handler *h = g->handler;
    for (Goal *x = g->next; x; x = x->next) {
        for (; h != x->handler; h = h->outer) {
            if (!h || h->finalizer != CATCH_EXCEPTION || h->scope->op != CATCH_GOAL)
                goto none;
            const Code *code = h->scope->compiled.code;
            if (code)
                complete_frame(p, h->scope);
            Atom *recovery = code ? caught_part(p, code, code->right, 2, h->scope->compiled.frame, 1000)
                                  : h->scope->compiled.syntax->expr.elems[3];
            if (!recovery)
                goto failed;
            done = pl_term(p, "catch", done ? done : yes, catcher(p, h->scope), recovery);
        }
        switch (x->op) {
        case SUCCEED: continue;
        case PRUNE_ELSE:
            done = control_atom(p, ",", done ? done : yes, commit_atom(p, x->cut - 1, true));
            continue;
        case CUT:
            if (done)
                done = control_atom(p, "call", control_atom(p, ",", done, control_atom(p, "!", NULL, NULL)), NULL);
            continue;
        case COMMIT: done = control_atom(p, "->", done ? done : yes, commit_atom(p, x->cut, false)); continue;
        case REJECT:
            done = control_atom(p, "->", done ? done : yes, commit_atom(p, x->cut, false)); /* fall through */
        case FAIL:
            done = control_atom(p, ",", done ? done : yes, control_atom(p, "fail", NULL, NULL));
            continue;
        default: break;
        }
        const Code *code = x->op == ENTER_ATOMS ? x->compiled.code : NULL;
        if (code && has(pl_plain_goal(code), "$reset_end", 2)) {
            complete_frame(p, x);
            Term *end = pl_plain_goal(code);
            Atom *wanted = pl_input(p, end, x->compiled.frame, 0);
            Atom *rest = pl_input(p, end, x->compiled.frame, 1);
            if (!may_unify(p, ball, wanted)) {
                done = pl_term(p, "reset", done ? done : yes, wanted, rest);
                continue;
            }
            Atom *goals = pl_atom_list(p, &done, done != NULL, NULL);
            bool ok = meet(p, ball, wanted) &&
                      meet(p, rest, control_atom(p, "call_continuation", goals, NULL));
            return pl_goal(p, ok ? SUCCEED : FAIL, x->next, x->handler, x->cut);
        }
        Atom *t = goal_left(p, x);
        if (!t && p->error)
            goto failed;
        if (!t)
            goto none;
        if (done)
            t = control_atom(p, ",", done, t);
        /* A cut in it concerns all before it, and nothing after it. */
        done = pl_branch(x->op) ? control_atom(p, "call", t, NULL) : t;
    }
none:
    pl_atom_existence(p, "reset", ball);
failed:
    return pl_goal(p, FAIL, NULL, g->handler, g->cut);
}

bool pl_match_catcher(Pl *p, Goal *scope, Atom *ball) {
    Scan *s = p->run.scan;
    Code *code = scope->compiled.code;
    if (!code)
        return meet(p, catcher(p, scope), ball);
    Term *pattern = raw_arg(code->term, 1);
    PlFrame *f = scope->compiled.frame;
    if (code->pattern && !pl_assigns(p) && !atom_has_vars(ball) &&
        !atom_structural_has_rational(ball)) {
        HeadMatch m = {p, s, f, code->pattern - 1, 32};
        for (unsigned i = 0; i < pl_arity(pattern); ++i)
            if (pl_arity(raw_arg(pattern, i)))
                goto full;
        return head_argument(&m, pattern, ball);
    }
full:
    return meet(p, catcher(p, scope), ball);
}

static inline bool clause_frame_fits(Pl *p, const Clause *c) {
    /* A frame is allocated as one object. Repeated source variables
     * require logical slots even when all their equations simplify.
     * They overlap the compiled slots, so take the larger bound. */
    size_t slots = c->slots > c->source_slots ? c->slots : c->source_slots;
    return pl_result_fits(p, cetta_gc_budget_add(p->parked, sizeof(PlFrame)),
                          slots, sizeof(Atom *));
}

/* The first structural equation of a head variable belongs to the
 * head even when the body still uses that variable. When failure can
 * suppress a wake, or an occurs error can be observed, match the
 * entire head in argument order in one step. The ordinary compiled
 * equations still supply the operands, including shared variables. */
static bool enter_with_tests(Pl *p, Scan *s, Goal *g, Clause *c, Atom *const *args) {
    PlFrame *f = pl_raw(&s->terms, sizeof(*f) + (size_t)c->slots * sizeof(Atom *));
    *f = (PlFrame){.parent = s->frames, .origin = c, .count = c->slots};
    memset(f->slots, 0, c->slots * sizeof(*f->slots));
    for (unsigned i = 0; i < pl_arity(c->head); ++i) {
        Term *t = raw_arg(c->head, i);
        if (pl_tag(t) == VARIABLE && !f->slots[pl_variable_id(t)])
            f->slots[pl_variable_id(t)] = pl_settle(p, args[i]);
    }
    /* A compound argument can introduce variables of its own. Only
     * the initial run supplied by the caller already has an age. */
    while (f->inherited < c->head_slots && f->slots[f->inherited])
        ++f->inherited;
    pl_complete_slots(s, f);
    HeadMatch m = {p, s, f, 0, 32, true};
    Code *code = c->code, *end = NULL;
    if (code->op == BOTH && code->right->op == REST_END) {
        end = code->right;
        code = code->left;
    }
    unsigned tests = c->entry_tests;
    for (unsigned i = 0; i < pl_arity(c->head); ++i) {
        Term *t = raw_arg(c->head, i);
        if (!head_argument(&m, t, args[i]))
            return false;
        if (!tests || pl_tag(t) != VARIABLE)
            continue;
        Term *eq = code->op == BOTH ? code->left->term : code->term;
        assert(has(eq, "=", 2) && pl_tag(raw_arg(eq, 0)) == VARIABLE);
        if (pl_variable_id(raw_arg(eq, 0)) != pl_variable_id(t))
            continue;
        if (!head_argument(&m, raw_arg(eq, 1), args[i]))
            return false;
        --tests;
        code = code->op == BOTH ? code->right : NULL;
    }
    assert(!tests);
    s->frames = f;
    Goal *rest = g->next;
    if (observe_frame(p, f))
        rest = observe_entry(p, f, rest, g->cut);
    if (end)
        rest = pl_shared_code(p, end, f, rest, g->cut);
    p->run.todo = code ? pl_shared_code(p, code, f, rest, g->cut) : rest;
    return true;
}

/* One caller slot per distinct variable needs no equality test.
 * Only the additional body variables then require a fresh frame.
 * Other heads supply the body slots as the matcher visits each input. */
static bool enter_rule(Pl *p, Scan *s, Goal *g, Clause *c, Atom *const *args) {
    if (p->run.tracing)
        pl_trace_clause(p, g->next, c);
    size_t n = c->slots;
    bool fact = c->code == &p->fact;
    if ((c->source_slots || (n && (!fact || !c->distinct_variables))) && !clause_frame_fits(p, c))
        return false;
    if (c->entry_tests && (p->cycles == CETTA_CYCLE_REPORT || pl_waits(p)))
        return enter_with_tests(p, s, g, c, args);
    if (c->distinct_variables) {
        p->run.todo = open_body(p, s, c, args, g->next, g->cut);
        return true;
    }
    bool assigns = pl_assigns(p);
    if (fact && !n && (c->datalog || !assigns)) {
        /* Consuming equal scalar fields never needs a constructor or
         * a binding. Only materialize the unexamined suffix. */
        unsigned i = 0;
        if (assigns || !pl_kept_atom(c->head)) {
            for (; i < c->owner->arity; ++i) {
                Atom *a = args[i];
                Term *field = raw_arg(c->head, i);
                int direct = scalar_head(p, field, a);
                if (direct < 0)
                    break;
                if (!direct)
                    return false;
            }
            if (i == c->owner->arity)
                return true;
        }
        Atom *head = assigns ? NULL : pl_clause_head(p, c, &s->terms);
        for (; i < c->owner->arity; ++i)
            if (!meet(p, args[i], head ? head->expr.elems[i + 1]
                                       : pl_frame_atom(p, &s->terms, raw_arg(c->head, i), NULL)))
                return false;
        return true;
    }
    PlFrame *frame = pl_raw(&s->terms, sizeof(*frame) + n * sizeof(Atom *));
    *frame = (PlFrame){.parent = s->frames, .origin = c,
                       .count = c->head_slots, .inherited = c->head_slots};
    HeadMatch m = {p, s, frame, 0, 32, assigns};
    if (m.unordered) {
        /* A variable that is first met as an argument of the head itself is
         * that of the call, which is older than what the head builds. One
         * that is met before within a term belongs to that term. */
        memset(frame->slots, 0, frame->count * sizeof(*frame->slots));
        uint32_t met = 0;
        for (unsigned i = 0; i < pl_arity(c->head); ++i) {
            Term *t = raw_arg(c->head, i);
            uint32_t end = pl_tag(t) == VARIABLE ? pl_variable_id(t) + 1
                                                 : pl_template_slot_limit(t, c->head_slots);
            if (pl_tag(t) == VARIABLE && end > met)
                frame->slots[end - 1] = pl_settle(p, args[i]);
            met = end > met ? end : met;
        }
    }
    for (unsigned i = 0; i < pl_arity(c->head); ++i)
        if (!head_argument(&m, raw_arg(c->head, i), args[i]))
            return false;
    head_slots(&m, frame->count);
    body_slots(p, s, c, c->code, frame);
    s->frames = frame;
    p->run.todo = pl_shared_code(p, c->code, frame, g->next, g->cut);
    return true;
}

/* Whether VALUE is an instance of PATTERN. Only the variables of the pattern
 * get values. One that has a value already stands for that very term, and so
 * does a part of the pattern that comes again. */
static bool instance(Pl *p, PlFrame *f, Term *pattern, Atom *value) {
    typedef struct {
        Term *pattern;
        Atom *value;
    } Pair;
    enum { SMALL = 64 }; /* no need to look for parts that come again */
    Scan *s = p->run.scan;
    ArenaMark saved = arena_mark(&p->scratch);
    PlMap seen = {0};
    Pair local[16], *todo = local;
    size_t n = 1, cap = 16, parts = 0;
    bool same = true;
    local[0] = (Pair){pattern, value};
    while (same && n) {
        Pair next = todo[--n];
        Term *t = next.pattern;
        if (pl_tag(t) == VARIABLE) {
            Atom **known = &f->slots[pl_variable_id(t)];
            if (*known)
                same = pl_identical(p, *known, next.value);
            else
                *known = pl_settle(p, next.value);
            continue;
        }
        Atom *v = pl_scan_resolve(p, next.value);
        unsigned arity = pl_arity(t);
        if (v->kind == ATOM_VAR)
            same = false;
        else if (v == pl_kept_atom(t))
            continue;
        else if (!arity) {
            int direct = scalar_head(p, t, v);
            same = direct >= 0        ? direct
                   : pl_is_nil(p, t) ? cetta_term_is_nil(v, s->constructors)
                                     : pl_identical(p, pl_frame_atom(p, &s->terms, t, f), v);
        } else {
            uint64_t use = ++parts > SMALL ? pl_template_use(t) : PL_TEMPLATE_OPEN;
            if (use == PL_TEMPLATE_GROUND) {
                same = pl_identical(p, pl_frame_atom(p, &s->terms, t, f), v);
                continue;
            }
            if (use == PL_TEMPLATE_SHARED) {
                void **known = pl_entry(p, &seen, t, NULL);
                if (*known) {
                    same = pl_identical(p, *known, v);
                    continue;
                }
                *known = v;
            }
            if (atom_is_rational_value(v))
                v = pl_open_term(s, v);
            same = v->kind == ATOM_EXPR && v->expr.len == arity + 1u;
            SymbolId name = same ? atom_symbol_current_id(v->expr.elems[0]) : SYMBOL_ID_NONE;
            same = same && (name == p->lists.cell ? pl_name(t) == p->list_cons
                                                  : name == name_symbol(p, t));
            for (unsigned i = same ? arity : 0; i; --i) {
                if (n == cap)
                    todo = pl_spill(todo, local, &cap, sizeof(*todo));
                todo[n++] = (Pair){raw_arg(t, i - 1), v->expr.elems[i]};
            }
        }
    }
    if (todo != local)
        pl_drop(todo);
    arena_reset(&p->scratch, saved);
    return same;
}
/* The frame of rule C for a call that has the form it asks for, or NULL. */
static PlFrame *matched(Pl *p, const Clause *c, Atom *const *args) {
    Scan *s = p->run.scan;
    PlFrame *f = pl_raw(&s->terms, sizeof(*f) + (size_t)c->slots * sizeof(Atom *));
    *f = (PlFrame){.parent = s->frames, .origin = c,
                       .count = c->head_slots, .inherited = c->head_slots};
    memset(f->slots, 0, c->head_slots * sizeof(*f->slots));
    const Term *pattern = pl_pattern(c);
    for (unsigned i = 0; i < pl_arity(pattern); ++i) {
        Term *x = raw_arg(c->head, i), *form = raw_arg(pattern, i);
        if (!instance(p, f, x, args[i]) || (form != x && !instance(p, f, form, args[i])))
            return NULL;
    }
    return f;
}
/* No rule fits a call. As in SWI-Prolog the error names a module only if it
 * is another one than user. */
static bool no_rule(Pl *p, const Pred *pred, Atom *const *args) {
    Atom *goal = pred->arity ? pl_term_of(p, pred->name, args, pred->arity)
                             : pl_symbol_atom(p, pred->name);
    if (pred->module)
        goal = pl_term(p, ":", pl_symbol_atom(p, pred->module), goal);
    Term *formal = binary(p, "existence_error", atom(p, "matching_rule"), pl_fault_culprit(p, goal));
    p->error = binary(p, "error", formal,
                      binary(p, "context", pl_owner_indicator(p, pred), variable(p)));
    return false;
}
/* The first rule takes a call whose head has it as an instance and whose guard
 * succeeds. Until then nothing has happened to the call, so the next rule
 * needs no alternative, unless a guard does more than look. */
static bool rule_step(Pl *p, Scan *s, Goal *g) {
    Invocation *call = g->invocation;
    bool numbered = pl_assigns(p);
    ChoicePoint before = numbered ? search_context_save(&s->search) : (ChoicePoint){0};
    uint32_t placed = s->placed;
    for (Clause *c; (c = pl_take(p, &call->cursor));) {
        if (!clause_frame_fits(p, c))
            return false;
        PlTemporary built = pl_temporary(s);
        PlFrame *f = matched(p, c, call->inputs);
        Code *code = c->rule->chosen;
        if (f && code) {
            for (Code *at = c->code; f && at != code; at = at->right)
                if (at->left->op != CUT && at->left->op != SUCCEED &&
                    !pl_run_direct(p, at->left, f)) {
                    if (p->error)
                        return false;
                    f = NULL;
                }
        } else if (f) {
            code = c->code;
            /* A numbered program can have used a variable of the call. */
            if (numbered) {
                search_context_rollback(&s->search, before);
                s->placed = placed;
            }
            pl_choice(p, g);
            if (numbered)
                f = matched(p, c, call->inputs);
        }
        if (f) {
            body_slots(p, s, c, code, f);
            s->frames = f;
            if (p->run.tracing)
                pl_trace_clause(p, g->next, c);
            p->run.todo = pl_shared_code(p, code, f, g->next, g->cut);
            return true;
        }
        if (numbered) {
            search_context_rollback(&s->search, before);
            s->placed = placed;
        }
        pl_release_temporary(s, built);
    }
    return no_rule(p, call->rules, call->inputs);
}

static Atom *fill_output(Pl *p, Build *b, Atom *tail) {
    Arena *pool = &p->run.scan->terms;
    Atom *node = b->pending->source;
    unsigned field = b->rule->child;
    Atom *head = node->expr.elems[0];
    AtomExprHead layout;
    atom_expr_head_init(&layout, head);
    for (Output *out = b->pending; out; out = out->parent) {
        Atom *src = out->source;
        if (src->expr.len == 3) {
            Atom **v = src->expr.elems;
            tail = atom_expr_headed3(pool, &layout, head, field == 1 ? tail : v[1],
                                     field == 2 ? tail : v[2]);
        } else {
            Atom *result = atom_expr_builder_begin(pool, src->expr.len);
            if (!result)
                pl_exhausted();
            memcpy(result->expr.elems, src->expr.elems, src->expr.len * sizeof(Atom *));
            result->expr.elems[field] = tail;
            tail = atom_expr_builder_finish(pool, result);
        }
        if (!tail)
            pl_exhausted();
    }
    return tail;
}

static void descend(Pl *p, Goal *g, Build *b, Atom *source) {
    Output *out = pl_raw(&p->run.scan->terms, sizeof(*out));
    *out = (Output){b->pending, source};
    b->pending = out;
    b->args[b->rule->input] = source->expr.elems[b->rule->child];
    p->run.todo = g;
}

static bool known_output(Clause *c, unsigned last) {
    if (!c->slots)
        return true;
    Term *result = raw_arg(c->head, last);
    if (pl_tag(result) == VARIABLE)
        for (unsigned i = 0; i < last; ++i)
            if (raw_arg(c->head, i) == result)
                return true;
    return false;
}

bool pl_build_step(Pl *p, Goal *g, int64_t *budget) {
    Scan *s = p->run.scan;
    Build *b = g->build;
    Atom *source = b->args[b->rule->input];
    Atom *parent = b->pending->source;
    while (source->kind == ATOM_EXPR && source->expr.len == parent->expr.len &&
           atom_symbol_current_id(source->expr.elems[0]) == atom_symbol_current_id(parent->expr.elems[0])) {
        /* The same rule applies again. A descent has no effects or
         * choices. Keep one continuation for the whole run, charging
         * the next reduction only when it can start. */
        descend(p, g, b, source);
        if (!*budget || p->run.delays.service)
            return true;
        pl_charge_step(p, budget);
        p->run.todo = g->next;
        source = b->args[b->rule->input];
    }
    Pred *pred = b->rule->owner;
    unsigned last = pred->arity - 1;
    Cursor cursor;
    pl_atom_inputs(p, pred, b->args, &cursor);
    Cursor probe = cursor;
    Clause *c = pl_take(p, &probe);
    if (!c)
        return false;
    /* A sole fact supplying a known input closes the output directly.
     * General clauses get a fresh variable at the remaining hole. */
    if (!probe.exact && !probe.wild && c->code == &p->fact && known_output(c, last)) {
        if (!clause_frame_fits(p, c))
            return false;
        PlFrame *f = pl_raw(&s->terms, sizeof(*f) + (size_t)c->slots * sizeof(Atom *));
        *f = (PlFrame){.count = c->slots};
        HeadMatch m = {p, s, f, 0, 32};
        for (unsigned i = 0; i < last; ++i)
            if (!head_argument(&m, raw_arg(c->head, i), b->args[i]))
                return false;
        Atom *tail = pl_frame_atom(p, &s->terms, raw_arg(c->head, last), f);
        return meet(p, b->destination, fill_output(p, b, tail));
    }
    PlFrame *f = pl_raw(&s->terms, sizeof(*f) + sizeof(Atom *));
    *f = (PlFrame){.parent = s->frames, .count = 1};
    pl_fresh_slots(s, f, 0);
    s->frames = f;
    Atom *hole = b->args[last] = pl_settle(p, f->slots[0]);
    if (!meet(p, b->destination, fill_output(p, b, hole)))
        return false;
    return pl_scan_step(p, selected_inputs(p, pred, b->args, cursor, g->next));
}

static bool start_output(Pl *p, Goal *g, Clause *c, Atom *const *args) {
    unsigned n = c->owner->arity;
    Atom *inputs[PL_INPUT_LIMIT];
    if (n > PL_INPUT_LIMIT || !pl_unique_constructor(c))
        return false;
    Atom *output = args[n - 1];
    const Atom *open = pl_scan_resolve(p, output);
    if (output->kind != ATOM_VAR || open->kind != ATOM_VAR || pl_is_awaited(p, open))
        return false;
    for (unsigned i = 0; i + 1 < n; i++) {
        Atom *a = args[i];
        if (a->kind == ATOM_VAR)
            a = (Atom *)pl_scan_resolve(p, a);
        if (atom_has_vars(a) || atom_structural_has_rational(a))
            return false;
        inputs[i] = a;
    }
    Atom *source = inputs[c->input];
    Term *pattern = raw_arg(c->head, c->input);
    /* The output has the constructor of the input. If the program assigns its
     * arguments, each one needs a place. */
    if (pl_assigned(p, pl_name(pattern), pl_arity(pattern)))
        return false;
    if (source->kind != ATOM_EXPR || source->expr.len != pl_arity(pattern) + 1 ||
        pl_symbol_spelling(p, atom_symbol_current_id(source->expr.elems[0])) != pl_name(pattern))
        return false;
    Build *b = pl_raw(&p->run.scan->terms, sizeof(*b) + n * sizeof(Atom *));
    b->rule = c;
    b->pending = NULL;
    b->destination = output;
    memcpy(b->args, inputs, (n - 1) * sizeof(Atom *));
    b->args[n - 1] = NULL;
    Goal *next = pl_goal(p, BUILD_OUTPUT, g->next, p->run.step_handler, g->cut);
    next->build = b;
    descend(p, next, b, source);
    return true;
}

/* Observe the next candidate without resuming the call or advancing
 * its generation-pinned cursor. Top-level scans own their cursor. */
Clause *pl_choice_clause(const Pl *p, const Goal *g) {
    if (!g || g->op != MATCH_ATOMS)
        return NULL;
    const Scan *s = p->run.scan;
    if (!g->invocation && (!s->pred || !s->indexed))
        return NULL;
    Cursor cursor = g->invocation ? g->invocation->cursor : s->cursor;
    return pl_take(p, &cursor);
}

/* A retry holds the inputs of the call, independently of the clause
 * that may answer next. Inspecting it must leave the cursor in place. */
const Pred *pl_choice_owner(const Goal *g) {
    if (!g || g->op != MATCH_ATOMS || !g->invocation)
        return NULL;
    const Invocation *call = g->invocation;
    const Link *next = call->cursor.exact ? call->cursor.exact : call->cursor.wild;
    return call->rules ? call->rules : next ? next->clause->owner : NULL;
}
Atom *pl_choice_call(Pl *p, const Goal *g) {
    Arena *pool = &p->run.scan->terms;
    if (g->op == RETRY_BUILTIN) {
        Atom *call = g->retry.data;
        const PlSignature *signature = g->retry.signature;
        /* Enumerated answers can occupy a private final field. */
        if (signature && is_listed(&(PlCall){.signature = signature, .atom = call}))
            return pl_require_atom(atom_expr(pool, call->expr.elems, signature->arity + 1));
        return call;
    }
    const Pred *pred = pl_choice_owner(g);
    if (!pred)
        return NULL;
    if (!pred->arity)
        return pl_symbol_atom(p, pred->name);
    Atom *term = atom_expr_builder_begin(pool, pred->arity + 1);
    if (!term)
        pl_exhausted();
    term->expr.elems[0] = pl_symbol_atom(p, pred->name);
    const FirstCall *first = first_call(g);
    for (unsigned i = 0; i < pred->arity; ++i) {
        Atom *value = g->invocation->inputs[i];
        if (!value && first) {
            uint32_t slot = pl_variable_id(raw_arg(g->term, i));
            if (slot < first->frame->count)
                value = first->frame->slots[slot];
        }
        term->expr.elems[i + 1] = value ? value : pl_symbol_atom(p, "<garbage_collected>");
    }
    return pl_require_atom(atom_expr_builder_finish(pool, term));
}

bool pl_scan_step(Pl *p, Goal *g) {
    Scan *s = p->run.scan;
    Invocation *call = g->invocation;
    if (call && call->rules)
        return rule_step(p, s, g);
    if (call) {
        Clause *c = pl_take(p, &call->cursor);
        while (c && test_refuses(p, c, call->inputs))
            c = pl_take(p, &call->cursor);
        if (!c)
            return false;
        bool more = another(p, &call->cursor, call->inputs, true);
        if (g->term) {
            FirstCall *r = (FirstCall *)call;
            if (!c->slots && c->code == &p->fact) {
                if (more)
                    pl_choice(p, g);
                return supply_locals(p, c, g->term, r->frame, r->args);
            }
            /* A later clause may be open or have a body. Give its
             * outputs real identities before the next checkpoint. */
            pl_fresh_slots(s, r->frame, r->given);
            for (unsigned i = 0; i < pl_arity(g->term); ++i)
                if (!r->args[i])
                    r->args[i] = r->frame->slots[pl_variable_id(raw_arg(g->term, i))];
            g->term = NULL;
        }
        if (g->next && !c->slots && c->code == &p->fact && !pl_assigns(p) &&
            pl_project_fact(p, g, call->inputs, c, more))
            return true;
        if (more)
            pl_choice(p, g);
        else if (c->child && !p->debug && !c->owner->enclosed && start_output(p, g, c, call->inputs))
            return true;
        retry_head(p, c->owner);
        return enter_rule(p, s, g, c, call->inputs);
    }
    if (!s->pred) {
        Atom *goal = s->goal;
        return pl_apply_term(p, symbol_bytes(p->symbols, atom_symbol_current_id(goal->expr.elems[0])),
                             goal->expr.len - 1, s->primitive, goal->expr.elems + 1);
    }
    if (s->index) {
        close_locals(s);
        s->answer = NULL;
        search_context_rollback(&s->search, s->base.point);
    }
    Atom *head;
    if (s->indexed) {
        Clause *clause = pl_take(p, &s->cursor);
        if (!clause)
            return false;
        ++s->index;
        if (another(p, &s->cursor, s->inputs, true))
            pl_choice(p, g);
        if (clause->slots || pl_assigns(p)) {
            /* There is no following goal in a top-level fact scan.
             * Its fresh values remain in the answer until retry. */
            PlFrame *caller = s->frames;
            retry_head(p, clause->owner);
            bool ok = enter_rule(p, s, g, clause, s->inputs);
            s->frames = caller;
            return ok;
        }
        head = pl_clause_head(p, clause, &s->terms);
    } else {
        if (s->index >= s->count)
            return false;
        size_t at = s->index++;
        head = p->heads->heads[s->positions[at]];
        if (s->index < s->count)
            pl_choice(p, g);
    }
    if (atom_has_vars(head)) {
        Atom *instance = cetta_instantiate_frame_syntax(&s->terms, head);
        if (!instance)
            pl_exhausted();
        return meet_head(p, s->inputs, instance, NULL);
    }
    BindingsBuilder *bb = search_context_builder(&s->search);
    if (!s->goal)
        return meet_head(p, s->inputs, head,
                         s->projection->kind == ATOM_VAR ? s->projection : NULL);
    if (s->positional && s->pred->arity) {
        CettaFrameIdentity frame = var_epoch_suffix(s->goal->expr.elems[1]->var_id);
        if (match_atoms_epoch_positional_linear_builder(head, s->goal, bb, &s->terms, frame))
            return true;
        search_context_rollback(&s->search, s->base.point);
    }
    /* A flat predicate call can add its bindings directly. A compound
     * pattern still uses directional graph matching against the fact. */
    bool flat = true;
    for (unsigned i = 1; i <= s->pred->arity && flat; i++)
        flat = s->goal->expr.elems[i]->kind != ATOM_EXPR;
    if (flat)
        return meet(p, s->goal, head);
    CettaTermMatch images;
    CettaTermMatchPair pair = {s->goal, head};
    CettaTermMatchStatus status = term_graph_match_compounds(
        &s->terms, &pair, 1, CETTA_TERM_MATCH_FORWARD, s->constructors, s->equal, &images);
    if (status == CETTA_TERM_MATCH_MISMATCH)
        return false;
    if (status != CETTA_TERM_MATCH_OK)
        pl_exhausted();
    /* This top-level fact has no body or caller continuation. A
     * variable projection can take its image straight from the
     * matcher until retry releases the current answer. */
    if (s->projection->kind == ATOM_VAR) {
        for (uint32_t i = 0; i < images.count; i++)
            if (var_id_eq(s->projection->var_id, images.variables[i]->var_id)) {
                s->answer = images.values[i];
                break;
            }
        return true;
    }
    for (uint32_t i = 0; i < images.count; i++)
        if (!bindings_builder_add_var_fresh(bb, images.variables[i], images.values[i]))
            pl_exhausted();
    return true;
}

typedef struct {
    SymbolTable *source;
    CettaVarMap fresh;
} Publication;
static Atom *fresh(Arena *pool, Atom *var, uint32_t ordinal, void *ctx) {
    (void)var;
    (void)ordinal;
    (void)ctx;
    return atom_var_with_id(pool, "_", fresh_var_id());
}
static Atom *publish_leaf(Arena *pool, Atom *value, void *ctx) {
    Publication *out = ctx;
    if (value->kind == ATOM_VAR)
        return cetta_var_map_get_or_add(&out->fresh, pool, value, fresh, NULL);
    if (value->kind == ATOM_SYMBOL) {
        SymbolId id = symbol_try_intern_bytes(
            g_symbols, (const uint8_t *)symbol_bytes(out->source, atom_symbol_current_id(value)),
            symbol_len(out->source, atom_symbol_current_id(value)));
        return id ? atom_symbol_id(pool, id) : NULL;
    }
    return atom_deep_copy(pool, value);
}
void pl_scan_readout(Pl *p) {
    Scan *s = p->run.scan;
    if (s->printed) {
        /* The final answer shares its variable names with earlier
         * writes of this proof, even after moving a live activation. */
        pl_output_term(p, s->projection, s->projection, true);
        return;
    }
    if (s->marked) {
        pl_observe_term(p, s->projection, s->projection);
        return;
    }
    Atom *value = s->answer ? s->answer : s->projection;
    if (value->kind == ATOM_VAR)
        value = (Atom *)pl_scan_resolve(p, value);
    if (value->kind == ATOM_VAR)
        return;
    if (!atom_has_vars(value)) {
        pl_publish_variables(p, value);
        return;
    }
    ArenaMark mark = arena_mark(&s->terms);
    value = bindings_apply_graph(&s->search.bindings.current, &s->terms, value);
    if (!value)
        pl_exhausted();
    pl_publish_variables(p, value);
    arena_reset(&s->terms, mark);
}
static Atom *publish(Pl *p, Atom *value, Arena *dst) {
    Atom *answer = NULL;
    const CettaTermGraphRef *ref = NULL;
    Atom *const *params;
    uint32_t count;
    if (value && atom_structural_has_rational(value) &&
        (p->symbols != g_symbols || !term_graph_value_node(value, &ref, &params, &count) ||
         !term_graph_infinite(ref->graph, ref->node))) {
        answer = pl_transport_graph(p, value, dst);
    } else if (value && p->symbols == g_symbols && !atom_has_vars(value)) {
        answer = atom_deep_copy(dst, value);
    } else if (value) {
        Publication out = {.source = p->symbols};
        answer = atom_deep_copy_mapped(dst, value, publish_leaf, &out);
        cetta_var_map_free(&out.fresh);
    }
    return answer;
}
Atom *pl_scan_answer(Pl *p, Arena *dst) {
    Scan *s = p->run.scan;
    if (s->answer)
        return publish(p, s->answer, dst);
    ArenaMark mark = arena_mark(&s->terms);
    CettaTermDomainScope scope = {0};
    if (p->symbols != g_symbols && !cetta_term_domain_enter(p->domain, &scope))
        return NULL;
    Atom *value = bindings_apply_graph(&s->search.bindings.current, &s->terms, s->projection);
    if (value && s->marked && cetta_cycle_marked(value))
        value = cetta_unify_graph(&s->search, s->projection, s->constructors);
    cetta_term_domain_leave(&scope);
    Atom *answer = publish(p, value, dst);
    arena_reset(&s->terms, mark);
    return answer;
}
