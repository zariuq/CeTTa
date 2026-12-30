#include "activation.h"
#include "streams.h"
#include "space.h"
#include "space_order.h"
#include <assert.h>
#include <math.h>
#include <time.h>

/* A queue Space owns the order and multiplicity. Its rows name reusable
 * slots, so the term universe need not keep every message ever written.
 * Each occupied slot holds one independent answer with its constraints.
 * Serials increase across reuse. A suspended take can only consume the
 * occurrence it actually matched. */
typedef struct {
    PlMessage packet;
    uint64_t serial;
    uint32_t key;
    size_t next;
} Message;

typedef struct PlMailbox {
    struct PlMailbox *next;
    SymbolId alias;
    PlResourceRef *reference;
    uint64_t id, posted;
    bool attached, sealed;
    struct PlMailbox *sibling, **previous; /* replies with the same producer */
    size_t limit;
    PlWaiters readers, writers;
    Space *order;
    CettaOrder by_key;
    size_t skipped;
    Message *messages;
    size_t count, capacity, vacant;
    size_t owners;
} Mailbox;

static size_t display(const void *item, char *out, size_t cap) {
    return (size_t)snprintf(out, cap, "<message_queue>(0x%" PRIx64 ")", ((const PlOpaque *)item)->id);
}
static Atom *inspect(const void *item, Arena *a) {
    (void)item;
    return atom_symbol(a, "PrologMessageQueue");
}
static size_t bytes(const void *item) {
    (void)item;
    return sizeof(PlResourceRef);
}
static const CettaStructuralClass queue_type = {
    "PrologMessageQueue", pl_opaque_retain, pl_opaque_release, pl_opaque_equal,
    pl_opaque_order, pl_opaque_hash, display, inspect, bytes
};

bool pl_is_mailbox(const Atom *a) {
    return atom_is_structural(a) && cetta_structural_class(a->ground.ptr) == &queue_type;
}
static bool queue_handle(Pl *p, const PlCall *call) {
    return pl_is_mailbox(pl_value(p, call->args[0]));
}
static size_t size(const Mailbox *q) {
    return q->order ? space_length64(q->order) : 0;
}
/* Only a private reply channel has a single publisher. A posted
 * request can still be in the target's inbox when it exits. Wake the
 * receiver even then. Already published messages remain readable. */
static void unwatch(Mailbox *q) {
    if (q->previous) {
        *q->previous = q->sibling;
        if (q->sibling)
            q->sibling->previous = q->previous;
        q->previous = NULL;
        q->sibling = NULL;
    }
}

bool pl_expect_reply(Pl *p, PlTask *t, Atom *arg) {
    Atom *id = pl_value(p, arg);
    if (!pl_is_mailbox(id))
        return pl_atom_type(p, "message_queue", id);
    PlResourceRef *r = id->ground.ptr;
    Mailbox *q = r->box;
    if (r->is.space != pl_space_identity(p) || !q || q->sealed)
        return pl_atom_existence(p, "message_queue", id);
    if (q->attached || q->previous || q->posted)
        return pl_atom_permission(p, "use", "message_queue", id);
    if (t) {
        q->sibling = t->replies;
        if (q->sibling)
            q->sibling->previous = &q->sibling;
        q->previous = &t->replies;
        t->replies = q;
    }
    return true;
}

void pl_end_replies(PlTask *t) {
    while (t->replies) {
        Mailbox *q = t->replies;
        unwatch(q);
        q->sealed = true;
        pl_work_notify(&q->readers);
        pl_work_notify(&q->writers);
    }
}

static void discard(Mailbox *q) {
    unwatch(q);
    if (q->reference)
        q->reference->box = NULL;
    cetta_order_free(&q->by_key);
    pl_work_notify(&q->readers);
    pl_work_notify(&q->writers);
    if (q->order) {
        space_free(q->order);
        free(q->order);
    }
    for (size_t i = 0; i < q->count; ++i)
        pl_release_message(&q->messages[i].packet);
    free(q->messages);
    if (q->reference)
        pl_opaque_release(q->reference);
    free(q);
}
void pl_free_mailboxes(Pl *p) {
    while (p->mailboxes) {
        Mailbox *q = p->mailboxes;
        p->mailboxes = q->next;
        discard(q);
    }
}
/* A pending packet holds its value and all restrictions together.
 * The backing slot can be reused as soon as the packet is consumed. */
void pl_visit_packets(Pl *p, void (*visit)(void *, Atom *), void *context) {
    for (Mailbox *q = p->mailboxes; q; q = q->next)
        for (size_t i = 0; i < q->count; ++i) {
            PlMessage *m = &q->messages[i].packet;
            if (m->storage)
                visit(context, m->value.term);
        }
    for (PlTask *t = p->tasks; t; t = t->next) {
        if (t->request.storage)
            visit(context, t->request.value.term);
        if (t->delivery.storage)
            visit(context, t->delivery.value.term);
        if (t->exception.storage && t->exception.value.term)
            visit(context, t->exception.value.term);
        for (PlPosted *post = t->signals.first; post; post = post->next)
            visit(context, post->message.value.term);
        for (PlPosted *block = t->signals.blocked; block; block = block->next)
            visit(context, block->message.value.term);
    }
    for (PlPosted *post = p->main_signals.first; post; post = post->next)
        visit(context, post->message.value.term);
    for (PlPosted *block = p->main_signals.blocked; block; block = block->next)
        visit(context, block->message.value.term);
}
/* Registration contributes one hold. Subtract other holds only when the
 * source is an exclusively owned arena that we can actually enumerate.
 * Every unclassified hold is therefore a root. The same edges are used
 * in both passes, including a message sent to a retained query itself. */
typedef struct {
    uint64_t space;
    bool tracing;
    PlResourceRef *todo;
} Census;

static void mark_resource(Census *c, PlResourceRef *ref) {
    if (!ref->live) {
        ref->live = true;
        ref->pending = c->todo;
        c->todo = ref;
    }
}

static void visit_owner(void *context, void *owner, void (*release)(void *)) {
    if (release != pl_opaque_release)
        return;
    Census *c = context;
    PlOpaque *id = owner;
    if (id->space != c->space || (id->type != &queue_type && id->type != &pl_task_type))
        return;
    PlResourceRef *ref = owner;
    if (id->type == &queue_type ? !ref->box : !ref->task)
        return;
    if (c->tracing)
        mark_resource(c, ref);
    else
        ++ref->internal;
}

static void message_edges(Census *c, const PlMessage *m) {
    if (m->storage && m->storage->shares == 1)
        arena_visit_retained_owners(&m->storage->arena, visit_owner, c);
}

static void queue_edges(Census *c, const Mailbox *q) {
    if (q && q->owners)
        for (size_t i = 0; i < q->count; ++i)
            message_edges(c, &q->messages[i].packet);
}
static void task_edges(Census *c, const PlTask *t) {
    pl_flag_owners(t->options.local_flags, visit_owner, c);
    message_edges(c, &t->request);
    message_edges(c, &t->delivery);
    message_edges(c, &t->exception);
    for (PlPosted *post = t->signals.first; post; post = post->next)
        message_edges(c, &post->message);
    for (PlPosted *block = t->signals.blocked; block; block = block->next)
        message_edges(c, &block->message);
    queue_edges(c, t->mailbox);
    /* While running, the saved state in the slot is the caller's. */
    if (!t->busy && t->job)
        pl_job_owners(t->job, visit_owner, c);
}

static void prepare(PlResourceRef *ref) {
    if (ref) {
        ref->internal = 1;
        ref->live = false;
    }
}
static void roots(Census *c, PlResourceRef *ref, bool protected) {
    if (ref && (protected ||
        atomic_load_explicit(&ref->is.holds, memory_order_acquire) != ref->internal))
        mark_resource(c, ref);
}
static bool subscribed(const Mailbox *q) {
    return q && (q->writers.count || q->readers.count);
}

static void trace(Pl *p, bool cleanup) {
    Census c = {.space = pl_space_identity(p)};
    for (Mailbox *q = p->mailboxes; q; q = q->next)
        prepare(q->reference);
    for (PlTask *t = p->tasks; t; t = t->next)
        prepare(t->reference);
    for (Mailbox *q = p->mailboxes; q; q = q->next)
        if (q->reference)
            queue_edges(&c, q);
    for (PlTask *t = p->tasks; t; t = t->next)
        if (t->reference)
            task_edges(&c, t);
    for (Mailbox *q = p->mailboxes; q; q = q->next)
        roots(&c, q->reference, subscribed(q));
    for (PlTask *t = p->tasks; t; t = t->next)
        roots(&c, t->reference, t->alias != SYMBOL_ID_NONE || (t->thread && t->status == PL_PENDING) ||
                                t->busy || t->waiters.count || subscribed(t->mailbox) ||
                                (!cleanup && pl_job_cleanup(t->job)));
    c.tracing = true;
    while (c.todo) {
        PlResourceRef *ref = c.todo;
        c.todo = ref->pending;
        ref->pending = NULL;
        if (ref->is.type == &queue_type)
            queue_edges(&c, ref->box);
        else
            task_edges(&c, ref->task);
    }
}

/* A cleanup may publish another handle or change the directory.
 * Run it at a query boundary, never during a moving collection. Repeat
 * the census before acting on any previous observation of liveness. */
void pl_collect_resources(Pl *p, bool cleanup) {
    if (p->collecting_resources)
        return;
    p->collecting_resources = true;
    uint64_t before = p->last_task;
    for (;;) {
        trace(p, cleanup);
        PlTask *close = NULL;
        if (cleanup)
            for (PlTask *t = p->tasks; t; t = t->next)
                if (t->reference && !t->reference->live && pl_job_cleanup(t->job)) {
                    close = t;
                    break;
                }
        if (!close)
            break;
        if (close->id > before)
            cleanup = false;
        else
            pl_destroy_task(p, close);
    }
    p->resource_credit = 0;
    for (PlTask *t = p->tasks, *next; t; t = next) {
        next = t->next;
        if (t->reference && !t->reference->live)
            pl_destroy_task(p, t);
        else
            ++p->resource_credit;
    }
    for (Mailbox **slot = &p->mailboxes; *slot;) {
        Mailbox *q = *slot;
        if (q->reference && !q->reference->live) {
            *slot = q->next;
            discard(q);
        } else {
            ++p->resource_credit;
            slot = &q->next;
        }
    }
    if (p->mutexes)
        pl_collect_mutexes(p);
    if (p->handles)
        pl_collect_handles(p);
    p->collecting_resources = false;
}

/* Backtracking can discard handles without growing the term stack.
 * Revisit old handles after as many creations as the last survivors. */
void pl_resource_creation(Pl *p, PlBlobType type) {
    pl_count_blob(p, type, 1);
    if (!p->resource_credit)
        pl_collect_resources(p, true);
    else
        --p->resource_credit;
}
static Mailbox *new_mailbox(Pl *p, SymbolId alias, PlResourceRef *ref, size_t limit) {
    if (p->last_mailbox == INT64_MAX)
        pl_exhausted();
    Mailbox *q = calloc(1, sizeof(*q));
    if (!q)
        pl_exhausted();
    q->id = ++p->last_mailbox;
    cetta_order_init(&q->by_key);
    q->alias = alias;
    q->limit = limit;
    if (ref) {
        pl_opaque_retain(ref);
        ref->box = q;
        q->reference = ref;
    }
    q->next = p->mailboxes;
    return p->mailboxes = q;
}

static Mailbox *find(Pl *p, Atom *arg, bool report) {
    Atom *x = pl_value(p, arg);
    bool number = pl_is_int64(x) && x->ground.ival == 1;
    bool attached = number || pl_has(x, "main", 0);
    if (attached && !report)
        return NULL;
    if (!attached && p->tasks) {
        PlTask *t = pl_thread(p, x, false);
        if (t && report && t->status == PL_PENDING) {
            if (!t->mailbox) {
                t->mailbox = new_mailbox(p, SYMBOL_ID_NONE, NULL, 0);
                t->mailbox->attached = true;
            }
            return t->mailbox;
        }
    }
    if (attached || x->kind == ATOM_SYMBOL) {
        SymbolId name = number ? atom_symbol_register_id(pl_symbol_atom(p, "main")) : atom_symbol_register_id(x);
        for (Mailbox *q = p->mailboxes; q; q = q->next)
            if (q->alias == name)
                return q;
        if (attached) {
            Mailbox *q = new_mailbox(p, name, NULL, 0);
            q->attached = true;
            return q;
        }
    } else if (pl_is_mailbox(x)) {
        const PlResourceRef *ref = x->ground.ptr;
        if (ref->is.space == pl_space_identity(p) && ref->box)
            return ref->box;
    } else {
        if (report)
            pl_atom_type(p, pl_is_int64(x) && x->ground.ival > 0 ? "thread" : "message_queue", x);
        return NULL;
    }
    if (report)
        pl_atom_existence(p, "message_queue", arg);
    return NULL;
}
bool pl_queue_name(Pl *p, Atom *name) {
    return pl_has(name, "main", 0) || find(p, name, false);
}
static bool queue_exists(Pl *p, const PlCall *call) {
    return find(p, call->args[0], false) != NULL;
}
static bool max_size(Pl *p, Atom *x, size_t *n) {
    if (!pl_is_int64(x))
        return pl_atom_type(p, "integer", x);
    if (x->ground.ival < 0)
        return pl_atom_domain(p, "not_less_than_zero", x);
    *n = (size_t)x->ground.ival;
    return true;
}
static bool create(Pl *p, const PlCall *call) {
    Atom *name = pl_value(p, call->args[0]), *alias = NULL;
    size_t limit = 0;
    if (call->signature->arity == 2) {
        PlListWalk options = pl_walk_list(call->args[1]);
        Atom *opt;
        Name key;
        for (Atom *x; (x = pl_next_option(p, &options, &opt, &key));) {
            if (!strcmp(key, "alias")) {
                if (x->kind != ATOM_SYMBOL)
                    return pl_atom_type(p, "atom", x);
                alias = x;
            } else if (!strcmp(key, "max_size") && !max_size(p, x, &limit))
                return false;
        }
        if (p->error)
            return false;
    }
    if (name->kind != ATOM_VAR) {
        if (alias && (name->kind != ATOM_SYMBOL || atom_symbol_register_id(alias) != atom_symbol_register_id(name)))
            return pl_atom_type(p, "variable", name);
        if (name->kind != ATOM_SYMBOL)
            return pl_atom_type(p, "message_queue", name);
        alias = name;
    }
    pl_resource_creation(p, PL_QUEUE_BLOB);
    if (alias && (pl_queue_name(p, alias) || pl_thread(p, alias, false) || pl_task(p, alias, false)))
        return pl_atom_permission(p, "create", "message_queue", alias);
    Atom *out = alias ? alias : pl_opaque_atom(p, &p->run.scan->terms, &queue_type,
                                              sizeof(PlResourceRef), p->last_mailbox + 1);
    if (!meet(p, name, out))
        return false;
    new_mailbox(p, alias ? atom_symbol_register_id(alias) : SYMBOL_ID_NONE, alias ? NULL : out->ground.ptr, limit);
    return true;
}
static bool destroy(Pl *p, const PlCall *call) {
    Mailbox *q = find(p, call->args[0], true);
    if (!q)
        return false;
    if (q->attached)
        return pl_atom_permission(p, "destroy", "message_queue", call->args[0]);
    pl_detach_mailbox(p, q);
    return true;
}
void pl_detach_mailbox(Pl *p, Mailbox *q) {
    Mailbox **slot = &p->mailboxes;
    while (*slot != q)
        slot = &(*slot)->next;
    *slot = q->next;
    discard(q);
}
static bool change(Pl *p, const PlCall *call) {
    Mailbox *q = find(p, call->args[0], true);
    Atom *property = pl_value(p, call->args[1]);
    if (!q)
        return false;
    if (property->kind == ATOM_VAR)
        return pl_instantiation(p);
    if (!pl_has(property, "max_size", 1))
        return pl_atom_domain(p, "message_queue_property", property);
    if (!max_size(p, pl_part(p, property, 0), &q->limit))
        return false;
    if (!q->limit || size(q) < q->limit)
        pl_work_notify(&q->writers);
    return true;
}

static bool properties(Pl *p, const PlCall *call) {
    Atom *arg = pl_value(p, call->args[0]), *key = pl_value(p, call->args[1]);
    bool all = arg->kind == ATOM_VAR;
    Mailbox *q = all ? p->mailboxes : find(p, arg, true);
    if (p->error)
        return false;
    if (key->kind != ATOM_VAR && !pl_has(key, "alias", 1) && !pl_has(key, "size", 1) &&
        !pl_has(key, "max_size", 1) && !pl_has(key, "waiting", 1))
        return pl_atom_domain(p, "message_queue_property", key);
    PlAnswers rows = {0};
    for (; q; q = all ? q->next : NULL) {
        if (all && q->attached)
            continue;
        Atom *name = !all ? arg : q->reference
                           ? pl_require_atom(atom_structural(&p->run.scan->terms, q->reference))
                           : pl_name_atom(p, q->alias);
        if (q->attached && (key->kind == ATOM_VAR ||
            (pl_has(key, "alias", 1) && pl_part(p, key, 0)->kind == ATOM_VAR))) {
            /* An attached queue has no independent alias. SWI reports
             * an open field when enumerating its properties. */
            Atom *alias = pl_general(p, "alias", 1, &(PlMade){0});
            pl_answer(p, call, &rows, name, alias, NULL);
        } else if (!q->reference && !q->attached)
            pl_answer(p, call, &rows, name, pl_term(p, "alias", name), NULL);
        pl_answer(p, call, &rows, name, pl_term(p, "size", pl_integer_atom(p, size(q))), NULL);
        if (q->limit)
            pl_answer(p, call, &rows, name, pl_term(p, "max_size", pl_integer_atom(p, q->limit)), NULL);
        if (q->readers.count)
            pl_answer(p, call, &rows, name, pl_term(p, "waiting", pl_integer_atom(p, q->readers.count)), NULL);
    }
    return pl_answers(p, call, &rows);
}

/* Resolve the name once. Rebinding an alias cannot transfer a suspended
 * receive to a different queue. Relative time becomes one deadline, so
 * waking and trying again does not renew the timeout. */
static bool access_queue(Pl *p, const PlCall *call) {
    double span = INFINITY, absolute = INFINITY;
    unsigned arity = call->signature->arity;
    PlListWalk options = arity == 3 ? pl_walk_list(call->args[2]) : (PlListWalk){0};
    Atom *opt;
    Name key;
    for (Atom *x; arity == 3 && (x = pl_next_option(p, &options, &opt, &key));) {
        if (!strcmp(key, "timeout") || !strcmp(key, "deadline")) {
            double *value = *key == 't' ? &span : &absolute;
            if (!pl_float_argument(p, x, "float", value))
                return false;
        } else if (!strcmp(key, "signals") && pl_truth(x) < 0) {
            double v;
            if (x->kind == ATOM_VAR)
                return pl_instantiation(p);
            if (!pl_is_number(x) || !pl_float_argument(p, x, "float", &v) || !(v >= 0))
                return pl_atom_domain(p, "signal_option", x);
        }
    }
    if (p->error || !(span >= 0))
        return false;
    if (isfinite(absolute)) {
        struct timespec now;
        clock_gettime(CLOCK_REALTIME, &now);
        double left = absolute - ((double)now.tv_sec + (double)now.tv_nsec / 1e9);
        if (!(left > 0))
            return false;
        if (left < span)
            span = left;
    }
    Atom *name = arity == 1 ? pl_thread_self(p) : call->args[0];
    Atom *term = call->args[arity == 1 ? 0 : 1];
    Mailbox *q = find(p, name, true);
    if (!q)
        return false;
    double end = span == 0 ? 0 : isfinite(span) ? pl_seconds() + span : -1;
    Atom *keyed = pl_term(p, "$mailbox", name, pl_integer_atom(p, q->id),
                          pl_float_atom(p, end), pl_integer_atom(p, arity));
    Atom *action = call->signature->variant ? pl_term(p, "$queue_send", keyed, term)
                    : pl_term(p, "$queue_receive", keyed, pl_integer_atom(p, 0), term);
    return pl_replace_call(p, call, action);
}

static Mailbox *ticket(Pl *p, Atom *arg, double *until) {
    Atom *x = pl_value(p, arg);
    if (pl_has(x, "$mailbox", 4)) {
        Atom *id = pl_part(p, x, 1), *end = pl_part(p, x, 2), *arity = pl_part(p, x, 3);
        if (pl_is_int64(id) && pl_is_float(end) && pl_is_int64(arity) &&
            arity->ground.ival >= 1 && arity->ground.ival <= 3) {
            p->context = !strcmp(p->context, "$queue_send")
                             ? "thread_send_message" : "thread_get_message";
            p->context_arity = (unsigned)arity->ground.ival;
            Atom *name = pl_part(p, x, 0);
            Mailbox *q = find(p, name, true);
            if (q && ((uint64_t)id->ground.ival != q->id ||
                      (q->sealed && (!size(q) || !strcmp(p->context, "thread_send_message"))))) {
                pl_atom_existence(p, "message_queue", name);
                return NULL;
            }
            if (until)
                *until = end->ground.fval < 0 ? INFINITY : end->ground.fval;
            return q;
        }
    }
    pl_atom_type(p, "message_queue", arg);
    return NULL;
}

static void open_order(Pl *p, Mailbox *q) {
    Space *order = calloc(1, sizeof(*order));
    if (!order)
        pl_exhausted();
    if (!space_try_init_with_universe(order, cetta_term_domain_universe(p->domain))) {
        free(order);
        pl_exhausted();
    }
    order->kind = SPACE_KIND_QUEUE;
    space_set_strict(order, true);
    q->order = order;
}

/* Secondary order on live slots. The key can rule out a message but
 * cannot accept one. If the index has no room, ordinary selection
 * still visits the same candidates in the queue's original order. */
static int compare(uint32_t a, uint64_t i, uint32_t b, uint64_t j) {
    return a == b ? (i > j) - (i < j) : (a > b) - (a < b);
}
static bool compare_slots(void *context, uint32_t i, uint32_t j, int *out) {
    Mailbox *q = context;
    const Message *a = &q->messages[i], *b = &q->messages[j];
    *out = compare(a->key, a->serial, b->key, b->serial);
    return true;
}
static bool index_slot(Mailbox *q, size_t i) {
    if (i < CETTA_ORDER_NONE && cetta_order_insert(&q->by_key, (uint32_t)i, compare_slots, q))
        return true;
    cetta_order_free(&q->by_key);
    return false;
}
typedef struct {
    Mailbox *queue;
    uint32_t key;
    uint64_t first;
} Probe;
static bool compare_probe(void *context, uint32_t i, int *out) {
    const Probe *probe = context;
    const Message *m = &probe->queue->messages[i];
    *out = compare(m->key, m->serial, probe->key, probe->first);
    return true;
}
static Message *first_key(Mailbox *q, uint32_t key, uint64_t cursor) {
    Probe probe = {q, key, cursor + 1};
    uint32_t i;
    if (!cetta_order_lower_bound(&q->by_key, compare_probe, &probe, &i) ||
        i == CETTA_ORDER_NONE || q->messages[i].key != key)
        return NULL;
    return &q->messages[i];
}

static bool send_message(Pl *p, const PlCall *call) {
    double until;
    Mailbox *q = ticket(p, call->args[0], &until);
    if (!q || (call->goal->asked && pl_seconds() >= until))
        return false;
    if (q->limit && size(q) >= q->limit)
        return pl_work_wait(p, call, &q->writers, until);
    if (!q->order)
        open_order(p, q);
    if (q->posted == INT64_MAX || q->count == INT64_MAX)
        pl_exhausted();
    size_t i = q->vacant ? q->vacant - 1 : q->count;
    if (i == q->capacity)
        q->messages = pl_grow(q->messages, &q->capacity, sizeof(Message), false);
    AtomId slot = tu_intern_int(cetta_term_domain_universe(p->domain), (int64_t)i);
    if (slot == CETTA_ATOM_ID_NONE)
        pl_exhausted();
    uint32_t key = pl_value_key(p, pl_value(p, call->args[1]));
    PlMessage packet = pl_message(p, call->args[1]);
    if (!space_add_atom_ids_batch(q->order, &slot, 1)) {
        pl_release_message(&packet);
        pl_exhausted();
    }
    if (q->vacant)
        q->vacant = q->messages[i].next;
    else
        ++q->count;
    q->messages[i] = (Message){.packet = packet, .serial = ++q->posted, .key = key};
    if (packet.storage->arena.retained_owners)
        ++q->owners;
    if (q->by_key.count)
        index_slot(q, i);
    pl_work_notify(&q->readers);
    return true;
}

static Message *message(Pl *p, Mailbox *q, size_t rank) {
    AtomId slot = space_get_atom_id_at64(q->order, rank);
    if (slot == CETTA_ATOM_ID_NONE)
        pl_exhausted();
    size_t i = (size_t)tu_int(cetta_term_domain_universe(p->domain), slot);
    assert(i < q->count && q->messages[i].packet.storage);
    return &q->messages[i];
}

/* First remaining occurrence after a cursor. In the absence of holes
 * the distance between two serials is their rank difference. */
static size_t after(Pl *p, Mailbox *q, uint64_t cursor) {
    size_t n = size(q);
    if (!n)
        return 0;
    uint64_t first = message(p, q, 0)->serial;
    if (first > cursor)
        return 0;
    size_t low = 1, high = n;
    uint64_t guess = cursor - first + 1;
    if (guess < n) {
        if (message(p, q, (size_t)guess)->serial == cursor + 1)
            return (size_t)guess;
        high = (size_t)guess;
    }
    while (low < high) {
        size_t mid = low + (high - low) / 2;
        if (message(p, q, mid)->serial <= cursor)
            low = mid + 1;
        else
            high = mid;
    }
    return low;
}
static bool serial_number(Pl *p, Atom *arg, uint64_t *n) {
    Atom *x = pl_value(p, arg);
    if (!pl_is_int64(x))
        return pl_atom_type(p, "integer", x);
    if (x->ground.ival < 0)
        return pl_atom_domain(p, "not_less_than_zero", x);
    *n = (uint64_t)x->ground.ival;
    return true;
}
static bool available(Pl *p, const PlCall *call) {
    double until;
    Mailbox *q = ticket(p, call->args[0], &until);
    uint64_t seen = 0;
    if (!q || !serial_number(p, call->args[1], &seen))
        return false;
    if ((seen || call->goal->asked) && pl_seconds() >= until)
        return false;
    size_t n = size(q);
    if (n && message(p, q, n - 1)->serial > seen)
        return meet(p, call->args[2], pl_integer_atom(p, q->posted));
    if (q->sealed)
        return false;
    return pl_work_wait(p, call, &q->readers, until);
}

/* Build only after a queue's worth of skipped messages. A sequence of
 * plain FIFO operations needs no ordered index. */
static Message *candidate(Pl *p, Mailbox *q, uint64_t from, uint32_t key) {
    size_t n = size(q);
    for (size_t i = after(p, q, from); i < n; ++i) {
        Message *m = message(p, q, i);
        if (!key || !m->key || m->key == key)
            return m;
        if (!q->by_key.count && ++q->skipped >= n) {
            q->skipped = 0;
            for (size_t j = 0; j < q->count; ++j)
                if (q->messages[j].packet.storage && !index_slot(q, j))
                    break;
        }
        if (q->by_key.count) {
            Message *exact = first_key(q, key, from), *open = first_key(q, 0, from);
            return !open || (exact && exact->serial < open->serial) ? exact : open;
        }
    }
    return NULL;
}

/* Retry through the ordinary choice stack. A failed attribute wake
 * rolls back the trial as well as the variables in the message. */
static bool offer(Pl *p, const PlCall *call) {
    unsigned arity = call->signature->arity;
    bool peek = arity <= 2;
    Mailbox *q = peek ? find(p, arity == 1 ? pl_thread_self(p) : call->args[0], true)
                      : ticket(p, call->args[0], NULL);
    if (!q)
        return false;
    uint64_t from = call->position, last = q->posted;
    if (!peek && ((!from && !serial_number(p, call->args[1], &from)) ||
                  !serial_number(p, call->args[2], &last)))
        return false;
    Atom *pattern = call->args[peek ? arity - 1 : 3];
    Message *m = candidate(p, q, from, pl_value_key(p, pl_value(p, pattern)));
    if (!m || m->serial > last)
        return false;
    size_t depth = p->run.depth;
    if (m->serial < last)
        pl_further(p, call, m->serial);
    if (!meet(p, pattern, pl_restore_term(p, &m->packet.value)))
        return false;
    if (!peek)
        return meet(p, call->args[4], pl_integer_atom(p, m->serial));
    /* Peek commits to the first structural unification. */
    pl_prune(p, depth);
    return true;
}

static bool take(Pl *p, const PlCall *call) {
    Mailbox *q = ticket(p, call->args[0], NULL);
    uint64_t serial = 0;
    if (!q || !serial_number(p, call->args[1], &serial) || !serial)
        return false;
    CettaIndex at = after(p, q, serial - 1);
    if (at == size(q))
        return false;
    Message *m = message(p, q, at);
    if (m->serial != serial)
        return false;
    if (!space_erase_position(q->order, at))
        pl_exhausted();
    if (q->by_key.count)
        cetta_order_remove(&q->by_key, (uint32_t)(m - q->messages));
    if (!size(q))
        q->skipped = 0;
    if (m->packet.storage->arena.retained_owners)
        --q->owners;
    pl_release_message(&m->packet);
    *m = (Message){.next = q->vacant};
    q->vacant = (size_t)(m - q->messages) + 1;
    pl_work_notify(&q->writers);
    return true;
}

const PlSignature pl_queue_operations[] = {
    {"message_queue_create", 1, PL_COMMAND, .holds = create},
    {"message_queue_create", 2, PL_COMMAND, .holds = create},
    {"message_queue_destroy", 1, PL_COMMAND, .holds = destroy},
    {"message_queue_property", 2, PL_ANSWERS, .holds = properties},
    {"message_queue_set", 2, PL_COMMAND, .holds = change},
    {"is_message_queue", 1, PL_COMMAND, .holds = queue_exists},
    {"thread_peek_message", 1, PL_ANSWERS, .holds = offer},
    {"thread_peek_message", 2, PL_ANSWERS, .holds = offer},
    {"$queue_handle", 1, PL_COMMAND, .holds = queue_handle},
    {"thread_send_message", 2, PL_PAUSES, .holds = access_queue, .variant = 1},
    {"thread_send_message", 3, PL_PAUSES, .holds = access_queue, .variant = 1},
    {"thread_get_message", 1, PL_PAUSES, .holds = access_queue},
    {"thread_get_message", 2, PL_PAUSES, .holds = access_queue},
    {"thread_get_message", 3, PL_PAUSES, .holds = access_queue},
    {"$queue_send", 2, PL_PAUSES, .holds = send_message},
    {"$queue_range", 3, PL_PAUSES, .holds = available},
    {"$queue_item", 5, PL_ANSWERS, .holds = offer},
    {"$queue_take", 2, PL_COMMAND, .holds = take},
    {0}};
