#include "activation.h"
#include <assert.h>
#include <pthread.h>

/* A logical lock belongs to a resumable execution. A pthread mutex cannot
 * itself be held across suspension and release on a different worker.
 * Sessions in the same term domain share the interned name. A registry
 * entry exists only for the lifetime of the protected choice. */
struct PlScope {
    struct PlScope *next;
    Pl *owner;
    Arena *worker;
    Name lock;
    size_t start;
    struct PlOutput *output;
    Atom *call;
};
static pthread_mutex_t registry = PTHREAD_MUTEX_INITIALIZER;
static struct PlScope *locks;

static Name scope_name(Pl *p, const Goal *marker) {
    return pl_symbol_spelling(p, marker->cleanup.scope->call->expr.elems[0]->sym_id);
}
/* The first argument of the call. IMAGE says which variables it holds. */
static Term *subject(Pl *p, const Goal *marker, PlImage *image) {
    *image = pl_image(p, marker->cleanup.scope->call->expr.elems[1]);
    return image->goal;
}
bool pl_enter_scope(Pl *p, Goal *marker, Atom *call) {
    struct PlScope *s = pl_alloc(p->heap, sizeof(*s));
    s->call = call;
    marker->cleanup.scope = s;
    Name name = scope_name(p, marker);
    PlImage image;
    Term *x = *name == 'w' ? subject(p, marker, &image) : NULL;
    if (!strcmp(name, "with_output_to"))
        return pl_begin_output(p, x, marker, &s->output);
    pl_choice(p, marker);
    if (!x) {
        s->start = p->journal.count;
        ++p->journal.depth;
        return true;
    }
    s->owner = p;
    s->worker = p->local;
    s->lock = pl_name(x);
    pthread_mutex_lock(&registry);
    for (struct PlScope *i = locks; i; i = i->next) {
        if ((i->owner != p || i->worker != p->local) &&
            i->owner->domain == p->domain && i->lock == s->lock) {
            pthread_mutex_unlock(&registry);
            --p->run.depth;
            return false;
        }
    }
    s->next = locks;
    locks = s;
    pthread_mutex_unlock(&registry);
    return true;
}

/* Hand over the text that a scope has collected, if it collects any. */
bool pl_deliver_output(Pl *p, Goal *marker) {
    struct PlScope *s = marker->cleanup.scope;
    if (!s->output)
        return true;
    PlImage image = {0};
    Term *sink = subject(p, marker, &image);
    return pl_collected(p, s->output, sink) && pl_return_image(p, &image);
}
void pl_leave_scope(Pl *p, Goal *marker, bool success) {
    struct PlScope *s = marker->cleanup.scope;
    if (s->output) {
        pl_end_output(p, s->output);
        return;
    }
    if (!s->lock) {
        pl_end_transaction(p, s->start, success && strcmp(scope_name(p, marker), "snapshot"));
        return;
    }
    pthread_mutex_lock(&registry);
    struct PlScope **link = &locks;
    while (*link != s) {
        assert(*link);
        link = &(*link)->next;
    }
    *link = s->next;
    pthread_mutex_unlock(&registry);
}

/* A collection takes a scope along with its MARKER, which has just been
 * copied. The first argument of the call is all that is read again. */
Atom **pl_move_scope(Goal *marker, Arena *pool) {
    struct PlScope *s = pl_raw(pool, sizeof(*s));
    *s = *marker->cleanup.scope;
    marker->cleanup.scope = s;
    return &s->call;
}
/* From now on the scope of TO has the lock of that of FROM. */
void pl_scope_moved(const Goal *from, const Goal *to) {
    struct PlScope *old = from->cleanup.scope, *s = to->cleanup.scope;
    if (!s->lock)
        return;
    pthread_mutex_lock(&registry);
    struct PlScope **link = &locks;
    while (*link != old)
        link = &(*link)->next;
    s->next = old->next;
    *link = s;
    pthread_mutex_unlock(&registry);
}

/* CALL is the call that opened a scope. */
PlProtected pl_protected_by(const Goal *marker, Atom **call) {
    if (marker->op != SCOPE_FAIL)
        return PL_CLEANUP;
    const struct PlScope *s = marker->cleanup.scope;
    *call = s->call;
    return s->output ? PL_OUTPUT : s->lock ? PL_MUTEX : PL_TRANSACTION;
}

/* A flag key observes the principal functor. The previous scalar must
 * remain a value in the query even after subsequent assignments. */
typedef struct PlFlag {
    struct PlFlag *next;
    Tag tag;
    Name name;
    int64_t number;
    Term *value;
} Flag;

bool pl_update_flag(Pl *p, Term *t) {
    Term *key = arg(t, 0);
    Tag tag = pl_tag(key);
    if (tag != FUNCTOR && tag != INTEGER && tag != PL_NIL)
        return pl_type(p, "key", key);
    Name name = tag == FUNCTOR ? pl_name(key) : NULL;
    int64_t number = tag == INTEGER ? pl_i64(key) : pl_arity(key);
    Flag *entry = p->flags;
    while (entry && (entry->tag != tag || entry->name != name || entry->number != number))
        entry = entry->next;
    Term *old = entry ? pl_copy(p, p->heap, entry->value, false) : integer(p, 0);
    if (!unify(p, arg(t, 1), old))
        return false;
    Term *value = arg(t, 2);
    if (!is_atom(value)) {
        Term *result = variable(p);
        if (!pl_compute(p, result, value))
            return false;
        value = deref(result);
        if (pl_tag(value) == PL_BIGINT)
            return pl_flag_overflow(p, value);
    }
    if (!entry) {
        entry = pl_alloc(&p->db, sizeof(*entry));
        *entry = (Flag){p->flags, tag, name, number, pl_alloc(&p->db, sizeof(Term))};
        p->flags = entry;
    }
    pl_replace_scalar(entry->value, value);
    return true;
}
