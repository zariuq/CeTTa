#include "internal.h"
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
};
static pthread_mutex_t registry = PTHREAD_MUTEX_INITIALIZER;
static struct PlScope *locks;

bool pl_enter_scope(Pl *p, Term *call, Goal *marker) {
    struct PlScope *s = pl_alloc(p->heap, sizeof(*s));
    marker->cleanup.scope = s;
    if (has(call, "with_output_to", 2))
        return pl_begin_output(p, arg(call, 0), marker, &s->output);
    pl_choice(p, marker);
    if (!has(call, "with_mutex", 2)) {
        s->start = p->journal.count;
        ++p->journal.depth;
        return true;
    }
    s->owner = p;
    s->worker = p->local;
    s->lock = pl_name(arg(call, 0));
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

bool pl_leave_scope(Pl *p, Goal *marker, bool success) {
    struct PlScope *s = marker->cleanup.scope;
    if (s->output)
        return pl_end_output(p, s->output, arg(marker->term, 0), success);
    if (!s->lock) {
        pl_end_transaction(p, s->start, success && !has(marker->term, "snapshot", 1));
        return true;
    }
    pthread_mutex_lock(&registry);
    struct PlScope **link = &locks;
    while (*link != s) {
        assert(*link);
        link = &(*link)->next;
    }
    *link = s->next;
    pthread_mutex_unlock(&registry);
    return true;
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
        if (!pl_arithmetic(p, binary(p, "is", result, value), NULL))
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
