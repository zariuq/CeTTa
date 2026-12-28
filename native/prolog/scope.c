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
    double alarm, earlier;
};
static pthread_mutex_t registry = PTHREAD_MUTEX_INITIALIZER;
static struct PlScope *locks;

static Name scope_name(Pl *p, const Goal *marker) {
    return pl_symbol_spelling(p, atom_symbol_current_id(marker->cleanup.scope->call->expr.elems[0]));
}
/* The first argument of the call. */
static Atom *subject(Pl *p, const Goal *marker) {
    return pl_value(p, marker->cleanup.scope->call->expr.elems[1]);
}
/* The usual first-answer scope owns the alarm. This makes its lifetime
 * follow the continuation, even on a different worker after a pause. */
bool pl_time_limit(Pl *p, const PlCall *call) {
    double seconds;
    if (!pl_float_argument(p, call->args[1], "number", &seconds))
        return false;
    if (!(seconds > 0))
        return pl_atom_domain(p, "positive_time", call->args[1]);
    Atom *ball = pl_own_image(p, pl_ordered_image(p, call->args[2]));
    Goal *g = call->goal;
    Goal *start = pl_goal(p, SCOPE_BEGIN, g->next, g->handler, g->cut);
    start->cleanup.call = pl_term(p, "$with_time_limit", call->args[0],
                                  pl_float_atom(p, seconds), ball);
    p->run.asked = start;
    return true;
}
static void arm_alarm(Pl *p, struct PlScope *s) {
    s->earlier = p->run.deadline;
    if (s->alarm > 0 && (!s->earlier || s->alarm < s->earlier))
        p->run.deadline = s->alarm;
}
/* A timeout can be caught inside the timed goal. Remove that one
 * alarm and update just the scopes that inherited its deadline. */
Atom *pl_expired_alarm(Pl *p) {
    struct PlScope *inner = NULL;
    for (Goal *m = p->run.cleanup; m; m = m->cleanup.outer) {
        if (m->op != SCOPE_FAIL || !m->cleanup.scope->alarm)
            continue;
        struct PlScope *s = m->cleanup.scope;
        if (s->alarm == p->run.deadline) {
            p->run.deadline = s->earlier;
            s->alarm = -1;
            while (inner) {
                struct PlScope *nested = inner;
                inner = nested->next;
                nested->next = NULL;
                arm_alarm(p, nested);
            }
            return subject(p, m);
        }
        s->next = inner;
        inner = s;
    }
    abort();
}
bool pl_enter_scope(Pl *p, Goal *marker, Atom *call) {
    struct PlScope *s = pl_alloc(p->heap, sizeof(*s));
    s->call = call;
    marker->cleanup.scope = s;
    Name name = scope_name(p, marker);
    if (!strcmp(name, "with_output_to"))
        return pl_begin_output(p, subject(p, marker), marker, &s->output);
    if (!strcmp(name, "$with_time_limit")) {
        s->call = pl_term(p, name, pl_part(p, call, 2));
        pl_choice(p, marker);
        s->alarm = pl_seconds() + pl_part(p, call, 1)->ground.fval;
        arm_alarm(p, s);
        return true;
    }
    pl_choice(p, marker);
    if (*name != 'w') {
        s->start = p->journal.count;
        ++p->journal.depth;
        return true;
    }
    s->owner = p;
    s->worker = p->local;
    s->lock = pl_symbol_spelling(p, atom_symbol_current_id(subject(p, marker)));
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
    return !s->output || pl_collected(p, s->output, subject(p, marker));
}
void pl_leave_scope(Pl *p, Goal *marker, bool success) {
    struct PlScope *s = marker->cleanup.scope;
    if (s->alarm) {
        p->run.deadline = s->earlier;
        return;
    }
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
    return s->alarm ? PL_TIMER : s->output ? PL_OUTPUT : s->lock ? PL_MUTEX : PL_TRANSACTION;
}

/* A flag belongs to an integer, or to the name and the arity of its key. */
typedef struct PlFlag {
    struct PlFlag *next; /* the one before it */
    Tag tag; /* of the key */
    SymbolId name;
    int64_t number;
    Atom value; /* an atom, or a number of one machine word */
} Flag;
bool pl_flag(Pl *p, const PlCall *call) {
    Scan *s = p->run.scan;
    Atom *key = pl_value(p, call->args[0]);
    Flag wanted = {.tag = pl_constructor_category(s, key)};
    if (key->kind == ATOM_EXPR && pl_is_compound(s, key)) {
        wanted.name = atom_symbol_current_id(key->expr.elems[0]);
        wanted.number = key->expr.len - 1;
    } else if (key->kind == ATOM_SYMBOL)
        wanted.name = atom_symbol_current_id(key);
    else if (wanted.tag == INTEGER)
        wanted.number = key->ground.ival;
    else if (wanted.tag != PL_NIL)
        return pl_atom_type(p, "key", key);
    Flag *entry = p->flags;
    while (entry && (entry->tag != wanted.tag || entry->name != wanted.name || entry->number != wanted.number))
        entry = entry->next;
    /* What the query has of the value remains when the flag changes. */
    Atom *old = !entry                            ? pl_integer_atom(p, 0)
                : entry->value.kind == ATOM_SYMBOL ? atom_symbol_canonical(atom_symbol_current_id(&entry->value))
                : pl_is_int64(&entry->value)       ? pl_integer_atom(p, entry->value.ground.ival)
                                                   : atom_float(&s->terms, entry->value.ground.fval);
    if (!old)
        pl_exhausted();
    if (!meet(p, call->args[1], old))
        return false;
    Atom *value = pl_value(p, call->args[2]);
    if (value->kind != ATOM_SYMBOL) {
        value = pl_evaluated(p, value);
        if (!value)
            return false;
        if (pl_is_bigint(value))
            return pl_unrepresentable(p, "int64_t", value);
        if (value->ground.gkind == GV_RATIONAL)
            return pl_atom_type(p, "flag_value", value);
    }
    if (!entry) {
        entry = pl_alloc(&p->db, sizeof(*entry));
        *entry = wanted;
        entry->next = p->flags;
        p->flags = entry;
    }
    entry->value = *value;
    return true;
}
/* '$current_flag'(-Key): each key once, with variables as its arguments. */
bool pl_flag_keys(Pl *p, const PlCall *call) {
    PlAnswers found = {0};
    PlMade made = {0};
    for (const Flag *f = p->flags; f; f = f->next) {
        Atom *key;
        if (f->tag == INTEGER)
            key = pl_integer_atom(p, f->number);
        else if (f->tag == PL_NIL)
            key = pl_atom_list(p, NULL, 0, NULL);
        else {
            key = pl_general(p, pl_symbol_spelling(p, f->name), (unsigned)f->number, &made);
            if (f->tag == PL_NULLARY && !f->number)
                key = pl_nullary_atom(&p->run.scan->terms, key);
        }
        pl_answer(p, call, &found, key, NULL, NULL);
    }
    return pl_answers(p, call, &found);
}
