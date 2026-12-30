#include "activation.h"

/* A scope keeps its view in the search. An explicit handle can survive
 * that search, including in a saved term or a message. The session owns
 * the views. A copy of a closed handle still names the same object. */
typedef struct PlSavedView {
    PlOpaque is;
    struct PlSavedView *next;
    Snapshot *view;
    uint64_t owner;
    size_t depth;
} SavedView;

static size_t display(const void *item, char *out, size_t cap) {
    const SavedView *r = item;
    return (size_t)snprintf(out, cap, "<db_snapshot>(0x%" PRIx64 ")", r->is.id);
}
static Atom *inspect(const void *item, Arena *a) {
    (void)item;
    return atom_symbol(a, "PrologDatabaseSnapshot");
}
static size_t bytes(const void *item) {
    (void)item;
    return sizeof(SavedView);
}
const CettaStructuralClass pl_snapshot_type = {
    "PrologDatabaseSnapshot", pl_opaque_retain, pl_opaque_release,
    pl_opaque_equal, pl_opaque_order, pl_opaque_hash, display, inspect, bytes
};
static SavedView *handle(Atom *a) {
    return pl_is_snapshot(a) ? a->ground.ptr : NULL;
}

static size_t view_size(size_t count) {
    if (count > (SIZE_MAX - sizeof(Snapshot)) / sizeof(((Snapshot *)0)->roots[0]))
        pl_exhausted();
    return sizeof(Snapshot) + count * sizeof(((Snapshot *)0)->roots[0]);
}

/* The first links and the generation fix occurrence identity and order.
 * An assertion at the front changes the public entry link, an assertion
 * at the back is newer than the reader. Neither requires copying terms. */
static size_t root_count(Pl *p) {
    size_t n = 0;
    for (Pred *pred = p->predicates.first; pred; pred = pred->later)
        n += pred->dynamic && pred->all.first;
    return n;
}
static void capture(Pl *p, Snapshot *s) {
    *s = (Snapshot){.id = ++p->next_snapshot, .generation = p->generation,
                    .scope = p->owned.scope, .epoch = p->clauses->epoch,
                    .transactional = p->journal.depth != 0};
    for (Pred *pred = p->predicates.first; pred; pred = pred->later)
        if (pred->dynamic && pred->all.first) {
            s->roots[s->count].pred = pred;
            s->roots[s->count++].first = pred->all.first;
        }
}

Snapshot *pl_take_snapshot(Pl *p) {
    if (p->next_snapshot == INT64_MAX) {
        pl_error(p, "resource_error", "db_snapshot", NULL);
        return NULL;
    }
    Snapshot *s = pl_raw(p->heap, view_size(root_count(p)));
    capture(p, s);
    s->outer = p->run.snapshot;
    return s;
}
void pl_enter_snapshot(Pl *p, Snapshot *s) {
    p->borrowed_epoch = s->epoch;
    p->run.snapshot = s;
    s->boundary = mark(p);
}

static void close_view(Pl *p, SavedView *r) {
    if (r->view) {
        p->parked -= view_size(r->view->count);
        free(r->view);
        r->view = NULL;
    }
}

/* A nested commit promotes the view to the parent. A rollback must
 * invalidate even a view acquired before the first local write. */
void pl_finish_views(Pl *p, size_t depth, bool promote) {
    for (SavedView *r = p->views; r; r = r->next)
        if (r->view && r->owner == p->owned.scope && r->depth >= depth) {
            if (promote)
                r->depth = depth - 1;
            else
                close_view(p, r);
        }
}

/* The directory contributes one hold. After the last external holder
 * drops its copy, no caller can reach the pinned clause storage. */
void pl_sweep_views(Pl *p, bool all) {
    for (SavedView **link = &p->views; *link;) {
        SavedView *r = *link;
        if (all || atomic_load_explicit(&r->is.holds, memory_order_acquire) == 1) {
            close_view(p, r);
            *link = r->next;
            r->next = NULL;
            p->parked -= sizeof(*r);
            pl_opaque_release(r);
        } else
            link = &r->next;
    }
}

/* The directory is in reverse order of acquisition. */
uint64_t pl_view_epoch(const Pl *p) {
    for (const SavedView *r = p->views; r; r = r->next)
        if (r->view)
            return r->view->epoch;
    return 0;
}

bool pl_open_view(Pl *p, const PlCall *call) {
    Atom *out = pl_value(p, call->args[0]);
    if (out->kind != ATOM_VAR)
        return false;
    if (p->next_snapshot == INT64_MAX)
        return pl_error(p, "resource_error", "db_snapshot", NULL);
    size_t size = view_size(root_count(p));
    if (size > SIZE_MAX - sizeof(SavedView) ||
        !pl_result_fits(p, pl_stack_bytes(p), 1, size + sizeof(SavedView)))
        return false;
    Atom *token = pl_opaque_atom(p, &p->run.scan->terms, &pl_snapshot_type,
                                 sizeof(SavedView), p->next_snapshot + 1);
    if (!meet(p, out, token))
        return false;
    SavedView *r = handle(token);
    r->view = malloc(size);
    if (!r->view)
        pl_exhausted();
    capture(p, r->view);
    r->depth = p->journal.depth;
    r->owner = p->owned.scope;
    pl_opaque_retain(r);
    r->next = p->views;
    p->views = r;
    p->parked += size + sizeof(*r);
    return true;
}

bool pl_close_view(Pl *p, const PlCall *call) {
    Atom *a = pl_value(p, call->args[0]);
    if (pl_is_int64(a) || pl_is_bigint(a))
        return pl_atom_permission(p, "close", "db_snapshot", a);
    SavedView *r = handle(a);
    if (!r)
        return pl_atom_type(p, "db_snapshot", a);
    if (r->is.space != pl_space_identity(p) || r->owner != p->owned.scope)
        return pl_atom_permission(p, "close", "db_snapshot", a);
    close_view(p, r);
    return true;
}

bool pl_view_handle(Pl *p, const PlCall *call) {
    return handle(pl_value(p, call->args[0])) != NULL;
}
bool pl_view_handles(Pl *p, const PlCall *call) {
    PlAnswers found = {0};
    for (SavedView *r = p->views; r; r = r->next)
        pl_answer(p, call, &found, pl_require_atom(atom_structural(&p->run.scan->terms, r)), NULL, NULL);
    return pl_answers(p, call, &found);
}

bool pl_unscoped_view(Pl *p, const PlCall *call) {
    return pl_atom_permission(p, "call", call->signature->arity == 1 ? "db_snapshot_scope"
                                                                   : "db_snapshot_call",
                              call->args[0]);
}

Snapshot *pl_snapshot(Pl *p, Atom *arg, Pred *pred, Name name, unsigned arity, bool clauses) {
    bool defined = pred && pred->defined;
    if ((defined ? !pred->dynamic : pl_reserved(p, name, arity)) ||
        (!clauses && arity && !strcmp(name, "call"))) {
        pl_permission(p, "access", "private_procedure", pl_indicator(p, name, arity));
        return NULL;
    }
    if (!clauses && pred && (pred->wrapping || pred->tabled)) {
        pl_permission(p, "access", "wrapped_procedure", pl_indicator(p, name, arity));
        return NULL;
    }
    if (clauses && !defined)
        return NULL;
    Atom *id = pl_value(p, arg);
    SavedView *r = handle(id);
    Snapshot *s = NULL;
    if (r) {
        if (r->is.space != pl_space_identity(p) || r->owner != p->owned.scope) {
            pl_atom_permission(p, "access", "db_snapshot", id);
            return NULL;
        }
        s = r->view;
    } else if (pl_is_int64(id)) {
        s = p->run.snapshot;
        while (s && s->id != id->ground.ival)
            s = s->outer;
    } else if (!pl_is_bigint(id)) {
        pl_atom_type(p, "db_snapshot", id);
        return NULL;
    }
    if (!s)
        pl_atom_existence(p, "db_snapshot", id);
    return defined ? s : NULL;
}

/* Once a cursor is issued it owns the view independently of the
 * handle. A close between answers does not invalidate a live retry. */
Cursor pl_snapshot_cursor(Pl *p, const Snapshot *s, Pred *pred, Atom *const *inputs) {
    if (s->epoch > p->borrowed_epoch)
        p->borrowed_epoch = s->epoch;
    Cursor cursor = {.generation = s->generation, .scope = s->scope};
    if (pred->revision <= s->generation || (s->transactional && (pred->marks & PL_NOT_UNDONE))) {
        pl_atom_inputs(p, pred, inputs, &cursor);
        return cursor;
    }
    for (size_t i = 0; i < s->count; ++i)
        if (s->roots[i].pred == pred) {
            cursor.exact = s->roots[i].first;
            break;
        }
    return cursor;
}
