#include "internal.h"

/* Session-local names and non-backtrackable argument assignment.
 * The existing term heap owns both named roots and query variables. */
static Globals *state(Pl *p) {
    if (!p->globals)
        p->globals = pl_alloc(pl_local(p), sizeof(*p->globals));
    return p->globals;
}

/* A permanent write (including deletion and reuse of a name slot) cuts
 * the chain of reversible assignments to that slot alone. */
void pl_finish_assignments(Globals *gs, size_t mark, bool commit) {
    while (gs->assignments > mark) {
        PlAssignment a = gs->history[gs->assignments - 1];
        if (a.entry->assignment == gs->assignments && !commit) {
            a.entry->value = a.previous;
            a.entry->assignment = a.older;
            --gs->count;
        } else {
            if (a.entry->assignment == gs->assignments)
                a.entry->assignment = 0;
            if (a.previous)
                --gs->count;
        }
        --gs->assignments;
    }
}

void pl_forget_updates(Globals *gs) {
    free(gs->updates);
    gs->updates = NULL;
    gs->capacity = gs->fields = 0;
    gs->moving = false;
    cetta_u64_index_free(&gs->changed);
}

/* Older terms can gain edges into a younger region by assignment.
 * Keep just one root per changed destination, independent of how
 * many times the application updates that field. */
static void record_write(Pl *p, Globals *gs, Term *owner, Term **slot) {
    uint32_t ignored;
    if (!cetta_u64_index_find(&gs->changed, (uintptr_t)slot, &ignored)) {
        if (gs->fields == gs->capacity)
            gs->updates = pl_grow(gs->updates, &gs->capacity, sizeof(Update), false);
        if (cetta_u64_index_insert(&gs->changed, (uintptr_t)slot, 0) !=
            CETTA_GSLT_U32_INDEX_INSERTED_V1)
            pl_exhausted();
        gs->updates[gs->fields++] = (Update){owner, slot};
    }
    pl_freeze_values(p);
}

static bool older_than(Term *t, const Mark *base) {
    return pl_tag(t) == VARIABLE ? pl_variable_id(t) <= base->serial
                                 : pl_compound_position(t) <= base->heap.live_bytes;
}

/* A younger owner will either be reached through its own roots or
 * die. Its address must not outlive this collection. Prepare the new
 * index before replacing the old one so refusal is recoverable. */
void pl_filter_updates(Globals *gs, const Mark *base) {
    size_t n = 0;
    for (size_t i = 0; i < gs->fields; ++i)
        n += older_than(gs->updates[i].owner, base);
    if (n == gs->fields)
        return;
    if (!n) {
        pl_forget_updates(gs);
        return;
    }
    CettaU64Index next = {0};
    for (size_t i = 0; i < gs->fields; ++i) {
        Update u = gs->updates[i];
        if (older_than(u.owner, base) && cetta_u64_index_insert(&next, (uintptr_t)u.slot, 0) !=
                                             CETTA_GSLT_U32_INDEX_INSERTED_V1) {
            cetta_u64_index_free(&next);
            pl_exhausted();
        }
    }
    size_t j = 0;
    for (size_t i = 0; i < gs->fields; ++i)
        if (older_than(gs->updates[i].owner, base))
            gs->updates[j++] = gs->updates[i];
    gs->fields = n;
    cetta_u64_index_free(&gs->changed);
    gs->changed = next;
}

static bool assign(Pl *p, Term *index, Term *object, Term *value) {
    if (pl_tag(index) != INTEGER)
        return pl_type(p, "integer", index);
    if (!pl_arity(object))
        return pl_type(p, "compound", object);
    int64_t n = pl_i64(index);
    if (n < 0)
        return pl_domain(p, "not_less_than_zero", index);
    if (!n || n > pl_arity(object))
        return false;
    unsigned slot = (unsigned)n - 1;
    Globals *gs = state(p);
    Term *old = arg(object, slot);
    Term *image = pl_arity(value) ? pl_store_value(p, value, old) : value;
    if (pl_template_use(object) == PL_TEMPLATE_GROUND)
        return pl_permission(p, "modify", "static_term", object);
    /* An initial open argument can itself be the variable shared
     * with the caller. Replacing a reference to an earlier argument,
     * in contrast, changes just the selected position. */
    bool open = pl_tag(old) == VARIABLE;
    record_write(p, gs, object, pl_arg_slot(object, slot));
    if (open && old != image && old == raw_arg(object, slot)) {
        bool first = true;
        for (unsigned j = 0; j < slot; ++j)
            if (raw_arg(object, j) == old) {
                first = false;
                break;
            }
        if (first) {
            record_write(p, gs, old, pl_reference_slot(old));
            pl_alias_fresh(old, image);
        }
    }
    *pl_arg_slot(object, slot) = image;
    return true;
}

bool pl_global_builtin(Pl *p, Term *call, Goal *goal) {
    Term *key = arg(call, 0);
    if (has(call, "nb_setarg", 3))
        return assign(p, key, arg(call, 1), arg(call, 2));
    bool current = has(call, "nb_current", 2);
    Globals *gs = p->globals;
    if (current && pl_tag(key) == VARIABLE) {
        Rows rows = {0};
        for (Global *g = gs ? gs->names : NULL; g; g = g->next)
            if (g->value)
                pl_add_row(p, &rows, atom(p, g->name), g->value, NULL);
        return pl_rows(p, goal, rows);
    }
    if (!is_atom(key))
        return pl_type(p, "atom", key);
    Global *entry = gs ? gs->names : NULL, *empty = NULL;
    while (entry && entry->name != pl_name(key)) {
        if (!entry->value)
            empty = entry;
        entry = entry->next;
    }
    if (has(call, "nb_delete", 1)) {
        if (entry && entry->value) {
            --gs->count;
            entry->value = NULL;
            entry->assignment = 0;
        }
        return true;
    }
    Term *value = arg(call, 1);
    if (current || has(call, "nb_getval", 2) || has(call, "b_getval", 2)) {
        if (!entry || !entry->value)
            return current ? false : pl_error(p, "existence_error", "variable", key);
        return unify(p, value, entry->value);
    }
    gs = state(p);
    bool reversible = has(call, "b_setval", 2);
    Term *stored = reversible || has(call, "nb_linkval", 2)
                       ? value : pl_store_value(p, value, entry ? entry->value : NULL);
    if (!entry)
        entry = empty;
    if (!entry) {
        entry = pl_alloc(pl_local(p), sizeof(*entry));
        entry->next = gs->names;
        gs->names = entry;
    }
    if (reversible) {
        PlAssignment saved = {entry, entry->value, entry->assignment};
        PL_PUSH(gs->history, gs->assignments, gs->room, saved, false);
        entry->assignment = gs->assignments;
        ++gs->count;
    } else {
        entry->assignment = 0;
        if (!entry->value)
            ++gs->count;
    }
    pl_freeze_values(p);
    entry->name = pl_name(key);
    entry->value = stored;
    return true;
}
