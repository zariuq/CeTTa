#include "activation.h"
#include "atoms.h"
#include "term_blocks.h"
#include <assert.h>

/* The global variables of a session, and the assignment of arguments. */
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
        } else if (a.entry->assignment == gs->assignments)
            a.entry->assignment = 0;
        --gs->assignments;
    }
}

/* The newest record of a name, from the record I on, that stays. */
static size_t kept_from(const Globals *gs, const size_t *at, size_t i) {
    while (i && at[i] == at[i - 1])
        i = gs->history[i - 1].older;
    return i;
}
/* Of the first N records AT[N] stay, among them the oldest of every name. */
void pl_keep_assignments(Globals *gs, const size_t *at) {
    for (Global *g = gs->names; g; g = g->next) {
        size_t i = kept_from(gs, at, g->assignment);
        g->assignment = at[i];
        while (i) {
            size_t *older = &gs->history[i - 1].older;
            i = kept_from(gs, at, *older);
            *older = at[i];
        }
    }
    size_t n = 0;
    for (size_t i = 0; i < gs->assignments; ++i)
        if (at[i + 1] > at[i])
            gs->history[n++] = gs->history[i];
    gs->assignments = n;
}

static Global *lookup(Globals *gs, Name key, Global **empty) {
    for (Global *g = gs ? gs->names : NULL; g; g = g->next) {
        if (g->value.kind && g->name == key)
            return g;
        if (empty && !g->value.kind)
            *empty = g;
    }
    return NULL;
}
static Global *entry_of(Pl *p, Globals *gs, Name key) {
    Global *empty = NULL, *entry = lookup(gs, key, &empty);
    if (!entry && !(entry = empty)) {
        entry = pl_alloc(pl_local(p), sizeof(*entry));
        entry->next = gs->names;
        gs->names = entry;
    }
    entry->name = key;
    return entry;
}

/* A rollback needs the value before the first write in its interval.
 * The latest record for this name can serve every later write until
 * another live mark intervenes (WitnessedUndoLog.record_preserves_mark).
 * A handler and a snapshot can be younger than the newest choice. */
static bool already_saved(const Pl *p, const Global *entry) {
    size_t i = entry->assignment;
    return i > p->load_mark.assignments && i <= p->globals->assignments &&
           p->globals->history[i - 1].entry == entry &&
           (!p->run.depth || i > p->run.choices[p->run.depth - 1].mark.assignments) &&
           (!p->run.step_handler || i > p->run.step_handler->mark.assignments) &&
           (!p->run.snapshot || i > p->run.snapshot->boundary.assignments);
}
static Global *write_value(Pl *p, Name key, PlValue value, bool reversible) {
    Globals *gs = p->globals;
    Global *entry = entry_of(p, gs, key);
    gs->written |= pl_value_in_store(value) || pl_value_in_store(entry->value);
    if (!reversible)
        entry->assignment = 0;
    else if (!already_saved(p, entry)) {
        PlAssignment saved = {entry, entry->value, entry->assignment};
        PL_PUSH(gs->history, gs->assignments, gs->room, saved, false);
        entry->assignment = gs->assignments;
    }
    entry->value = value;
    return entry;
}

static bool assignable(const Atom *a, void *p) {
    return a->kind == ATOM_EXPR && a->expr.len > 1 && a->expr.elems[0]->kind == ATOM_SYMBOL &&
           pl_assigned(p, pl_symbol_spelling(p, atom_symbol_current_id(a->expr.elems[0])), a->expr.len - 1);
}
static bool lasts(const Atom *a, void *p) {
    return pl_lasts(((Pl *)p)->run.scan, a);
}
static bool compound(const Atom *a) {
    return a->kind == ATOM_EXPR ? a->expr.len > 1 : atom_is_rational_value(a);
}
/* An atom, the empty list or a small integer. Storing one leaves nothing to
 * bring back. */
static bool plain(const Pl *p, const Atom *a) {
    return a->kind == ATOM_SYMBOL || (a->kind == ATOM_GROUNDED && a->ground.gkind == GV_INT) ||
           cetta_term_is_nil(a, p->lists);
}
/* Some argument in A, which has no variables, can be assigned. A closed term
 * that lasts has none: such arguments are variables there. */
bool pl_has_places(Pl *p, const Atom *a) {
    return compound(a) && pl_assigns(p) &&
           (p->assigned.all || atom_shared_any(a, assignable, lasts, p));
}
/* The global variable keeps a small value by itself. */
static bool small_value(const Pl *p, const Atom *a, PlValue *v) {
    if (a->kind == ATOM_SYMBOL)
        *v = (PlValue){.kind = PL_HELD_SYMBOL, .symbol = atom_symbol_current_id(a)};
    else if (cetta_term_is_nil(a, p->lists))
        *v = (PlValue){.kind = PL_HELD_NIL};
    else if (atom_is_plain_integer(a))
        *v = (PlValue){.kind = PL_HELD_INTEGER, .integer = a->ground.ival};
    else if (a->kind == ATOM_GROUNDED && a->ground.gkind == GV_FLOAT)
        *v = (PlValue){.kind = PL_HELD_REAL, .real = a->ground.fval};
    else
        return false;
    return true;
}
static PlValue closed_value(Pl *p, Atom *a) {
    PlValue v;
    if (!small_value(p, a, &v))
        v = (PlValue){.kind = PL_HELD_LIVE, .term = pl_lasting_term(p, a)};
    return v;
}
/* A copy of A, which has no variables, for the name KEY. If nobody but the
 * running query can have the old value, that is taken over where A is built
 * from it. So pushing onto a stored list takes constant time. */
static PlValue closed_copy(Pl *p, Name key, Atom *a) {
    PlValue v;
    if (small_value(p, a, &v))
        return v;
    const Global *g = p->assigned.links ? NULL : lookup(p->globals, key, NULL);
    Atom *old = g && g->value.kind == PL_HELD_LIVE ? g->value.term : NULL;
    if (old && atom_has_vars(old))
        old = NULL;
    /* A copy into a new name has no observable cells yet. If an old
     * spine has been read, the ordinary copier can share it on prepend. */
    if (!old && a->kind == ATOM_EXPR && !p->assigned.links) {
        const CettaTermBlocks *blocks;
        if (!cetta_term_blocks_store(pl_kept(p->run.scan), p->lists, a, &blocks))
            pl_exhausted();
        if (blocks)
            return (PlValue){.kind = PL_HELD_BLOCKS, .blocks = blocks};
    }
    return (PlValue){.kind = PL_HELD_LIVE,
                     .term = pl_lasting_copy(p, a, old ? &old : NULL, true, false)};
}
/* The arguments that setarg/3, nb_setarg/3 and nb_linkarg/3 can assign are
 * variables of the store, so a write is a new content of that variable.
 * setarg/3 undoes it on backtracking. */
static Term *culprit(Pl *p, Atom *a) {
    return pl_observe_term(p, NULL, pl_ordered_image(p, a));
}
PlValueUse pl_assign(Pl *p, Name op, Atom *const *args) {
    Scan *s = p->run.scan;
    p->context = op;
    p->context_arity = 3;
    const Atom *index = pl_scan_resolve(p, args[0]), *t = pl_scan_resolve(p, args[1]);
    if (index->kind == ATOM_GROUNDED && index->ground.gkind == GV_BIGINT)
        return pl_fault(p, unary(p, "representation_error",
                                 unary(p, "size_t", culprit(p, args[0]))));
    if (index->kind != ATOM_GROUNDED || index->ground.gkind != GV_INT)
        return pl_type(p, "integer", culprit(p, args[0]));
    int64_t n = index->ground.ival;
    if (n <= 0)
        return n ? pl_domain(p, "not_less_than_zero", culprit(p, args[0])) : false;
    if (atom_is_rational_value(t))
        return n < pl_open_term(s, (Atom *)t)->expr.len &&
               pl_error(p, "representation_error", "cyclic_term", NULL);
    if (t->kind != ATOM_EXPR || cetta_term_is_nil(t, s->constructors))
        return pl_type(p, "compound", culprit(p, args[1]));
    if (n >= t->expr.len)
        return false;
    Name name = pl_symbol_spelling(p, atom_symbol_current_id(t->expr.elems[0]));
    if (!pl_assigned_before(p, pl_assigned_by_now(p), name, t->expr.len - 1, atom_has_vars(t))) {
        if (p->assigned.all)
            return pl_error(p, "system_error", NULL, NULL);
        pl_note_assigned(p, name, t->expr.len - 1);
        return PL_VALUE_AGAIN;
    }
    Atom *place = t->expr.elems[n];
    assert(pl_is_field(s, place));
    Atom *value = pl_settle(p, args[2]);
    const Atom *image = value;
    Atom *pair = NULL, *waits, *linked = NULL;
    if (*op == 'n' && image->kind != ATOM_VAR) {
        if (op[3] == 's') {
            linked = (Atom *)pl_scan_resolve(p, place);
            pair = pl_with_waiting(p, value, linked);
            value = pl_lasting_copy(p, pair ? pair : value, &linked, false, pair);
            if (pair)
                value = pl_without_waiting(p, value, &waits);
        } else if (!plain(p, image))
            linked = value;
        else
            value = pl_lasting_term(p, value);
    }
    const Atom *current = pl_scan_resolve(p, place);
    if (*op == 's' && current->kind == ATOM_VAR && !var_id_eq(current->var_id, place->var_id) &&
        !pl_waits_for(p, current))
        place = (Atom *)current; /* a free argument is what it refers to */
    if (*op == 'n') {
        /* No retry takes the write back, so what can be refused comes first. */
        if (pair)
            pl_wait_again(p, waits, true);
        else if (image->kind == ATOM_VAR || op[3] == 'l')
            pl_keep_waiting(p, value);
        if (image->kind == ATOM_VAR ? pl_waits_for(p, image) : !plain(p, image))
            pl_note_stored(p);
        if (linked) {
            p->assigned.links = true;
            pl_ready_to_link(p);
        }
        if (linked && value == linked)
            pl_link(p, place, value);
        else
            pl_hold(p, place, value);
        if (linked)
            pl_note_linked(p, NULL, place, linked);
    } else {
        CettaUnifyPolicy policy = pl_unification(s, CETTA_CYCLE_CLOSE, s->fields);
        s->replaced += pl_scan_image(p, place->var_id) != NULL;
        if (cetta_unify_replace(&s->search, place, value, &policy) != CETTA_UNIFY_OK)
            pl_exhausted();
    }
    return true;
}

/* A term that the running query keeps as it is. For good, a variable is kept,
 * and a compound term is linked. */
static PlValue live_value(Pl *p, Atom *a, bool lasting) {
    PlValue small;
    a = (Atom *)pl_scan_resolve(p, a);
    if (small_value(p, a, &small))
        return small;
    if (lasting && a->kind != ATOM_VAR && !compound(a))
        return closed_value(p, a);
    a = pl_settle(p, a);
    if (lasting) {
        /* A slot of a clause is a new variable again after a retry. */
        if (a->kind == ATOM_VAR)
            a = pl_lasting_term(p, pl_first_use(p, a));
        pl_keep_waiting(p, a);
    }
    return (PlValue){.kind = PL_HELD_LIVE, .term = a};
}
static void count_live(PlValue *v, void *count) {
    *(size_t *)count += pl_value_in_store(*v);
}
size_t pl_live_values(Globals *gs) {
    size_t live = 0;
    pl_each_value(gs, count_live, &live);
    return live;
}
/* A copy with variables and places of its own. */
static PlValue opened_value(Pl *p, Atom *term, bool image, bool waits) {
    Atom *list;
    term = pl_lasting_copy(p, term, NULL, image, waits);
    if (waits) {
        term = pl_without_waiting(p, term, &list);
        pl_wait_again(p, list, true);
    }
    return (PlValue){.kind = PL_HELD_LIVE, .term = term};
}
static void delete_value(Globals *gs, Global *entry) {
    gs->written |= pl_value_in_store(entry->value);
    entry->value.kind = PL_UNSET;
    entry->assignment = 0;
}
static Atom *value_atom(Pl *p, PlValue *v) {
    Scan *s = p->run.scan;
    Arena *a = &s->terms;
    Atom *image;
    switch (v->kind) {
    case PL_HELD_SYMBOL: image = atom_symbol_id(a, v->symbol); break;
    case PL_HELD_INTEGER: image = atom_int(a, v->integer); break;
    case PL_HELD_REAL: image = atom_float(a, v->real); break;
    case PL_HELD_NIL: image = cetta_term_nil(a, s->constructors); break;
    case PL_HELD_BLOCKS: {
        /* Publish once, after every cell exists. A later get must see
         * the same cells, including any subsequently assigned field.
         * Assignment capability may have changed since the copy. */
        bool fields = pl_assigned(p, p->list_cons, 2);
        image = pl_require_atom(cetta_term_blocks_list(fields ? a : pl_kept(s), &p->scratch,
                                s->constructors, v->blocks->first, NULL));
        if (fields) {
            image = pl_lasting_copy(p, image, NULL, true, false);
            pl_note_stored(p);
        }
        *v = (PlValue){.kind = PL_HELD_LIVE, .term = image};
        p->globals->written = true;
        bindings_builder_read_lasting(search_context_builder(&s->search), image);
        return image;
    }
    default:
        if (pl_lasts(s, v->term))
            bindings_builder_read_lasting(search_context_builder(&s->search), v->term);
        return v->term;
    }
    if (!image)
        pl_exhausted();
    return image;
}
void pl_each_value(Globals *gs, void (*visit)(PlValue *, void *), void *data) {
    for (Global *g = gs ? gs->names : NULL; g; g = g->next)
        visit(&g->value, data);
    for (size_t i = 0; gs && i < gs->assignments; ++i)
        visit(&gs->history[i].previous, data);
}

/* The names are the atoms and the empty list, for which NULL stands.
 * PL_VALUE_NAMES asks for the call for each name. After PL_VALUE_AGAIN the call
 * runs again: the program links a term, which no text had shown, and the
 * variables get their ages first. */
PlValueUse pl_global_operation(Pl *p, Name op, unsigned arity, Atom *const *args) {
    Scan *s = p->run.scan;
    const Atom *key = pl_scan_resolve(p, args[0]);
    bool write = *op == 'b' ? op[2] == 's' : op[3] == 's' || op[3] == 'l';
    p->context = op;
    p->context_arity = arity;
    if (key->kind != ATOM_SYMBOL && !cetta_term_is_nil(key, s->constructors)) {
        if (key->kind == ATOM_VAR && *op == 'n' && op[3] == 'c')
            return PL_VALUE_NAMES;
        pl_atom_type(p, "atom", args[0]);
        return PL_VALUE_FAILS;
    }
    Name name = key->kind == ATOM_SYMBOL ? pl_symbol_spelling(p, atom_symbol_current_id(key)) : NULL;
    if (write && op[3] == 'l' && !pl_assigns(p)) {
        pl_note_linking(p);
        return PL_VALUE_AGAIN;
    }
    if (write) {
        state(p);
        PlValue value;
        const Atom *given = pl_scan_resolve(p, args[1]);
        bool copies = *op == 'n' && op[3] == 's', links = false;
        Atom *pair = copies ? pl_with_waiting(p, args[1], NULL) : NULL;
        if (!copies || (given->kind == ATOM_VAR && !pair)) {
            value = live_value(p, args[1], *op == 'n');
            links = *op == 'n' && compound(given);
        } else if (pair || (p->assigned.all && given->kind == ATOM_EXPR && given->expr.len > 1))
            value = opened_value(p, pair ? pair : args[1], false, pair != NULL);
        else {
            Atom *image = pl_ordered_image(p, args[1]);
            value = atom_has_vars(image) || pl_has_places(p, image)
                        ? opened_value(p, image, true, false) : closed_copy(p, name, image);
        }
        if (*op == 'n' && !plain(p, given))
            pl_note_stored(p);
        if (links) {
            p->assigned.links = true;
            pl_ready_to_link(p);
        }
        Global *entry = write_value(p, name, value, *op == 'b');
        if (links)
            pl_note_linked(p, entry, NULL, value.term);
        return PL_VALUE_HOLDS;
    }
    Global *entry = lookup(p->globals, name, NULL);
    if (arity == 1) {
        if (entry)
            delete_value(p->globals, entry);
        return PL_VALUE_HOLDS;
    }
    if (!entry)
        return PL_VALUE_MISSING;
    return meet(p, args[1], value_atom(p, &entry->value)) ? PL_VALUE_HOLDS
                                                                            : PL_VALUE_FAILS;
}

/* '$global'(-Name): those that have a value. */
bool pl_global_names(Pl *p, const PlCall *call) {
    Scan *s = p->run.scan;
    PlAnswers found = {0};
    for (Global *g = p->globals ? p->globals->names : NULL; g; g = g->next)
        if (g->value.kind)
            pl_answer(p, call, &found, g->name ? pl_symbol_atom(p, g->name)
                                               : pl_require_atom(cetta_term_nil(&s->terms, s->constructors)),
                      NULL, NULL);
    return pl_answers(p, call, &found);
}
