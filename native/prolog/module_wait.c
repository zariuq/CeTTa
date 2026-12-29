#include "activation.h"
#include <time.h>

/* A suspended call carries only terms. The database owns the queues
 * and generation numbers. The producer scheduler removes a subscription
 * on resumption or cancellation. No pointer into a caller is retained. */
typedef struct {
    Name module;
    Atom *keys, *modified;
    double timeout, deadline, retry;
    bool db, single;
} Options;

static bool options(Pl *p, Atom *arg, bool updating, Options *o) {
    Atom *list = pl_unqualified(p, arg, "atom", &o->module);
    if (!list)
        return false;
    bool explicit_db = false;
    PlListWalk walk = pl_walk_list(list);
    Atom *option;
    Name k;
    for (Atom *x; (x = pl_next_option(p, &walk, &option, &k));) {
        if (!strcmp(k, "module")) {
            if (x->kind != ATOM_SYMBOL)
                return pl_atom_type(p, "atom", x);
            o->module = pl_module_name(p, x);
        } else if (updating) {
            if (strcmp(k, "notify"))
                continue;
            if (x->kind != ATOM_SYMBOL)
                return pl_atom_type(p, "atom", x);
            o->single = pl_has(x, "signal", 0);
            if (!o->single && !pl_has(x, "broadcast", 0))
                return pl_atom_domain(p, "notify_option", x);
        } else if (!strcmp(k, "db")) {
            if (!pl_switch(p, x, &o->db))
                return false;
            explicit_db = true;
        } else if (!strcmp(k, "wait_preds")) {
            o->keys = x;
        } else if (!strcmp(k, "modified")) {
            if (x->kind != ATOM_VAR)
                return pl_uninstantiation(p, pl_fault_culprit(p, x));
            o->modified = x;
        } else if (!strcmp(k, "timeout") || !strcmp(k, "deadline") || !strcmp(k, "retry_every")) {
            double *v = *k == 't' ? &o->timeout : *k == 'd' ? &o->deadline : &o->retry;
            if (!pl_float_argument(p, x, "float", v))
                return false;
        }
    }
    if (p->error)
        return false;
    if (!explicit_db)
        o->db = !o->keys || cetta_term_is_nil(o->keys, p->lists);
    return true;
}

/* A trial receives changes since the original call. A wake, in
 * contrast, requires a new change since the preceding trial. Preserve
 * order and multiplicity when a watch occurs twice in the list. */
static bool changes(Pl *p, Name module, Atom *keys, uint64_t since,
                    bool *changed, Atom **result) {
    PlListWalk walk = pl_walk_list(keys);
    Atom **items = NULL, *key;
    size_t n = 0, cap = 0;
    PlListPart part;
    *changed = false;
    while ((part = pl_next_item(p, &walk, &key)) == PL_ITEM) {
        key = pl_value(p, key);
        bool add = pl_has(key, "+", 1), remove = pl_has(key, "-", 1);
        Atom *pi = add || remove ? pl_part(p, key, 0) : key;
        Name owner = module, name;
        unsigned arity;
        if (!pl_read_indicator(p, pi, &owner, &name, &arity))
            return false;
        if (owner != module)
            return pl_atom_permission(p, "thread_wait", "external_procedure", pi);
        Pred *pred = pl_own_pred(p, module, name, arity);
        if (!pred || ((remove || pred->added_at <= since) && (add || pred->removed_at <= since)))
            continue;
        *changed = true;
        if (result) {
            Atom *id = pl_indicator_atom(p, name, arity);
            if (module)
                id = pl_term(p, ":", pl_module_atom(p, module), id);
            PUSH_TEMP(items, n, cap, id);
        }
    }
    if (part != PL_LIST_END)
        return pl_atom_type(p, "list", walk.rest);
    if (result)
        *result = pl_atom_list(p, items, n, NULL);
    return true;
}

static bool wait_setup(Pl *p, const PlCall *call) {
    Options o = {.timeout = INFINITY, .deadline = INFINITY, .retry = 1.0};
    if (!options(p, call->args[1], false, &o))
        return false;
    if (o.timeout < 0)
        return false;
    if (isfinite(o.deadline)) {
        struct timespec now;
        clock_gettime(CLOCK_REALTIME, &now);
        double span = o.deadline - ((double)now.tv_sec + (double)now.tv_nsec / 1e9);
        if (!(span > 0))
            return false;
        o.timeout = fmin(o.timeout, span);
    }
    Atom *keys = o.keys ? pl_ordered_image(p, o.keys) : pl_atom_list(p, NULL, 0, NULL);
    bool changed, owned;
    if (!changes(p, o.module, keys, p->generation, &changed, NULL))
        return false;
    PlModuleWatch *watch = pl_module_watch(p, o.module, true);
    Atom *lock = pl_monitor_lock(p, watch, &owned);
    if (owned || p->journal.depth) {
        Name module = NULL;
        Atom *goal = pl_unqualified(p, call->args[0], "atom", &module);
        return goal && pl_atom_permission(p, "thread", "wait", goal);
    }
    double until = isfinite(o.timeout) ? pl_seconds() + o.timeout : -1;
    Atom *plan = pl_term(p, "$watch", pl_module_atom(p, o.module), keys,
                         pl_integer_atom(p, p->generation), pl_integer_atom(p, o.db),
                         pl_float_atom(p, until), pl_float_atom(p, o.retry));
    return meet(p, call->args[2], lock) && meet(p, call->args[3], plan) &&
           (!o.modified || meet(p, call->args[4], o.modified));
}

static bool stamp_number(Pl *p, Atom *term, unsigned at, uint64_t *n) {
    Atom *v = pl_part(p, term, at);
    if (!pl_is_int64(v) || v->ground.ival < 0)
        return pl_atom_type(p, "nonneg", v);
    *n = (uint64_t)v->ground.ival;
    return true;
}

static bool watch(Pl *p, const PlCall *call) {
    Atom *plan = pl_value(p, call->args[0]);
    if (!pl_has(plan, "$watch", 6))
        return pl_atom_type(p, "compound", plan);
    Atom *owner = pl_part(p, plan, 0), *keys = pl_part(p, plan, 1);
    Atom *end = pl_part(p, plan, 4), *retry = pl_part(p, plan, 5);
    if (owner->kind != ATOM_SYMBOL || !pl_is_float(end) || !pl_is_float(retry))
        return pl_atom_domain(p, "thread_wait", plan);
    Name module = pl_module_name(p, owner);
    PlModuleWatch *w = pl_module_watch(p, module, false);
    if (!w)
        return false;
    uint64_t since;
    bool changed;
    if (call->signature->arity == 3) {
        Atom *modified;
        if (!stamp_number(p, plan, 2, &since) ||
            !changes(p, module, keys, since, &changed, &modified))
            return false;
        double next = pl_seconds() + fmax(0, retry->ground.fval);
        Atom *mark = pl_term(p, "$wait_at", pl_integer_atom(p, p->generation),
                             pl_integer_atom(p, w->broadcasts), pl_integer_atom(p, w->signals),
                             pl_float_atom(p, next));
        return meet(p, call->args[1], mark) && meet(p, call->args[2], modified);
    }
    Atom *last = pl_value(p, call->args[1]);
    if (!pl_has(last, "$wait_at", 4) || !pl_is_float(pl_part(p, last, 3)))
        return pl_atom_domain(p, "thread_wait", last);
    uint64_t all, one;
    if (!stamp_number(p, last, 0, &since) || !stamp_number(p, last, 1, &all) ||
        !stamp_number(p, last, 2, &one))
        return false;
    double now = pl_seconds(), next = pl_part(p, last, 3)->ground.fval;
    double deadline = end->ground.fval < 0 ? INFINITY : end->ground.fval;
    if (now >= deadline)
        return false;
    if (w->changed > since) {
        if (pl_truth(pl_part(p, plan, 3)) == 1)
            return true;
        if (!changes(p, module, keys, since, &changed, NULL))
            return false;
        if (changed)
            return true;
    }
    if (w->broadcasts > all || now >= next)
        return true;
    if (w->signals > one && w->signals > w->claimed) {
        w->claimed = (one > w->claimed ? one : w->claimed) + 1;
        return true;
    }
    return pl_work_wait(p, call, &w->readers, fmin(next, deadline)) ||
           (!p->error && next < deadline && pl_seconds() >= next);
}

static bool update_setup(Pl *p, const PlCall *call) {
    Options o = {0};
    if (!options(p, call->args[0], true, &o))
        return false;
    PlModuleWatch *w = pl_module_watch(p, o.module, true);
    bool owned;
    Atom *lock = pl_monitor_lock(p, w, &owned);
    Atom *notice = pl_term(p, "$notice", pl_module_atom(p, o.module), pl_integer_atom(p, o.single));
    return meet(p, call->args[1], lock) && meet(p, call->args[2], notice);
}

static bool update_notice(Pl *p, const PlCall *call) {
    Atom *n = pl_value(p, call->args[0]);
    if (!pl_has(n, "$notice", 2) || pl_part(p, n, 0)->kind != ATOM_SYMBOL)
        return pl_atom_domain(p, "thread_update", n);
    PlModuleWatch *w = pl_module_watch(p, pl_module_name(p, pl_part(p, n, 0)), false);
    if (!w)
        return false;
    if (pl_truth(pl_part(p, n, 1)) == 1)
        ++w->signals;
    else
        ++w->broadcasts;
    pl_work_notify(&w->readers);
    return true;
}

const PlSignature pl_watch_operations[] = {
    {"$wait_setup", 5, PL_COMMAND, .holds = wait_setup},
    {"$wait_mark", 3, PL_COMMAND, .holds = watch},
    {"$wait_event", 2, PL_PAUSES, .holds = watch},
    {"$update_setup", 3, PL_COMMAND, .holds = update_setup},
    {"$update_notice", 1, PL_COMMAND, .holds = update_notice},
    {0}};
