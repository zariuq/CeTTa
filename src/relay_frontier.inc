/* A reader owns a position in an immutable proof or outcome search.
 * The histories of its permissions are local to this owner. */
#include "native/tcalc/tcalc_cli.h"

static const char relay_frontier_kind[] = "relay-proof-work";

typedef struct {
    Arena arena;
    Atom *grant, *ticket;
} RelayFrontierWatch;

typedef struct {
    TcalcProofStream *reader;
    RelayFrontierWatch *watch;
    bool cancelled;
} RelayProofOwner;

static void relay_frontier_unwatch(RelayProofOwner *owner) {
    if (!owner->watch) return;
    arena_free(&owner->watch->arena);
    free(owner->watch);
    owner->watch = NULL;
}

static void relay_proof_drop(void *resource) {
    RelayProofOwner *owner = resource;
    tcalc_stream_close(owner->reader);
    relay_frontier_unwatch(owner);
    free(owner);
}

static Atom *relay_proof_own(TmMachine *m, TcalcProofStream *reader) {
    if (!reader) return NULL;
    RelayProofOwner *owner = calloc(1, sizeof *owner);
    if (!owner) { tcalc_stream_close(reader); return NULL; }
    owner->reader = reader;
    return relay_publish(m, relay_frontier_kind, owner, relay_proof_drop);
}

static const char *relay_proof_state(TcalcStreamView v) {
    return v.state == TC_STREAM_DONE ? "complete" :
           v.state == TC_STREAM_INCOMPLETE ? "incomplete" : "more";
}

static Atom *relay_proof_view(Arena *a, TcalcProofStream *reader) {
    TcalcStreamView v = tcalc_stream_view(reader);
    if (v.advances > INT64_MAX || v.claims > INT64_MAX) return NULL;
    if (v.outcomes) {
        if (v.reached > INT64_MAX || v.terminals > INT64_MAX) return NULL;
        if (v.met > INT64_MAX || v.decided > INT64_MAX) return NULL;
        Atom *items[9] = {atom_symbol(a, v.probes ? "ProbeFrontier" : "OutcomeFrontier"),
            atom_int(a, (int64_t)v.terminals),
            atom_int(a, (int64_t)v.advances), atom_int(a, (int64_t)v.spent),
            atom_int(a, (int64_t)v.remaining), atom_int(a, (int64_t)v.reached)};
        size_t n = 6;
        if (v.probes) {
            items[n++] = atom_int(a, (int64_t)v.met);
            items[n++] = atom_int(a, (int64_t)v.decided);
        }
        items[n++] = atom_symbol(a, relay_proof_state(v));
        for (size_t i = 0; i < n; ++i) if (!items[i]) return NULL;
        return atom_expr(a, items, n);
    }
    Atom *fields[] = {atom_symbol(a, "ProofFrontier"), atom_int(a, (int64_t)v.claims),
        atom_int(a, (int64_t)v.advances), atom_int(a, (int64_t)v.spent),
        atom_int(a, (int64_t)v.remaining), atom_symbol(a, relay_proof_state(v))};
    for (unsigned i = 0; i < 6; ++i) if (!fields[i]) return NULL;
    return atom_expr(a, fields, 6);
}

static Atom *relay_frontier_stop(Arena *a, const char *why, bool page) {
    Atom *status = relay_interrupted(a, why);
    if (!status || !page) return status;
    Atom *tag = atom_symbol(a, "Page"), *empty = atom_unit(a);
    return tag && empty ? atom_expr3(a, tag, empty, status) : NULL;
}

static Atom *relay_proof_page(TmMachine *parent, RelayProofOwner *owner, RelayWatch *guard, uint64_t count,
                              uint64_t advances) {
    Arena *a = &parent->arena;
    TcalcProofStream *trial = tcalc_stream_copy(owner->reader);
    if (!trial) return NULL;
    Atom *items = cetta_tcalc_frontier_page(a, trial, count, advances);
    const char *stop = guard ? relay_watch_check(guard) : NULL;
    if (stop) {
        tcalc_stream_close(trial);
        return relay_frontier_stop(a, stop, true);
    }
    TcalcStreamView v = tcalc_stream_view(trial);
    Atom *page = NULL;
    /* Proof claims must be closed. An outcome report also contains
     * branches that stopped on open goals. Preserve their unknowns. */
    if (items && items->kind == ATOM_EXPR && (v.outcomes || !atom_has_vars(items)) && relay_data(items)) {
        const char *status = v.state == TC_STREAM_ACTIVE && items->expr.len < count
                           ? "paused" : relay_proof_state(v);
        Atom *name = atom_symbol(a, "Page"), *end = atom_symbol(a, status);
        if (name && end) page = atom_expr3(a, name, items, end);
    }
    if (!page || tm_capacity_failed()) {
        tcalc_stream_close(trial);
        return NULL;
    }
    tcalc_stream_close(owner->reader);
    owner->reader = trial;
    return page;
}

static Atom *relay_proof_operation(TmMachine *m, RelayProofOwner *owner, Atom *call) {
    Arena *a = &m->arena;
    Atom **xs = call->expr.elems;
    if (owner->cancelled) return atom_symbol(a, "cancelled");
    if (!owner->reader) return atom_symbol(a, "moved");
    if (tm_named(xs[0], "work:cancel")) {
        Atom *answer = atom_symbol(a, "cancelled");
        if (!answer) return NULL;
        tcalc_stream_close(owner->reader);
        relay_frontier_unwatch(owner);
        owner->reader = NULL;
        owner->cancelled = true;
        return answer;
    }
    RelayWatch guard;
    bool take = tm_named(xs[0], "take");
    if (owner->watch) {
        const char *stop = relay_watch_resolve(m, owner->watch->grant, owner->watch->ticket, &guard);
        if (stop) return relay_frontier_stop(a, stop, take);
        if (tm_named(xs[0], "work:fork") || tm_named(xs[0], "work:watch"))
            return atom_symbol(a, "protected");
    } else if (tm_named(xs[0], "work:watch")) {
        RelayFrontierWatch *w = calloc(1, sizeof *w);
        if (!w || !arena_try_init_detached(&w->arena)) { free(w); return NULL; }
        Atom *status = relay_pin_watch(m, &w->arena, &w->grant, &w->ticket, xs[2], xs[3]);
        if (w->grant) owner->watch = w;
        else { arena_free(&w->arena); free(w); }
        return status;
    }
    if (tm_named(xs[0], "work:view")) return relay_proof_view(a, owner->reader);
    if (tm_named(xs[0], "work:transfer") || tm_named(xs[0], "work:fork")) {
        Atom *copy = relay_proof_own(m, tcalc_stream_copy(owner->reader));
        if (copy && tm_named(xs[0], "work:transfer")) {
            RelayProofOwner *to = cetta_native_handle_get_owned(m->context, relay_frontier_kind, copy);
            if (!to) return NULL;
            to->watch = owner->watch;
            owner->watch = NULL;
            tcalc_stream_close(owner->reader);
            owner->reader = NULL;
        }
        return copy;
    }
    if (tm_named(xs[0], "work:revalidate")) return atom_symbol(a, "current");
    if (!take) return atom_symbol(a, "protected");
    if (!relay_natural(xs[2]) || (call->expr.len == 4 && !relay_natural(xs[3]))) {
        raise_error(m, call, "ExpectedWorkBudget");
        return NULL;
    }
    return relay_proof_page(m, owner, owner->watch ? &guard : NULL, (uint64_t)xs[2]->ground.ival,
        call->expr.len == 4 ? (uint64_t)xs[3]->ground.ival : UINT64_MAX);
}
