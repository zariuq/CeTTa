/* ── What a step does outside the program ───────────────────────────────────
 *
 * What is kept of it, and why, stands in outside_record.h.  A call that acts
 * is begun only while the step has been told nothing, and its own news does
 * not stop it half way.  What the step has printed before is seen first. */

#include "seal.h"

static _Thread_local CettaOutsideCall *g_outside_call;  /* the innermost begun */

/* The place in STEP's record of the question that the thread is asking.  Only
 * one that calls or prints is given a place. */
static size_t petta_eval_step_question(PettaEvalTransaction *step) {
    EvalAsking *asking = g_eval_asking;
    if (!asking || asking == step->asking_around)
        return 0u;
    if (!asking->place) {
        Arena scratch;
        arena_init_detached(&scratch);
        Atom *question = asking->environment
            ? bindings_apply_if_vars(asking->environment, &scratch, asking->question)
            : asking->question;
        asking->place = cetta_outside_record_question(&step->outside,
            question ? question : asking->question);
        arena_free(&scratch);
    }
    return asking->place;
}

/* What HEAD does, looked up once for every name that says it alone. */
static CettaOutsideKind eval_outside_kind(Atom *head, Atom *first) {
    static _Thread_local struct {
        uint64_t symbols;
        SymbolId head;
        CettaOutsideKind kind;
    } known[64];
    SymbolId id = atom_symbol_current_id(head);
    uint64_t symbols = symbol_table_instance_id(g_symbols);
    size_t at = id % (sizeof(known) / sizeof(*known));
    if (known[at].symbols == symbols && known[at].head == id)
        return known[at].kind;
    const char *told = !first ? NULL
        : first->kind == ATOM_SYMBOL ? atom_name_cstr(first)
        : first->kind == ATOM_GROUNDED && first->ground.gkind == GV_STRING
            ? first->ground.sval : NULL;
    bool alone;
    CettaOutsideKind kind = cetta_outside_kind(atom_name_cstr(head), told, &alone);
    if (alone) {
        known[at].symbols = symbols;
        known[at].head = id;
        known[at].kind = kind;
    }
    return kind;
}

typedef struct {
    uint64_t own;           /* the number of what the step has made */
    bool space, handle, foreign;
} EvalOutsideThings;

static bool eval_outside_thing(const Atom *atom, void *context) {
    EvalOutsideThings *found = context;
    uint64_t maker = 0u;
    if (atom->kind == ATOM_SYMBOL) {
        found->space = found->space || atom_name_cstr((Atom *)atom)[0] == '&';
        return false;
    }
    if (atom->kind == ATOM_GROUNDED) {
        if (atom->ground.gkind == GV_SPACE || atom->ground.gkind == GV_STATE)
            found->space = true;
        if (atom->ground.gkind == GV_FOREIGN)
            found->foreign = true;
        if (atom->ground.gkind != GV_SEAL)
            return false;
        maker = cetta_seal_made_by(atom->ground.ptr);
    } else if (!cetta_native_handle_made_by(g_library_context, (Atom *)atom, &maker)) {
        return false;
    }
    found->handle = true;
    found->foreign = found->foreign || maker != found->own;
    return false;
}

/* Whether an operation on the request table works only on requests that STEP
 * has made since it last acted.  One that names none takes whichever ends. */
static bool eval_outside_requests_own(const PettaEvalTransaction *step,
                                      const char *name, Atom **args,
                                      uint32_t nargs) {
    bool waits = strncmp(name, "__cetta_lib_io_wait", 19u) == 0;
    bool named = nargs && (!waits || nargs == 3u ||
        (nargs == 2u && args[1]->kind == ATOM_GROUNDED &&
         args[1]->ground.gkind == GV_INT));
    if (!named)
        return false;
    if (args[0]->kind != ATOM_EXPR)
        return cetta_outside_record_made(&step->outside, args[0], false);
    bool own = args[0]->expr.len > 1u;      /* () names none, too */
    for (CettaExprIndex i = 1u; own && i < args[0]->expr.len; i++)
        own = cetta_outside_record_made(&step->outside, args[0]->expr.elems[i], false);
    return own;
}

/* Whether an operation that takes the answer of a request has found none: (io:idle). */
static bool eval_outside_found_none(const Atom *reply) {
    return reply && reply->kind == ATOM_EXPR && reply->expr.len == 1u &&
        atom_is_symbol(reply->expr.elems[0], "io:idle");
}

/* What CALL is to its step: whether it acts, what it is about, and where. */
static void eval_outside_call_describe(CettaOutsideCall *call) {
    PettaEvalTransaction *step = call->step;
    EvalOutsideThings things = {.own = step->maker.number};
    const char *name = atom_name_cstr(call->head);
    bool requests = strncmp(name, "__cetta_lib_io_", 15u) == 0;
    bool submits = requests && strcmp(name + 15u, "submit") == 0;
    bool cancels = requests && strcmp(name + 15u, "cancel") == 0;
    bool addresses = submits || cancels ||
        (requests && strcmp(name + 15u, "forward") == 0);
    /* The space of a request's answer is no concern of the outside here: what the
     * program does with it is done by another call (lib/io.metta). */
    uint32_t nargs = addresses && call->nargs == 2u ? 1u : call->nargs;
    for (uint32_t i = 0u; i < nargs; i++)
        (void)atom_tree_any(call->args[i], eval_outside_thing, &things);
    call->spaces = things.space;
    call->acts = call->kind == CETTA_OUTSIDE_ACTS || call->kind == CETTA_OUTSIDE_WAITS;
    if (call->kind == CETTA_OUTSIDE_OWN) {
        bool own = requests
            ? eval_outside_requests_own(step, name, call->args, call->nargs)
            : !things.foreign;
        /* A request that the step has not begun goes on until it is committed. */
        call->acts = !own && !(cancels && nargs &&
            !cetta_outside_record_made(&step->outside, call->args[0], true));
        call->moves = own && (requests || things.handle);
    } else if (submits && nargs == 1u &&
               call->args[0]->kind == ATOM_EXPR && call->args[0]->expr.len &&
               atom_is_symbol(call->args[0]->expr.elems[0], "timer:after")) {
        call->acts = false;     /* the step sleeps */
    }
    call->waits = call->acts || (requests && strncmp(name + 15u, "wait", 4u) == 0);
    call->polls = requests && strcmp(name + 15u, "poll") == 0;
    CettaExprLen len = (CettaExprLen)nargs + 1u;
    Atom **parts = arena_alloc(call->arena, (size_t)(len + 1u) * sizeof(*parts));
    parts[0] = call->head;
    for (uint32_t i = 0u; i < nargs; i++)
        parts[i + 1u] = call->args[i];
    if (call->told)
        parts[len++] = call->told;
    call->call = atom_expr(call->arena, parts, len);
    call->question = petta_eval_step_question(step);
}

/* (CALL REPLY), CALL as the program wrote it. */
static Atom *eval_outside_entry_atom(const PettaEvalTransaction *step,
                                     const CettaOutsideEntry *entry, Arena *a) {
    if (!entry->call)
        return atom_expr2(a, atom_symbol(a, "printed"),
                          atom_string_n(a, entry->text, entry->length));
    Atom *call = atom_deep_copy(a, entry->call);
    if (entry->relation)
        call = atom_expr(a, call->expr.elems, call->expr.len - 1u);
    Atom *written = cetta_library_call_presented(g_library_context, step->root, a, call);
    return atom_expr2(a, written ? written : call, entry->reply.term
        ? atom_deep_copy(a, entry->reply.term) : atom_unit(a));
}

/* SOURCE goes, or went, another way than the outside has seen. */
static Atom *eval_outside_error(Atom *source, Atom **left, size_t len, Arena *a) {
    Atom **parts = arena_alloc(a, (len + 1u) * sizeof(*parts));
    parts[0] = atom_symbol(a, "OutsideEffectRemains");
    for (size_t i = 0u; i < len; i++)
        parts[i + 1u] = left[i];
    return atom_error(a, source, atom_expr(a, parts, (CettaExprLen)(len + 1u)));
}

/* What STEP, which ends now with SOURCE done, has left of what its lost tries
 * did outside, as an error; NULL: nothing. */
static Atom *petta_eval_step_left(const PettaEvalTransaction *step, bool search,
                                  Atom *source, Arena *a) {
    size_t at = 0u, len = 0u;
    while (cetta_outside_record_left(&step->outside, search, &at))
        len++;
    if (!len)
        return NULL;
    Atom **left = arena_alloc(a, len * sizeof(*left));
    at = 0u;
    for (size_t i = 0u; i < len; i++)
        left[i] = eval_outside_entry_atom(step,
            cetta_outside_record_left(&step->outside, search, &at), a);
    return eval_outside_error(source, left, len, a);
}

/* What STEP has printed is seen now, and has been done outside. */
static void petta_eval_step_show(PettaEvalTransaction *step) {
    CettaHeldPiece piece;
    for (size_t at = 0u; cetta_host_output_next(&step->output, &at, &piece);)
        cetta_outside_record_keep(&step->outside, &(CettaOutsideEntry){
            .text = piece.text, .length = piece.length, .question = piece.mark,
            .channel = (uint8_t)piece.channel, .acts = true});
    (void)cetta_host_output_write(&step->output);
}

/* CettaHeldOutput.piece: whether the step still has to print it. */
static bool petta_eval_step_prints(void *context, CettaHeldPiece *piece) {
    PettaEvalTransaction *step = context;
    piece->mark = (uint32_t)petta_eval_step_question(step);
    const CettaOutsideEntry *entry;
    CettaOutsideAnswer answer = cetta_outside_record_ask_print(&step->outside,
        piece->mark, piece->channel, piece->text, piece->length, &entry);
    if (answer == CETTA_OUTSIDE_PARTED)
        step->parted = (size_t)(entry - step->outside.entries) + 1u;
    return answer != CETTA_OUTSIDE_GIVEN;
}

static void petta_eval_step_claim_changes(PettaEvalTransaction *step,
                                          const PettaEvalTransaction *transaction);

static bool petta_eval_step_visits(void *context, Space *space) {
    (void)context;
    CETTA_LOOK_COVER(visits);
    CETTA_SCOPED_SPACE_READ(visited, space);
    return true;
}

/* STEP is about to act outside, which it can do but once: what it has asked and
 * changed is claimed until it is decided.  False where some of it has changed
 * already, and where the evaluation is to stop, maybe since it began to wait. */
static bool petta_eval_step_claims(PettaEvalTransaction *step) {
    if (cetta_shared_transition_scope_active() && !cetta_guard_any_held()) {
        bool first = !step->look.claim;
        space_claim_look(&step->claim, &step->look);
        if (first)
            petta_eval_step_claim_changes(step, petta_eval_active_transaction());
        /* Whoever wrote there before the claim stood has finished. */
        if (space_claim_act(step->claim, &step->look)) {
            {
                CETTA_SCOPED_WORLD(names);
            }
            (void)space_look_each_space(&step->look, petta_eval_step_visits, NULL);
        }
    }
    return !space_look_told(&step->look) && !eval_native_interrupted();
}

static bool eval_variable_found(const Atom *atom, void *found) {
    if (atom->kind == ATOM_VAR && !cetta_var_map_lookup(found, atom->var_id))
        (void)cetta_var_map_add(found, atom->var_id, (Atom *)atom);
    return false;
}

/* (VARIABLE ...), those of ATOM as they are met. */
static Atom *eval_variables(Arena *a, Atom *atom) {
    CettaVarMap found;
    cetta_var_map_init(&found);
    if (atom_has_vars(atom))
        (void)atom_tree_any(atom, eval_variable_found, &found);
    Atom **variables = arena_alloc(a, (found.len + 1u) * sizeof(*variables));
    for (uint32_t i = 0u; i < found.len; i++)
        variables[i] = found.items[i].mapped_var;
    Atom *all = atom_expr(a, variables, found.len);
    cetta_var_map_free(&found);
    return all;
}

static Atom *eval_variable_renamed(Arena *a, Atom *variable, void *names) {
    Atom *name = cetta_var_map_lookup(names, variable->var_id);
    return name ? name : atom_deep_copy(a, variable);
}

/* The reply of ENTRY to CALL, which asks the same with other variables. */
static CettaCallOutcome eval_outside_reply(const CettaOutsideEntry *entry,
                                           Atom *call, Arena *a) {
    Atom *then = eval_variables(a, entry->call), *now = eval_variables(a, call);
    CettaVarMap names;
    cetta_var_map_init(&names);
    for (CettaExprIndex i = 0u; i < then->expr.len; i++)
        (void)cetta_var_map_add(&names, then->expr.elems[i]->var_id, now->expr.elems[i]);
    CettaCallOutcome reply = entry->reply;
    if (reply.term)
        reply.term = cetta_atom_rewrite_vars(a, reply.term, eval_variable_renamed, &names, false);
    if (reply.delayed)
        reply.delayed = cetta_atom_rewrite_vars(a, reply.delayed, eval_variable_renamed, &names,
                                                false);
    cetta_var_map_free(&names);
    return reply;
}

bool cetta_eval_outside_call_begin(CettaOutsideCall *call, Arena *a, Atom *head,
                                   Atom **args, uint32_t nargs, Atom *told,
                                   CettaCallOutcome *out) {
    *call = (CettaOutsideCall){0};
    CettaOutsideKind kind = told ? CETTA_OUTSIDE_ACTS
        : eval_outside_kind(head, nargs ? args[0] : NULL);
    if (kind != CETTA_OUTSIDE_FREE && !eval_may_act()) {
        *out = cetta_call_interrupted();
        return false;
    }
    PettaEvalTransaction *step = petta_eval_undecided_step();
    if (!step)
        return true;
    *call = (CettaOutsideCall){
        .around = g_outside_call, .step = step, .arena = a, .head = head,
        .args = args, .told = told, .nargs = nargs, .made = step->maker.made,
        .kind = kind == CETTA_OUTSIDE_KEPT ? CETTA_OUTSIDE_FREE : kind};
    if (call->kind != CETTA_OUTSIDE_FREE || step->outside.given) {
        eval_outside_call_describe(call);
        const CettaOutsideEntry *entry = step->parted
            ? &step->outside.entries[step->parted - 1u] : NULL;
        CettaOutsideAnswer answer = call->spaces && !call->acts ? CETTA_OUTSIDE_NEW
            : call->acts && step->parted ? CETTA_OUTSIDE_PARTED
            : cetta_outside_record_ask(&step->outside, call->question, call->call,
                                       call->kind != CETTA_OUTSIDE_FREE, &entry);
        if (answer == CETTA_OUTSIDE_GIVEN) {
            *out = eval_outside_reply(entry, call->call, a);
            return false;
        }
        if (answer == CETTA_OUTSIDE_PARTED) {
            step->parted = (size_t)(entry - step->outside.entries) + 1u;
            Atom *left = eval_outside_entry_atom(step, entry, a);
            *out = cetta_call_raised(eval_outside_error(call->call, &left, 1u, a));
            return false;
        }
    }
    /* Rules that stand behind the one that asks this do not wait for it too. */
    if (call->waits)
        waiting_turn_aside();
    if (call->acts) {
        if (!petta_eval_step_claims(step)) {
            step->stopped = true;
            eval_mark_interrupted(CETTA_EVAL_INCOMPLETE_CANCELLED);
            *out = cetta_call_interrupted();
            return false;
        }
        if (!call->polls)
            petta_eval_step_show(step);
        call->asked = g_eval_cancel_requested;
        call->news = step->stop.pair.query;
        step->stop.pair.query = NULL;
        if (!step->goes_on && g_eval_cancel_requested == &step->look.told)
            g_eval_cancel_requested = step->stop.token;
    }
    g_outside_call = call;
    return true;
}

void cetta_eval_outside_call_end(CettaOutsideCall *call, const CettaCallOutcome *out) {
    PettaEvalTransaction *step = call->step;
    if (!step)
        return;
    g_outside_call = call->around;
    if (call->acts) {
        g_eval_cancel_requested = call->asked;
        step->stop.pair.query = call->news;
    }
    bool made = step->maker.made != call->made;
    if (!out || (call->kind == CETTA_OUTSIDE_FREE && !made))
        return;
    if (!call->call)
        eval_outside_call_describe(call);
    bool interrupted = out->kind == CETTA_CALL_INTERRUPTED ||
        out->kind == CETTA_CALL_SUSPENDED ||
        (g_eval_completion_tracker && g_eval_completion_tracker->interrupted);
    /* What it read or did in the program is not told by its reply. */
    bool inside = call->spaces || call->ran_code;
    bool none = call->kind == CETTA_OUTSIDE_OWN && eval_outside_found_none(out->term);
    bool acted = call->acts && !none;
    if (acted ? interrupted && call->kind == CETTA_OUTSIDE_WAITS
              : interrupted || inside)
        return;
    if (acted && call->polls)
        petta_eval_step_show(step);
    cetta_outside_record_keep(&step->outside, &(CettaOutsideEntry){
        .call = call->call, .relation = call->told != NULL,
        .question = (uint32_t)call->question,
        .reply = g_petta_pending_raise ? cetta_call_raised(g_petta_pending_raise) : *out,
        .acts = acted, .moves = call->moves && !none,
        .spent = acted && (interrupted || inside)});
    /* What it made until now may be known outside. */
    if (acted)
        cetta_maker_renew(&step->maker);
}

/* The innermost transaction that the calling thread is in and that is not over yet. */
static PettaEvalTransaction *petta_eval_open_transaction(void) {
    PettaEvalTransaction *transaction = petta_eval_active_transaction();
    return transaction && (!transaction->step || petta_eval_undecided_step())
        ? transaction : NULL;
}

static PettaEvalTransaction *petta_eval_outermost_transaction(PettaEvalTransaction *inner) {
    while (inner && inner->parent)
        inner = inner->parent;
    return inner;
}

static void petta_eval_transaction_put_off(PettaEvalTransaction *transaction,
                                           const PettaEvalDeed *deed) {
    if (transaction->deed_len == transaction->deed_cap) {
        transaction->deed_cap = transaction->deed_cap ? transaction->deed_cap * 2u : 4u;
        transaction->deeds = cetta_realloc(transaction->deeds,
            transaction->deed_cap * sizeof(*transaction->deeds));
    }
    transaction->deeds[transaction->deed_len++] = *deed;
}

bool eval_once_committed(EvalDeed *deed, CettaTurn *turn, void *context, uint64_t subject,
                         Space *space, uint64_t since) {
    eval_note_act();
    PettaEvalTransaction *transaction = petta_eval_open_transaction();
    if (!transaction)
        return false;
    petta_eval_transaction_put_off(transaction,
        &(PettaEvalDeed){.deed = deed, .turn = turn, .context = context, .subject = subject,
                         .space = space, .pin = space ? space_lifetime_pin(space) : NULL,
                         .since = since});
    if (turn)
        petta_eval_step_sets(context, eval_outside_name(subject));
    return true;
}

void eval_outside_asked(const void *context, uint64_t subject) {
    space_look_ask_name(context, eval_outside_name(subject));
}

void eval_outside_changed(const void *context, uint64_t subject) {
    space_look_name_changed(context, eval_outside_name(subject));
}

uint64_t eval_transaction_number(uint64_t *outermost) {
    PettaEvalTransaction *transaction = petta_eval_open_transaction();
    *outermost = transaction ? petta_eval_outermost_transaction(transaction)->number : 0u;
    return transaction ? transaction->number : 0u;
}

uint64_t eval_transaction_loads(const void *table, SymbolId name) {
    PettaEvalTransaction *transaction = petta_eval_open_transaction();
    if (!transaction)
        return 0u;
    transaction->loads = true;
    petta_eval_step_sets(table, name);
    return transaction->number;
}

bool eval_transaction_around(uint64_t number) {
    const PettaEvalTransaction *transaction = petta_eval_active_transaction();
    while (transaction && transaction->number != number)
        transaction = transaction->parent;
    return transaction != NULL;
}

bool eval_once_over(CettaOutsideLetGo *let_go, void *context, uint64_t subject,
                    bool outermost) {
    PettaEvalTransaction *transaction = petta_eval_open_transaction();
    if (outermost)
        transaction = petta_eval_outermost_transaction(transaction);
    if (!transaction)
        return false;
    cetta_outside_record_hold(&transaction->outside, let_go, context, subject);
    return true;
}

bool eval_put_off(EvalDeed *deed, const void *context, uint64_t subject, Space **space) {
    for (const PettaEvalTransaction *transaction = petta_eval_open_transaction(); transaction;
         transaction = transaction->parent)
        for (size_t i = transaction->deed_len; i; i--) {
            const PettaEvalDeed *at = &transaction->deeds[i - 1u];
            if (at->deed != deed || at->context != context || at->subject != subject)
                continue;
            if (space)
                *space = at->space;
            return true;
        }
    return false;
}

/* TRANSACTION, which holds nothing, is over.  What it has put off counts if it is about
 * something that has begun SINCE a transaction: all of it does where this one stands (0),
 * where it fails what is about something begun in it (its own number), and nothing where it
 * begins again (EVAL_NOTHING_SINCE).  One inside another leaves what counts to that. */
#define EVAL_NOTHING_SINCE UINT64_MAX
static void petta_eval_transaction_do(PettaEvalTransaction *transaction, uint64_t since) {
    for (size_t i = 0u; i < transaction->deed_len; i++) {
        const PettaEvalDeed *deed = &transaction->deeds[i];
        bool counts = deed->since >= since;
        if (counts && transaction->parent) {
            petta_eval_transaction_put_off(transaction->parent, deed);
            continue;
        }
        deed->deed(deed->context, deed->subject, deed->space, counts);
        space_lifetime_unpin(deed->pin);
    }
    transaction->deed_len = 0u;
}

/* LOST counts for nothing: what it has put off is not done, and whatever it made since it
 * last acted ends. */
static void petta_eval_step_forget(PettaEvalTransaction *lost) {
    petta_eval_transaction_do(lost, EVAL_NOTHING_SINCE);
    const CettaOutsideRecord *outside = &lost->outside;
    size_t from = outside->acted_len > outside->given ? outside->acted_len : outside->given;
    for (size_t i = from; i < outside->len; i++) {
        const Atom *reply = outside->entries[i].reply.term;
        if (reply && reply->kind == ATOM_EXPR && reply->expr.len == 2u &&
            atom_is_symbol(reply->expr.elems[0], "io:pending"))
            cetta_library_forget_request(g_library_context, reply->expr.elems[1]);
    }
    if (lost->maker.made)
        cetta_native_handle_close_made_by(g_library_context, lost->maker.number);
}

/* What the next try is to know of LOST, which another branch came before. */
static CettaOutsideRecord petta_eval_step_hand_over(PettaEvalTransaction *lost) {
    petta_eval_step_forget(lost);
    CettaOutsideRecord outside = lost->outside;
    lost->outside = (CettaOutsideRecord){0};
    cetta_outside_record_again(&outside);
    outside.step = lost->number;
    return outside;
}
