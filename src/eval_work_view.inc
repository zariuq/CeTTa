/* A view owns detached descriptions. A ticket confers only one choice
 * on the matching work owner at the observed work and Space revisions. */
typedef struct {
    uint64_t owner, epoch, occurrence;
    SpaceReadToken source;
} WorkTicket;

static const char work_ticket_kind[] = "work-ticket";

static Atom *work_coordinate(Arena *a, uint64_t n) {
    char text[32];
    snprintf(text, sizeof(text), "%" PRIu64, n);
    return atom_string(a, text);
}

static bool work_selectable(EvalWork *work, size_t index) {
    if (work->state != EVAL_WORK_LIVE || !work->hub_ready || work->controller_live || work->pending || work->selected)
        return false;
    const CettaSelectionAutomaton *schedule = &work->hub.schedule;
    return index == 0u || schedule->lane[schedule->state] == CETTA_SELECTION_LANE_NEWEST;
}

static Atom *work_view(EvalWork *work, Arena *a) {
    size_t queued = work->hub_ready ? cetta_continuation_hub_length(&work->hub) : 0u;
    if (queued > SIZE_MAX / sizeof(Atom *) - 5u) return NULL;
    Atom **rows = arena_alloc(a, (queued + 5u) * sizeof(*rows));
    if (!rows) return NULL;
    size_t count = 0;
    SpaceReadToken read = space_read_token(work->space);
    const CettaOwnedReturn *input = work->flow && work->state == EVAL_WORK_LIVE
        ? cetta_owned_bind_pending(&work->flow->bind) : NULL;
    Atom *operation = work->source;
    if (operation->kind == ATOM_EXPR && operation->expr.len)
        operation = operation->expr.elems[0];
    Atom *info[] = {atom_symbol(a, "Work:Source"),
        operation->kind == ATOM_SYMBOL ? operation : atom_symbol(a, "dynamic"),
        work_coordinate(a, read.instance_id), work_coordinate(a, read.revision),
        work_coordinate(a, work->epoch),
        work->route == EVAL_WORK_ROUTE_COMPLETED ? atom_symbol(a, "unmetered")
                                                 : work_coordinate(a, work->transitions),
        work_coordinate(a, work->taken), atom_symbol(a, work->observer ? work->observer : "prefix")};
    rows[count++] = atom_expr(a, info, 8u);
    bool terminal = work->state == EVAL_WORK_FAILED || work->state == EVAL_WORK_COMPLETE;
    bool active = !terminal && (!work->hub_ready || work->controller_live);
    rows[count++] = atom_expr2(a, atom_symbol(a, "Work:State"),
        eval_work_state_atom(a, work, work->paused || input != NULL));
    for (size_t i = 0u; i < queued + active; ++i) {
        const CettaOwnedContinuation *entry = i < queued
            ? cetta_continuation_hub_at(&work->hub, i) : NULL;
        uint64_t occurrence = entry ? entry->occurrence_id :
            input ? work->flow->bind.producer.accepted + 1u : 0u;
        uint64_t parent = entry ? entry->parent_occurrence_id : 0u;
        bool select = entry && work_selectable(work, i);
        bool edit = input && !work->flow->replacement;
        Atom *ticket = atom_symbol(a, "Work:ReadOnly");
        if (select || edit) {
            WorkTicket *grant = cetta_malloc(sizeof(*grant));
            *grant = (WorkTicket){work->id, work->epoch, occurrence, read};
            uint64_t id;
            if (!cetta_native_handle_alloc(g_library_context, work_ticket_kind,
                                            grant, free, &id)) {
                free(grant);
                return NULL;
            }
            ticket = cetta_native_handle_owned_atom(g_library_context, a, work_ticket_kind, id);
            if (!ticket) {
                cetta_native_handle_close(g_library_context, work_ticket_kind, id);
                return NULL;
            }
        }
        Atom *fields[] = {atom_symbol(a, "Work:Pending"), ticket,
            work_coordinate(a, occurrence), work_coordinate(a, parent),
            atom_symbol(a, edit ? "Work:Replace" : select ? "Work:Select" : "Work:Resume")};
        rows[count++] = atom_expr(a, fields, 5u);
        if (input) {
            Atom *value = input->outcome.term;
            Atom *consumer = work->flow->replacement ? atom_symbol_id(a, work->flow->replacement) :
                work->flow->consumer;
            rows[count++] = atom_expr3(a, atom_symbol(a, "Work:Next"), ticket, consumer);
            if (!atom_has_identity_grounded(value) && !atom_has_vars(value))
                rows[count++] = atom_expr3(a, atom_symbol(a, "Work:Input"), ticket,
                                           atom_deep_copy(a, value));
        }
    }
    Space *view = space_new_data_view(eval_current_term_universe(), rows, count);
    if (!view) return NULL;
    held_space_register(view, false);
    eval_note_act();
    return atom_space(a, view);
}

/* A replacement has the same unary interface. The live evaluator still
 * checks the actual result, including any dependent return obligation. */
static bool work_same_interface(EvalWork *work, Arena *a, Atom *head) {
    if (!work_unary_equation(work, head)) return false;
    Atom **old = NULL, **next = NULL;
    SpaceTypeReading reading = cetta_type_reading(work->language);
    uint32_t m = space_declared_types(work->space, reading, a, work->flow->consumer, &old);
    uint32_t n = space_declared_types(work->space, reading, a, head, &next);
    const CettaOwnedReturn *input = cetta_owned_bind_pending(&work->flow->bind);
    bool same = input && m == n;
    bool fits = n == 0;
    for (uint32_t i = 0; same && i < n; ++i) {
        same = atom_alpha_eq(old[i], next[i]);
        if (!same || fits || get_function_arg_count(next[i]) != 1u) continue;
        Atom *value = input->outcome.term;
        Atom *domain = he_type_domain(next[i]->expr.elems[1],
            eval_current_profile_enables_dependent_telescope()).formal;
        /* Inspect the retained value, never evaluate it to certify an edit.
         * The two signatures agree also on any dependent return type. */
        if (atom_is_meta_type(domain))
            fits = atom_meta_type_accepts(a, domain, value);
        else if (he_value_checked_formal(domain))
            fits = he_value_fits_literal_formal(value, domain);
        else if (atom_is_symbol_id(domain, g_builtin_syms.undefined_type) ||
                 domain->kind == ATOM_VAR)
            fits = true;
        else {
            Atom **types = NULL;
            uint32_t count = space_declared_types(work->space, reading, a, value, &types);
            for (uint32_t j = 0; !fits && j < count; ++j)
                fits = atom_alpha_eq(types[j], domain);
            free(types);
        }
    }
    free(old);
    free(next);
    return same && fits;
}

static Atom *work_control(EvalWork *work, Arena *a, Atom *call,
                          Atom *token, Atom *replacement) {
    WorkTicket *ticket = cetta_native_handle_get_owned(
        g_library_context, work_ticket_kind, token);
    if (!ticket || work->state != EVAL_WORK_LIVE || ticket->owner != work->id || ticket->epoch != work->epoch ||
        !space_read_token_matches_live_space(ticket->source, work->space))
        return atom_error(a, call, atom_symbol(a, "WorkStaleTicket"));
    if (work->epoch == UINT64_MAX)
        return atom_error(a, call, atom_symbol(a, "WorkEpochCapacity"));
    if (!eval_may_act())
        return NULL;
    if (replacement) {
        if (!work->flow || !cetta_owned_bind_pending(&work->flow->bind) ||
            ticket->occurrence != work->flow->bind.producer.accepted + 1u ||
            work->flow->replacement || !work_same_interface(work, a, replacement))
            return atom_error(a, call, atom_symbol(a, "WorkIncompatibleConsumer"));
        work->flow->replacement = atom_symbol_current_id(replacement);
    } else {
        size_t length = cetta_continuation_hub_length(&work->hub);
        size_t i = 0;
        while (i < length &&
               cetta_continuation_hub_at(&work->hub, i)->occurrence_id != ticket->occurrence)
            ++i;
        if (i == length || !work_selectable(work, i))
            return atom_error(a, call, atom_symbol(a, "WorkSelectionRefused"));
        work->selected = ticket->occurrence;
    }
    work->epoch++;
    return atom_unit(a);
}
