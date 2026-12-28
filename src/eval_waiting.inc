/* ── When a firing happens (lib/waiting.metta, waiting_rules.h) ─────────────
 *
 *   (await F)        once, as soon as it can
 *   (whenever F)     each time it can, and it stays
 *   (choose F ...)   once and now, the first that can; no answer where none can
 *   (else F K)       the same, or else K
 *   (par P ...)      each process P by itself: a rule that waits for nothing
 *   (waiting S)      the rules that wait at the space S, a space themselves
 *   (tf:wake L R)    the turn of the rule R that waits in the list L
 *
 * F is a transform, a choice of several, or one of these quoted, and nothing of
 * it runs before it is chosen.  Each of these forms makes one firing.  An await and
 * a whenever fire nothing themselves and answer ().  They are left waiting at the
 * space their first transform names, as the calls they are written as, so what they
 * answer never tells whether they could have fired at once.  A turn fires one if it
 * can, takes it from the list
 * in the same step (cetta_transform_run_rule), and leaves with every space it
 * asked, that of each alternative, the question whose answer makes it ready
 * again.  A transform that takes nothing fires in one turn, if its rule stays,
 * on all that the rule has not fired on yet (rule_memory.h). */

/* What follows from the firings of such a turn.  All of them are made while the
 * rule looks, and each leaves an expression of the program.  They stand in the line
 * then, with the number of that turn, and whoever takes them evaluates the next and
 * lets the others stand: where one fails, those are not lost. */
typedef struct EvalFirings {
    WaitingWork work;
    Arena arena;
    Atom **forms;
    size_t len, cap, given;
    _Atomic uint32_t users;
} EvalFirings;

/* Where the turn that is evaluated on this thread leaves them. */
static _Thread_local EvalFirings **g_eval_firings;

static void eval_firings_release(WaitingWork *work) {
    EvalFirings *firings = (EvalFirings *)work;
    if (atomic_fetch_sub_explicit(&firings->users, 1u, memory_order_acq_rel) != 1u)
        return;
    arena_free(&firings->arena);
    free(firings->forms);
    free(firings);
}

/* The next of those who have been taken from UNIVERSE's line. */
static Atom *eval_firings_next(WaitingWork *work, Arena *arena, TermUniverse *universe) {
    (void)arena;
    EvalFirings *firings = (EvalFirings *)work;
    Atom *form = firings->forms[firings->given++];
    if (firings->given < firings->len) {
        atomic_fetch_add_explicit(&firings->users, 1u, memory_order_relaxed);
        waiting_work_stand(&firings->work, universe);
    }
    return form;
}

typedef struct EvalMoment {
    Atom **arms;          /* the transforms of F, in the order they are tried */
    size_t len, cap;
    Atom *answer;         /* where nothing has fired: K, or a value */
    bool evaluates;       /* the answer is code */
    bool later;           /* nothing is to fire in this call */
    size_t arm;           /* the one that is tried; its run is the producer's */
    bool fired;
    bool settled;         /* an arm has been chosen, or none */
    bool undecided;       /* the arm may still fire (CettaTransformObservation) */
    Atom *call;
    Atom *home;           /* names the space whose list is asked for, or where */
    Atom *leaves;         /* ... these rules are left if nothing has fired */
    Atom *list;           /* the list in which */
    Atom *row;            /* ... this rule waits, whose turn it is */
    bool stays;
    WaitingTurn *turn;    /* over once the rule has fired or found nothing */
    const Space *moves;   /* the rule goes to this list, where its name is now */
} EvalMoment;

static bool eval_moment_head(const Atom *form, CettaTransformName name) {
    return atom_head_symbol_id(form) == cetta_transform_name_id(name);
}

/* The transforms of the firing FORM; false where it is none. */
static bool eval_moment_arms(EvalMoment *moment, Arena *a, Atom *form) {
    while (form->kind == ATOM_EXPR && form->expr.len == 2u &&
           atom_head_symbol_id(form) == g_builtin_syms.quote)
        form = form->expr.elems[1];
    if (form->kind != ATOM_EXPR || form->expr.len < 2u)
        return false;
    if (eval_moment_head(form, CETTA_TRANSFORM_NAME_CHOOSE)) {
        bool all = true;
        for (CettaExprIndex i = 1u; all && i < form->expr.len; i++)
            all = eval_moment_arms(moment, a, form->expr.elems[i]);
        return all;
    }
    if (!eval_moment_head(form, CETTA_TRANSFORM_NAME_TRANSFORM) ||
        (form->expr.len != 4u && form->expr.len != 5u))
        return false;
    if (moment->len == moment->cap) {
        size_t cap = moment->cap ? moment->cap * 2u : 4u;
        Atom **arms = arena_alloc(a, cap * sizeof(*arms));
        if (!arms)
            return false;
        if (moment->len)
            memcpy(arms, moment->arms, moment->len * sizeof(*arms));
        moment->arms = arms;
        moment->cap = cap;
    }
    moment->arms[moment->len++] = form;
    return true;
}

static Atom *eval_moment_refuse(EvalTransformProducer *producer,
                                const char *reason) {
    return atom_error(&producer->source, producer->moment->call,
                      atom_symbol(&producer->source, reason));
}

/* The waiting list of the moment's home, as a value; NULL with *ERROR where
 * that is no space.  A name of PeTTa's that nobody has written to yet stands
 * for an empty space, and gets it here. */
static Atom *eval_moment_list(EvalTransformProducer *producer, Atom **error) {
    Space *space = NULL;
    producer->context.makes = true;
    if (!producer->host.resolve_space(&producer->context, producer->moment->home,
                                      &space) || !space) {
        *error = eval_moment_refuse(producer, "WaitingExpectsSpace");
        return NULL;
    }
    return atom_space(&producer->source, eval_waiting_list(space));
}

/* The moment fires FORM.  False where memory ran out; where FORM is no firing,
 * or one of its transforms is malformed, that is the answer. */
static bool eval_moment_firing(EvalTransformProducer *producer, Atom *form) {
    Arena *a = &producer->source;
    EvalMoment *moment = producer->moment;
    if (!eval_moment_arms(moment, a, form)) {
        producer->error = eval_moment_refuse(producer, "FiringExpected");
        return producer->error != NULL;
    }
    for (size_t i = 0u; i < moment->len; i++) {
        Atom *malformed = cetta_transform_malformed_source(
            a, moment->arms[i]->expr.elems[2]);
        if (!malformed)
            continue;
        producer->error = atom_error(a, atom_deep_copy(a, malformed),
                                     atom_symbol(a, "MalformedTransformSource"));
        return producer->error != NULL;
    }
    return true;
}

/* The processes of the call WRITTEN are left at the program's own space, each as a
 * rule that takes nothing and so is ready at once.  False where memory ran out. */
static bool eval_moment_start(EvalTransformProducer *producer, Atom *written) {
    Arena *a = &producer->source;
    EvalMoment *moment = producer->moment;
    moment->home = producer->host.dialect == CETTA_TRANSFORM_DIALECT_HE
        ? atom_space(a, producer->context.root)
        : atom_symbol_id(a, g_builtin_syms.self);
    moment->answer = atom_unit(a);
    Atom *await = atom_symbol_id(a, cetta_transform_name_id(CETTA_TRANSFORM_NAME_AWAIT));
    Atom *transform =
        atom_symbol_id(a, cetta_transform_name_id(CETTA_TRANSFORM_NAME_TRANSFORM));
    const CettaExprLen len = written->expr.len - 1u;
    Atom **rules = arena_alloc(a, len * sizeof(*rules));
    if (!moment->home || !moment->answer || !await || !transform || !rules)
        return false;
    for (CettaExprIndex i = 0u; i < len; i++) {
        Atom *process = atom_deep_copy(a, written->expr.elems[i + 1u]);
        Atom *parts[4] = {transform, moment->home, moment->answer, process};
        Atom *firing = process ? atom_expr(a, parts, 4u) : NULL;
        rules[i] = firing ? atom_expr2(a, await, firing) : NULL;
        if (!rules[i])
            return false;
    }
    moment->leaves = atom_expr(a, rules, len);
    return moment->leaves != NULL;
}

/* PRODUCER is to answer CALL, one of the forms above, whose rule is the call as
 * WRITTEN.  False where memory ran out. */
static bool eval_moment_open(EvalTransformProducer *producer, Atom *call,
                             Atom *written) {
    Arena *a = &producer->source;
    EvalMoment *moment = arena_alloc(a, sizeof(*moment));
    if (!moment)
        return false;
    *moment = (EvalMoment){.call = call};
    producer->moment = moment;
    Atom **args = call->expr.elems;
    if (eval_moment_head(call, CETTA_TRANSFORM_NAME_WAITING)) {
        moment->home = args[1];
        return true;
    }
    if (eval_moment_head(call, CETTA_TRANSFORM_NAME_PAR))
        return eval_moment_start(producer, written);
    Atom *firing = args[1];
    if (eval_moment_head(call, CETTA_TRANSFORM_NAME_WAKE)) {
        moment->list = args[1];
        moment->row = args[2];
        moment->stays = eval_moment_head(args[2], CETTA_TRANSFORM_NAME_WHENEVER);
        moment->turn = args[1]->kind == ATOM_GROUNDED && args[1]->ground.gkind == GV_SPACE
            ? waiting_turn_of(args[1]->ground.ptr) : NULL;
        /* What else has been put into the list is no rule. */
        if (!moment->turn || args[2]->kind != ATOM_EXPR || args[2]->expr.len != 2u ||
            !(moment->stays || eval_moment_head(args[2], CETTA_TRANSFORM_NAME_AWAIT)))
            return true;
        if (!eval_moment_firing(producer, args[2]->expr.elems[1]))
            return false;
        bool changes = false;
        for (size_t i = 0u; !changes && i < moment->len; i++)
            changes = moment->arms[i]->expr.len != 4u ||
                cetta_transform_sources_take(moment->arms[i]->expr.elems[2]);
        if (!changes)
            waiting_turn_shares(moment->turn);
        return true;
    }
    bool now = !eval_moment_head(call, CETTA_TRANSFORM_NAME_AWAIT) &&
        !eval_moment_head(call, CETTA_TRANSFORM_NAME_WHENEVER);
    if (eval_moment_head(call, CETTA_TRANSFORM_NAME_ELSE)) {
        moment->answer = args[2];
        moment->evaluates = true;
    } else if (eval_moment_head(call, CETTA_TRANSFORM_NAME_CHOOSE)) {
        firing = call;
    }
    if (!eval_moment_firing(producer, firing))
        return false;
    if (now || producer->error)
        return true;
    moment->later = true;
    moment->home = moment->arms[0]->expr.elems[1];
    Atom *rule = atom_deep_copy(a, written);
    moment->leaves = rule ? atom_expr(a, &rule, 1u) : NULL;
    moment->answer = atom_unit(a);
    return moment->leaves && moment->answer;
}

/* The firing that takes the rule whose turn it is to LIST. */
static Atom *eval_moment_move(EvalTransformProducer *producer, Space *list) {
    Arena *a = &producer->source;
    EvalMoment *moment = producer->moment;
    Atom *parts[5] = {
        atom_symbol_id(a, cetta_transform_name_id(CETTA_TRANSFORM_NAME_TRANSFORM)),
        moment->list, atom_unit(a), moment->row, atom_space(a, list)};
    return parts[0] && parts[2] && parts[4] ? atom_expr(a, parts, 5u) : NULL;
}

/* The arm that is to be tried has its run.  Otherwise *VALUE says why not, or
 * nothing where memory ran out. */
static bool eval_moment_run(EvalTransformProducer *producer, Atom **value) {
    EvalMoment *moment = producer->moment;
    Atom *arm = moment->arms[moment->arm];
    Space *space = NULL;
    if (!producer->host.resolve_space(&producer->context, arm->expr.elems[1],
                                      &space)) {
        *value = eval_moment_refuse(producer, "WaitingExpectsSpace");
        return false;
    }
    WaitingRule *rule = moment->turn ? moment->turn->rule : NULL;
    Space *to = rule && moment->arm == 0u && space &&
        waiting_rule_moves(rule, cetta_library_program_space(g_library_context, space))
        ? eval_waiting_list(space) : NULL;
    moment->moves = to;
    if (to)
        arm = eval_moment_move(producer, to);
    if (!arm || !eval_transform_producer_take(producer, arm, CETTA_TRANSFORM_ONE_FIRING))
        return false;
    *value = producer->error;
    if (producer->error)
        return false;
    RuleMemory *memory = rule && moment->stays && !moment->moves
        ? waiting_rule_memory(rule) : NULL;
    if (memory)
        memory->arm = (uint32_t)moment->arm;
    if (moment->row)
        cetta_transform_run_rule(producer->run, moment->list, moment->row,
                                 waiting_rule_row(rule),
                                 moment->stays && !moment->moves, memory);
    if (rule)
        cetta_transform_run_rests(producer->run, waiting_rule_look(rule));
    return true;
}

/* Look at the arms in turn until one fires, and after a firing that is not to
 * be the last, on from there.  None is tried after one that may still fire. */
static CettaTransformOutcome eval_moment_try(EvalTransformProducer *producer,
                                             Atom **value) {
    EvalMoment *moment = producer->moment;
    for (; moment->arm < moment->len; moment->arm++) {
        if (!producer->run && !eval_moment_run(producer, value)) {
            moment->settled = true;
            return *value ? CETTA_TRANSFORM_ERROR : CETTA_TRANSFORM_INTERRUPTED;
        }
        waiting_rules_left_at(moment->moves);
        CettaTransformOutcome outcome =
            cetta_transform_run_next(producer->run, value);
        waiting_rules_left_at(NULL);
        CettaTransformObservation found = cetta_transform_run_observation(producer->run);
        bool ends = found.completion != CETTA_TRANSFORM_PENDING;
        moment->undecided = outcome == CETTA_TRANSFORM_NONE && found.undecided;
        if (moment->moves && !moment->undecided &&
            (outcome == CETTA_TRANSFORM_FIRED || outcome == CETTA_TRANSFORM_NONE)) {
            /* It went, or had been cancelled: nothing more is its. */
            cetta_transform_run_close(producer->run);
            producer->run = NULL;
            *value = NULL;
            moment->fired = moment->settled = true;
            return CETTA_TRANSFORM_NONE;
        }
        if (outcome != CETTA_TRANSFORM_NONE) {
            /* In HE a question that ends in an error answers for one match, and
             * another may still fire. */
            moment->fired = true;
            moment->settled = ends || (outcome == CETTA_TRANSFORM_FIRED &&
                                       !cetta_transform_run_goes_on(producer->run));
            return outcome;
        }
        if (found.completion == CETTA_TRANSFORM_SELECTED_FIRING_COMPLETE) {
            moment->fired = moment->settled = true;
            return outcome;
        }
        cetta_transform_run_close(producer->run);
        producer->run = NULL;
        if (moment->undecided)
            break;
    }
    return CETTA_TRANSFORM_NONE;
}

/* What follows from a firing that answers VALUE is left for later, as
 * eval_transform_producer_next would answer it.  False where memory ran out. */
static bool eval_moment_leave(EvalTransformProducer *producer, Atom *value) {
    if (producer->into)
        return true;
    EvalFirings *firings = *g_eval_firings;
    if (!firings) {
        firings = calloc(1u, sizeof(*firings));
        if (!firings)
            return false;
        firings->work = (WaitingWork){
            .place.since = producer->moment->turn->since,
            .form = eval_firings_next, .drop = eval_firings_release};
        arena_init_detached(&firings->arena);
        firings->arena.read_elsewhere = true;
        atomic_init(&firings->users, 1u);
        *g_eval_firings = firings;
    }
    if (firings->len == firings->cap) {
        size_t cap = firings->cap ? firings->cap * 2u : 8u;
        Atom **forms = realloc(firings->forms, cap * sizeof(*forms));
        if (!forms)
            return false;
        firings->forms = forms;
        firings->cap = cap;
    }
    Arena *a = &firings->arena;
    Atom *form = atom_deep_copy(a, value);
    if (form && !producer->caller) {
        Atom *destination = atom_deep_copy(a, producer->destination);
        form = destination ? atom_expr2(a, destination, form) : NULL;
    }
    if (form && producer->host.dialect != CETTA_TRANSFORM_DIALECT_HE)
        form = atom_expr2(a, atom_symbol_id(a, producer->caller ? g_builtin_syms.eval
                                                                : g_builtin_syms.reduce), form);
    firings->forms[firings->len] = form;
    firings->len += form != NULL;
    return form != NULL;
}

/* One firing of the first arm that can fire, or, of a rule that goes on, all.
 * Beside other branches it is so at one moment that none can: whoever changes
 * what an arm has asked, while the later ones are looked at, is told of. */
static CettaTransformOutcome eval_moment_fire(EvalTransformProducer *producer,
                                              Atom **value) {
    EvalMoment *moment = producer->moment;
    WaitingRule *rule = moment->turn ? moment->turn->rule : NULL;
    bool alone = !cetta_shared_transition_scope_active();
    if (rule && alone)
        cetta_shared_transition_scope_enter();
    CettaLook own = {0};
    CettaLook *look = rule ? waiting_rule_look(rule) : !alone ? &own : NULL;
    CettaTransformOutcome outcome;
    bool again;
    do {
        if (look)
            space_look_read(look);
        outcome = eval_moment_try(producer, value);
        while (rule && !moment->settled && outcome == CETTA_TRANSFORM_FIRED)
            outcome = eval_moment_leave(producer, *value)
                ? eval_moment_try(producer, value) : CETTA_TRANSFORM_INTERRUPTED;
        if (look)
            space_look_rest(look);
        /* A rule that waits has another turn instead. */
        again = look == &own && !moment->settled &&
            outcome == CETTA_TRANSFORM_NONE && space_look_told(&own);
        if (again)
            moment->arm = 0u;
        space_look_end(&own);
    } while (again);
    if (rule && alone)
        cetta_shared_transition_scope_leave();
    /* The same atoms may be there again, for it or for a rule equal to it. */
    if (rule && moment->settled && outcome != CETTA_TRANSFORM_ERROR)
        waiting_rule_wake(rule);
    else if (rule && !moment->settled && outcome == CETTA_TRANSFORM_NONE &&
             !moment->undecided && !space_look_told(look) &&
             rule_memory_looked(waiting_rule_memory(rule)))
        waiting_rule_wake(rule);
    if (rule && (moment->settled || outcome == CETTA_TRANSFORM_NONE)) {
        waiting_turn_end(moment->turn);
        moment->turn = NULL;
    }
    return outcome;
}

/* waiting_rule_left */
static void eval_rule_left(void *context, uint64_t row, Space *home, bool stands) {
    (void)context;
    if (stands)
        waiting_rule_left(home, (AtomId)row);
}

/* RULE as its turns can read it: what a file that is loaded into another space than the
 * program's own calls &self is that space. */
static Atom *eval_rule_to_keep(EvalTransformProducer *producer, Atom *rule) {
    Space *own = cetta_library_program_space(g_library_context, producer->context.root);
    if (!cetta_library_loads_elsewhere(g_library_context, own))
        return rule;
    Registry names;
    registry_init(&names);
    registry_bind_id(&names, g_builtin_syms.self, atom_space(&producer->source, own));
    rule = eval_read_registry_words(&names, NULL, &producer->source, rule);
    registry_free(&names);
    return rule;
}

/* RULE is left in the list that LIST_REF is.  The error that refuses it, or NULL. */
static Atom *eval_moment_leave_rule(EvalTransformProducer *producer, Atom *list_ref,
                                    Atom *rule) {
    Space *list = list_ref->ground.ptr;
    rule = eval_rule_to_keep(producer, rule);
    waiting_rules_left_at(list);
    Atom *error = producer->host.add_atom(&producer->context, list_ref, rule);
    waiting_rules_left_at(NULL);
    const Space *copy = error ? list : eval_transaction_space(list, false);
    /* It is the last there, and comes to the list with the transaction. */
    if (copy != list)
        (void)eval_once_committed(eval_rule_left, NULL, NULL,
            space_get_atom_id_at64(copy, space_length64(copy) - 1u),
            space_waiting_home(list), 0u);
    return error;
}

/* The first answer of PRODUCER's moment, as cetta_transform_run_next gives a
 * run's.  Where nothing has fired, what is to be answered instead stays in the
 * moment. */
static CettaTransformOutcome eval_moment_next(EvalTransformProducer *producer,
                                              Atom **value) {
    EvalMoment *moment = producer->moment;
    if (moment->settled)
        return producer->run ? cetta_transform_run_next(producer->run, value)
                             : CETTA_TRANSFORM_NONE;
    CettaTransformOutcome outcome = moment->later || moment->len == 0u
        ? CETTA_TRANSFORM_NONE : eval_moment_fire(producer, value);
    moment->settled = moment->settled || outcome == CETTA_TRANSFORM_NONE;
    if (moment->fired || outcome != CETTA_TRANSFORM_NONE) {
        moment->answer = NULL;
        return outcome;
    }
    if (!moment->home)
        return CETTA_TRANSFORM_NONE;
    Atom *list = eval_moment_list(producer, value);
    for (CettaExprIndex i = 0u;
         list && !*value && moment->leaves && i < moment->leaves->expr.len; i++)
        *value = eval_moment_leave_rule(producer, list, moment->leaves->expr.elems[i]);
    if (list && !moment->leaves)
        moment->answer = list;
    if (!*value)
        return CETTA_TRANSFORM_NONE;
    moment->answer = NULL;
    return CETTA_TRANSFORM_ERROR;
}

/* RULE's turn as an expression of the program, made in A; its answers are the
 * continuation's.  NULL where memory ran out. */
static Atom *eval_waiting_call(Arena *a, const WaitingRule *rule) {
    Space *list = waiting_rule_list(rule);
    Atom *row = term_universe_copy_atom(list->native.universe, a,
                                        waiting_rule_row(rule));
    Atom *head = atom_symbol_id(a, cetta_transform_name_id(CETTA_TRANSFORM_NAME_WAKE));
    Atom *place = atom_space(a, list);
    return row && head && place ? atom_expr3(a, head, place, row) : NULL;
}
