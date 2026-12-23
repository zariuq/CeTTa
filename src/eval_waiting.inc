/* ── When a firing happens (lib/waiting.metta, waiting_rules.h) ─────────────
 *
 *   (await F)        once: now, or as soon as it can
 *   (whenever F)     each time it can, and the rule stays
 *   (choose F ...)   once and now, the first that can; no answer where none can
 *   (else F K)       the same, or else K
 *   (waiting S)      the rules that wait at the space S, a space themselves
 *   (tf:wake L R)    the turn of the rule R that waits in the list L
 *
 * F is a transform, a choice of several, or one of these quoted, and nothing of
 * it runs before it is chosen.  Each of these forms makes one firing.  What is
 * not to fire now is left waiting at the space its first transform names, as
 * the call it is written as.  A turn fires it if it can, takes it from the list
 * in the same step (cetta_transform_run_rule), and leaves with every space it
 * asked, that of each alternative, the question whose answer makes it ready
 * again.  A transform that takes nothing answers in one turn, if its rule
 * stays, with all that the rule has not fired on yet (rule_memory.h). */
typedef struct EvalMoment {
    Atom **arms;          /* the transforms of F, in the order they are tried */
    size_t len, cap;
    Atom *answer;         /* where nothing has fired: K, or a value */
    bool evaluates;       /* the answer is code */
    bool later;           /* nothing is to fire in this call */
    size_t arm;           /* the one that is tried; its run is the producer's */
    bool fired;
    bool settled;         /* an arm has been chosen, or none */
    Atom *call;
    Atom *home;           /* names the space whose list is asked for, or where */
    Atom *leaves;         /* ... this rule is left if nothing has fired */
    Atom *list;           /* the list in which */
    Atom *row;            /* ... this rule waits, whose turn it is */
    bool stays;
    WaitingTurn *turn;    /* over once the rule has fired or found nothing */
    bool moves;           /* the rule goes to the list where its name is now */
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
        producer->context.makes = true;
        return eval_moment_firing(producer, args[2]->expr.elems[1]);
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
    moment->later = eval_moment_head(call, CETTA_TRANSFORM_NAME_WHENEVER);
    moment->home = moment->arms[0]->expr.elems[1];
    moment->leaves = atom_deep_copy(a, written);
    moment->answer = atom_unit(a);
    return moment->leaves && moment->answer;
}

/* The firing that takes the rule whose turn it is to the list of SPACE. */
static Atom *eval_moment_move(EvalTransformProducer *producer, Space *space) {
    Arena *a = &producer->source;
    EvalMoment *moment = producer->moment;
    Atom *parts[5] = {
        atom_symbol_id(a, cetta_transform_name_id(CETTA_TRANSFORM_NAME_TRANSFORM)),
        moment->list, atom_unit(a), moment->row,
        atom_space(a, eval_waiting_list(space))};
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
    moment->moves = rule && moment->arm == 0u && space &&
        waiting_rule_moves(rule, eval_original_space(space));
    if (moment->moves)
        arm = eval_moment_move(producer, space);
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
    return true;
}

/* Look at the arms in turn until one fires, and after a firing that is not to
 * be the last, on from there. */
static CettaTransformOutcome eval_moment_try(EvalTransformProducer *producer,
                                             Atom **value) {
    EvalMoment *moment = producer->moment;
    for (; moment->arm < moment->len; moment->arm++) {
        if (!producer->run && !eval_moment_run(producer, value)) {
            moment->settled = true;
            return *value ? CETTA_TRANSFORM_ERROR : CETTA_TRANSFORM_INTERRUPTED;
        }
        CettaTransformOutcome outcome =
            cetta_transform_run_next(producer->run, value);
        CettaTransformCompletion found =
            cetta_transform_run_observation(producer->run).completion;
        bool ends = found != CETTA_TRANSFORM_PENDING;
        if (moment->moves && (outcome == CETTA_TRANSFORM_FIRED ||
                              outcome == CETTA_TRANSFORM_NONE)) {
            /* It went, or had been cancelled: nothing more is its. */
            cetta_transform_run_close(producer->run);
            producer->run = NULL;
            *value = NULL;
            moment->fired = moment->settled = true;
            return CETTA_TRANSFORM_NONE;
        }
        if (outcome != CETTA_TRANSFORM_NONE) {
            moment->fired = true;
            moment->settled = ends || !cetta_transform_run_goes_on(producer->run);
            return outcome;
        }
        if (found == CETTA_TRANSFORM_SELECTED_FIRING_COMPLETE) {
            moment->fired = moment->settled = true;
            return outcome;
        }
        cetta_transform_run_close(producer->run);
        producer->run = NULL;
    }
    return CETTA_TRANSFORM_NONE;
}

/* One firing of the first arm that can fire, or the next of a turn that goes on.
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
    CettaLook *look = rule ? waiting_rule_look(rule)
        : !alone && !moment->leaves ? &own : NULL;
    CettaTransformOutcome outcome;
    bool again;
    do {
        if (look)
            space_look_read(look);
        outcome = eval_moment_try(producer, value);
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
             !space_look_told(look))
        rule_memory_looked(waiting_rule_memory(rule));
    if (rule && (moment->settled || outcome == CETTA_TRANSFORM_NONE)) {
        waiting_turn_end(moment->turn);
        moment->turn = NULL;
    }
    return outcome;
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
    if (list && moment->leaves)
        *value = producer->host.add_atom(&producer->context, list, moment->leaves);
    else if (list)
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
