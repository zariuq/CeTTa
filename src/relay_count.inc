static bool relay_space_plain_rows(Space *space, SymbolId head) {
    const TmSpaceTaint *rows = space_rows_at(space, space_read_token(space));
    if (!rows || rows->open_all || !space_taint_allows(rows, head)) return false;
    for (uint8_t i = 0; i < rows->open_count; ++i)
        if (rows->open_heads[i] == head) return false;
    return true;
}

/* A count observer does not request the witnesses of a join. Use the
 * engine's grouped path implementation only when the answer template is
 * a bound column and every possible row of those relations is rigid.
 * Work pages, nested collectors and contextual stores still go through
 * ordinary branch enumeration and its complete read accounting. */
static bool relay_count_path(TmMachine *m, TmBranch *b, TmCode *code, bool *taken) {
    *taken = false;
    if (!m->query.relay || cetta_eval_episode_counts(&m->episode) || m->transaction || b->collector->parent ||
        b->retry_constraints || b->bindings.eq_len || b->bindings.prime_ext || b->residual ||
        m->program->mixed.in_term_binders) return true;
    TmCode *collect = code->children[0];
    if (collect->op != TM_COLLECT || relay_overridden(m->program, collect, collect->head->source))
        return true;
    TmCode *query = collect->children[0];
    if (query->op != TM_MATCH || query->arity != 3 || query->contextual ||
        !tm_named(query->head->source, "match") ||
        relay_overridden(m->program, query, query->head->source) ||
        !tm_named(query->children[0]->source, "&self") ||
        query->children[2]->source->kind != ATOM_VAR) return true;
    Space *space = m->space;
    if (!space_plan_is_bag(space) ||
        space->overlay_base || space->match_backend.kind != SPACE_ENGINE_NATIVE ||
        cetta_library_import_execution_space(m->context, space) != space)
        return true;
    Atom *pattern = quote_text(m, b, query->children[1], b->scope);
    Atom *answer = quote_text(m, b, query->children[2], b->scope);
    if (!pattern || !answer) return false;
    if (answer->kind != ATOM_VAR) return true;
    bool joined = query_form(pattern, ",");
    CettaExprLen n = joined ? pattern->expr.len - 1 : 1;
    Atom **parts = joined ? pattern->expr.elems + 1 : &pattern;
    if (!n) return true;
    bool bound = false;
    for (CettaExprIndex i = 0; i < n; ++i) {
        Atom *p = parts[i];
        if (!flat_read_key(m, p) || query_form(p, "|") || query_form(p, ",")) return true;
        for (CettaExprIndex j = 1; j < p->expr.len; ++j) {
            Atom *field = p->expr.elems[j];
            if (field->kind == ATOM_VAR && var_id_eq(field->var_id, answer->var_id)) bound = true;
        }
    }
    if (!bound) return true;
    SpaceReadToken version = space_read_token(space);
    {
        CETTA_SCOPED_SPACE_OBSERVE(scan, space);
        /* The view accepts logical positions: a marked physical
         * slot is not an extra, inaccessible occurrence at the end. */
        CettaCount live = space_view_length64(space);
        for (CettaIndex i = 0; i < live; ++i) {
            if (!(i & 1023) && eval_native_interrupted()) {
                m->episode.completion = CETTA_EVAL_INCOMPLETE_CANCELLED;
                *taken = true;
                return true;
            }
            Atom *row = space_view_get_at64(space, i);
            if (!row || row->kind == ATOM_VAR) return true;
            if (row->kind != ATOM_EXPR || !row->expr.len) continue;
            Atom *head = row->expr.elems[0];
            if (head->kind != ATOM_SYMBOL || tm_named(head, "ctx")) return true;
            for (CettaExprIndex p = 0; p < n; ++p) {
                if (atom_symbol_current_id(head) == atom_symbol_current_id(parts[p]->expr.elems[0]) &&
                    (atom_has_vars(row) || !flat_read_key(m, row))) return true;
            }
        }
    }
    uint64_t count;
    if (!space_native_flat_chain_count(space, &m->arena, parts, n, &b->bindings, &count) ||
        count > INT64_MAX) return !tm_capacity_failed();
    *taken = true;
    if (!space_read_token_matches_live_space(version, space)) {
        m->episode.completion = CETTA_EVAL_INCOMPLETE_INVALIDATED;
        return true;
    }
    b->code = NULL;
    b->value = atom_int(&m->arena, (int64_t)count);
    return b->value != NULL;
}

static bool relay_own_name(const TmCode *match, VarId name) {
    for (uint32_t i = 0; i < match->own_count; ++i)
        if (var_id_eq(match->own_names[i], name)) return true;
    return false;
}

/* A match, all of a collection, whose open names occur nowhere else. Each way to
 * meet its patterns gives a value straight to the collection, without an
 * alternative and an environment of its own. The template is data, made of
 * the columns, or it runs in the fast machine with the columns as operands.
 * What fits neither takes everything back: the match goes on in the ordinary
 * way. */
typedef struct {
    const Atom *pattern;
    uint32_t *column;     /* the operand of each field, or UINT32_MAX */
    bool *first;          /* the field gives its operand the value */
    Arena keys;
    ArenaMark origin;
} RelayLeg;

typedef struct {
    TmMachine *machine;
    TmQuerySpace *source;
    const TmCode *template;
    RelayLeg *legs;
    uint32_t leg_count, leg;      /* the one that is read */
    uint32_t count, all;          /* columns, and with the names from around */
    VarId names[RELAY_PURE_MAX_PARAMS];
    Atom *values[RELAY_PURE_MAX_PARAMS];
    RelayPureIterSlot *slot;      /* NULL: the template is data */
    Arena scratch;
    ArenaMark origin;
    AnswerBank *answers;
    Arena *kept;                  /* that of the answers */
    AtomDeepCopySession *copy;    /* for columns: a record stays in place */
    uint32_t turn;
    bool declined, stopped;
} RelayCollection;

/* Whether a call of this word with so many operands stays what it is. */
static bool relay_names_nothing(TmMachine *m, Atom *head, uint32_t arity) {
    const TmProgram *program = m->program;
    SymbolId id = atom_symbol_current_id(head);
    size_t begin, end;
    if (arity > RELAY_PURE_PLAIN_ARITY || !relay_pure_plain_head(head) ||
        relay_pure_syntax_tag_id(program, id) || tm_declaration(program, head) ||
        (m->registry && registry_lookup_id(m->registry, id))) return false;
    tm_equation_range(program, id, &begin, &end);
    if (begin != end) return false;
    tm_equation_range(program, SYMBOL_ID_NONE, &begin, &end);
    return begin == end;
}

static bool relay_data_template(TmMachine *m, const RelayPureIterPrep *prep, const TmCode *code, unsigned left) {
    if (!left || code->contextual || code->names_module || code->authored || code->lexical) return false;
    Atom *source = code->source;
    if (code->op == TM_DATA) {
        if (source->kind != ATOM_VAR) return relay_pure_value_ok(m->program, source);
        return relay_pure_iter_has_param(prep, source->var_id);
    }
    if (code->op != TM_CALL) return false;
    if (!code->head) return source->kind == ATOM_SYMBOL && relay_names_nothing(m, source, 0);
    Atom *head = code->head->source;
    if (head->kind == ATOM_VAR ? !relay_pure_iter_has_param(prep, head->var_id) :
        head->kind != ATOM_SYMBOL || !relay_names_nothing(m, head, code->arity)) return false;
    for (uint32_t i = 0; i < code->arity; ++i)
        if (!relay_data_template(m, prep, code->children[i], left - 1u)) return false;
    return code->arity <= RELAY_PURE_PLAIN_ARITY;
}

static Atom *relay_column(RelayCollection *c, const Atom *name) {
    for (uint32_t k = 0; k < c->count; ++k)
        if (var_id_eq(c->names[k], name->var_id)) return c->values[k];
    return NULL;
}

/* The template with the columns in it, built among the answers. A tuple is a
 * call if its first part is the name of a function. */
static Atom *relay_data_value(RelayCollection *c, const TmCode *code) {
    if (code->op == TM_DATA || !code->head) {
        Atom *part = code->source->kind == ATOM_VAR ? relay_column(c, code->source) : code->source;
        return part ? atom_deep_copy_session_copy(c->copy, part) : NULL;
    }
    Atom *parts[RELAY_PURE_PLAIN_ARITY + 1u];
    parts[0] = code->head->source;
    if (parts[0]->kind == ATOM_VAR) {
        parts[0] = relay_column(c, parts[0]);
        if (!parts[0] || parts[0]->kind == ATOM_EXPR ||
            (parts[0]->kind == ATOM_SYMBOL && !relay_names_nothing(c->machine, parts[0], code->arity))) {
            c->declined = true;
            return NULL;
        }
    }
    if (!(parts[0] = atom_deep_copy_session_copy(c->copy, parts[0]))) return NULL;
    for (uint32_t i = 0; i < code->arity; ++i)
        if (!(parts[i + 1u] = relay_data_value(c, code->children[i]))) return NULL;
    return atom_expr(c->kept, parts, code->arity + 1u);
}

static SpaceMatchOccurrenceVerdict relay_collect_value(RelayCollection *c) {
    TmMachine *m = c->machine;
    Atom *value;
    bool added;
    if (!c->slot) {
        value = relay_data_value(c, c->template);
        added = value && answer_bank_add_kept(c->answers, value);
    } else {
        for (uint32_t k = 0; k < c->count; ++k)
            if (!relay_pure_value_ok(m->program, c->values[k])) c->declined = true;
        CettaCallOutcome outcome = {0};
        if (c->declined || !cetta_prepared_pure_program_execute_arguments(c->slot->program, &c->scratch,
                c->values, c->all, relay_pure_poll, &m->episode, &outcome, NULL)) {
            c->declined = true;
            return SPACE_MATCH_OCCURRENCE_FAILED;
        }
        if (outcome.kind == CETTA_CALL_INTERRUPTED) c->stopped = true;
        else if (outcome.kind == CETTA_CALL_FAILURE &&
                 cetta_prepared_pure_program_returns_optional(c->slot->program))
            return SPACE_MATCH_OCCURRENCE_UNMET;
        else if (outcome.kind != CETTA_CALL_VALUE || !outcome.term || atom_is_error(outcome.term) ||
                 atom_has_vars(outcome.term)) c->declined = true;
        if (c->stopped || c->declined) return SPACE_MATCH_OCCURRENCE_FAILED;
        added = answer_bank_add(c->answers, outcome.term, NULL, NULL, NULL);
        arena_reset(&c->scratch, c->origin);
    }
    return added ? SPACE_MATCH_OCCURRENCE_MET : SPACE_MATCH_OCCURRENCE_FAILED;
}

static bool relay_read_leg(RelayCollection *c, uint32_t leg);

static SpaceMatchOccurrenceVerdict relay_collect_record(void *context,
        const SpaceMatchScan *scan, SpaceMatchScanOccurrence read) {
    RelayCollection *c = context;
    RelayLeg *leg = &c->legs[c->leg];
    const Atom *pattern = leg->pattern;
    if (!(++c->turn & 255u) && relay_pure_poll(&c->machine->episode)) {
        c->stopped = true;
        return SPACE_MATCH_OCCURRENCE_FAILED;
    }
    Atom *row = space_match_scan_occurrence_stored(scan, read);
    /* A small space offers all its atoms. One with another head does not fit. */
    if (row && row->kind == ATOM_EXPR && row->expr.len && row->expr.elems[0]->kind == ATOM_SYMBOL &&
        atom_symbol_current_id(row->expr.elems[0]) != atom_symbol_current_id(pattern->expr.elems[0]))
        return SPACE_MATCH_OCCURRENCE_UNMET;
    if (!row || row->kind != ATOM_EXPR || atom_is_list_form(row) || atom_has_vars(row) ||
        atom_may_mention_binder(row) || atom_may_be_contextual(row) ||
        atom_structural_may_have_internal_tag(row) || relay_record_needs_scope(row)) {
        c->declined = true;
        return SPACE_MATCH_OCCURRENCE_FAILED;
    }
    if (row->expr.len != pattern->expr.len ||
        !atom_eq(row->expr.elems[0], pattern->expr.elems[0])) return SPACE_MATCH_OCCURRENCE_UNMET;
    for (CettaExprIndex i = 1; i < row->expr.len; ++i) {
        uint32_t k = leg->column[i];
        Atom *field = row->expr.elems[i];
        if (leg->first[i]) c->values[k] = field;
        else if (!atom_eq(k == UINT32_MAX ? pattern->expr.elems[i] : c->values[k], field))
            return SPACE_MATCH_OCCURRENCE_UNMET;
    }
    if (c->leg + 1u == c->leg_count) return relay_collect_value(c);
    bool read_all = relay_read_leg(c, c->leg + 1u);
    return read_all ? SPACE_MATCH_OCCURRENCE_MET : SPACE_MATCH_OCCURRENCE_FAILED;
}

/* The records for LEG, what the legs before it have found being known. */
static bool relay_read_leg(RelayCollection *c, uint32_t number) {
    RelayLeg *leg = &c->legs[number];
    const Atom *pattern = leg->pattern;
    Atom *key = (Atom *)pattern;
    if (number) {
        CettaExprLen len = pattern->expr.len;
        Atom **parts = arena_alloc(&leg->keys, (size_t)len * sizeof *parts);
        if (!parts) return false;
        for (CettaExprIndex i = 0; i < len; ++i) {
            uint32_t k = i ? leg->column[i] : UINT32_MAX;
            Atom *known = k != UINT32_MAX && !leg->first[i] ? c->values[k] : NULL;
            /* The index knows scalars without floats. */
            bool indexed = known && tm_scalar_leaf(known) &&
                !(known->kind == ATOM_GROUNDED && known->ground.gkind == GV_FLOAT);
            for (CettaExprIndex e = 1; indexed && e < i; ++e)
                if (leg->column[e] == k && leg->first[e]) indexed = false;
            parts[i] = indexed ? known : pattern->expr.elems[i];
        }
        key = atom_expr(&leg->keys, parts, len);
        if (!key) return false;
    }
    uint32_t outer = c->leg;
    c->leg = number;
    SpaceMatchScan scan;
    space_match_scan_init_empty(&scan);
    SpaceMatchScanStep step = SPACE_MATCH_SCAN_FAILED;
    if (space_match_scan_open(&scan, c->source->space, &c->machine->arena, key,
                              SPACE_MATCH_SCAN_MODULE_ORDER, NULL) == SPACE_MATCH_CURSOR_READY)
        do step = space_match_scan_next(&scan, NULL, relay_collect_record, c, NULL);
        while (step == SPACE_MATCH_SCAN_OCCURRENCE);
    else c->declined = true;
    space_match_scan_release(&scan);
    c->leg = outer;
    if (number) arena_reset(&leg->keys, leg->origin);
    return step == SPACE_MATCH_SCAN_END;
}

static bool relay_collect_values(TmMachine *m, TmBranch *b, TmContinuation *frame,
                                 TmQuerySpace *source, Atom *pattern, bool *taken) {
    TmProgram *program = m->program;
    const TmCode *code = frame->code, *template = code->children[2];
    const Atom *written = code->children[1]->source;
    if (!relay_pure_machine_ok(m, b) || code->authored || code->contextual ||
        b->continuation || !b->collector->caller || b->bindings.eq_len || b->bindings.prime_ext ||
        !program || program->error || program->mixed.in_term_binders || !relay_plain_theory(program) ||
        query_form(pattern, "|") || pattern->kind != ATOM_EXPR || written->expr.len != pattern->expr.len)
        return !tm_capacity_failed();
    bool joined = query_form(pattern, ",");
    CettaExprLen legs = joined ? pattern->expr.len - 1u : 1u;
    if (!legs || legs > UINT32_MAX) return true;
    RelayCollection c = {.machine = m, .source = source, .template = template,
                         .leg_count = (uint32_t)legs, .answers = b->collector->answers};
    RelayPureIterPrep prep = {.machine = m, .branch = b, .outer_scope = frame->scope, .scratch = &m->arena};
    c.legs = work(m, (size_t)legs * sizeof *c.legs);
    if (!c.legs) return false;
    for (uint32_t l = 0; l < c.leg_count; ++l) {
        RelayLeg *leg = &c.legs[l];
        Atom *part = joined ? pattern->expr.elems[l + 1u] : pattern;
        const Atom *names = joined ? written->expr.elems[l + 1u] : written;
        if (!rigid_key(m, part) || query_form(part, ",") || query_form(part, "|") ||
            names->kind != ATOM_EXPR || names->expr.len != part->expr.len ||
            !reads_closed_records(m, b, source, part)) return !tm_capacity_failed();
        leg->pattern = part;
        leg->column = work(m, (size_t)part->expr.len * sizeof *leg->column);
        leg->first = work(m, (size_t)part->expr.len * sizeof *leg->first);
        if (!leg->column || !leg->first) return false;
        for (CettaExprIndex i = 1; i < part->expr.len; ++i) {
            leg->column[i] = UINT32_MAX;
            if (part->expr.elems[i]->kind != ATOM_VAR) continue;
            const Atom *name = names->expr.elems[i];
            if (name->kind != ATOM_VAR || !relay_own_name(code, name->var_id)) return true;
            uint32_t k = 0;
            while (k < prep.param_count && !var_id_eq(prep.params[k], name->var_id)) ++k;
            if (k == RELAY_PURE_MAX_PARAMS) return true;
            leg->first[i] = k == prep.param_count;
            if (leg->first[i]) {
                c.names[k] = prep.params[k] = name->var_id;
                ++prep.param_count;
            }
            leg->column[i] = k;
        }
    }
    c.count = c.all = prep.base_param_count = prep.param_count;
    if (!relay_data_template(m, &prep, template, 32u)) {
        if (template->lexical || !space_theory_token_matches_live_space(program->token, m->space))
            return true;
        if (!relay_pure_body(m, program, &prep, TM_COLLECT, template, &c.slot)) return false;
        if (!c.slot) return true;
        c.all = prep.param_count;
        for (uint32_t k = c.count; k < c.all; ++k) c.values[k] = prep.param_vals[k];
    }
    c.kept = c.answers->external_arena ? c.answers->external_arena : &c.answers->arena;
    if (!c.slot) {
        c.copy = atom_deep_copy_session_new(c.kept);
        if (!c.copy) return false;
    } else if (arena_try_init_detached(&c.scratch)) {
        arena_set_hashcons(&c.scratch, NULL);
        c.origin = arena_mark(&c.scratch);
    } else return false;
    uint32_t ready = 1;
    for (; ready < c.leg_count && arena_try_init_detached(&c.legs[ready].keys); ++ready) {
        arena_set_hashcons(&c.legs[ready].keys, NULL);
        c.legs[ready].origin = arena_mark(&c.legs[ready].keys);
    }
    CettaCount before = c.answers->len;
    *taken = ready == c.leg_count && relay_read_leg(&c, 0) &&
        space_read_token_matches_live_space(source->version, source->space);
    for (uint32_t l = 1; l < ready; ++l) arena_free(&c.legs[l].keys);
    if (c.copy) atom_deep_copy_session_free(c.copy);
    else arena_free(&c.scratch);
    if (*taken) {
        source->consulted = true;
        if (relay_pure_debug())
            fprintf(stderr, "relay-pure: collected %llu of a match\n",
                    (unsigned long long)(c.answers->len - before));
        if (!c.slot) return true;
        relay_pure_note_reads(m, b, c.slot->symbols, c.slot->symbol_len);
        return relay_pure_note_questions(m, b);
    }
    answer_bank_truncate(c.answers, before);
    if (c.stopped || tm_capacity_failed()) {
        m->episode.completion = tm_capacity_failed() ?
            CETTA_EVAL_INCOMPLETE_CAPACITY : CETTA_EVAL_INCOMPLETE_CANCELLED;
        return false;
    }
    return true;
}
