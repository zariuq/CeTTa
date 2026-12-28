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
