/* Installed source is immutable. It can be inspected and applied, not
 * used as a mutable Space. A call has its own empty reference registry
 * and can neither write its theory nor use the caller's effect rights. */
static const char relay_module_kind[] = "relay-module";

typedef struct {
    Space *space;
    TmProgram *program;
    PettaProgram *equations;
    Arena arena;
    Atom *source;
} RelayModule;

static void relay_module_drop(void *resource) {
    RelayModule *module = resource;
    petta_program_free(module->equations);
    tm_program_release(module->program);
    if (module->space) relay_free_space(module->space);
    arena_free(&module->arena);
    free(module);
}

static Atom *relay_install(TmMachine *m, Atom *document) {
    Arena *a = &m->arena;
    if (!relay_tagged(document, "Source") || !relay_data(document))
        return atom_symbol(a, "not-source");
    CettaExprLen count = document->expr.len - 1;
    if (count > SIZE_MAX / sizeof(Atom *)) return NULL;
    Atom **forms = count ? work(m, count * sizeof *forms) : NULL;
    if (count && !forms) return NULL;
    for (CettaExprIndex i = 0; i < count; ++i) {
        Atom *form = document->expr.elems[i + 1];
        if (!relay_tagged(form, "Record") || form->expr.len != 2)
            return atom_symbol(a, "not-declarative");
        forms[i] = form->expr.elems[1];
    }
    Atom *facts = atom_expr(a, forms, count);
    RelayModule *p = facts ? calloc(1, sizeof *p) : NULL;
    if (!p || !arena_try_init_detached(&p->arena)) { free(p); return NULL; }
    p->source = atom_deep_copy(&p->arena, document);
    p->space = p->source ? relay_bag(m, facts, 0) : NULL;
    TmProgram *program = p->space ? tm_program(m->context, p->space) : NULL;
    if (!program || program->error) {
        Atom *err = program ? atom_deep_copy(a, program->error) : NULL;
        relay_module_drop(p);
        return err;
    }
    RelayJudgment check = relay_judge(program, a, &m->episode,
                                      atom_unit(a), NULL, NULL, RELAY_SYNTHESIZE, NULL);
    if (check.outcome != CETTA_NIK_OUTCOME_ESTABLISHED) {
        relay_module_drop(p);
        if (check.outcome == CETTA_NIK_OUTCOME_INCOMPLETE) return NULL;
        return atom_expr2(a, atom_symbol(a, "Unadmitted"), atom_symbol(a, check.reason));
    }
    tm_program_retain(program);
    p->program = program;
    return relay_publish(m, relay_module_kind, p, relay_module_drop);
}

static void relay_module_charge_trace(SymbolId head, const char *event, uint64_t debit) {
    const char *option = getenv("CETTA_OPEN_EQUATIONS_DEBUG");
    if (option && !strncmp(option, "charged:", 8) &&
        !strcmp(option + 8, symbol_bytes(g_symbols, head)))
        fprintf(stderr, "module charge: %s %llu\n", event, (unsigned long long)debit);
}

static Atom *relay_module_eval(TmMachine *m, RelayModule *module, Atom *term) {
    Arena *a = &m->arena;
    if (!relay_data(term) || atom_has_vars(term)) return atom_symbol(a, "expected-closed-code");
    bool plain = !m->transaction && !module->program->strategies &&
        !module->program->mixed.in_term_binders;
    /* A nested complete query is one synchronous operation of the caller.
     * Only the answer and total child charge cross this boundary. Never
     * substitute for an observable prefix of the child. */
    CettaMamScalarKey key = {0};
    bool sample = plain && m->checkpoint.instance_id && m->episode.count_steps &&
        term->kind == ATOM_EXPR && term->expr.len == 2 &&
        term->expr.elems[0]->kind == ATOM_SYMBOL && !atom_is_list_form(term) &&
        term->expr.elems[1]->kind == ATOM_GROUNDED &&
        term->expr.elems[1]->ground.gkind == GV_INT &&
        cetta_eval_module_read_admitted(m->context, module->space, &module->program->binders,
                                        &module->equations, term);
    if (sample) {
        key = (CettaMamScalarKey){space_instance_id(module->space),
            space_revision(module->space), atom_head_symbol_id(term),
            term->expr.elems[1]->ground.ival};
        const char *reference = getenv("CETTA_MAM_CHARGED_REFERENCE");
        const CettaMamScalarRead *entry = &m->charged_read;
        if ((!reference || strcmp(reference, "1")) && cetta_mam_scalar_matches(entry, key) &&
            (!m->episode.budget_limited || entry->debit <= m->episode.budget_remaining) &&
            !eval_native_interrupted()) {
            Atom *value = atom_int(a, entry->result);
            Atom *bag = value ? atom_expr(a, &value, 1u) : NULL;
            Atom *answer = bag ? atom_expr2(a, atom_symbol(a, "Answers"), bag) : NULL;
            if (!answer || !cetta_eval_episode_step(&m->episode, entry->debit)) return NULL;
            relay_module_charge_trace(atom_head_symbol_id(term), "reused", entry->debit);
            return answer;
        }
    }
    Registry isolated;
    if (!registry_try_init(&isolated)) return NULL;
    AnswerBank bank;
    answer_bank_init(&bank);
    CettaEvalEpisode episode = {0};
    bool shared = plain && !m->fifo && !m->checkpoint.instance_id &&
        cetta_eval_module_equations(m->context, module->space, &isolated,
            &module->program->binders, &module->equations, a, term, &bank, &m->episode);
    CettaCallOutcome result;
    if (shared) {
        const AnswerRecord *first = answer_bank_get(&bank, 0);
        result = m->episode.completion != CETTA_EVAL_COMPLETE ? cetta_call_interrupted()
            : first ? cetta_call_completed_value(first->result) : cetta_call_failure();
    } else {
        result = evaluate(m->context, module->space, &isolated, a, term, -1,
                          NULL, m, TM_CLOSED_ANSWERS, &bank, &episode, module->program);
    }
    registry_free(&isolated);
    Atom *answer = NULL;
    if (result.kind == CETTA_CALL_RAISED) {
        /* Do not let an error whose subject mentions the private Space
         * become a way of exporting the Space. */
        Atom *reason = result.term && result.term->kind == ATOM_EXPR &&
            result.term->expr.len == 3 ? result.term->expr.elems[2] : NULL;
        if (!reason || !relay_data(reason) || atom_has_vars(reason))
            reason = atom_symbol(a, "refused");
        if (reason) answer = atom_expr2(a, atom_symbol(a, "Fault"), reason);
    } else if (result.kind == CETTA_CALL_SUSPENDED) {
        answer = atom_symbol(a, "waiting");
    } else if (result.kind != CETTA_CALL_INTERRUPTED) {
        if (bank.len > SIZE_MAX / sizeof(Atom *)) goto done;
        Atom **items = bank.len ? work(m, bank.len * sizeof *items) : NULL;
        if (bank.len && !items) goto done;
        for (CettaIndex i = 0; i < bank.len; ++i) {
            const AnswerRecord *entry = answer_bank_get(&bank, i);
            Atom *resolved = bindings_apply_graph((Bindings *)&entry->bindings, a, entry->result);
            if (!resolved) goto done;
            if (atom_has_vars(resolved) || !relay_data(resolved) || entry->bindings.eq_len ||
                bindings_prime_present(&entry->bindings) || variant_instance_present(&entry->variant)) {
                answer = atom_symbol(a, "not-closed-data");
                goto done;
            }
            items[i] = atom_deep_copy_single(a, resolved);
            if (!items[i]) goto done;
        }
        Atom *bag = atom_expr(a, items, bank.len);
        if (bag && bank.len > 1) bag = cetta_term_msort_structural(a, bag);
        if (bag) answer = atom_expr2(a, atom_symbol(a, "Answers"), bag);
        if (sample && answer && episode.completion == CETTA_EVAL_COMPLETE && bank.len == 1 &&
            items[0]->kind == ATOM_GROUNDED && items[0]->ground.gkind == GV_INT) {
            cetta_mam_scalar_save(&m->charged_read, key, items[0]->ground.ival,
                                  episode.steps_spent);
            relay_module_charge_trace(atom_head_symbol_id(term), "evaluated", episode.steps_spent);
        }
    }
done:
    answer_bank_free(&bank);
    return answer;
}

/* Keep the original module for reflection. This observer is for
 * binding structure only. Each record owns its schematic variables.
 * The interpretation of the named binders belongs to the module. */
static Atom *relay_module_scoped(TmMachine *m, RelayModule *module) {
    Arena *a = &m->arena;
    if (module->program->mixed.in_term_binders) return atom_symbol(a, "NamedContext");
    const AbtSignature *sig = &module->program->binders;
    Atom *source = module->source;
    if (source->expr.len > SIZE_MAX / sizeof(Atom *)) return NULL;
    Atom **fields = work(m, source->expr.len * sizeof *fields);
    if (!fields || !(fields[0] = atom_symbol(a, "ScopedRecords"))) return NULL;
    for (CettaExprIndex i = 1; i < source->expr.len; ++i) {
        fields[i] = relay_read_record(m, sig, source->expr.elems[i]->expr.elems[1]);
        if (!fields[i]) return NULL;
        if (!relay_tagged(fields[i], "Contextual")) return fields[i];
    }
    return atom_expr(a, fields, source->expr.len);
}

static bool relay_module_call(TmMachine *m, TmBranch *b, Atom *call, bool *handled) {
    CettaExprLen n = call->expr.len;
    if (n < 2) return true;
    Atom **xs = call->expr.elems;
    bool install = n == 2 && tm_named(xs[0], "module:install");
    bool inspect = n == 2 && tm_named(xs[0], "module:inspect");
    bool ask = n == 3 && tm_named(xs[0], "module:query");
    bool scoped = n == 2 && tm_named(xs[0], "module:scoped");
    if (!install && !inspect && !ask && !scoped) return true;
    *handled = true;
    if (m->transaction || (install && (m->read_only || b->collector->caller))) {
        raise_error(m, call, "ReadOnlyCollection");
        return true;
    }
    RelayModule *module = install ? NULL :
        cetta_native_handle_get_owned(m->context, relay_module_kind, xs[1]);
    Atom *answer = install ? relay_install(m, xs[1]) :
        !module ? atom_symbol(&m->arena, "not-installed") :
        inspect ? atom_deep_copy(&m->arena, module->source) :
        scoped ? relay_module_scoped(m, module) :
        relay_module_eval(m, module, xs[2]);
    if (m->episode.completion != CETTA_EVAL_COMPLETE) return true;
    if (!answer) return false;
    b->code = NULL;
    b->value = answer;
    return true;
}
