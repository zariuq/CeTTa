/* Typed Transform sessions. The executable input is an ordinary
 * program. The adjacent interface describes its term and proof
 * arguments. It cannot install steps, hypotheses or a search policy. */
static bool typed_declaration(Reader *r, const Form *form) {
    if (form_head(r, form, "ports")) {
        bool ok = form->count == 5 && form_head(r, item_of(r, form, 2), "in") &&
            form_head(r, item_of(r, form, 3), "out") &&
            (form_head(r, item_of(r, form, 4), "sorts") || form_head(r, item_of(r, form, 4), "telescope"));
        for (uint32_t j = 2; ok && j <= 3; ++j) {
            const Form *ports = item_of(r, form, j);
            for (uint32_t i = 1; ok && i < ports->count; ++i)
                ok = item_of(r, ports, i)->kind == F_INTEGER;
        }
        return ok || fail(r, form->line, form->column, "expected numbered input and output ports with their types");
    }
    if (form_head(r, form, "confirmation"))
        return form->count == 1 || fail(r, form->line, form->column, "expected (confirmation)");
    return form_head(r, form, "object-signature") || form_head(r, form, "native-binder") ||
           form_head(r, form, "result-sort") || form_head(r, form, "telescope") ||
           form_head(r, form, "congruence") || form_head(r, form, "collection") ||
           form_head(r, form, "family") || form_head(r, form, "clause") ||
           fail(r, form->line, form->column, "expected a constructor, port or proof layout in the signature");
}

static bool typed_proof_port(Reader *r, TcJudgments *program, const Form *f) {
    if (f->count != 6 || !form_head(r, item_of(r, f, 3), "parameters") ||
        !form_head(r, item_of(r, f, 4), "inputs") || !form_head(r, item_of(r, f, 5), "children"))
        return fail(r, f->line, f->column, "expected a clause name, judgment, parameters, inputs and proof children");
    const Form *name = item_of(r, f, 1);
    Form port_name = judgment_name_form(r, item_of(r, f, 2));
    uint32_t mode = judgment_mode(program, &port_name);
    if (name->kind != F_SYMBOL || mode == UINT32_MAX)
        return fail(r, f->line, f->column, "a clause names a proof constructor and a declared judgment");
    for (size_t j = 0; j < program->nproof_ports; ++j)
        if (spelled(program->proof_ports[j].label, name->text, name->length))
            return fail(r, name->line, name->column, "proof constructor already declared");
    ProofPort *ports = judgment_grow(program->proof_ports, program->nproof_ports,
                                      &program->proof_port_cap, sizeof *ports);
    if (!ports) return no_memory(r);
    program->proof_ports = ports;
    Form params = *item_of(r, f, 3);
    params.first++;
    params.count--;
    const Form *inputs = item_of(r, f, 4), *children = item_of(r, f, 5);
    ProofPort *port = &ports[program->nproof_ports++];
    *port = (ProofPort){.label = judgment_word(name), .mode = mode, .parameters = params.count,
                        .inputs = inputs->count - 1, .children = children->count - 1};
    if (!port->label) return no_memory(r);
    if (params.count) {
        JudgmentReader params_reader = {.reader = r, .terms = r->terms, .program = program, .variables.judgment = true};
        bool valid = judgment_parameters(&params_reader, &params, true, &port->telescope);
        scope_free(&params_reader.variables);
        if (!valid) return false;
    }
    if (port->inputs) port->position = calloc(port->inputs, sizeof *port->position);
    if (port->children) port->child = calloc(port->children, sizeof *port->child);
    if ((port->inputs && !port->position) || (port->children && !port->child)) return no_memory(r);
    for (uint32_t i = 0; i < port->inputs; ++i) {
        const Form *at = item_of(r, inputs, i+1);
        if (at->kind != F_INTEGER || at->value < 0 || (uint64_t)at->value >= params.count)
            return fail(r, at->line, at->column, "a proof input must select a parameter");
        port->position[i] = (uint32_t)at->value;
        for (uint32_t j = 0; j < i; ++j)
            if (port->position[j] == port->position[i])
                return fail(r, at->line, at->column, "repeated proof input");
    }
    Scope scope = {.parameter_sort = true};
    bool ok = true;
    for (uint32_t i = 0; ok && i < params.count; ++i) {
        const Form *v = item_of(r, item_of(r, &params, i), 0);
        ok = scope_index(&scope, v->text, v->length) == i;
        if (ok) scope.declared++;
    }
    for (uint32_t i = 0; ok && i < port->children; ++i) {
        const Form *child = item_of(r, children, i+1), *head = child;
        while ((form_head(r, head, "fresh") && head->count == 3) ||
               (form_head(r, head, "assume") && head->count == 2))
            head = item_of(r, head, head->count - 1);
        Form child_name = judgment_name_form(r, head);
        if (judgment_mode(program, &child_name) == UINT32_MAX && !is_word(r, head, "equality")) {
            ok = fail(r, child->line, child->column, "unknown proof child");
            break;
        }
        /* An equality child declares the implicit endpoint telescope.
         * Only the generated checker gives evidence for the conversion. */
        if (is_word(r, head, "equality")) program->proofs = true;
        port->child[i] = term_of(r, r->terms, child, &scope, true);
        ok = port->child[i] != 0;
    }
    scope_free(&scope);
    return ok;
}

/* A quoted judgment is a string in the generated program. Reconstruct
 * the same term for a question, its proof and a stored line. */
static TcTerm typed_judgment_head(TcTerms *terms, const JudgmentMode *port) {
    size_t n = strlen(port->name);
    return port->quoted ? tc_string(terms, port->name, n) : tc_symbol(terms, port->name, n);
}

/* The checked caller supplies the input arguments in port order.
 * Each requested output and its occurrence in the continuation are
 * the same state unknown. No user-authored string is evaluated here. */
static TcTerm typed_goal(TcTerms *terms, const JudgmentMode *port, const TcTerm *fields,
                         TcTerm expected, TcTerm result_head) {
    uint64_t count = (uint64_t)port->inputs + port->outputs;
    if (count >= UINT32_MAX) return 0;
    TcTerm *goal = calloc((size_t)count + port->outputs + 2, sizeof *goal);
    if (!goal) return 0;
    TcTerm *result = goal + count + 1;
    goal[0] = typed_judgment_head(terms, port);
    for (uint32_t i = 0; i < port->inputs; ++i) goal[1+i] = fields[i];
    result[0] = result_head;
    for (uint32_t i = 0; i < port->outputs; ++i)
        goal[1+port->inputs+i] = result[1+i] = expected ? tc_item(terms, expected, 1+i) : tc_unknown(terms, i);
    TcTerm request = tc_expression(terms, goal, (uint32_t)count + 1);
    TcTerm answer = tc_expression(terms, result, port->outputs + 1);
    free(goal);
    TcTerm k = answer ? tc_binding_form(terms, TC_BINDER_QUOTE, &answer, 1) : 0;
    TcTerm cmd[] = {tc_symbol(terms, "goal", 4), request, k};
    return cmd[0] && request && k ? tc_expression(terms, cmd, 3) : 0;
}

/* A registry entry is the sequent itself, closed over its parameters.
 * Term references are resolved before insertion. No spelling, printed
 * variable or term table index becomes part of a clause pattern. */
static TcTerm typed_symbol(TcTerms *terms, const char *name) {
    return tc_symbol(terms, name, strlen(name));
}

static TcTerm typed_word(TcTerms *terms, const char *name) {
    return tc_string(terms, name, strlen(name));
}

static TcTerm typed_pair(TcTerms *terms, const char *head, TcTerm first, TcTerm second) {
    if (!first || !second) return 0;
    TcTerm row[] = {typed_symbol(terms, head), first, second};
    return row[0] ? tc_expression(terms, row, 3) : 0;
}

static TcTerm typed_parts(TcTerms *terms, TcTerm head, TcTerm input, TcTerm output) {
    uint32_t n = tc_length(terms, input), m = tc_length(terms, output);
    /* A nullary argument tuple is stored by its bare head. */
    if (!n && input == typed_symbol(terms, "arguments")) n = 1;
    if (!m && output == typed_symbol(terms, "arguments")) m = 1;
    if (!n || !m || !head || m-1 > UINT32_MAX-n) return 0;
    TcTerm *parts = calloc((size_t)n + m - 1, sizeof *parts);
    if (!parts) return 0;
    parts[0] = head;
    for (uint32_t j = 1; j < n; ++j) parts[j] = tc_item(terms, input, j);
    for (uint32_t j = 1; j < m; ++j) parts[n+j-1] = tc_item(terms, output, j);
    TcTerm item = tc_expression(terms, parts, n+m-1);
    free(parts);
    return item;
}

static TcTerm typed_arguments(TcTerms *terms, const TcJudgments *program,
                              TcTerm row, TcTerm *name) {
    if (tc_length(terms, row) != 5 || !tc_form_head(terms, row, "given")) return 0;
    uint32_t which = (uint32_t)tc_value(terms, tc_item(terms, row, 2));
    if (which >= program->nmodes) return 0;
    *name = typed_word(terms, program->modes[which].name);
    return typed_parts(terms, typed_symbol(terms, "fields"), tc_item(terms, row, 3), tc_item(terms, row, 4));
}

static TcTerm typed_requirement(TcTerms *terms, const TcJudgments *program,
                                 TcTerm row, uint32_t depth, TcTerm rest) {
    if (depth >= TC_PREMISE_DEPTH || tc_length(terms, row) != 5) return 0;
    if ((uint32_t)tc_value(terms, tc_item(terms, row, 2)) == JUDGMENT_SEQUENT) {
        TcTerm scope = tc_item(terms, row, 3), type, body;
        uint32_t binders = 0;
        while (tc_telescope_field(terms, scope, &type, &body)) {
            scope = tc_item(terms, body, 1);
            if (++binders > TC_RULE_DEPTH) return 0;
        }
        uint32_t n = tc_length(terms, scope);
        if (n < 2) return 0;
        TcTerm answer = typed_requirement(terms, program, tc_item(terms, scope, n-1), depth+1, 0);
        for (uint32_t i = n-1; answer && i > 1; --i)
            answer = typed_requirement(terms, program, tc_item(terms, scope, i-1), depth+1, answer);
        while (binders-- && answer) {
            TcTerm all[] = {typed_symbol(terms, "all"), tc_binding_form(terms, TC_BINDER_LAMBDA, &answer, 1)};
            answer = all[0] && all[1] ? tc_expression(terms, all, 2) : 0;
        }
        return rest ? typed_pair(terms, "assuming-all", answer, rest) : answer;
    }
    TcTerm name = 0;
    TcTerm fields = typed_arguments(terms, program, row, &name);
    if (!name || !fields) return 0;
    if (!rest) return typed_pair(terms, "need", name, fields);
    TcTerm data[] = {typed_symbol(terms, "assuming"), name, fields, rest};
    return data[0] ? tc_expression(terms, data, 4) : 0;
}

static TcTerm typed_entry(TcTerms *terms, const TcJudgments *program, TcTerm claim) {
    uint32_t names = 0;
    TcTerm sort, body;
    while (tc_telescope_field(terms, claim, &sort, &body)) {
        claim = tc_item(terms, body, 1);
        if (++names > TC_RULE_DEPTH) return 0;
    }
    uint32_t n = tc_length(terms, claim);
    if (n < 2) return 0;
    TcTerm name = 0;
    TcTerm fields = typed_arguments(terms, program, tc_item(terms, claim, n-1), &name);
    TcTerm pending = typed_symbol(terms, "nil");
    for (uint32_t i = n-1; pending && i > 1; --i) {
        TcTerm goal = typed_requirement(terms, program, tc_item(terms, claim, i-1), 0, 0);
        pending = typed_pair(terms, "cons", goal, pending);
    }
    TcTerm entry = typed_pair(terms, "line", fields, pending);
    while (names-- && entry) {
        TcTerm bind[] = {typed_symbol(terms, "bind"), tc_binding_form(terms, TC_BINDER_LAMBDA, &entry, 1)};
        entry = bind[0] && bind[1] ? tc_expression(terms, bind, 2) : 0;
    }
    return entry;
}

static bool typed_registry(TcJudgmentSession *session, const JudgmentLemma *query, bool in_order) {
    TcTerms *terms = tc_program_terms(session->store);
    /* Judgment keys are strings. An order request uses a distinct symbol
     * key and leaves the registry with the other local assumptions. */
    if (in_order) {
        TcTerm order = typed_pair(terms, "registry", typed_symbol(terms, "order"), typed_symbol(terms, "in-order"));
        if (!order || !tc_program_add_atom(session->executor, order)) return false;
    }
    if (!session->nlines && !query->ncontext) return true;
    TcJudgments *program = session->program;
    TcTerm *entries = calloc(program->nmodes, sizeof *entries);
    if (!entries) return false;
    bool ok = true;
    for (size_t i = session->nlines; ok && i; --i) {
        const JudgmentLemma *line = &session->lines[i-1];
        if (line->only_cited) continue;
        uint32_t j = line->conclusion.mode;
        TcTerm entry = typed_entry(terms, program, line->telescope);
        TcTerm more = entries[j] ? entries[j] : typed_symbol(terms, "nil");
        entries[j] = typed_pair(terms, "cons", entry, more);
        ok = entries[j] != 0;
    }
    /* Local assumptions precede persistent rows, and disappear with
     * this request even when its search runs out of budget. */
    for (size_t i = 0; ok && i < query->ncontext; ++i) {
        const tc_assumption *fact = &query->context[i];
        if (fact->family == JUDGMENT_BINDING) continue;
        uint32_t j = fact->judgment;
        if (j >= program->nmodes) { ok = false; break; }
        TcTerm args = typed_parts(terms, typed_symbol(terms, "fields"),
                                  tr_value_written(program->context, fact->input),
                                  tr_value_written(program->context, fact->output));
        TcTerm nil = typed_symbol(terms, "nil");
        TcTerm row = typed_pair(terms, "line", args, nil);
        entries[j] = typed_pair(terms, "cons", row, entries[j] ? entries[j] : nil);
        ok = entries[j] != 0;
    }
    for (size_t j = 0; ok && j < program->nmodes; ++j) {
        if (!entries[j]) continue;
        TcTerm name = typed_word(terms, program->modes[j].name);
        TcTerm row = typed_pair(terms, "registry", name, entries[j]);
        ok = row && tc_program_add_atom(session->executor, row);
    }
    free(entries);
    return ok;
}

/* The session's supporting atoms are immutable. Check the entire
 * terminal state, including multiplicity, before extracting a result. */
static TcTerm typed_observation(const TcProgram *program, const TcTerm *state, size_t count, TcTerm label) {
    if (count != program->atoms + 1) return 0;
    TcTerm answer = 0;
    for (size_t i = 0; i < count; ++i) {
        if (tc_length(program->terms, state[i]) && tc_item(program->terms, state[i], 0) == label) {
            if (answer) return 0;
            answer = state[i];
            continue;
        }
        size_t copies = 0, initial = 0;
        for (size_t j = 0; j <= i; ++j) copies += state[i] == state[j];
        for (size_t j = 0; j < program->atoms; ++j) initial += state[i] == program->atom[j];
        if (copies > initial) return 0;
    }
    return answer;
}

static TcOutcomes *typed_run(TcJudgmentSession *tables, TcTerm task, TcTerm first, uint64_t *budget) {
    TcProgram *program = tables->executor;
    size_t before = program->atoms;
    TcInterpretation how = tables->how;
    how.first = first;
    how.budget = *budget;
    if (!task || !tc_program_add_atom(program, task)) return NULL;
    TcOutcomes *out = tc_explore(program, &how);
    program->atoms = before;
    if (out) {
        uint64_t spent = tc_outcomes_work(out);
        *budget = *budget > spent ? *budget - spent : 0;
    }
    return out;
}

/* First answers need not preserve failure. On a miss, the checker
 * itself can establish emptiness or supply a missed witness. Both
 * runs draw on the very same request budget. A suspended continuation
 * in either run never supplies evidence of a negative answer. */
static TcOutcomes *typed_query(TcJudgmentSession *session, TcTerm task, TcTerm answer, bool one,
                               uint64_t *remaining, bool *complete) {
    TcTerm first = one ? answer : 0;
    TcOutcomes *out = typed_run(session, task, first, remaining);
    if (!out) return NULL;
    *complete = tc_outcomes_finished(out);
    if (!session->view.confirmation) return out;
    TcProgram *program = session->executor;
    for (size_t i = 0; i < tc_outcomes_count(out); ++i) {
        size_t used = 0;
        const TcTerm *atoms = tc_outcome_atoms(out, i, &used);
        if (typed_observation(program, atoms, used, answer)) return out;
    }
    *complete = false;
    uint64_t retry = *remaining < session->how.again ? *remaining : session->how.again;
    if (!retry || !tc_outcomes_finished(out)) return out;
    tc_outcomes_free(out);
    TcTerms *terms = program->terms;
    TcTerm confirm = typed_pair(terms, "confirm", tc_item(terms, task, 1), tc_item(terms, task, 2));
    TcTerm empty = typed_symbol(terms, "empty");
    if (!confirm || !empty) return NULL;
    uint64_t left = retry;
    /* Both (answer ...) and (empty) are observable here. Selecting
     * only an answer would discard a singleton proof of exhaustion. */
    out = typed_run(session, confirm, 0, &left);
    *remaining -= retry - left;
    if (!out) return NULL;
    bool witness = false, exhausted = tc_outcomes_count(out) != 0;
    for (size_t i = 0; i < tc_outcomes_count(out); ++i) {
        size_t used = 0;
        const TcTerm *atoms = tc_outcome_atoms(out, i, &used);
        TcTerm marker = typed_observation(program, atoms, used, empty);
        exhausted &= marker && tc_length(terms, marker) == 1;
        witness |= typed_observation(program, atoms, used, answer) != 0;
    }
    *complete = tc_outcomes_finished(out) && (witness || exhausted);
    return out;
}

static TcTerm typed_fields(tr_ctx *context, tr_term fields, uint32_t count) {
    if (!fields || tr_term_arity(context, fields) != count) return 0;
    TcTerms *terms = tr_ctx_table(context);
    TcTerm *items = calloc((size_t)count + 1, sizeof *items);
    if (!items) return 0;
    items[0] = tc_symbol(terms, "arguments", 9);
    bool ok = items[0] != 0;
    for (uint32_t i = 0; ok && i < count; ++i)
        ok = (items[i+1] = tr_term_written(context, tr_term_arg(context, fields, i))) != 0;
    TcTerm result = ok ? tc_expression(terms, items, count + 1) : 0;
    free(items);
    return result;
}

/* Publish the same shared subterms as a terms submission. Only closed
 * answers of the requested target can extend the caller's table. */
static bool typed_replies(TcJudgmentSession *session, Reader *r, const Form *table_name,
                          const JudgmentLemma *asked, const SessionNames *names,
                          const tr_term *rows, size_t count, const char *status, FILE *out) {
    SessionTable *table = session_open_table(session, r, table_name, 1);
    if (!table) return false;
    uint32_t place = (uint32_t)(table - session->tables), before = table->entries.count;
    tr_ctx *context = session->program->context;
    bool ok = session_note_entries(session) || no_memory(r);
    size_t replies = asked->conclusion.output ? 0 : count;
    for (size_t i = 0; ok && i < replies; ++i)
        for (uint32_t j = 0; ok && j < tr_term_arity(context, rows[i]); ++j) {
            tr_term part = session_rename(names, context, tr_term_arg(context, rows[i], j), true);
            ok = part && session_show(session, r, place, part);
        }
    if (ok) {
        table = &session->tables[place];
        SessionPrinter printer = {session, place};
        fprintf(out, "(asked %s (terms ", status);
        tc_print(r->terms, table->name, out);
        fprintf(out, " %" PRIu64, table->entries.first + before);
        for (uint32_t i = before; i < table->entries.count; ++i) {
            fputc(' ', out);
            receipt_print_entry(out, context, table->entries.cells[i].term.value, session_print_part, &printer);
        }
        fputc(')', out);
        for (size_t i = 0; i < replies; ++i) {
            fputs(" (", out);
            for (uint32_t j = 0; j < tr_term_arity(context, rows[i]); ++j) {
                if (j) fputc(' ', out);
                session_print_part(out, &printer, session_rename(names, context, tr_term_arg(context, rows[i], j), true));
            }
            fputc(')', out);
        }
        fputs(")\n", out);
        if (fflush(out) || ferror(out)) ok = no_memory(r);
    }
    if (!ok) session_take_back(session, place, before);
    session_keep_table(session, ok);
    return ok;
}

static bool typed_answer(TcJudgmentSession *session, Reader *r, const Form *table, const Form *form,
                         JudgmentLemma *asked, const SessionNames *names, uint64_t remaining, bool in_order, FILE *out) {
    TcJudgments *program = &session->view;
    tr_ctx *context = program->context;
    JudgmentConclusion claim = asked->conclusion;
    if (claim.mode >= program->nmodes || program->nproof_ports)
        return fail(r, form->line, form->column, "expected a query port");
    const JudgmentMode *port = &program->modes[claim.mode];
    TcTerm input = typed_fields(context, claim.input, port->inputs);
    TcTerm expected = claim.output ? typed_fields(context, claim.output, port->outputs) : 0;
    TcTerm answer = tc_symbol(r->terms, "answer", 6);
    if (!input || (claim.output && !expected) || !answer) return no_memory(r);
    TcTerm *args = calloc((size_t)port->inputs + 1, sizeof *args);
    if (!args) return no_memory(r);
    for (uint32_t i = 0; i < port->inputs; ++i) args[i] = tc_item(r->terms, input, 1+i);
    TcTerm task = typed_goal(r->terms, port, args, expected, answer);
    free(args);
    size_t before = session->executor->atoms;
    if (!typed_registry(session, asked, in_order)) {
        session->executor->atoms = before;
        return no_memory(r);
    }
    bool one = !session->executor->atoms && (claim.output || !port->outputs);
    bool complete = false;
    TcOutcomes *replies = typed_query(session, task, answer, one, &remaining, &complete);
    if (!replies) { session->executor->atoms = before; return no_memory(r); }
    size_t n = tc_outcomes_count(replies), count = 0;
    tr_term *rows = calloc(n ? n : 1, sizeof *rows);
    tr_term *parts = calloc((size_t)port->outputs + 1, sizeof *parts);
    bool ok = (rows && parts) || no_memory(r);
    for (size_t i = 0; ok && i < n; ++i) {
        size_t used = 0;
        const TcTerm *atoms = tc_outcome_atoms(replies, i, &used);
        TcTerm value = typed_observation(session->executor, atoms, used, answer);
        if (!value) continue;
        if (!tc_ground(r->terms, value)) { complete = false; continue; }
        if (tc_length(r->terms, value) != 1 + port->outputs) {
            ok = fail(r, form->line, form->column, "answer does not match the output ports");
            break;
        }
        for (uint32_t j = 0; ok && j < port->outputs; ++j) {
            TcTerm written = tc_item(r->terms, value, j+1);
            parts[j] = tr_term_of(context, written);
            ok = parts[j] && (!expected || written == tc_item(r->terms, expected, j+1));
        }
        if (!ok) {
            fail(r, form->line, form->column, "answer changed a requested argument");
            break;
        }
        tr_term row = tr_app(context, tr_symbol(context, "arguments", port->outputs), parts);
        if (!row) { ok = no_memory(r); break; }
        tr_verdict check = judgment_check_input(program, r->terms, &session->formation,
            (JudgmentQuery){.mode = claim.mode, .input = claim.input, .expected = row,
                            .open = asked->parameter, .context = asked->context, .ncontext = asked->ncontext},
            &remaining);
        if (check == TR_BUDGET_EXHAUSTED) { complete = false; break; }
        if (check != TR_ADMITTED) { ok = session_formed(r, form, check); break; }
        rows[count++] = row;
    }
    if (!count && tc_outcomes_cyclic(replies)) complete = false;
    tc_outcomes_free(replies);
    session->executor->atoms = before;
    if (ok) {
        if (!complete && !one) count = 0;
        /* An exhausted retry allowance or an unresolved constraint is
         * different from exhausting the shared work budget itself. */
        const char *status = count ? "answered" : complete ? "empty" :
                             remaining ? "undecided" : "incomplete";
        ok = typed_replies(session, r, table, asked, names, rows, count, status, out);
    }
    free(rows);
    free(parts);
    return ok;
}

static bool typed_ask_form(TcJudgmentSession *tables, Reader *r, const Form *name, const Form *form,
                           uint64_t budget, bool in_order, FILE *out) {
    JudgmentLemma asked = {0};
    SessionNames names = {0};
    JudgmentQuery unknown = {0};
    bool open = session_open_statement(tables, r, form);
    bool ok = session_statement(tables, r, open ? item_of(r, form, 1) : NULL,
                           open ? item_of(r, form, 2) : form, &unknown, &asked);
    asked.parameter = open;
    if (ok && unknown.unknowns)
        ok = fail(r, form->line, form->column, "the table stores closed answers");
    for (size_t i = 0; ok && i < asked.ncontext; ++i)
        if (asked.context[i].family != JUDGMENT_BINDING && asked.context[i].judgment >= tables->program->nmodes)
            ok = fail(r, form->line, form->column, "a local fact must have a declared judgment");
    if (ok) ok = session_small_names(tables, &asked, &names) || no_memory(r);
    if (ok) ok = typed_answer(tables, r, name, form, &asked, &names, budget, in_order, out);
    session_free_names(&names);
    free((void *)asked.context);
    return ok;
}

int tc_transform_ask(TcJudgmentSession *tables, TcText name, TcText question, FILE *out, TcSyntaxError *error) {
    return tc_session_ask(tables, name, question, TC_ASK_ANSWERS, out, NULL, error);
}
