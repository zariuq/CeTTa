/* A receipt is a DAG of sequents. The reader resolves earlier term
 * addresses and validates scopes. It offers each cited sequent to the
 * generated checker only for the duration of its immediate consumer.
 * Consequently the value of an earlier node can be shared without
 * expanding all of its descendants at every citation. */
typedef struct {
    TcJudgmentSession *session;
    TcJudgments *program;
    TcTerms *terms;
    tr_ctx *context;
    SessionDerivation *proof;
    uint64_t remaining;
    size_t index;
    TcInferredScope names;
} TypedReplay;

static bool typed_equal(const tc_assumption *a, const tc_assumption *b) {
    return a->family == b->family && a->judgment == b->judgment && a->input == b->input && a->output == b->output;
}

static bool typed_contains(const tc_call_evidence *node, const tc_assumption *a) {
    for (size_t j = 0; j < node->ncontext; ++j)
        if (typed_equal(&node->context[j], a)) return true;
    return false;
}

static bool typed_declared(TypedReplay *r, const tc_call_evidence *node, tr_term value) {
    JudgmentContext context = {r->context, node->context, node->ncontext};
    uint32_t names;
    return value && tr_term_closed_scope(r->context, value, &names) &&
           (!names || tr_term_visit_names(r->context, value, 0, judgment_declared_name, &context));
}

static const tc_call_evidence *typed_parent(TypedReplay *r, const tc_call_evidence *node, size_t i) {
    if (i >= node->nparents || !node->parents[i] || node->parents[i] > r->index) return NULL;
    return &r->proof->nodes[node->parents[i] - 1];
}

static TcTerm typed_statement(TypedReplay *r, uint32_t mode, tr_term input, tr_term output) {
    if (mode >= r->program->nmodes || !input || !output) return 0;
    const JudgmentMode *j = &r->program->modes[mode];
    if (!judgment_has_ports(r->context, input, "arguments", j->inputs) ||
        !judgment_has_ports(r->context, output, "arguments", j->outputs)) return 0;
    return typed_parts(r->terms, typed_judgment_head(r->terms, j),
                       tr_value_written(r->context, input), tr_value_written(r->context, output));
}

static bool typed_normal(TypedReplay *r, TcTerm term, TcTerm *normal) {
    if (!term) return false;
    TcBinder *binder = tc_binder_new(r->terms);
    if (!binder) { r->terms->failed = true; return false; }
    TcDecision status = tc_binder_compute(binder, term, &r->remaining, normal);
    tc_binder_free(binder);
    if (status == TC_DECIDED_NO_MEMORY) r->terms->failed = true;
    return status == TC_DECIDED_ADMITTED;
}

/* Instantiate an earlier line at the operands explicitly supplied by
 * the article. Its telescope checks each operand in the actual context
 * before opening the next binder. */
static TcTerm typed_instance(TypedReplay *r, const tc_call_evidence *node, const JudgmentLemma *line) {
    if (node->nbindings != (size_t)line->parameters + line->nouter) return 0;
    TcTerm body = line->telescope;
    for (uint32_t j = 0; j < node->nbindings; ++j) {
        tr_term at = node->bindings[j].value;
        if (node->bindings[j].local != j || !typed_declared(r, node, at)) return 0;
        if (j >= line->parameters) {
            if (at != line->outer[j - line->parameters]) return 0;
            continue;
        }
        TcTerm sort, fn, expected, arg = tr_value_written(r->context, at);
        if (!arg || !tc_telescope_field(r->terms, body, &sort, &fn) || !typed_normal(r, sort, &expected) ||
            tc_infer_formation(r->terms, &r->session->formation, arg, expected,
                               &r->names, &r->remaining) != TC_DECIDED_ADMITTED) return 0;
        body = tc_open_abstraction(r->terms, fn, arg);
        if (!body) return 0;
    }
    TcTerm result;
    return typed_normal(r, body, &result) ? result : 0;
}

/* Each proof child is read under exactly the hypotheses available at
 * the citation, plus the names and assumptions of that particular premise.
 * Weakening is allowed. A new hypothesis cannot come from a sibling. */
static bool typed_premise(const tc_call_evidence *node, const tc_call_evidence *child,
                          const tc_assumption *extra, size_t count, const tc_assumption *goal) {
    if (child->judgment != goal->judgment || child->input != goal->input || child->output != goal->output)
        return false;
    for (size_t j = 0; j < count; ++j) {
        const tc_assumption *a = &extra[j];
        if (a->family != JUDGMENT_BINDING) continue;
        for (size_t k = 0; k < node->ncontext; ++k)
            if (node->context[k].family == JUDGMENT_BINDING && node->context[k].input == a->input) return false;
    }
    for (size_t j = 0; j < child->ncontext; ++j) {
        const tc_assumption *a = &child->context[j];
        if (typed_contains(node, a)) continue;
        size_t k = 0;
        while (k < count && !typed_equal(a, &extra[k])) ++k;
        if (k == count) return false;
    }
    return true;
}

static bool typed_line_premises(TypedReplay *r, const tc_call_evidence *node, TcTerm opened) {
    TcTerms *terms = r->terms;
    uint32_t n = tc_length(terms, opened);
    if (n < 2 || n-2 != node->nparents) return false;
    uint64_t next = node->first_name;
    for (uint32_t j = 1; j < n-1; ++j) {
        const tc_call_evidence *child = typed_parent(r, node, j-1);
        TcTerm row = tc_item(terms, opened, j);
        if (!child || tc_length(terms, row) != 5) return false;
        tc_assumption goal = {.judgment = (uint32_t)tc_value(terms, tc_item(terms, row, 2)),
                              .input = tr_term_of(r->context, tc_item(terms, row, 3)),
                              .output = tr_term_of(r->context, tc_item(terms, row, 4))};
        if (goal.judgment == JUDGMENT_SEQUENT) {
            JudgmentSequent sub = {0};
            if (!judgment_open_sequent(r->program, terms, goal.input, next, &sub)) return false;
            bool ok = sub.count && typed_premise(node, child, sub.entries, sub.count-1, &sub.entries[sub.count-1]);
            next += sub.names;
            free(sub.entries);
            if (!ok) return false;
        } else if (!typed_premise(node, child, NULL, 0, &goal)) return false;
    }
    return next == (uint64_t)node->first_name + node->nfresh;
}

static TcTerm typed_line_claim(TypedReplay *r, const tc_call_evidence *node) {
    if (node->assumed) {
        if (!node->assumption || node->assumption > node->ncontext ||
            node->nparents || node->nbindings || node->nfresh) return 0;
        const tc_assumption *a = &node->context[node->assumption - 1];
        return a->family != JUDGMENT_BINDING ? typed_statement(r, a->judgment, a->input, a->output) : 0;
    }
    if (node->rule < r->program->nproof_ports) return 0;
    size_t i = node->rule - r->program->nproof_ports;
    if (i >= r->session->nlines) return 0;
    if (i >= r->proof->lines) {
        /* A higher-order assumption is scoped to the node citing it. */
        size_t k = 0;
        for (; k < node->ncontext; ++k) {
            const tc_assumption *a = &node->context[k];
            if (a->judgment == JUDGMENT_SEQUENT &&
                tc_memo_get(&r->session->hypotheses, a->input) == i+1) break;
        }
        if (k == node->ncontext) return 0;
    }
    const JudgmentLemma *line = &r->session->lines[i];
    TcTerm opened = typed_instance(r, node, line);
    if (!opened || !typed_line_premises(r, node, opened)) return 0;
    TcTerm row = tc_item(r->terms, opened, tc_length(r->terms, opened)-1);
    if (tc_length(r->terms, row) != 5 || line->conclusion.mode != node->judgment) return 0;
    return typed_parts(r->terms, typed_judgment_head(r->terms, &r->program->modes[node->judgment]),
                       tc_item(r->terms, row, 3), tc_item(r->terms, row, 4));
}

/* A checked parent is visible through a single read-only grant. Its
 * conclusion is abstracted over the names introduced at this port.
 * The receiver reopens it at the very names bound by the source rule.
 * The tag and port are private to this one transition problem. */
static TcTerm typed_grant(TypedReplay *r, uint32_t port, TcTerm claim, const TcTerm *names, uint32_t count) {
    TcTerms *terms = r->terms;
    if (!claim) return 0;
    TcTerm closed = count ? tc_binder_capture(terms, names, count, claim) : claim;
    TcTerm owner = tc_integer(terms, (int64_t)r->index + 1), id = tc_integer(terms, port);
    if (!closed || !owner || !id) return 0;
    TcTerm fact[] = {typed_symbol(terms, "grant"), owner, id, closed};
    TcTerm use[] = {typed_word(terms, "seen"), owner, id, typed_symbol(terms, "nil")};
    for (uint32_t j = count; j; --j)
        use[3] = typed_pair(terms, "cons", names[j-1], use[3]);
    if (!fact[0] || !use[0] || !use[3]) return 0;
    TcTerm row = tc_expression(terms, fact, 4);
    if (!row || !tc_program_add_atom(r->session->executor, row)) return 0;
    return tc_expression(terms, use, count ? 4 : 3);
}

/* The context canonicalizes sort annotations. The same occurrence
 * in a proof constructor is an object-language argument, including
 * applications of nullary type constructors. */
static TcTerm typed_sort_argument(TcTerms *terms, TcTerm sort) {
    TcTerm slot = tc_unknown(terms, 0);
    return slot ? tc_sort_view(terms, sort, slot, TC_NULLARY_APPLIED) : 0;
}

/* Conversion certificates give the entire intermediate term after
 * each named edge. Preserve direction, address and the supplied term.
 * The generated checker replays every edge at its actual position. */
static TcTerm typed_conversion(TypedReplay *r, const tc_call_evidence *node) {
    TcTerms *terms = r->terms;
    if (!node->produced || node->judgment != r->program->nmodes ||
        node->rule != r->program->nproof_ports || node->nparents || node->nfresh || node->nbindings ||
        tr_term_kind(r->context, node->produced) != TR_CODE ||
        !judgment_has_ports(r->context, node->input, "arguments", 4) ||
        !judgment_has_ports(r->context, node->output, "arguments", 0)) return 0;
    int64_t code = tr_term_code(r->context, node->produced);
    if (code <= 0 || (uint64_t)code >= tc_total_nodes(terms)) return 0;
    TcTerm witness = (TcTerm)code;
    if (!tc_form_head(terms, witness, "witness")) return 0;
    TcTerm nil = typed_symbol(terms, "nil"), edges = nil;
    for (uint32_t j = tc_length(terms, witness); j > 1; --j) {
        TcTerm edge = tc_item(terms, witness, j-1);
        if (tc_length(terms, edge) != 4 ||
            !(tc_form_head(terms, edge, "forward") || tc_form_head(terms, edge, "reverse"))) return 0;
        TcTerm at = tc_item(terms, edge, 2), location = nil;
        if (!tc_form_head(terms, at, "at")) return 0;
        for (uint32_t k = tc_length(terms, at); k > 1; --k) {
            TcTerm position = tc_item(terms, at, k-1);
            if (tc_kind(terms, position) != TC_INTEGER || tc_value(terms, position) < 0) return 0;
            location = typed_pair(terms, "site", position, location);
        }
        TcTerm data[] = {tc_item(terms, edge, 0), tc_item(terms, edge, 1), location, tc_item(terms, edge, 3)};
        if (!location || tc_kind(terms, data[1]) != TC_STRING || !tc_ground(terms, data[3])) return 0;
        TcTerm one = tc_expression(terms, data, 4);
        edges = typed_pair(terms, "edges", one, edges);
        if (!edges) return 0;
    }
    TcTerm args[4];
    for (uint32_t j = 0; j < 4; ++j) {
        args[j] = tr_operand_written(r->context, tr_term_arg(r->context, node->input, j));
        if (!args[j]) return 0;
    }
    args[0] = typed_sort_argument(terms, args[0]);
    if (!args[0] || args[2] != typed_symbol(terms, "=")) return 0;
    TcTerm data[] = {typed_word(terms, "equality"), args[0], args[1], args[3], edges};
    return data[0] ? tc_expression(terms, data, 5) : 0;
}

static TcTerm typed_fresh_sort(TypedReplay *r, TcTerm type, TcTerm *actuals, uint32_t n, TcTerm supplied) {
    TcTerms *terms = r->terms;
    if (tc_binder_tag(terms, type) == TC_BINDER_INDEX && tc_length(terms, type) == 2) {
        uint32_t ix = tc_index(terms, tc_item(terms, type, 1));
        if (ix >= n) return 0;
        if (!actuals[n-1-ix]) actuals[n-1-ix] = typed_sort_argument(terms, supplied);
        return actuals[n-1-ix];
    }
    if (tc_indices_within(terms, type, 0)) return type;
    TcBinder *binder = tc_binder_new(terms);
    if (!binder) return 0;
    for (uint32_t j = n; j && type; --j) {
        TcTerm v = actuals[j-1] ? actuals[j-1] : tc_unknown(terms, j-1);
        type = v ? tc_binder_substitute(binder, type, v) : 0;
    }
    tc_binder_free(binder);
    TcTerm computed;
    return type && tc_ground(terms, type) && typed_normal(r, type, &computed) ? computed : 0;
}

typedef struct {
    TcTerm binder, hypothesis;
} TypedOpening;

static TcTerm typed_child(TypedReplay *r, const tc_call_evidence *node, const ProofPort *port,
                          uint32_t j, TcTerm *actuals, uint32_t *fresh) {
    const tc_call_evidence *child = typed_parent(r, node, j);
    if (!child) return 0;
    TcTerms *terms = r->terms;
    TcTerm shape = port->child[j];
    uint32_t depth = 0, count = 0;
    for (TcTerm p = shape; tc_length(terms, p); p = tc_item(terms, p, tc_length(terms, p)-1))
        if (++depth > TC_PREMISE_DEPTH) return 0;
    if (!depth) {
        for (size_t i = 0; i < child->ncontext; ++i)
            if (!typed_contains(node, &child->context[i])) return 0;
        if (child->produced)
            return shape == typed_symbol(terms, "equality") ? typed_conversion(r, child) : 0;
        if (child->judgment >= r->program->nmodes ||
            shape != typed_judgment_head(terms, &r->program->modes[child->judgment])) return 0;
        return typed_grant(r, j, typed_statement(r, child->judgment, child->input, child->output), NULL, 0);
    }
    TcTerm *names = calloc(depth, sizeof *names), *all = calloc(depth, sizeof *all);
    TypedOpening *opens = calloc(depth, sizeof *opens);
    size_t *additional = calloc(child->ncontext+1, sizeof *additional);
    TcTerm result = 0;
    if (!names || !all || !opens || !additional) {
        terms->failed = true;
        goto cleanup;
    }
    size_t more = 0, used = 0;
    for (size_t i = 0; i < child->ncontext; ++i)
        if (!typed_contains(node, &child->context[i])) additional[more++] = i;
    for (uint32_t i = 0; i < depth; ++i) {
        const tc_assumption *extra = used < more ? &child->context[additional[used]] : NULL;
        if (tc_form_head(terms, shape, "fresh") && tc_length(terms, shape) == 3) {
            uint64_t number = (uint64_t)node->first_name + *fresh;
            if (*fresh >= node->nfresh || number >= UINT32_MAX) goto cleanup;
            ++*fresh;
            tr_term mark = tr_name(r->context, (uint32_t)number);
            for (size_t k = 0; k < node->ncontext; ++k)
                if (node->context[k].family == JUDGMENT_BINDING && node->context[k].input == mark)
                    goto cleanup;
            if (extra && extra->family == JUDGMENT_BINDING && extra->input == mark) {
                TcTerm sort = tr_value_written(r->context, extra->output);
                if (!sort) goto cleanup;
                TcTerm expected = typed_fresh_sort(r, tc_item(terms, shape, 1), actuals, port->parameters, sort);
                if (!expected || !tc_same_sort(terms, expected, sort)) goto cleanup;
                ++used;
            }
            all[i] = names[count++] = tr_value_written(r->context, mark);
            shape = tc_item(terms, shape, 2);
        } else if (tc_form_head(terms, shape, "assume") && tc_length(terms, shape) == 2) {
            /* Proof binders have a separate range from object names.
             * They disappear when the child proof is abstracted. */
            TcTerm slot = tc_integer(terms, (int64_t)UINT32_MAX + 1 + i);
            all[i] = opens[i].binder = slot ? tc_binding_form(terms, TC_BINDER_NAME, &slot, 1) : 0;
            if (extra && extra->family != JUDGMENT_BINDING) {
                opens[i].hypothesis = typed_statement(r, extra->judgment, extra->input, extra->output);
                if (!opens[i].hypothesis) goto cleanup;
                ++used;
            }
            shape = tc_item(terms, shape, 1);
        } else goto cleanup;
        if (!all[i]) goto cleanup;
    }
    if (used != more || child->judgment >= r->program->nmodes ||
        shape != typed_judgment_head(terms, &r->program->modes[child->judgment])) goto cleanup;
    result = typed_grant(r, j, typed_statement(r, child->judgment, child->input, child->output), names, count);
    for (uint32_t k = depth; result && k; --k) {
        TypedOpening open = opens[k-1];
        if (open.hypothesis) {
            TcTerm use[] = {typed_word(terms, "requires"), open.binder, open.hypothesis, result};
            result = use[0] ? tc_expression(terms, use, 4) : 0;
        }
    }
    if (result) result = tc_binder_capture(terms, all, depth, result);
cleanup:
    free(additional);
    free(opens);
    free(all);
    free(names);
    return result;
}

/* A missing article field is an unknown to be reconstructed by the
 * checker from the stated conclusion and the actual children. At
 * function type expose the whole binding spine, so a body can be
 * matched before a later premise applies it to an argument. */
static TcTerm typed_implicit(TcTerms *terms, uint32_t j, TcTerm sort) {
    uint32_t n = 0;
    while (tc_form_head(terms, sort, "Arrow") && tc_length(terms, sort) == 3) {
        if (++n > TC_RULE_DEPTH) return 0;
        sort = tc_item(terms, sort, 2);
    }
    TcTerm variable = tc_unknown(terms, j);
    if (!n || !variable) return variable;
    TcTerm *spine = calloc((size_t)n+1, sizeof *spine);
    if (!spine) { terms->failed = true; return 0; }
    spine[0] = variable;
    for (uint32_t i = 0; i < n; ++i) spine[i+1] = bound_term(terms, n-1-i);
    TcTerm term = terms->failed ? 0 : tc_binding_form(terms, TC_BINDER_APPLY, spine, n+1);
    free(spine);
    for (uint32_t i = 0; term && i < n; ++i) term = tc_binding_form(terms, TC_BINDER_LAMBDA, &term, 1);
    return term;
}

static TcTerm typed_constructor(TypedReplay *r, const ProofPort *port, const tc_call_evidence *node, TcTerm *args) {
    if (node->judgment != port->mode || node->nparents != port->children ||
        (uint64_t)port->inputs + port->children >= UINT32_MAX) return 0;
    for (size_t j = 0; j < node->nbindings; ++j) {
        uint32_t k = node->bindings[j].local;
        if (k >= port->parameters || args[k] || !typed_declared(r, node, node->bindings[j].value)) return 0;
        uint32_t i = 0;
        while (i < port->inputs && port->position[i] != k) ++i;
        if (i == port->inputs || !(args[k] = tr_value_written(r->context, node->bindings[j].value))) return 0;
    }
    uint32_t size = 1 + port->inputs + port->children, fresh = 0;
    TcTerm *fields = calloc(size, sizeof *fields);
    if (!fields) { r->terms->failed = true; return 0; }
    bool ok = true;
    for (uint32_t j = 0; ok && j < port->children; ++j) {
        fields[1+port->inputs+j] = typed_child(r, node, port, j, args, &fresh);
        ok = fields[1+port->inputs+j] != 0;
    }
    ok = ok && fresh == node->nfresh;
    TcTerm telescope = port->telescope;
    for (uint32_t i = 0; ok && i < port->parameters; ++i) {
        TcTerm sort, body;
        if (!tc_telescope_field(r->terms, telescope, &sort, &body)) { ok = false; break; }
        for (uint32_t j = 0; j < port->inputs; ++j) {
            if (port->position[j] != i) continue;
            if (!args[i]) args[i] = typed_implicit(r->terms, j, sort);
            fields[1+j] = args[i];
            ok = args[i] != 0;
        }
        telescope = tc_item(r->terms, body, 1);
    }
    const char prefix[] = "proof:";
    size_t width = strlen(port->label);
    char *label = malloc(sizeof prefix + width);
    if (!label) r->terms->failed = true;
    else {
        memcpy(label, prefix, sizeof prefix - 1);
        memcpy(label + sizeof prefix - 1, port->label, width+1);
        fields[0] = typed_word(r->terms, label);
        free(label);
    }
    TcTerm result = ok && fields[0] ? tc_expression(r->terms, fields, size) : 0;
    free(fields);
    return result;
}

static TcTerm typed_proof_goal(TypedReplay *r, TcTerm statement, TcTerm witness,
                               const ProofPort *port, const TcTerm *args, TcTerm answer) {
    TcTerms *terms = r->terms;
    uint32_t n = tc_length(terms, statement);
    if (!n || n == UINT32_MAX || !witness || !answer) return 0;
    TcTerm *fields = calloc((size_t)n+1, sizeof *fields);
    if (!fields) { terms->failed = true; return 0; }
    fields[0] = tc_item(terms, statement, 0);
    fields[1] = witness;
    for (uint32_t j = 1; j < n; ++j) fields[j+1] = tc_item(terms, statement, j);
    TcTerm question = tc_expression(terms, fields, n+1);
    free(fields);
    n = port ? port->inputs : 0;
    TcTerm *expected = calloc((size_t)n+1, sizeof *expected);
    if (!expected) { terms->failed = true; return 0; }
    expected[0] = answer;
    for (uint32_t j = 0; j < n; ++j) expected[j+1] = args[port->position[j]];
    TcTerm payload = tc_expression(terms, expected, n+1);
    free(expected);
    TcTerm k = payload ? tc_binding_form(terms, TC_BINDER_QUOTE, &payload, 1) : 0;
    return typed_pair(terms, "goal", question, k);
}

static TcVerdict typed_check_result(TypedReplay *r, const tc_call_evidence *node,
                                    const ProofPort *port, TcTerm *params, TcTerm claim, TcTerm proof) {
    TcTerm answer = typed_symbol(r->terms, "answer");
    TcTerm request = typed_proof_goal(r, claim, proof, port, params, answer);
    if (!request) return TC_INVALID;
    TcProgram *program = r->session->executor;
    TcOutcomes *out = typed_run(r->session, request, program->atoms ? 0 : answer, &r->remaining);
    if (!out) { r->terms->failed = true; return TC_UNDECIDED; }
    TcVerdict verdict = tc_outcomes_finished(out) ? TC_INVALID : TC_INCOMPLETE;
    for (size_t i = 0; i < tc_outcomes_count(out); ++i) {
        size_t used = 0;
        const TcTerm *atoms = tc_outcome_atoms(out, i, &used);
        TcTerm result = typed_observation(program, atoms, used, answer);
        if (!result || !tc_ground(r->terms, result) ||
            tc_length(r->terms, result) != 1 + (port ? port->inputs : 0)) continue;
        if (port && port->parameters) {
            bool formed = true;
            for (uint32_t k = 0; k < port->inputs; ++k) {
                TcTerm value = tc_item(r->terms, result, k+1);
                params[port->position[k]] = value;
                formed &= typed_declared(r, node, tr_term_of(r->context, value));
            }
            if (!formed) continue;
            TcDecision status = tc_telescope_formed(r->terms, &r->session->formation, port->telescope,
                                                   params, port->parameters, &r->names, &r->remaining);
            if (status != TC_DECIDED_ADMITTED) {
                verdict = session_verdict(judgment_formed(r->terms, status, r->remaining));
                continue;
            }
        }
        verdict = TC_CHECKED;
        break;
    }
    tc_outcomes_free(out);
    return verdict;
}

static TcVerdict typed_node(TypedReplay *r) {
    const tc_call_evidence *node = &r->proof->nodes[r->index];
    if (node->nreads || node->nmember_reads || node->nabsences || node->ncomputations ||
        !judgment_open_context(r->context, node->context, node->ncontext, 0) ||
        !typed_declared(r, node, node->input) || !typed_declared(r, node, node->output)) return TC_INVALID;
    /* Context hypotheses too must be closed at their own binder depth.
     * Otherwise decoding a loose index would look like a failed allocation. */
    for (size_t j = 0; j < node->ncontext; ++j) {
        const tc_assumption *a = &node->context[j];
        uint32_t names;
        if (!tr_term_closed_scope(r->context, a->input, &names) ||
            !tr_term_closed_scope(r->context, a->output, &names)) return TC_INVALID;
    }
    tr_verdict formed = judgment_check_input(r->program, r->terms, &r->session->formation,
        (JudgmentQuery){.mode = node->judgment, .input = node->input, .expected = node->output,
                        .open = true, .context = node->context, .ncontext = node->ncontext}, &r->remaining);
    if (formed != TR_ADMITTED) return session_verdict(formed);
    TcDecision names = judgment_bindings(r->terms, r->context, &r->session->formation,
                                        node->context, node->ncontext, &r->names, &r->remaining);
    if (names != TC_DECIDED_ADMITTED) return session_verdict(judgment_formed(r->terms, names, r->remaining));
    const ProofPort *port = NULL;
    TcTerm *params = NULL, claim, proof;
    if (node->produced) {
        proof = typed_conversion(r, node);
        if (!proof) return TC_INVALID;
        TcTerm relation[] = {typed_symbol(r->terms, "equality"), tc_item(r->terms, proof, 1),
                             tc_item(r->terms, proof, 2), tc_item(r->terms, proof, 3)};
        claim = relation[0] ? tc_expression(r->terms, relation, 4) : 0;
    } else {
        claim = typed_statement(r, node->judgment, node->input, node->output);
        if (!claim) return TC_INVALID;
        if (node->assumed || node->rule >= r->program->nproof_ports) {
            TcTerm earlier = typed_line_claim(r, node);
            proof = earlier ? typed_grant(r, 0, earlier, NULL, 0) : 0;
        } else {
            port = &r->program->proof_ports[node->rule];
            params = calloc((size_t)port->parameters + 1, sizeof *params);
            if (!params) { r->terms->failed = true; return TC_UNDECIDED; }
            proof = typed_constructor(r, port, node, params);
        }
    }
    TcVerdict result = proof && claim ? typed_check_result(r, node, port, params, claim, proof) : TC_INVALID;
    free(params);
    return result;
}

static TcVerdict typed_derivation(TcJudgmentSession *session, SessionDerivation *proof) {
    TypedReplay replay = {.session = session, .program = &session->view,
                          .terms = tc_program_terms(session->store), .context = session->view.context,
                          .proof = proof, .remaining = session->how.budget};
    if (!proof->count || !replay.program->nproof_ports) return TC_INVALID;
    size_t fixed = session->executor->atoms;
    TcVerdict result = TC_INVALID;
    for (size_t i = 0; i < proof->count; ++i) {
        if (!replay.remaining) return TC_INCOMPLETE;
        --replay.remaining;
        replay.index = i;
        result = typed_node(&replay);
        session->executor->atoms = fixed;
        free(replay.names.entry);
        replay.names = (TcInferredScope){0};
        if (result != TC_CHECKED) break;
    }
    return result;
}
