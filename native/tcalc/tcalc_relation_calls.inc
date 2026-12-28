/* A scoped computation asks the same judgment table as its caller.
 * The only additional assumptions it can carry are the sorts of names
 * that the computation itself opens. */

typedef struct {
    const JudgmentSource *source;
    tc_producer_table *turn;
    TcOpenScope caller;
    TcTerm marker;
    TcJudgmentPremises calls;
} JudgmentRelations;

/* A nullary judgment has the unique empty telescope. */
static bool relation_declared(const JudgmentMode *mode) {
    return !mode->command && !mode->provider &&
           (mode->sorts || mode->telescope || (!mode->inputs && !mode->outputs));
}

static uint32_t relation_mode(const TcJudgments *declarations, const TcTerms *terms, TcTerm form) {
    if (!tc_form_head(terms, form, "relation") || tc_length(terms, form) < 3) return UINT32_MAX;
    TcTerm name = tc_item(terms, form, 1);
    if (tc_kind(terms, name) != TC_STRING && tc_kind(terms, name) != TC_SYMBOL) return UINT32_MAX;
    size_t count;
    const char *label = tc_bytes(terms, name, &count);
    for (size_t j = 0; j < declarations->nmodes; ++j) {
        const JudgmentMode *mode = &declarations->modes[j];
        if (relation_declared(mode) &&
            (uint64_t)mode->inputs + mode->outputs == tc_length(terms, form) - 3 &&
            spelled(mode->name, label, count)) return (uint32_t)j;
    }
    return UINT32_MAX;
}

/* Static edges include calls in quantified and scoped premises. They
 * are needed before the first proof, to stratify absence queries. */
static bool premise_dependencies(const TcJudgments *declarations, const TcTerms *terms, TcTerm p,
                                 uint32_t **calls, size_t *used) {
    while (tc_form_head(terms, p, "each") || tc_form_head(terms, p, "scope")) {
        p = tc_item(terms, p, tc_length(terms, p) - 1);
        while (tc_binder_tag(terms, p) == TC_BINDER_LAMBDA) p = tc_item(terms, p, 1);
    }
    if (tc_form_head(terms, p, "when")) {
        for (uint32_t i = 1; i < tc_length(terms, p); ++i)
            if (!premise_dependencies(declarations, terms, tc_item(terms, p, i), calls, used)) return false;
        return true;
    }
    uint32_t dep = relation_mode(declarations, terms, p);
    if (dep == UINT32_MAX) return true;
    for (size_t k = 0; k < *used; ++k)
        if ((*calls)[k] == dep) return true;
    if (!*calls) *calls = calloc(declarations->nmodes, sizeof **calls);
    if (!*calls) return false;
    (*calls)[(*used)++] = dep;
    return true;
}

static bool relation_dependencies(const TcJudgments *declarations, const JudgmentProof *proof,
                                  uint32_t **result, size_t *count) {
    const ProgramView *program = proof->program;
    *result = NULL;
    *count = 0;
    for (size_t i = 0; i < program->rules; ++i) {
        const TcStoredRule *rule = &program->rule[i];
        if (!rule->contextual) continue;
        for (uint32_t j = 0; j < rule->reads; ++j)
            if (!premise_dependencies(declarations, proof->terms, program->term[rule->terms + 1 + j], result, count)) {
                free(*result);
                *result = NULL;
                return false;
            }
    }
    return true;
}

/* Reconstruct the declaration-order tuple and all its actual field
 * sorts, including those depending on earlier values. The proof of
 * the child supplies its values. No term in the caller's claim does. */
static TcDecision closed_fact(const JudgmentSource *source, uint32_t index, tr_term input, tr_term output,
                              TcOpenScope scope, TcTerm *result, uint64_t *remaining) {
    TcTerms *terms = source->proof.terms;
    const TcJudgments *declarations = source->declarations;
    if (index >= declarations->nmodes) return TC_DECIDED_DECLINED;
    const JudgmentMode *mode = &declarations->modes[index];
    tr_ctx *context = declarations->context;
    if (!relation_declared(mode) ||
        !judgment_has_ports(context, input, "arguments", mode->inputs) ||
        !judgment_has_ports(context, output, "arguments", mode->outputs))
        return TC_DECIDED_DECLINED;
    uint32_t n = mode->inputs + mode->outputs;
    if (n == UINT32_MAX || (size_t)n + 1 > SIZE_MAX / (2 * sizeof(TcTerm))) return TC_DECIDED_NO_MEMORY;
    if ((uint64_t)n + 1 > *remaining) { *remaining = 0; return TC_DECIDED_INTERRUPTED; }
    *remaining -= (uint64_t)n + 1;
    TcTerm *sorts = calloc((size_t)n + 1, 2 * sizeof *sorts);
    if (!sorts) return TC_DECIDED_NO_MEMORY;
    TcTerm *tuple = sorts + n + 1;
    sorts[0] = tc_symbol(terms, "sorts", 5);
    tuple[0] = tc_symbol(terms, "tuple", 5);
    TcDecision status = sorts[0] && tuple[0] ? TC_DECIDED_ADMITTED : TC_DECIDED_NO_MEMORY;
    TcTerm telescope = mode->telescope;
    TcBinder *binder = NULL;
    for (uint32_t i = 0; status == TC_DECIDED_ADMITTED && i < n; ++i) {
        uint32_t p = judgment_port_position(terms, mode, i);
        tr_term field = p < mode->inputs ? tr_term_arg(context, input, p)
                                        : tr_term_arg(context, output, p - mode->inputs);
        tuple[i + 1] = tr_value_written(context, field);
        if (!tuple[i + 1]) { status = TC_DECIDED_NO_MEMORY; break; }
        /* A receipt can retain the grouping used by its own inference.
         * Supply the caller with the assembled field, including when
         * later sorts in the telescope depend on this field. */
        if (declarations->open_collections || declarations->written) {
            status = tc_normalize_value(terms, tuple[i + 1], false,
                                        &declarations->value_laws, &tuple[i + 1], remaining);
            if (status != TC_DECIDED_ADMITTED) break;
        }
        if (mode->telescope)
            status = tc_function_scope(terms, &binder, telescope, tuple[i + 1], &sorts[i + 1], &telescope, remaining);
        else sorts[i + 1] = tc_item(terms, mode->sorts, p + 1);
    }
    tc_binder_free(binder);
    if (status == TC_DECIDED_ADMITTED && mode->telescope && !tc_telescope_result(terms, telescope))
        status = TC_DECIDED_DECLINED;
    if (status == TC_DECIDED_ADMITTED) {
        TcTerm fields[] = {tc_symbol(terms, "fact", 4), tc_string(terms, mode->name, strlen(mode->name)),
                           tc_expression(terms, sorts, n + 1), tc_expression(terms, tuple, n + 1)};
        TcTerm fact = fields[0] && fields[1] && fields[2] && fields[3] ? tc_expression(terms, fields, 4) : 0;
        *result = fact ? tc_close_premise_scope(terms, fact, scope) : 0;
        if (!*result) status = TC_DECIDED_NO_MEMORY;
    }
    free(sorts);
    return status;
}

static TcDecision change_opening(TcTerms *terms, TcTerm value, const TcSortEntry *from,
                                 const TcSortEntry *to, size_t n, TcTerm *result) {
    if (!n) { *result = value; return TC_DECIDED_ADMITTED; }
    TcTerm closed = tc_close_premise_scope(terms, value, (TcOpenScope){from, n});
    return closed ? tc_open_premise_proof(terms, closed, (TcOpenScope){to, n}, result) :
                    TC_DECIDED_NO_MEMORY;
}

/* Input ports are chosen by the mode. Generate any missing inputs as
 * one tuple, so two occurrences of the same unknown agree. The outputs
 * remain available for the caller to recover from each returned tuple. */
static TcDecision relation_request(void *state, TcTerm goal, TcTerm *request) {
    const JudgmentRelations *reading = state;
    const JudgmentSource *source = reading->source;
    TcTerms *terms = source->proof.terms;
    uint32_t j = relation_mode(source->declarations, terms, goal);
    if (j == UINT32_MAX) return TC_DECIDED_DECLINED;
    const JudgmentMode *mode = &source->declarations->modes[j];
    if (mode->inputs == UINT32_MAX) return TC_DECIDED_NO_MEMORY;
    TcTerm *fields = calloc((size_t)mode->inputs + 1, sizeof *fields);
    if (!fields) return TC_DECIDED_NO_MEMORY;
    fields[0] = tc_integer(terms, j);
    for (uint32_t i = 0; i < mode->inputs + mode->outputs; ++i) {
        uint32_t p = judgment_port_position(terms, mode, i);
        if (p < mode->inputs) fields[p + 1] = tc_item(terms, goal, i + 3);
    }
    *request = fields[0] ? tc_expression(terms, fields, mode->inputs + 1) : 0;
    free(fields);
    return *request ? TC_DECIDED_ADMITTED : TC_DECIDED_NO_MEMORY;
}

/* The relation statement uses declaration order. The proof uses
 * input and output tuples. Project the spelling in exactly the same
 * permutation as the value, then put every answer back at its port. */
static TcSpelling relation_names(TcTerms *terms, const TcJudgments *program, const JudgmentMode *mode,
                                 TcSpelling request, const TcDerivationScopes *scopes, tc_proof_view proof) {
    if (!terms->spelling) return 0;
    uint64_t size = (uint64_t)mode->inputs + mode->outputs + 3;
    if (size > UINT32_MAX) { terms->failed = true; return 0; }
    uint32_t width = (uint32_t)size;
    TcSpelling small[12] = {0};
    TcSpelling *ports = width <= 12 ? small : calloc(width, sizeof *ports);
    if (!ports) { terms->failed = true; return 0; }
    for (uint32_t i = 3; i < width; ++i) {
        uint32_t p = judgment_port_position(terms, mode, i-3);
        if (p < mode->inputs) ports[p+1] = tc_spell_child(terms, request, i);
    }
    TcSpelling input = tc_spell(terms, 0, NULL, 0, ports, mode->inputs+1);
    TcSpelling output = judgment_result_names(terms, program, scopes, proof, input);
    ports[1] = ports[2] = 0;
    for (uint32_t i = 3; i < width; ++i) {
        uint32_t p = judgment_port_position(terms, mode, i-3);
        ports[i] = p < mode->inputs ? tc_spell_child(terms, request, i) :
                   tc_spell_child(terms, output, p - mode->inputs + 1);
    }
    TcSpelling result = tc_spell(terms, 0, NULL, 0, ports, width);
    if (ports != small) free(ports);
    return result;
}

static bool relation_news(void *state, size_t *question) {
    return tc_producer_news(((JudgmentRelations *)state)->turn, question);
}

static TcDecision relation_replies(void *state, TcTerm request, TcOpenScope scope, uint32_t names,
                                  const TcReadings *known, bool later, TcReading *asked,
                                  TcPremiseAnswer **items, size_t *count, uint64_t *remaining) {
    JudgmentRelations *reading = state;
    const JudgmentSource *source = reading->source;
    TcTerms *terms = source->proof.terms;
    tr_ctx *ctx = source->declarations->context;
    if (!tc_length(terms, request) || tc_kind(terms, tc_item(terms, request, 0)) != TC_INTEGER)
        return TC_DECIDED_DECLINED;
    int64_t key = tc_value(terms, tc_item(terms, request, 0));
    if (key < 0 || (uint64_t)key >= source->declarations->nmodes) return TC_DECIDED_DECLINED;
    uint32_t j = (uint32_t)key;
    const JudgmentMode *mode = &source->declarations->modes[j];
    if (tc_length(terms, request) - 1 != mode->inputs) return TC_DECIDED_DECLINED;
    size_t outer = reading->caller.count;
    if (scope.count < outer || scope.count > UINT32_MAX || !reading->turn)
        return TC_DECIDED_INTERRUPTED;
    uint32_t fresh = (uint32_t)(scope.count - outer);
    TcSortEntry *open = scope.count ? calloc(scope.count, sizeof *open) : NULL;
    tr_term *sorts = fresh ? calloc(fresh, sizeof *sorts) : NULL;
    tr_term *args = mode->inputs ? calloc(mode->inputs, sizeof *args) : NULL;
    TcDecision status = TC_DECIDED_NO_MEMORY;
    if ((scope.count && !open) || (fresh && !sorts) || (mode->inputs && !args)) goto done;
    if (outer) memcpy(open, reading->caller.name, outer * sizeof *open);
    for (uint32_t i = 0; i < fresh; ++i) {
        size_t k = outer + i;
        status = change_opening(terms, scope.name[k].sort, scope.name, open, k, &open[k].sort);
        if (status != TC_DECIDED_ADMITTED) goto done;
        tr_term name = tc_producer_name(reading->turn, i);
        open[k].name = name ? tr_value_written(ctx, name) : 0;
        sorts[i] = tr_term_of(ctx, open[k].sort);
        if (!open[k].name || !sorts[i]) { status = TC_DECIDED_NO_MEMORY; goto done; }
    }
    for (uint32_t p = 0; p < mode->inputs; ++p) {
        TcTerm arg = tc_item(terms, request, p + 1);
        if (!tc_ground(terms, arg)) { status = TC_DECIDED_INTERRUPTED; goto done; }
        TcTerm value = 0;
        status = change_opening(terms, arg, scope.name, open, scope.count, &value);
        if (status != TC_DECIDED_ADMITTED) goto done;
        args[p] = tr_term_of(ctx, value);
        if (!args[p]) { status = TC_DECIDED_INTERRUPTED; goto done; }
    }
    tr_term input = tr_app(ctx, tr_symbol(ctx, "arguments", mode->inputs), args);
    const tc_table_reply *replies;
    size_t size;
    if (!input || !tc_producer_read(reading->turn, j, input, sorts, fresh, &replies, &size)) {
        status = TC_DECIDED_INTERRUPTED;
        goto done;
    }
    *asked = (TcReading){tc_judgment_question(tc_producer_question(reading->turn)), later ? 0 : size};
    size_t unread = tc_first_unread(known, asked->question);
    replies += unread;
    size = size > unread ? size - unread : 0;
    status = TC_DECIDED_ADMITTED;
    if (later) *count = size;
    if (later || !size) goto done;
    if (!reading->marker) reading->marker = tc_private_name(terms);
    TcPremiseAnswer *found = calloc(size, sizeof *found);
    if (!found || !reading->marker) { free(found); status = TC_DECIDED_NO_MEMORY; goto done; }
    for (size_t i = 0; i < size; ++i) {
        status = closed_fact(source, j, input, replies[i].output, (TcOpenScope){open,scope.count},
                             &found[i].statement, remaining);
        if (status != TC_DECIDED_ADMITTED) break;
        if (replies[i].citation > INT64_MAX) { status = TC_DECIDED_INTERRUPTED; break; }
        found[i].spelling = relation_names(terms, source->declarations, mode, names, tc_producer_scopes(reading->turn),
                                            tc_producer_proof(reading->turn, replies[i].citation));
        TcTerm fields[] = {reading->marker, tc_integer(terms, (int64_t)replies[i].citation)};
        found[i].proof = fields[1] ? tc_expression(terms, fields, 2) : 0;
        if (!found[i].proof) { status = TC_DECIDED_NO_MEMORY; break; }
    }
    if (status != TC_DECIDED_ADMITTED) free(found);
    else { *items = found; *count = size; }
done:
    free(args);
    free(sorts);
    free(open);
    return status;
}

/* A private head marks a subproof while the computation is searching.
 * Number only its occurrences in the selected claim. No part of a
 * submitted term can contain this fresh head. Each occurrence gets its
 * own citation, even when two uses point to the same tabled answer. */
typedef struct {
    TcTerm term, *parts;
    uint32_t next;
} JudgmentVisit;

static TcTerm number_premises(JudgmentRelations *links, TcTerm proof, size_t *work) {
    if (!links->marker) return proof;
    TcTerms *terms = links->source->proof.terms;
    size_t count = 0, capacity = 0, ordinal = 0;
    JudgmentVisit *stack = NULL;
    TcTerm term = proof;
    while (*work) {
        --*work;
        /* Only the spine containing citations needs to be rebuilt. A shared
         * subproof with a marker still gets a number at every occurrence. */
        uint32_t length = (terms->node[term].ground & TC_NODE_NO_PRIVATE) ? 0 : tc_length(terms, term);
        if (length) {
            if (tc_item(terms, term, 0) == links->marker) {
                if (length != 2) break;
                TcTerm key = tc_item(terms, term, 1);
                if (tc_kind(terms, key) != TC_INTEGER || ordinal >= INT64_MAX ||
                    !tc_producer_cite(links->turn, (size_t)tc_value(terms, key))) break;
                TcTerm ref[] = {tc_symbol(terms, "judgment", 8), tc_integer(terms, (int64_t)++ordinal)};
                term = ref[0] && ref[1] ? tc_expression(terms, ref, 2) : 0;
                if (!term) break;
            } else {
                if (length > *work) { *work = 0; break; }
                JudgmentVisit *more = judgment_grow(stack, count, &capacity, sizeof *stack);
                if (!more) { terms->failed = true; break; }
                stack = more;
                TcTerm *children = judgment_room(terms, length, sizeof *children);
                if (!children) break;
                stack[count++] = (JudgmentVisit){term, children, 0};
                term = tc_item(terms, term, 0);
                continue;
            }
        }
        while (count) {
            JudgmentVisit *parent = &stack[count - 1];
            parent->parts[parent->next++] = term;
            uint32_t size = tc_length(terms, parent->term);
            if (parent->next < size) {
                term = tc_item(terms, parent->term, parent->next);
                break;
            }
            term = tc_expression(terms, parent->parts, size);
            free(parent->parts);
            --count;
            if (!term) break;
        }
        if (!count) { free(stack); return term; }
        if (!term) break;
    }
    while (count) free(stack[--count].parts);
    free(stack);
    return 0;
}

/* The scheduler has checked the original context and the exact set
 * of fresh declarations. Recover their telescope in introduction order
 * independently of the order in which the context was written. */
static TcDecision child_fact(const JudgmentSource *source, TcOpenScope caller,
                             const tc_call_evidence *node, const tc_call_evidence *child,
                             TcTerm *fact, uint64_t *remaining) {
    if (node->ncontext > child->ncontext) return TC_DECIDED_DECLINED;
    size_t n = child->ncontext - node->ncontext;
    if (!n) return closed_fact(source, child->judgment, child->input, child->output,
                               caller, fact, remaining);
    if (n > UINT32_MAX || caller.count > UINT32_MAX - n) return TC_DECIDED_DECLINED;
    tr_ctx *context = source->declarations->context;
    TcSortEntry *fields = calloc(caller.count + n, sizeof *fields);
    if (!fields) return TC_DECIDED_NO_MEMORY;
    if (caller.count) memcpy(fields, caller.name, caller.count * sizeof *fields);
    uint32_t top = 0;
    for (size_t i = 0; i < child->ncontext; ++i) {
        const tc_assumption *b = &child->context[i];
        if (b->family == JUDGMENT_BINDING && tr_term_kind(context, b->input) == TR_NAME &&
            tr_term_index(context, b->input) > top) top = tr_term_index(context, b->input);
    }
    TcDecision status = TC_DECIDED_DECLINED;
    if ((uint64_t)top + 1 < n) goto done;
    uint32_t first = (uint32_t)((uint64_t)top + 1 - n);
    for (size_t i = 0; i < child->ncontext; ++i) {
        const tc_assumption *b = &child->context[i];
        if (b->family != JUDGMENT_BINDING || tr_term_kind(context, b->input) != TR_NAME) continue;
        uint32_t name = tr_term_index(context, b->input);
        if (name < first) continue;
        TcSortEntry *field = &fields[caller.count + name - first];
        if (field->name) goto done;
        field->name = tr_value_written(context, b->input);
        field->sort = tr_value_written(context, b->output);
        if (!field->name || !field->sort) { status = TC_DECIDED_NO_MEMORY; goto done; }
    }
    for (size_t i = 0; i < n; ++i) if (!fields[caller.count + i].name) goto done;
    status = closed_fact(source, child->judgment, child->input, child->output,
                         (TcOpenScope){fields,caller.count + n}, fact, remaining);
done:
    free(fields);
    return status;
}
